import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s39585 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 9002839860469435924516) (lf 90117)) (node (lf 1433647) (lf 1117010366271782998) (lf 9002920943954426413126) (lf 1433647)) (node (lf 16040714383) (lf 9150666020136072118318) (lf 16040714383) (lf 16040714383)) (node (lf 16712114419) (lf 122607895248952) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155085) (lf 107212047613968) (lf 7748461264554416341030) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 7600923328666862616592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 7896071256936496496698) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 127558114336860) (lf 2072701) (lf 2072701))) (node (node (lf 101165808402568) (lf 113260637044776) (lf 6936804531906789441586) (lf 101165808402568)) (node (lf 139101174472891) (lf 963872580610506780) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547813) (lf 122607492390962) (lf 16443547813) (lf 16443547813)) (node (lf 8658034801) (lf 7231970428395444469768) (lf 8658034801) (lf 8658034801))) (node (node (lf 1351717) (lf 1135007172595253302) (lf 8707773031077955321912) (lf 1351717)) (node (lf 8486430125394151096454) (lf 981890277923356712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2072813) (lf 122606553071652) (lf 2072813) (lf 2072813)) (node (lf 3326251) (lf 7748461250260765179916) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 8707745998485074772004) (lf 4630618117)) (node (lf 1433745) (lf 783705503086903312) (lf 990907372917162066) (lf 1433745)) (node (lf 12470512453668770955282) (lf 900825483422728244) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 1062972120223285308) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 981874338628845584) (lf 1044942876830105638) (lf 5301739535)) (node (lf 31339772813353) (lf 9298122862643030704144) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 7896107289032050409536) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 6272631650169745866760) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478020867438799962124) (lf 878307492130979886) (lf 7305793456577180106802) (lf 10478020867438799962124)) (node (lf 11806208975238779568160) (lf 1135017065582231580) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 1004423672310235144) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 909801897425715208) (lf 3227907) (lf 3227907))) (node (node (lf 88859811084653856798556166) (lf 900825483422752832) (lf 882808886963765308) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 1135024762163740712) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 1004410480183771174) (lf 16040911023) (lf 16040911023)) (node (lf 3440955) (lf 9002956940865608237068) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3228021) (lf 990882084149723172) (lf 13356032135)) (node (lf 92487031319406406334308386) (lf 900799095143464976) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 1117005965339246644) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259286072) (lf 1098986074036666436) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1224988445433233416) (lf 102265520603164) (lf 801734198066298922) (lf 1224988445433233416)) (node (lf 32439015923739) (lf 131948911853596) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 9298140903429819285568) (lf 942183) (lf 942183)) (node (lf 9335178535360133824700) (lf 7305658325498614562824) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319063) (lf 105557411659811) (lf 945853784188928050) (lf 1319063)) (node (lf 680003) (lf 900815587817930792) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 1004410478438940684) (lf 7315742763) (lf 7315742763)) (node (lf 3375377) (lf 6567779557548658819084) (lf 3375377) (lf 3375377))) (node (node (lf 1333096278779019300) (lf 1116998268757737507) (lf 8707809062073997606972) (lf 1333096278779019300)) (node (lf 14698504331) (lf 1135002771930906670) (lf 14698504331) (lf 14698504331)) (node (lf 17248952553) (lf 1004410480452206634) (lf 17248952553) (lf 17248952553)) (node (lf 3293509) (lf 1044926384021225508) (lf 3293509) (lf 3293509)))) (node (node (node (lf 109960827576454) (lf 3416479) (lf 1044928583178731558) (lf 109960827576454)) (node (lf 64325255864357) (lf 900799095143563280) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401673) (lf 9150449851752004452406) (lf 5973401673) (lf 5973401673)) (node (lf 8389615731) (lf 1099000918181838922) (lf 8389615731) (lf 8389615731))) (node (node (lf 10109185075051814371347) (lf 138549404860444) (lf 7305793452179133595690) (lf 10109185075051814371347)) (node (lf 9224227824150620029082) (lf 113254932578332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 8043744299713359953998) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 7231925392399170682888) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 138551552344116) (lf 1044938479991488568) (lf 4362346525)) (node (lf 47834057990151) (lf 864791188308672552) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930661) (lf 860280998322323492) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490079) (lf 7231871351402665394188) (lf 3490079) (lf 3490079))) (node (node (lf 8633913991695749628042) (lf 1135017068199903304) (lf 909834882774548548) (lf 8633913991695749628042)) (node (lf 1941645) (lf 9150449847353957941294) (lf 1941645) (lf 1941645)) (node (lf 16846315731) (lf 1004413779524010034) (lf 16846315731) (lf 16846315731)) (node (lf 3359055) (lf 7305712384087305895972) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3293533) (lf 7748479277853414228004) (lf 155659)) (node (lf 11142328850567594852390) (lf 1080983768276009050) (lf 127556637098054) (lf 11142328850567594852390)) (node (lf 1695889) (lf 864791188308672564) (lf 1695889) (lf 1695889)) (node (lf 16712114405) (lf 1062954527768805432) (lf 16712114405) (lf 16712114405))) (node (node (lf 1206973497100812292) (lf 819744752043212816) (lf 8707691956389057855526) (lf 1206973497100812292)) (node (lf 101717107859607) (lf 9150449830861283524624) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 9298023806540972556346) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 129757942898796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 131952334995496) (lf 828760193877082162) (lf 3959660571)) (node (lf 1564735) (lf 1135009369000722460) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 1004392885984198664) (lf 7449927751) (lf 7449927751)) (node (lf 8657969217) (lf 8117414143935113560072) (lf 8657969217) (lf 8657969217))) (node (node (lf 10773348927599102173218) (lf 900822190994817082) (lf 990893079266000952) (lf 10773348927599102173218)) (node (lf 48933166964805) (lf 963880277192015912) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211023) (lf 127558315442212) (lf 7584211023) (lf 7584211023)) (node (lf 3506479) (lf 9002839847275296391180) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3260781) (lf 891802892078989348) (lf 1543577607)) (node (lf 1974465) (lf 864770297587531792) (lf 1098999263142838360) (lf 1974465)) (node (lf 1089990970954113218) (lf 1080969471201902644) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 909834889686761540) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 1116982327450206224) (lf 8707773021182350671910) (lf 13892722831)) (node (lf 66524279136297) (lf 9150666003643397701648) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 9298059838636526469184) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 7231862342004387381256) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164998020038606860) (lf 927848737299611694) (lf 8117450195821876772914) (lf 10478164998020038606860)) (node (lf 11806492703664705568800) (lf 981902372551442460) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803301) (lf 1098983321566609416) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 945830694444744712) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 927847081589628992) (lf 7453376421863937851452) (lf 127005875364007)) (node (lf 15638012041) (lf 1117024657037197352) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723052) (lf 122606687289382) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3350935) (lf 9003001976861882023948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3252619) (lf 1044956070835617828) (lf 40133315338247)) (node (lf 102266796662946) (lf 1080943082922639376) (lf 102266796662946) (lf 102266796662946)) (node (lf 65426915254343) (lf 1117010363385823284) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775456441) (lf 122608834773062) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956873) (lf 109964249595932) (lf 7231952432688632627242) (lf 9731956873)) (node (lf 94905178124558541550665754) (lf 837765192095219740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 7896134315027861192776) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 9002758780282980319240) (lf 1056879) (lf 1056879))) (node (node (lf 1269911) (lf 113260637044788) (lf 1098976173398622258) (lf 1269911)) (node (lf 1728707) (lf 1116988373152940072) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 1004418175020449804) (lf 7181262891) (lf 7181262891)) (node (lf 3490065) (lf 7305649320498383061004) (lf 3490065) (lf 3490065))) (node (node (lf 1400875) (lf 1135014321366990912) (lf 1098981670956761148) (lf 1400875)) (node (lf 1810635) (lf 8855256906177794457646) (lf 1810635) (lf 1810635)) (node (lf 7852679251) (lf 122606955724842) (lf 7852679251) (lf 7852679251)) (node (lf 3227975) (lf 6936741473815424745508) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033271307) (lf 3383707) (lf 6936777503711955402790) (lf 5033271307)) (node (lf 11363716799950966136882) (lf 1116971880478572560) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248486510664) (lf 9150485880549023481910) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8255332411) (lf 127558315819090) (lf 8255332411) (lf 8255332411))) (node (node (lf 1499287) (lf 95668450738216) (lf 1044942877098541098) (lf 1499287)) (node (lf 35738222026805) (lf 136347495333916) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 9298276019115222040654) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 1044932979212042248) (lf 2023663) (lf 2023663))) (node (node (lf 532513) (lf 864791188510081078) (lf 7748515317645549535288) (lf 532513)) (node (lf 98531217821735768159698950) (lf 1116992771199516712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399517284) (lf 860288694903832612) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227941) (lf 1044926382410612748) (lf 3227941) (lf 3227941))) (node (node (lf 1941675) (lf 981897981551394894) (lf 8117513256112264724548) (lf 1941675)) (node (lf 1062970471896088716) (lf 8855337970971087274030) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2007157) (lf 127556168073266) (lf 2007157) (lf 2007157)) (node (lf 3539279) (lf 1044932981091090468) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 8707709969688055742500) (lf 1335431)) (node (lf 11745452175) (lf 1135026965952036954) (lf 9003002008747719229510) (lf 11745452175)) (node (lf 1646737) (lf 1116992771199516724) (lf 1646737) (lf 1646737)) (node (lf 8121147495) (lf 1004410481660166204) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940491) (lf 864780748316999696) (lf 846767995316830246) (lf 9731940491)) (node (lf 135801968418983) (lf 8855337954478412857360) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 8043708259921224646714) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 1099008066416705644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 138549404860456) (lf 9002839868166017318962) (lf 12550627467)) (node (lf 516143) (lf 981890277923356700) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 1004400582565707784) (lf 16577798375) (lf 16577798375)) (node (lf 17249050817) (lf 882780299661443080) (lf 17249050817) (lf 17249050817))) (node (node (lf 15302172834) (lf 981886984287633466) (lf 1044956072177795128) (lf 15302172834)) (node (lf 1477220814650114056) (lf 1135017065582231592) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449731119) (lf 860280998456541222) (lf 7449731119) (lf 7449731119)) (node (lf 3375413) (lf 9002857861673805905932) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9002902910864219226148) (lf 9597689991)) (node (lf 32439284441139) (lf 1080943082922541072) (lf 1099005867192123484) (lf 32439284441139)) (node (lf 16443400389) (lf 963880277192015924) (lf 16443400389) (lf 16443400389)) (node (lf 9150697582724241866934) (lf 1004418178778546244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 10939072540) (lf 1044956070969835558) (lf 13892706439)) (node (lf 66524816023593) (lf 3489988636) (lf 66524816023593) (lf 66524816023593)) (node (lf 193522637176920) (lf 9150512907644345892928) (lf 193522637176920) (lf 193522637176920)) (node (lf 139104664527069) (lf 1044925282630533128) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270351) (lf 1080959579020197934) (lf 7748524321546269409330) (lf 270351)) (node (lf 17248559293) (lf 1080983764853276700) (lf 17248559293) (lf 17248559293)) (node (lf 9150666052579048063176) (lf 860278797688422412) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227913) (lf 1062924286098604040) (lf 3227913) (lf 3227913))) (node (node (lf 1035927981531652258) (lf 981890277923356707) (lf 8707755018878469062716) (lf 1035927981531652258)) (node (lf 50033081278475) (lf 837765192095268910) (lf 50033081278475) (lf 50033081278475)) (node (lf 202318730371180) (lf 127558315458598) (lf 202318730371180) (lf 202318730371180)) (node (lf 3473729) (lf 6789149506826970382372) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 1099005863434027044) (lf 40134926016521)) (node (lf 33538930286643) (lf 7084333429808762830864) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834326425623) (lf 1135026961187029044) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185273) (lf 1062972120894373958) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187981) (lf 117660831105052) (lf 828755795830571050) (lf 1187981)) (node (lf 138001394393267) (lf 963865983540641820) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 8855401035659521736776) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 7231889363602151653384) (lf 974959) (lf 974959))) (node (node (lf 1237135) (lf 119859854393396) (lf 1099005864373551154) (lf 1237135)) (node (lf 11953940559313576148996) (lf 105557411659816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 990896930777956364) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 8117306059743079727116) (lf 3391773) (lf 3391773))) (node (node (lf 10994736874783047434250) (lf 981894683016511560) (lf 1099005865044639804) (lf 10994736874783047434250)) (node (lf 15906611403) (lf 8043618181331607306286) (lf 15906611403) (lf 15906611403)) (node (lf 8255332403) (lf 1099000916034355242) (lf 8255332403) (lf 8255332403)) (node (lf 3424585) (lf 7748398213060121411620) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11476770955) (lf 3539327) (lf 801731999043043366) (lf 11476770955)) (node (lf 31339772796967) (lf 9150404794865009737744) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 8043744286519220420662) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 120959097602136) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 100066497314856) (lf 1044946175633473578) (lf 14429905047)) (node (lf 68723570860085) (lf 963870381587218460) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564517) (lf 9150666042126304673878) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 7305739390291907379208) (lf 1958079) (lf 1958079))) (node (node (lf 303139) (lf 963870386754863158) (lf 9002893914660080746552) (lf 303139)) (node (lf 127008023060679) (lf 927843783054671912) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 882810541331480612) (lf 16980484331) (lf 16980484331)) (node (lf 3162407) (lf 7305712370893166362636) (lf 3162407) (lf 3162407))) (node (node (lf 1548453) (lf 1117005970372755534) (lf 127556502880324) (lf 1548453)) (node (lf 1504245711217672206) (lf 8043708253324154880046) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 68727597867061) (lf 860290895269298232) (lf 68727597867061) (lf 68727597867061)) (node (lf 3359063) (lf 7231952429390097743908) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 7748515306650433257508) (lf 872488965)) (node (lf 16040452239) (lf 1135039060579942512) (lf 990902974870650954) (lf 16040452239)) (node (lf 63228026216531) (lf 963872580610506804) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798679) (lf 122608163684412) (lf 7986798679) (lf 7986798679))) (node (node (lf 1171471) (lf 927831143100301328) (lf 9002857875967457067046) (lf 1171471)) (node (lf 9076653869361651826838) (lf 8043708236831480463376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 9150666026733141884986) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 6936606350433440595976) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025421) (lf 107214061076526) (lf 8117414167024857743410) (lf 33537051025421)) (node (lf 1564847) (lf 963880277192015900) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 1004410478170505224) (lf 16040911015) (lf 16040911015)) (node (lf 1157563659344281792) (lf 891787498916200456) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 56628003282983) (lf 1116999922454822970) (lf 1099005864776204344) (lf 56628003282983)) (node (lf 128106595147973) (lf 1135020364117164072) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194287) (lf 1004403883113906214) (lf 16175194287) (lf 16175194287)) (node (lf 3424567) (lf 1044942875085275148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 8707773020082839044132) (lf 11208351879)) (node (lf 32439284424723) (lf 79168327188496) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810629) (lf 1135017065582231604) (lf 1810629) (lf 1810629)) (node (lf 13872528070710259515480) (lf 127556503724100) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 9346855575561) (lf 10939170844) (lf 1099005863568244774) (lf 9346855575561)) (node (lf 16711688377) (lf 109955994943516) (lf 16711688377) (lf 16711688377)) (node (lf 193522637144096) (lf 9150548936441364922432) (lf 193522637144096) (lf 193522637144096)) (node (lf 9445872513900345131228) (lf 6567788562548890320904) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188431) (lf 100066497314868) (lf 9002902918560800620594) (lf 188431)) (node (lf 1597507) (lf 1135043453861691420) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465800) (lf 860288693293219852) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195149) (lf 1062977064535949320) (lf 3195149) (lf 3195149))) (node (node (lf 31338833174565) (lf 1080969471201902627) (lf 1044946176841433148) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 963865983540690990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974511) (lf 1099000915765919782) (lf 1974511) (lf 1974511)) (node (lf 3178821) (lf 7453232293481722200100) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152083120300036) (lf 3187075) (lf 6936741474914936373286) (lf 9740205152083120300036)) (node (lf 64325524299827) (lf 9297942718657935556624) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917328870719638) (lf 7084387493895012302902) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 122609103208522) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570224147) (lf 131954482479132) (lf 7231970447087142141994) (lf 5570224147)) (node (lf 138001260109979) (lf 100059182432284) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 9298140907827865796680) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 1044928581165465608) (lf 2105591) (lf 2105591))) (node (node (lf 1826959) (lf 131954482479156) (lf 7453331383668640809016) (lf 1826959)) (node (lf 1876165) (lf 119852807651368) (lf 1876165) (lf 1876165)) (node (lf 15772246187) (lf 1062954524816015372) (lf 15772246187) (lf 15772246187)) (node (lf 3522845) (lf 6272640659568023879692) (lf 3522845) (lf 3522845))) (node (node (lf 15772016811) (lf 1080973874818842696) (lf 1044943978355015748) (lf 15772016811)) (node (lf 1941701) (lf 7600923345159537033262) (lf 1941701) (lf 1941701)) (node (lf 16443662547) (lf 1004406082942500914) (lf 16443662547) (lf 16443662547)) (node (lf 3244363) (lf 8707628904894762926116) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11476885643) (lf 100066497421366) (lf 9002812839971183280166) (lf 11476885643)) (node (lf 65424633258007) (lf 8855274904083629555728) (lf 65424633258007) (lf 65424633258007)) (node (lf 12765696388745191374874) (lf 9150666024534118629430) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250203) (lf 129755190755416) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319049) (lf 105557613084712) (lf 1062942977796276266) (lf 1319049)) (node (lf 68723839311901) (lf 1135007169977434140) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 9298239996915272777818) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 8117396129536604045320) (lf 8658067577) (lf 8658067577))) (node (node (lf 1351843) (lf 1080963977066709046) (lf 9002902921859335503928) (lf 1351843)) (node (lf 127007486173319) (lf 1135009369000722472) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974509) (lf 1004413778584485924) (lf 1974509) (lf 1974509)) (node (lf 3162411) (lf 9002812825677532119052) (lf 3162411) (lf 3162411))) (node (node (lf 1941693) (lf 981902372551442499) (lf 1062977068562481220) (lf 1941693)) (node (lf 16040714443) (lf 9150548926545760272430) (lf 16040714443) (lf 16040714443)) (node (lf 13724918087124272316468) (lf 1004411580903374904) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3211609) (lf 828752497295687716) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 7231970443788607258660) (lf 155653)) (node (lf 25841409253391) (lf 1117010368419266646) (lf 945864779305205830) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 9298239972726016966702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 1004423675531460664) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944059559947) (lf 89619861667856) (lf 828753596807315494) (lf 15944059559947)) (node (lf 101717107957927) (lf 7896071233846752313360) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 8043645209526441345082) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 127558315901020) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 113262784528424) (lf 7231952437086679138354) (lf 1269787)) (node (lf 16980091067) (lf 981886979388424220) (lf 16980091067) (lf 16980091067)) (node (lf 15369543845) (lf 860264503768612872) (lf 15369543845) (lf 15369543845)) (node (lf 1056889) (lf 7305757404690416893960) (lf 1056889) (lf 1056889))) (node (node (lf 29139809902597) (lf 1135014320695902262) (lf 945857082723811384) (lf 29139809902597)) (node (lf 8486466154191170060422) (lf 1080969471201902632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 990896932388569124) (lf 1957999) (lf 1957999)) (node (lf 3359023) (lf 828739303156154380) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 9002893903664964468772) (lf 4630814725)) (node (lf 1974447) (lf 79168327090192) (lf 1098993765584666706) (lf 1974447)) (node (lf 14698602707) (lf 927847081589604404) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 1098983325056270396) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 981891930814890000) (lf 8707745999584586399782) (lf 5301985295)) (node (lf 66524279136309) (lf 8855419019271705673744) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 8043681241621995257920) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245757) (lf 6567779555349635563528) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164982626875817996) (lf 900815593925050414) (lf 7453367409167124955186) (lf 10478164982626875817996)) (node (lf 11806492703664705601592) (lf 963883575726948380) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136905372803303) (lf 127556167729160) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260675) (lf 8117477194329896861704) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120682653817520134) (lf 900827140743299136) (lf 8117450201319434911804) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 1080983764853276712) (lf 15638012101) (lf 15638012101)) (node (lf 16040714415) (lf 1004411579695415334) (lf 16040714415) (lf 16040714415)) (node (lf 3506491) (lf 990868890010189836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 127554355396644) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 927820693310341136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587207) (lf 1135020364117164084) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710125068344) (lf 1099000917779185732) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1224996691971784716) (lf 107214866432028) (lf 1044932981493743658) (lf 1224996691971784716)) (node (lf 67623924949035) (lf 136347495235612) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 9150666030031676768320) (lf 942187) (lf 942187)) (node (lf 9445872510601273245884) (lf 747672310840082440) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319055) (lf 105564055535668) (lf 9002956961756329164850) (lf 1319055)) (node (lf 1614019) (lf 927837185984806952) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 1004411577950584844) (lf 7449960523) (lf 7449960523)) (node (lf 3408145) (lf 6789140486433576091660) (lf 3408145) (lf 3408145))) (node (node (lf 1333088032240467976) (lf 1116998271643877440) (lf 990895278289256508) (lf 1333088032240467976)) (node (lf 129207314800843) (lf 6863008546213539004462) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974505) (lf 1004411579963850794) (lf 1974505) (lf 1974505)) (node (lf 3342661) (lf 8707610890496253411364) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 3506557) (lf 8707628905994274553894) (lf 1138699)) (node (lf 64325524299813) (lf 963849490866274320) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901719) (lf 9298023804341949300790) (lf 8120901719) (lf 8120901719)) (node (lf 8389615723) (lf 115461539430482) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237015) (lf 138546787147804) (lf 7453367404769078444074) (lf 1237015)) (node (lf 9224227824150619963546) (lf 117653515960348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1597603) (lf 8855401038958056620110) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 7305712368694143107080) (lf 2056431) (lf 2056431))) (node (node (lf 270365) (lf 837769597188259894) (lf 8707709980683172020280) (lf 270365)) (node (lf 98530627489893313900199942) (lf 900819985864507432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 1004396186398179364) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522847) (lf 7453232280287582666764) (lf 3522847) (lf 3522847))) (node (node (lf 1400997) (lf 1135017070347386952) (lf 8117477227315245695044) (lf 1400997)) (node (lf 15906611397) (lf 9298023799943902789678) (lf 15906611397) (lf 15906611397)) (node (lf 16846315699) (lf 1004418177570586674) (lf 16846315699) (lf 16846315699)) (node (lf 3440975) (lf 7748434241857140441124) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 846766895805202468) (lf 548883)) (node (lf 11142328850567594852366) (lf 1080983770423492698) (lf 1062958370959065158) (lf 11142328850567594852366)) (node (lf 16174932169) (lf 900819985864507444) (lf 16174932169) (lf 16174932169)) (node (lf 16980549861) (lf 1062972119954849848) (lf 16980549861) (lf 16980549861))) (node (node (lf 1206980094371930122) (lf 878301992559493136) (lf 9002839861568947552294) (lf 1206980094371930122)) (node (lf 135802102669479) (lf 9298023783451228373008) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 8855337977568157040698) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889492573) (lf 129757943160940) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107144219) (lf 131954482479144) (lf 8117396152626348228658) (lf 6107144219)) (node (lf 532543) (lf 900825483422728220) (lf 532543) (lf 532543)) (node (lf 7986798663) (lf 860278797419986952) (lf 7986798663) (lf 7986798663)) (node (lf 1056833) (lf 1044938476770263048) (lf 1056833) (lf 1056833))) (node (node (lf 10773348921001831055364) (lf 900827140340645946) (lf 127555697573944) (lf 10773348921001831055364)) (node (lf 40136939708425) (lf 981894675969933352) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 1062972118612672548) (lf 7584210991) (lf 7584210991)) (node (lf 3162419) (lf 7305757406889440149516) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 8117459195324550135844) (lf 2617319431)) (node (lf 1974417) (lf 900799095143366672) (lf 129757942218840) (lf 1974417)) (node (lf 14832787653) (lf 1116998268757737524) (lf 14832787653) (lf 14832787653)) (node (lf 16577781975) (lf 1004413780731969604) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 1116999919636250640) (lf 127554489614374) (lf 11745222795)) (node (lf 35737953542185) (lf 9298239956233342550032) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 7896134310629814681664) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 7305649318299359805448) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164998020239958028) (lf 963865988708352046) (lf 1044942877635412018) (lf 10478164998020239958028)) (node (lf 12953559225) (lf 1080981565829988380) (lf 12953559225) (lf 12953559225)) (node (lf 132506789388489) (lf 1099000913752653832) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326211) (lf 8117513223126915891208) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427527) (lf 927848738507571264) (lf 891816086218522684) (lf 127005338427527)) (node (lf 1044945627757707400) (lf 1135039055815114792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317723713644) (lf 990896932522786854) (lf 202317723713644) (lf 202317723713644)) (node (lf 3375425) (lf 1099005861823414284) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541129293829) (lf 3375481) (lf 8707854084876131860516) (lf 22541129293829)) (node (lf 1089973376620322978) (lf 1116971880478474256) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106488855) (lf 1135024762163740724) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283625) (lf 1004423676470984774) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187983) (lf 113260637044764) (lf 7305739408983605051434) (lf 1187983)) (node (lf 94905178124558541550600218) (lf 864786790262095900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 9150512912042392404040) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 6567806576947399835656) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 113262784528436) (lf 1044956071775141938) (lf 1269903)) (node (lf 1613893) (lf 1135002771930857512) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 76971720040460) (lf 16040960235) (lf 16040960235)) (node (lf 3522833) (lf 7453223273088327909388) (lf 3522833) (lf 3522833))) (node (node (lf 58827831894059) (lf 927851487487967304) (lf 1044956072446230588) (lf 58827831894059)) (node (lf 1941707) (lf 9150404811357684154414) (lf 1941707) (lf 1941707)) (node (lf 7852679219) (lf 1004423674591936554) (lf 7852679219) (lf 7852679219)) (node (lf 3260743) (lf 7231889378995314442276) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033517067) (lf 3408255) (lf 7231925408891845099558) (lf 5033517067)) (node (lf 11363716799950764785700) (lf 1134986279256490000) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1794139) (lf 9298059833138968330294) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 1062972121699680338) (lf 8255135803) (lf 8255135803))) (node (node (lf 1761431) (lf 95662008287272) (lf 9002893906963499352106) (lf 1761431)) (node (lf 35738222026781) (lf 138546787024924) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 8855419057754612645974) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 9002812823478508863496) (lf 2023647) (lf 2023647))) (node (node (lf 1319057) (lf 878307492667850806) (lf 882806687940509752) (lf 1319057)) (node (lf 118211393167559) (lf 1135007169977434152) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441600868452) (lf 1004403882979688484) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260709) (lf 9002758782482003574796) (lf 3260709) (lf 3260709))) (node (node (lf 12684976293) (lf 1080977171206242382) (lf 8707809066472044118084) (lf 12684976293)) (node (lf 1695823) (lf 9150485876150976970798) (lf 1695823) (lf 1695823)) (node (lf 66528306159669) (lf 127558315556914) (lf 66528306159669) (lf 66528306159669)) (node (lf 3162451) (lf 8707664933691781955620) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 9002857874867945439268) (lf 1597575)) (node (lf 16040452267) (lf 1117024659922944112) (lf 1062977068696698950) (lf 16040452267)) (node (lf 1974417) (lf 1135007169977434164) (lf 1974417) (lf 1974417)) (node (lf 8121147479) (lf 891816085010505788) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940491) (lf 864770297789153296) (lf 8117414160427787976742) (lf 9731940491)) (node (lf 7010591510958326464662) (lf 9150485859658302554128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 9298086856935755857978) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 6051162634893771505672) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 138551552344104) (lf 7231970451485188653106) (lf 14698111115)) (node (lf 1581247) (lf 1080969471201902620) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 860290892048072712) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 1044942874816839688) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368103) (lf 1080966176089964602) (lf 8707854095871248138296) (lf 1368103)) (node (lf 1477229061188665352) (lf 963883575726948392) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175194347) (lf 860285396503117862) (lf 16175194347) (lf 16175194347)) (node (lf 3391797) (lf 7305793435686459179020) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 7748542328248197529636) (lf 10134560903)) (node (lf 30240126951443) (lf 1116971880478375952) (lf 1099008067020685420) (lf 30240126951443)) (node (lf 1728709) (lf 981894675969933364) (lf 1728709) (lf 1728709)) (node (lf 2039929) (lf 107758045659199) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 13086556188) (lf 8707854085975643488294) (lf 13892968591)) (node (lf 12953526455) (lf 100059182333980) (lf 12953526455) (lf 12953526455)) (node (lf 193520221224992) (lf 9298086860234290741312) (lf 193520221224992) (lf 193520221224992)) (node (lf 139104664527037) (lf 8707601867903835865096) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 516129) (lf 1116988376039227438) (lf 891810588660383794) (lf 516129)) (node (lf 12953526433) (lf 1117012562409111580) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621465828) (lf 1004393985764278284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293449) (lf 1098953083654438920) (lf 3293449) (lf 3293449))) (node (node (lf 1035923583015338118) (lf 981890282822516800) (lf 9002902924058358759484) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 864786790262145070) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192107241) (lf 1062954526560845862) (lf 132507192107241) (lf 132507192107241)) (node (lf 3506497) (lf 6936723459416915230756) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205138888510980100) (lf 3473785) (lf 9003074047650059616292) (lf 9740205138888510980100)) (node (lf 31339638579237) (lf 7895990169053459496976) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419557713690646) (lf 1117024657037197364) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1153058410315284712) (lf 1099000917913403462) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1187977) (lf 119857706909724) (lf 1044936280028676138) (lf 1187977)) (node (lf 138001394393243) (lf 1080959575597105180) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925351) (lf 9298122893429356281928) (lf 1925351) (lf 1925351)) (node (lf 909375) (lf 7453250292487068925960) (lf 909375) (lf 909375))) (node (node (lf 1564823) (lf 131948911951907) (lf 9003074055346641010738) (lf 1564823)) (node (lf 11953940559313576148996) (lf 109955995041832) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 1004423672578670604) (lf 16040943787) (lf 16040943787)) (node (lf 3440925) (lf 1044925282898968588) (lf 3440925) (lf 3440925))) (node (node (lf 10994736881380117200906) (lf 1080973869248479267) (lf 7453376426261984362564) (lf 10994736881380117200906)) (node (lf 14832722061) (lf 8855274920576303972398) (lf 14832722061) (lf 14832722061)) (node (lf 7718199347) (lf 860288695843356722) (lf 7718199347) (lf 7718199347)) (node (lf 3457353) (lf 765702102512386084) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13624254603) (lf 10939293724) (lf 8117369124431514189862) (lf 13624254603)) (node (lf 31339772698647) (lf 7084387473004291375120) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072694859) (lf 8855401025763917086774) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 15570821208) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237129) (lf 102265520603176) (lf 9002956957358282653738) (lf 1237129)) (node (lf 68723570860061) (lf 981884780365135900) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 9298239994716249522262) (lf 6778560549) (lf 6778560549)) (node (lf 1827007) (lf 7453313342881852227592) (lf 1827007) (lf 1827007))) (node (node (lf 319523) (lf 963877534855512118) (lf 7453376419664914595896) (lf 319523)) (node (lf 118210990497927) (lf 981886979388424232) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941739) (lf 1004410480049553444) (lf 1941739) (lf 1941739)) (node (lf 3309863) (lf 801717705391882252) (lf 3309863) (lf 3309863))) (node (node (lf 1351821) (lf 1135020366734786638) (lf 1062957271447437380) (lf 1351821)) (node (lf 1504262753983479822) (lf 9150512897748741242926) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 66528306044981) (lf 1004406083345154104) (lf 66528306044981) (lf 66528306044981)) (node (lf 3424599) (lf 7305739405685070168100) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 2483101701) (lf 3162467) (lf 882795692824231972) (lf 2483101701)) (node (lf 131403384971431) (lf 1135043456478969976) (lf 1098989367538155594) (lf 131403384971431)) (node (lf 50033618214931) (lf 1080966172666970164) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798647) (lf 1004423675799896124) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973579) (lf 927848735286345744) (lf 7305793449980110340134) (lf 1140973579)) (node (lf 9076653868811560468630) (lf 8043744265628499492880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 9298239979323086733370) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672121417788) (lf 7231754255613330292744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 819750800632234030) (lf 1044938479588835378) (lf 51129237069837)) (node (lf 1581121) (lf 981894675969933340) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1004411577682149384) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 1044943974328483848) (lf 3162371) (lf 3162371))) (node (node (lf 30239724199943) (lf 1135009371618508858) (lf 9003074058645175894072) (lf 30239724199943)) (node (lf 110514274869385) (lf 981902372551442472) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 860290894061338662) (lf 16040943823) (lf 16040943823)) (node (lf 3522871) (lf 891789697939456012) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3506545) (lf 945846087607533604) (lf 13355835527)) (node (lf 63225878470707) (lf 819734300642836496) (lf 63225878470707) (lf 63225878470707)) (node (lf 2007261) (lf 963883575726948404) (lf 2007261) (lf 2007261)) (node (lf 13872528070710259515448) (lf 127558315704388) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143082815497) (lf 13086654492) (lf 9003074048749571244070) (lf 18143082815497)) (node (lf 136352328261814) (lf 113254932480028) (lf 136352328261814) (lf 136352328261814)) (node (lf 876645) (lf 9298122889031309770816) (lf 876645) (lf 876645)) (node (lf 9445872513900345131196) (lf 6789149491433807593480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 516111) (lf 100060054863924) (lf 909824987169898546) (lf 516111)) (node (lf 565315) (lf 95661001654312) (lf 565315) (lf 565315)) (node (lf 1117024664621449416) (lf 1004403881369075724) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244301) (lf 1099005861554978824) (lf 3244301) (lf 3244301))) (node (node (lf 22542605918217) (lf 1080969474624847936) (lf 9002920938456868274236) (lf 22542605918217)) (node (lf 14698537163) (lf 981880382318608430) (lf 14698537163) (lf 14698537163)) (node (lf 16175177961) (lf 1004400584847409194) (lf 16175177961) (lf 16175177961)) (node (lf 3195205) (lf 7748380198661611896868) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9731907719) (lf 3219847) (lf 7231889380094826070054) (lf 9731907719)) (node (lf 64324987412517) (lf 819734300642934800) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 7379562420672666271798) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 1004423676739420234) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422773267) (lf 136350381572124) (lf 7453331375972059414570) (lf 3422773267)) (node (lf 138001260044443) (lf 102258474123292) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 9150666034429723279432) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 8707628889501600137224) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 136350381572148) (lf 7748479288848530505784) (lf 8191210140627507527822)) (node (lf 1630279) (lf 131948911951912) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1099000914021089292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359007) (lf 6567788564747913576460) (lf 3359007) (lf 3359007))) (node (node (lf 12550758539) (lf 1117002669690388552) (lf 8707755023276515573828) (lf 12550758539)) (node (lf 1613965) (lf 7896071250339426730030) (lf 1613965) (lf 1613965)) (node (lf 16443662515) (lf 882810542271004722) (lf 16443662515) (lf 16443662515)) (node (lf 3260747) (lf 6789203550022498926628) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624369291) (lf 102265520676922) (lf 6936804525309719674918) (lf 13624369291)) (node (lf 65424633159703) (lf 9150422809263519252496) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388745191309338) (lf 9298276005921082507318) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250171) (lf 129757338239064) (lf 16846250171) (lf 16846250171))) (node (node (lf 1515681) (lf 107215269134376) (lf 1098971775352111146) (lf 1515681)) (node (lf 68723570810909) (lf 864793387331960860) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241445) (lf 9298276025712291807322) (lf 15638241445) (lf 15638241445)) (node (lf 8658067569) (lf 1044936277746974728) (lf 8658067569) (lf 8658067569))) (node (node (lf 1368227) (lf 1080971125167358006) (lf 7748542339243313807416) (lf 1368227)) (node (lf 127008023044231) (lf 900825483422728232) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484325) (lf 945860936114782244) (lf 16980484325) (lf 16980484325)) (node (lf 3244331) (lf 6936804511016068513804) (lf 3244331) (lf 3244331))) (node (node (lf 1941645) (lf 981902379597906006) (lf 1099005865581510724) (lf 1941645)) (node (lf 13893197967) (lf 9298122879135705120814) (lf 13893197967) (lf 13893197967)) (node (lf 13724936101522781798452) (lf 1004418177973239864) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3277145) (lf 8117396144929766834212) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 7305757420083579682852) (lf 286725)) (node (lf 61026049810471) (lf 1135024764781297750) (lf 9002956972751445442630) (lf 61026049810471)) (node (lf 1695945) (lf 9298276001523035996206) (lf 1695945) (lf 1695945)) (node (lf 139104933028069) (lf 127556168122424) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559941) (lf 89619861766160) (lf 8117396146029278461990) (lf 15944059559941)) (node (lf 101717107957911) (lf 8043645186436697161744) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 8855301948771138011194) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 1062972122370768988) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1946378259) (lf 117658683621416) (lf 7305739413381651562546) (lf 1946378259)) (node (lf 16980123837) (lf 1080966172666970140) (lf 16980123837) (lf 16980123837)) (node (lf 9003074085041038983332) (lf 1004379691844468744) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658034753) (lf 7453331357280361742344) (lf 8658034753) (lf 8658034753))) (node (node (lf 55528894308389) (lf 864793393975787578) (lf 1044950574619574328) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 1116998268757737512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 1004423674189283364) (lf 7584211051) (lf 7584211051)) (node (lf 3440943) (lf 1044936278015410188) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3178861) (lf 7453376408669798318116) (lf 1105927)) (node (lf 12953444497) (lf 819734300642738192) (lf 127558113525848) (lf 12953444497)) (node (lf 16309215443) (lf 963875879145439284) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 1099000917242314812) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 9002893904764476096550) (lf 9731956875)) (node (lf 35737953558569) (lf 9150566924451595370512) (lf 35737953558569) (lf 35737953558569)) (node (lf 2072797) (lf 8855337980866691924032) (lf 2072797) (lf 2072797)) (node (lf 139105067049149) (lf 6789140484234552836104) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10478164998020239958042) (lf 900827139535339566) (lf 7748515314347014651954) (lf 10478164998020239958042)) (node (lf 96718788228421268288241696) (lf 1117005965339246620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404873) (lf 127558315212808) (lf 132506789404873) (lf 132506789404873)) (node (lf 3285391) (lf 1044946173351772168) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120685952352403462) (lf 927847081589604387) (lf 1044942878306500668) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 1117012562409111592) (lf 13490495625) (lf 13490495625)) (node (lf 8855513644349823500462) (lf 1004413778718703654) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522875) (lf 127552744783884) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3309941) (lf 1062939679261392932) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 963849490866176016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254355) (lf 981902372551442484) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554793) (lf 1004413780866187334) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971784712) (lf 105564055535644) (lf 9002812842170206535722) (lf 1224996691971784712)) (node (lf 67623924883483) (lf 138546786926620) (lf 67623924883483) (lf 67623924883483)) (node (lf 876579) (lf 9298239982621621616704) (lf 876579) (lf 876579)) (node (lf 1056891) (lf 1044926382142177288) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 107215269134388) (lf 990889780731117618) (lf 1564833)) (node (lf 1630403) (lf 981880382318559272) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 909832137485139980) (lf 8255266891) (lf 8255266891)) (node (lf 3440913) (lf 6936714439023520940044) (lf 3440913) (lf 3440913))) (node (node (lf 1333096278779019272) (lf 1116999922857476160) (lf 127555966009404) (lf 1333096278779019272)) (node (lf 8634058124478159274122) (lf 7379517380278345973806) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105585) (lf 1004418177033715754) (lf 2105585) (lf 2105585)) (node (lf 3162439) (lf 9002758795676143108132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1812045835) (lf 3539325) (lf 9002776811174164250662) (lf 1812045835)) (node (lf 11363464596172608782372) (lf 981863889644191760) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 66526426882121) (lf 7896107283534492270646) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615707) (lf 122609640079442) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 138551552344092) (lf 882798991359115306) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 119852807651356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 9150548944137946316878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 801715506368626696) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 878304194132918326) (lf 9002857885863061717048) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 927841584031383592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639371844329750628) (lf 860285396368900132) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178789) (lf 747674509863337996) (lf 3178789) (lf 3178789))) (node (node (lf 1548459) (lf 963883580894396494) (lf 1044946177378304068) (lf 1548459)) (node (lf 14832672909) (lf 7600959373956556062766) (lf 14832672909) (lf 14832672909)) (node (lf 16309182643) (lf 105015306551346) (lf 16309182643) (lf 16309182643)) (node (lf 3457359) (lf 801730899531415588) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 8117414159328276348964) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 1117012567442522202) (lf 1098987168514900038) (lf 11142328850567594819598)) (node (lf 13893181585) (lf 963870381587218484) (lf 13893181585) (lf 13893181585)) (node (lf 1135043461982863588) (lf 1099000916973879352) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206980094170578948) (lf 837759150552727568) (lf 7231970444888118886438) (lf 1206980094170578948)) (node (lf 135802102669463) (lf 7896107262643771342864) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 9150485882748046737466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 134155989409908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107127827) (lf 136350381572136) (lf 1044936280565547058) (lf 6107127827)) (node (lf 516155) (lf 927847081589604380) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1004393985495842824) (lf 6912794663) (lf 6912794663)) (node (lf 17249050873) (lf 8707709954294892953608) (lf 17249050873) (lf 17249050873))) (node (node (lf 88255274414891845003001860) (lf 927843788759089210) (lf 1062950674377670712) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 1080973869248479272) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960495) (lf 1098983323445657636) (lf 7449960495) (lf 7449960495)) (node (lf 3227955) (lf 7748479264659274694668) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 1044943976207532068) (lf 4764803079)) (node (lf 131954281660560) (lf 963849490866077712) (lf 134155988795480) (lf 131954281660560)) (node (lf 16443482323) (lf 1135012667535654964) (lf 16443482323) (lf 16443482323)) (node (lf 16577781943) (lf 945863679390810175) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 1134996725959720976) (lf 1062940778773020710) (lf 13892706443)) (node (lf 66524816023605) (lf 9298275985030361579536) (lf 66524816023605) (lf 66524816023605)) (node (lf 8657805401) (lf 8043708263219759530048) (lf 8657805401) (lf 8657805401)) (node (lf 141304224653533) (lf 738665111585325064) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270363) (lf 963877534318641198) (lf 8707746006181656166450) (lf 270363)) (node (lf 141300197728441) (lf 1117010363385823260) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899593) (lf 860277698176778252) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178761) (lf 990866690986934280) (lf 3178761) (lf 3178761))) (node (node (lf 127005875298439) (lf 963875884313002048) (lf 8117459208518689669180) (lf 127005875298439)) (node (lf 1663051) (lf 1135043453861691432) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 1004423674323501094) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3408193) (lf 6272640672762163413028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133315338245) (lf 3408249) (lf 9003001990056021557284) (lf 40133315338245)) (node (lf 133053122240674) (lf 1134986279256391696) (lf 133053122240674) (lf 133053122240674)) (node (lf 65426915254295) (lf 1080983764853276724) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956283577) (lf 127556637941830) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731940489) (lf 113262784528412) (lf 7453313361573549899818) (lf 9731940489)) (node (lf 103916399648939) (lf 900815587817930780) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 9298086864632337252424) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 6789167505832317108232) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 117660831105076) (lf 9003001997752602951730) (lf 1564827)) (node (lf 1459221259681833026) (lf 100059182432296) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16846266603) (lf 105012756414476) (lf 16846266603) (lf 16846266603)) (node (lf 3391763) (lf 7748371178268217606156) (lf 3391763) (lf 3391763))) (node (node (lf 10994520702000933650442) (lf 963880282359513160) (lf 9003002003250161090620) (lf 10994520702000933650442)) (node (lf 1663117) (lf 7084387489496965791790) (lf 1663117) (lf 1663117)) (node (lf 7986896947) (lf 127556168007722) (lf 7986896947) (lf 7986896947)) (node (lf 3293511) (lf 7305676355290286866468) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597722763) (lf 3473791) (lf 7453286337776762372134) (lf 9597722763)) (node (lf 11363716799950966136868) (lf 7084369458605781860368) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 51133398278219) (lf 7896134305132256542774) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 1098993765584617535) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 10939170856) (lf 1044943976610185258) (lf 12282159239)) (node (lf 68723839311931) (lf 864791188308672540) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 9150566962934502342742) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 6936804508817045258248) (lf 2023615) (lf 2023615))) (node (node (lf 1581217) (lf 900827140072210486) (lf 1044942878038065208) (lf 1581217)) (node (lf 127007486189767) (lf 864793387331960872) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091627) (lf 860290893927120932) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309861) (lf 6789203536828359393292) (lf 3309861) (lf 3309861))) (node (node (lf 11476967565) (lf 1080977173353726030) (lf 9002956971651933814852) (lf 11476967565)) (node (lf 61028197556295) (lf 9298059828740921819182) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329415221) (lf 1062972119552196658) (lf 68727329415221) (lf 68727329415221)) (node (lf 3227987) (lf 9002812838871671652388) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 7305793448880598712356) (lf 1335435)) (node (lf 11745419407) (lf 1117024662070427760) (lf 1099005865715728454) (lf 11745419407)) (node (lf 131955221397648) (lf 864793387331960884) (lf 131955221397648) (lf 131955221397648)) (node (lf 8121147447) (lf 1004418178241675324) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155211) (lf 878307490117713936) (lf 1044938478783528998) (lf 1155211)) (node (lf 9076653869361651925158) (lf 9298059812248247402512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 9150566947541339553850) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 6124949611188743929864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 95668450787374) (lf 7453331380370105925682) (lf 14698373275)) (node (lf 1564859) (lf 1116998268757737500) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 1004406080123928584) (lf 15638257831) (lf 15638257831)) (node (lf 17249018049) (lf 8707745983091911983112) (lf 17249018049) (lf 17249018049))) (node (node (lf 30239724216359) (lf 1080971125435793466) (lf 9003002001051137835064) (lf 30239724216359)) (node (lf 1477229061188648968) (lf 1080977167783411752) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16175194343) (lf 1004400584578973734) (lf 16175194343) (lf 16175194343)) (node (lf 3424565) (lf 7748515293456293724172) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3441009) (lf 909817290588504100) (lf 11208302727)) (node (lf 32439150206995) (lf 1134986279256293392) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007251) (lf 1080973869248479284) (lf 2007251) (lf 2007251)) (node (lf 70926621122649) (lf 122608700555332) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 7600842263877932630150) (lf 95668450738204) (lf 9003001991155533185062) (lf 7600842263877932630150)) (node (lf 136902151184567) (lf 102258474024988) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585337443753328672) (lf 8043744292016778559552) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 139104664395965) (lf 9002749773083725561864) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221207) (lf 1116999921649516590) (lf 8117459203021131530290) (lf 221207)) (node (lf 17248559289) (lf 1117024657037197340) (lf 17248559289) (lf 17248559289)) (node (lf 1080992019110461640) (lf 860280996711710732) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326217) (lf 1044956068956569608) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981061849222) (lf 981890277923381312) (lf 7748542341442337062972) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 900815587817979950) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194345) (lf 1062972118746890278) (lf 16175194345) (lf 16175194345)) (node (lf 3522881) (lf 7231871364596804927524) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 6567806593440074252326) (lf 79791760605864921497911300)) (node (lf 64325255864371) (lf 8043564121643404345360) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 1135039055815114804) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 1004418179181199434) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319057) (lf 119859854393372) (lf 8707691958588081111082) (lf 1319057)) (node (lf 102816351084699) (lf 1116988373152940060) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 8855419050058031251528) (lf 1990887) (lf 1990887)) (node (lf 14093889000144529899582) (lf 765686709349597192) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1826967) (lf 131952334995508) (lf 7231970454783723536440) (lf 1826967)) (node (lf 1459221259480481796) (lf 113254932578344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 127556167761932) (lf 16846250187) (lf 16846250187)) (node (lf 3473693) (lf 8707601870102859120652) (lf 3473693) (lf 3473693))) (node (node (lf 12550791339) (lf 1080973872671359048) (lf 7748524331441874059332) (lf 12550791339)) (node (lf 15906463885) (lf 9150422825756193669166) (lf 15906463885) (lf 15906463885)) (node (lf 16577896691) (lf 1004403883919212594) (lf 16577896691) (lf 16577896691)) (node (lf 3162443) (lf 8117333094534983532580) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476787339) (lf 10939293736) (lf 1044932981225308198) (lf 11476787339)) (node (lf 30239992635415) (lf 7896044212248988041232) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 9150548930943806783542) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 15571083352) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515671) (lf 105557411561507) (lf 990885382684606506) (lf 1515671)) (node (lf 35738221977629) (lf 1080963973643681820) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 9298276023513268551766) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 7748461248061741924360) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 352291) (lf 981884785264377910) (lf 891813887195267128) (lf 352291)) (node (lf 127008023109831) (lf 1080966172666970152) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517101) (lf 1004411579561197604) (lf 16980517101) (lf 16980517101)) (node (lf 3375401) (lf 8117369110137863028748) (lf 3375401) (lf 3375401))) (node (node (lf 1941669) (lf 1135020368882270286) (lf 1098986069003272260) (lf 1941669)) (node (lf 1504262753983447054) (lf 9298086850338686091310) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 68727329300533) (lf 882810542673657912) (lf 68727329300533) (lf 68727329300533)) (node (lf 3473751) (lf 7453313358275015016484) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 4630585349) (lf 3228003) (lf 8117450188125295378468) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 1135043458626453624) (lf 1044956073385754698) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 1116994970222805044) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986667575) (lf 127556168155196) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 963859940119330832) (lf 882796792335859750) (lf 1140973575)) (node (lf 1515577) (lf 8855401004873196158992) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716380) (lf 9298276008120105762874) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792886373586534460) (lf 1044912088490803208) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384602653) (lf 837765199141748782) (lf 8707709977384637136946) (lf 51131384602653)) (node (lf 35738222010401) (lf 1080973869248479260) (lf 35738222010401) (lf 35738222010401)) (node (lf 16577781927) (lf 1004418174752014344) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 8707754990291166740488) (lf 3187075) (lf 3187075))) (node (node (lf 56628540203047) (lf 1135014320964337722) (lf 7305793462074738245692) (lf 56628540203047)) (node (lf 15638012103) (lf 1080981565829988392) (lf 15638012103) (lf 15638012103)) (node (lf 16040943791) (lf 1004406082137194534) (lf 16040943791) (lf 16040943791)) (node (lf 3359035) (lf 1044943974596919308) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3539313) (lf 8707809048879858073636) (lf 11208417415)) (node (lf 63225878437907) (lf 837748699420753936) (lf 63225878437907) (lf 63225878437907)) (node (lf 2007237) (lf 981897974504865844) (lf 2007237) (lf 2007237)) (node (lf 113643749955258445950812216) (lf 1062957277017636932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10035172900632860393480) (lf 100066497314844) (lf 6789203553321033809962) (lf 10035172900632860393480)) (node (lf 1531963) (lf 117653515862044) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 8855419045659984740416) (lf 942181) (lf 942181)) (node (lf 9445872513900345000124) (lf 6936723444023752441864) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551816850932691550222) (lf 102265520603188) (lf 1044946176170344498) (lf 10551816850932691550222)) (node (lf 581699) (lf 837765192095219752) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 860290892316508172) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 6125057699778824273932) (lf 3293453) (lf 3293453))) (node (node (lf 31338833174537) (lf 1080969471201927232) (lf 945859281747066940) (lf 31338833174537)) (node (lf 13893197963) (lf 1080959575597154350) (lf 13893197963) (lf 13893197963)) (node (lf 16175177961) (lf 1004403883382341674) (lf 16175177961) (lf 16175177961)) (node (lf 3227973) (lf 747687704002871332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490004103) (lf 3375485) (lf 7453250308979743342630) (lf 13490004103)) (node (lf 33538930286629) (lf 837748699420852240) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553853078) (lf 8043645207327418089526) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 127556906377290) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570256915) (lf 136352529055772) (lf 1044938479051964458) (lf 5570256915)) (node (lf 7010609527555859234970) (lf 105557411659804) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 9298239987019668127816) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 6789203534629336137736) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 136352529055796) (lf 846777890921480248) (lf 1318945)) (node (lf 47834058006599) (lf 136347495333928) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 860278799299035172) (lf 1941613) (lf 1941613)) (node (lf 3408159) (lf 6789149493632830849036) (lf 3408159) (lf 3408159))) (node (node (lf 15772115115) (lf 1117002671837872200) (lf 9002902928456405270596) (lf 15772115115)) (node (lf 1941725) (lf 8043645202929371578414) (lf 1941725) (lf 1941725)) (node (lf 16577880275) (lf 1004410480989077554) (lf 16577880275) (lf 16577880275)) (node (lf 3293515) (lf 6936777502612443775012) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624500363) (lf 109964249595939) (lf 7231952430489609371686) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 9297996761853464100880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 7379562422871689527354) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 134153237332056) (lf 16846119099) (lf 16846119099))) (node (node (lf 1515657) (lf 109962102112296) (lf 1099005863836680234) (lf 1515657)) (node (lf 11658900736126696718364) (lf 900822184887795740) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16443613413) (lf 9298276037806919712880) (lf 16443613413) (lf 16443613413)) (node (lf 1056893) (lf 8707691939896383438856) (lf 1056893) (lf 1056893))) (node (node (lf 1400995) (lf 1116992774085738550) (lf 909828285704781880) (lf 1400995)) (node (lf 8486466157489772093634) (lf 927847081589604392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484325) (lf 1004418176631062564) (lf 16980484325) (lf 16980484325)) (node (lf 3260715) (lf 7231952416195958210572) (lf 3260715) (lf 3260715))) (node (node (lf 15906349221) (lf 1080981569252753494) (lf 9003074065242245660740) (lf 15906349221)) (node (lf 16040714439) (lf 8855419035764380090414) (lf 16040714439) (lf 16040714439)) (node (lf 13724936103172250566708) (lf 101160975851576) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3359067) (lf 1044936279626022948) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3178845) (lf 7453331372673524531236) (lf 548869)) (node (lf 11142112669538808283150) (lf 1135024766928781398) (lf 990900775847395398) (lf 11142112669538808283150)) (node (lf 1974479) (lf 837769590141796404) (lf 1974479) (lf 1974479)) (node (lf 16980582645) (lf 127558315606072) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887580933094851559428) (lf 107212047810576) (lf 1044936279760240678) (lf 9887580933094851559428)) (node (lf 135802102669491) (lf 8855301925681393827856) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 9150449853951027707962) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019261) (lf 1099000919389798492) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1946378251) (lf 119857706909736) (lf 7748461271151486107698) (lf 1946378251)) (node (lf 138551351550138) (lf 1116994970222805020) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892455) (lf 860277697908342792) (lf 1892455) (lf 1892455)) (node (lf 1056881) (lf 846751502642413576) (lf 1056881) (lf 1056881))) (node (node (lf 10773132748219717271556) (lf 878307492936286266) (lf 8707809059874974351416) (lf 10773132748219717271556)) (node (lf 1646665) (lf 1135012667535654952) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 127556167958564) (lf 7584211047) (lf 7584211047)) (node (lf 3457327) (lf 8707691942095406694412) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 7748524313849688014884) (lf 1006706695)) (node (lf 1581201) (lf 837748699420655632) (lf 1062970465587003480) (lf 1581201)) (node (lf 16309248211) (lf 981890277923356724) (lf 16309248211) (lf 16309248211)) (node (lf 16577880279) (lf 1004411581708681284) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 1080971122617221136) (lf 1044943976341749798) (lf 9731956871)) (node (lf 66524816023607) (lf 9298140877041540218896) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 9150485886046581620800) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 6936714436824497684488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 927837191689322542) (lf 882803389405626418) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 1135020364117164060) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136904835915977) (lf 1062972116733624328) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293443) (lf 8707773004689676255240) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 927847087293972544) (lf 9002893916859104002108) (lf 100617059360903)) (node (lf 128106595131529) (lf 1135026961187029032) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974385) (lf 1004418176765280294) (lf 1974385) (lf 1974385)) (node (lf 3277117) (lf 1044956069225005068) (lf 3277117) (lf 3277117)))) (node (node (node (lf 22541129293831) (lf 3342709) (lf 1098968476817227812) (lf 22541129293831)) (node (lf 133603213631667) (lf 981863889644093456) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587159) (lf 1080981565829988404) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554745) (lf 1004418178912763974) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971768328) (lf 107215269134364) (lf 6936804527508742930474) (lf 1224996691971768328)) (node (lf 94902964506261946789871642) (lf 95661001654300) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 9298276011418640646208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056887) (lf 8707610875103090622472) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 109964249595956) (lf 127555294920754) (lf 1826977)) (node (lf 1663171) (lf 1080959575597105192) (lf 1663171) (lf 1663171)) (node (lf 8255266859) (lf 945860934504169484) (lf 8255266859) (lf 8255266859)) (node (lf 3457297) (lf 7231862344203410636812) (lf 3457297) (lf 3457297))) (node (node (lf 1333096278779002888) (lf 1135012670153392192) (lf 1062952873400926268) (lf 1333096278779002888)) (node (lf 1663173) (lf 8043600166933097791534) (lf 1663173) (lf 1663173)) (node (lf 1990771) (lf 105014769680426) (lf 1990771) (lf 1990771)) (node (lf 3211591) (lf 6789167521225479897124) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2885787659) (lf 3359103) (lf 6789203551122010554406) (lf 2885787659)) (node (lf 93091568025198314593337380) (lf 1080943082922737680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120901705) (lf 8855337975369133785142) (lf 8120901705) (lf 8120901705)) (node (lf 8389615675) (lf 127557443248210) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237127) (lf 95660598951971) (lf 8117450191423830261802) (lf 1237127)) (node (lf 1548349) (lf 131948911951900) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 9298140911126400680014) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 8117369107938839773192) (lf 2056383) (lf 2056383))) (node (node (lf 270353) (lf 864791194952532022) (lf 7305793459875714990136) (lf 270353)) (node (lf 98531217821732469624815622) (lf 1080963973643681832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441600868458) (lf 1004400584444756004) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195173) (lf 8117315066942334484492) (lf 3195173) (lf 3195173))) (node (node (lf 1400973) (lf 963883583041880142) (lf 945863679793578052) (lf 1400973)) (node (lf 15906414733) (lf 7896107279136445759534) (lf 15906414733) (lf 15906414733)) (node (lf 9224480056519836713138) (lf 122607492595762) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490127) (lf 8117369123332002562084) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1044938478649311268) (lf 1138823)) (node (lf 11745452199) (lf 1135026963804553306) (lf 1044956073117319238) (lf 11745452199)) (node (lf 1974473) (lf 1080963973643681844) (lf 1974473) (lf 1974473)) (node (lf 2023543) (lf 882810542942093372) (lf 2023543) (lf 2023543))) (node (node (lf 1206980094371930116) (lf 864770297587589136) (lf 7453331373773036159014) (lf 1206980094371930116)) (node (lf 100617327796375) (lf 8043681215233716191248) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 9298059835337991585850) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 134155989672052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 136352529055784) (lf 8707691962986127622194) (lf 6107389979)) (node (lf 516151) (lf 963875879145439260) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 860285394489851912) (lf 16040927463) (lf 16040927463)) (node (lf 17249050865) (lf 9002857859474782650376) (lf 17249050865) (lf 17249050865))) (node (node (lf 10773348927598900822020) (lf 963877535123947578) (lf 1098979471933505592) (lf 10773348927598900822020)) (node (lf 48933166948361) (lf 1117002666804314152) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927727) (lf 1099000915631702052) (lf 7449927727) (lf 7449927727)) (node (lf 3277107) (lf 1044938477038698508) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 8707755005684329529380) (lf 4765048839)) (node (lf 1466419) (lf 981863889643995152) (lf 1062977070173093980) (lf 1466419)) (node (lf 1810643) (lf 927851479636181044) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 945863686705791044) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 1098969576328855590) (lf 11745222791)) (node (lf 66524279119913) (lf 95660598951964) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241853473) (lf 8855365002464456196160) (lf 6241853473) (lf 6241853473)) (node (lf 141304224522429) (lf 8117306057544056471560) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270359) (lf 981880387217866798) (lf 9002893911361545863218) (lf 270359)) (node (lf 12953559201) (lf 1135024762163740700) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803273) (lf 1004392886252634124) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211529) (lf 127552476348424) (lf 3211529) (lf 3211529))) (node (node (lf 819750800901554310) (lf 963877535526600768) (lf 1044943977818144828) (lf 819750800901554310)) (node (lf 58829979639883) (lf 819750793317351470) (lf 58829979639883) (lf 58829979639883)) (node (lf 202318730371182) (lf 127556167974950) (lf 202318730371182) (lf 202318730371182)) (node (lf 3440961) (lf 6567788577942053109796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134925950981) (lf 3424633) (lf 1062977066414997540) (lf 40134925950981)) (node (lf 133053390676130) (lf 783705503489703952) (lf 133053390676130) (lf 133053390676130)) (node (lf 65426781003847) (lf 1117012562409111604) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 127558315720774) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731940489) (lf 117658683621404) (lf 7748461266753439596586) (lf 9731940489)) (node (lf 103916399648923) (lf 927837185984806940) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 8043744296414825070664) (lf 1876163) (lf 1876163)) (node (lf 1007679) (lf 6936741458422261956616) (lf 1007679) (lf 1007679))) (node (node (lf 1826971) (lf 119857706909748) (lf 1062977067354521650) (lf 1826971)) (node (lf 1459205866317692932) (lf 102258474123304) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906726059) (lf 122604942458892) (lf 15906726059) (lf 15906726059)) (node (lf 3375389) (lf 738667310608580620) (lf 3375389) (lf 3375389))) (node (node (lf 10994736881380318601250) (lf 963880284506996808) (lf 1062977068025610300) (lf 10994736881380318601250)) (node (lf 13624713357) (lf 7379535394676855488558) (lf 13624713357) (lf 13624713357)) (node (lf 8255332435) (lf 127558315491370) (lf 8255332435) (lf 8255332435)) (node (lf 3342663) (lf 7453250307880231714852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10403029131) (lf 3506559) (lf 7748434242956652068902) (lf 10403029131)) (node (lf 1499191) (lf 8043600150440423374864) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 8043708257722201391158) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 1099000918718709842) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 4496719912) (lf 9002902914162754109482) (lf 14429642887)) (node (lf 33539064504349) (lf 900819985864507420) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 9298140915524447191126) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 7231952413996934955016) (lf 1958111) (lf 1958111))) (node (node (lf 1335331) (lf 927841589735833654) (lf 8707746009480191049784) (lf 1335331)) (node (lf 113812943986823) (lf 900822184887795752) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484331) (lf 1004406082002976804) (lf 16980484331) (lf 16980484331)) (node (lf 3326245) (lf 6936777489418304241676) (lf 3326245) (lf 3326245))) (node (node (lf 12684976269) (lf 1117005968225271886) (lf 990899676335767620) (lf 12684976269)) (node (lf 43435743043599) (lf 7896134300734210031662) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867109) (lf 1099000916571226162) (lf 68727597867109) (lf 68727597867109)) (node (lf 3277139) (lf 6936804524210208047140) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 106663500660870) (lf 3514795) (lf 7453367401470543560740) (lf 106663500660870)) (node (lf 16040452263) (lf 1135039058432458864) (lf 9002956974950468698186) (lf 16040452263)) (node (lf 1728595) (lf 900822184887795764) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 105015977639996) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187981) (lf 900827137522073616) (lf 8707709970787567370278) (lf 1187981)) (node (lf 9076653869361651925142) (lf 7896134284241535614992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 9298140900131284402234) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419772) (lf 6789032397843495747592) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 119859250946186) (lf 95662008336430) (lf 846774592386596914) (lf 119859250946186)) (node (lf 1564855) (lf 1135012667535654940) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 882810539452432392) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 9002893888271801679880) (lf 17248952513) (lf 17248952513))) (node (node (lf 25841275035655) (lf 1116994973108994106) (lf 1062977067757174840) (lf 25841275035655)) (node (lf 13490512069) (lf 1117005965339246632) (lf 13490512069) (lf 13490512069)) (node (lf 16175194319) (lf 860288695038050342) (lf 16175194319) (lf 16175194319)) (node (lf 3359031) (lf 882782498684698636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 1044946175230820388) (lf 13355786375)) (node (lf 63225878454323) (lf 783705503087001616) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443482309) (lf 1117002666804314164) (lf 16443482309) (lf 16443482309)) (node (lf 66528305946681) (lf 1004423676336767044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187857) (lf 107214061027356) (lf 1062977066549215270) (lf 1187857)) (node (lf 16711622839) (lf 105557411561500) (lf 16711622839) (lf 16711622839)) (node (lf 193522637176864) (lf 8855401031261475225664) (lf 193522637176864) (lf 193522637176864)) (node (lf 139104127525053) (lf 6272640657369000624136) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221199) (lf 1135002774548742190) (lf 1044943977147056178) (lf 221199)) (node (lf 9445602264933595545760) (lf 1135039055815114780) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020816129425608) (lf 860285394758287372) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178765) (lf 9003001974662858768392) (lf 3178765) (lf 3178765))) (node (node (lf 8486322024707295297670) (lf 981891934036115520) (lf 909830484728037436) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 927837185984856110) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194345) (lf 1098983323579875366) (lf 16175194345) (lf 16175194345)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 6789167522324991524902) (lf 9740205152082650513412)) (node (lf 33538661834789) (lf 9150368766067990708240) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 1135043453861691444) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 111063492919370) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422740499) (lf 131952334995484) (lf 9002839863767970807850) (lf 3422740499)) (node (lf 138001260109995) (lf 1135002771930857500) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 9150566955237920948296) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 8117333079141820743688) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 131948912074804) (lf 7305757431078695960632) (lf 1564815)) (node (lf 1646789) (lf 117653515960360) (lf 1646789) (lf 1646789)) (node (lf 16846250155) (lf 127558315245580) (lf 16846250155) (lf 16846250155)) (node (lf 3490077) (lf 9002749775282748817420) (lf 3490077) (lf 3490077))) (node (node (lf 11745452171) (lf 1080973869248479299) (lf 891820484265033796) (lf 11745452171)) (node (lf 1810629) (lf 7379562416274619760686) (lf 1810629) (lf 1810629)) (node (lf 16846332147) (lf 860290894866645042) (lf 16846332147) (lf 16846332147)) (node (lf 3195211) (lf 1044928583044513828) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624270987) (lf 13086654499) (lf 8707664934791293583398) (lf 13624270987)) (node (lf 65424633258023) (lf 8043618164838932889616) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191374922) (lf 9298122883533751631926) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846315707) (lf 129749620555839) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416376969) (lf 105564055535656) (lf 127554758049834) (lf 12416376969)) (node (lf 68723839311925) (lf 1116992771199516700) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 9150666044325327929434) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 828737104132898824) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 981891933365026870) (lf 1044943977549709368) (lf 417827)) (node (lf 118211393151111) (lf 1116994970222805032) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 909832139095752740) (lf 16980517101) (lf 16980517101)) (node (lf 3424553) (lf 1044932979480477708) (lf 3424553) (lf 3424553))) (node (node (lf 1548429) (lf 981902377450422358) (lf 1044956072983101508) (lf 1548429)) (node (lf 13893198023) (lf 8855401021365870575662) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250681444) (lf 1004410481391730744) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3178841) (lf 7748461263454904713252) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 2483134469) (lf 3260771) (lf 1044942876695887908) (lf 2483134469)) (node (lf 1581231) (lf 79167521783824) (lf 9003074068540780544074) (lf 1581231)) (node (lf 12470512451469747699730) (lf 1135009369000722484) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 127558315638844) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 963877532305375248) (lf 8117450189224807006246) (lf 3154255887)) (node (lf 35737953558581) (lf 9150548910053085855760) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810651) (lf 7600959383852160712768) (lf 1810651) (lf 1810651)) (node (lf 139105067245805) (lf 6125057697579801018376) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 864786796906020910) (lf 9002857882564526833714) (lf 51131384569869)) (node (lf 70922862567481) (lf 1117002666804314140) (lf 70922862567481) (lf 70922862567481)) (node (lf 15503777959) (lf 122604674023432) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 9002902895471056437256) (lf 3219847) (lf 3219847))) (node (node (lf 56628003266567) (lf 900825483422728227) (lf 7748515319844572790844) (lf 56628003266567)) (node (lf 13490512009) (lf 1117010363385823272) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 882810541465698342) (lf 16040911055) (lf 16040911055)) (node (lf 3391803) (lf 9002902897670079692812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3178869) (lf 9002956954059747770404) (lf 13355901063)) (node (lf 92484965266054652776169490) (lf 864770297587630096) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134155184259268) (lf 1080977167783411764) (lf 134155184259268) (lf 134155184259268)) (node (lf 13872496543863466033208) (lf 1062972120760156228) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10035172900632860393480) (lf 107214597963804) (lf 6936777505910978658346) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 119852807553052) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 9150566950839874437184) (lf 876647) (lf 876647)) (node (lf 9445872513899808129212) (lf 7231871349203642138632) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319067) (lf 107214866432052) (lf 9002920932959310135346) (lf 1319067)) (node (lf 614467) (lf 864786790262095912) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 882810539720867852) (lf 7315742795) (lf 7315742795)) (node (lf 3326221) (lf 6272631652368769122316) (lf 3326221) (lf 3326221))) (node (node (lf 31338833158153) (lf 1080971125838446656) (lf 1044950574888009788) (lf 31338833158153)) (node (lf 15772377291) (lf 1116988373152989230) (lf 15772377291) (lf 15772377291)) (node (lf 1974509) (lf 882810541734133802) (lf 1974509) (lf 1974509)) (node (lf 3260741) (lf 8117315080136474017828) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13490069641) (lf 3391869) (lf 8117333095634495160358) (lf 13490069641)) (node (lf 64325524332597) (lf 864770297587728400) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 8855301946572114755638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 127558315753546) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 138546786885660) (lf 8707709972986590625834) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 109955995041820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 9298276015816687157320) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 6936777487219280986120) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 138549404860468) (lf 8117414170323392626744) (lf 2214830097)) (node (lf 56630687948871) (lf 138546787024936) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930667) (lf 1004393987374891044) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473695) (lf 6936723446222775697420) (lf 3473695) (lf 3473695))) (node (node (lf 102816082649227) (lf 1135017065582231587) (lf 7748542345840383574084) (lf 102816082649227)) (node (lf 1810573) (lf 8855301942174068244526) (lf 1810573) (lf 1810573)) (node (lf 16577880243) (lf 1004411580500721714) (lf 16577880243) (lf 16577880243)) (node (lf 3342667) (lf 7231925407792333471780) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7453250302387237781643) (lf 89619861569552) (lf 7453313359374526644262) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 7379562399781945344016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 7600923351756606799930) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 134155384815704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416458889) (lf 109964249595944) (lf 9003074050948594499626) (lf 12416458889)) (node (lf 12953559227) (lf 927843783054671900) (lf 12953559227) (lf 12953559227)) (node (lf 16443547845) (lf 122606552866852) (lf 16443547845) (lf 16443547845)) (node (lf 8658067521) (lf 9002839845076273135624) (lf 8658067521) (lf 8658067521))) (node (node (lf 1466531) (lf 1116999922186387510) (lf 1044946176572997688) (lf 1466531)) (node (lf 7896134315035445444742) (lf 963875879145439272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941733) (lf 105014367027236) (lf 1941733) (lf 1941733)) (node (lf 3309867) (lf 7305739392490930634764) (lf 3309867) (lf 3309867))) (node (node (lf 1062952877562298508) (lf 1080981571400237142) (lf 909835982286176326) (lf 1062952877562298508)) (node (lf 13893165199) (lf 9150566940944269787182) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028083) (lf 105015709204536) (lf 139104933028083) (lf 139104933028083)) (node (lf 3391835) (lf 8707691955289546227748) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p39585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1236253848c8917129c245448f894e123a9bbc34526f94d4615b937689c7138c9a853918a024942941c4a925054ad60bf92b4a5230c5c948456b82f615aa9c7c4f70c191d763ae813c8367132427d937f03654e3627b853327171354306477790a21dda3ccc8510f314e2642285f8a70f075416e4191836213240c853858bf20d4c422c7c110894e0e01c937b25b14e0628e85150ca94dfe01a804107554df6020851f07094dee05780ab002d0d4e19d8352a6f3135c00992d8a6ef0c5c31280e9052d4dd638584b4a47b044491e537381d64d629b8c16105d64dbe0848124a6db13d429b536b82c64da640c81250eb31edc3ac535582d24d529b3c67305bd4d9628a85368b2716542c984e4a6c70c5c0748292a6c32044427c851109d4d7e28a8532a6bb1b6437086b8a6b71c3c2bb86baa6b312a4315837108b94d5e1d583f707094d5638584b5258a0c9a9a9c3470ab213929a8c4d7002606d2170c31505c14d3e2a08067098e074441187818f521e029a6d349269700d40da53498a3a146437a534783aa0b7a121c17704854d1638883368e67202c399534382d604029a0c17b0a2a06c299fc09f061e162c38392cd24cf16bc3c1d2670f054cf604f820c85c70c54171533b862a19cc17153398df217c434c5337a6564cba99ac17500ce0732999c5a10b3a1392998c44308d14cbe0ba806703a54cb61d583fd070948268f8838b24114cae92f8736a6531b8436b865aa64f1bec34c532581d6116a92dc33f0a92496c98f532380420d52990c3150bae176c16f531f82ea01ac0e9435589d60d5238ec4eb0a820cec0ba806700421c723e0c80b0f814c7609f814902014c6e2e085b70de94c6627e86b30c194c5e26984d50cfd48fe28f923e83571b9c37181ab04394c5638886bea6271c1c988c58b261f204c986c839106e16ba985c58b0622027c10548338b5a217c4308832a6131bfc19253078e0e12da956c4e925594c16276854102ea019c95481d12607497c3b25301a5ba1c3437a52ff868a12ac2548384a5fb192432886f4a5f701ac0e8478b90b21e2a8fed1fd037e06f47da51fda0fa06ec7f85021a04213c427691fca0434084274902284ff0c3c13f4351803a0d4402992f98e5e1eea960c30b25814bde00e8350a5eb0d1401d80b307094bce141923ea5e30c2c38392c3259a4bbe3d592ed90d21e0a975c4b702464ba640792e790c21d42972c16d25c703ac08052bf8c2a4afa970c7070b120fd496fc5af24ce1f8296ec66f0cda139296dc5510b494b660bd81b2a47f05ec91f52d7862607e419b52d589ee181c29952d389ee193c2994ad1843e2b42968c10b08f54b3e2c585aea59b162c0ca820ca59719d4213848ca59305a496092c7896e4b163d98815902e2052961c30f054a4b060b48328a57f0c3c0ca858b041a04e414052bd81d205b41598100a57719ac08782c8a5730c5433d85930de94ade25383150cfa1bd295ac5e504994aae26392ab0ad14ace286802f06cd015602a929b8ece1cbe42d872ea527033c946c3a900c11ca6273918b09f613d427c84f71ff246348b5918f00464a4c7c1929b23161db439487c109f245ac27d833b1ff2008c946465d8ce61bd232cc65d0db21962958c8270ed14abe3468568a5374a9494d434d86760d32956c68f0ad14aae4128859103506260b88188a55305c400f818ea54f14fc2b252a582e24a8e131818ea5430cec1aa529f8a82159294ec68f0acd4a6e0fb915ca5330d4494bc569252b1ef4413c849104d4a2e131868f0bf51de694587788e4b1c9442185faa5273fe42ae801f231e05c427384d1099a0cec1a58505252a4a4c0c7910904c6093c8ae82bd059a434403385410e3b074c3bc871d0f720d5294ac33b09ce1db439487c106a94a4e0bb84e709f613dc7fc918f04b6063a948c62f01e20a5a947c0d300c14a3627383548fab1f54945c8590f714a263ea88590ec94a1e07c80f302b54a162f1867d049d4a0e31780f108b54a060b1813d096a1d6c434880ca4ff04f43ff88610eb949f6046927b8faa216439b52798c8a192c37a52778ce212322b5c515051200f40da45678ad612ec2b3527581f649ce07a815aa4e314fc2b4526f8cf60b7a936c4e50b4a175c37a46c38956168c20146c18d821b5c361523b82fe48ea935c7730f9b202c3e65253a4a61de2934c6d50b5e219c933c8691061499642c87d48f8b1c743e2526383f640e2930c5410a7e3f3a92fc8590ef11f5e34985688e3f1c7c3eb525d81d6056a871c5410a7e438a3f7c7250fdd1f1e28192508f1f1c943c7471f8e3e1f1a92dc3b524b31f743bf52578ad249563ea925390b22092928c1790321493e37d85aea49b170c29a47dd8e521f723b8c8590ee11e363c6877b90921dea925c0c72493204c3a3c8390e8d491e0778016a48b03b400b524381ce005a920c09f018948fe02081b4864f0c2c1934c6180ea08440f04b6998c20ab414f82ab16d1318691f8c6105422e1291fc2a3055e2d8291dc5db049948e60bd801309ae06da91bd19504c63fea0c5c17103153e4691c923b246d3dbe7b78f4504b63e4291dd23b2026094c88f523d8dbe1b5c0ed82e2a47348e412f825104ba3fb291dc25504c23f7291bd237247348e412c82631fb548e68008257222148de7f7910104b6459291ac039007a056a1a7c33b069d) (ReplayFast.packedGroup 6 0x511633382caa4bb12a492e54438dfe0c9c34d944190861eb23e9c7d310254e1e9c39418a87f1fcc229543d82d24e129e2d3c50b5950e65348c530e0e50e461b8357080a31042c480a107e616b41d6943b8aba0fa2a1cd3fb08c21b84624943788464c929cfc707273e4e52a1ac76f0f8550ce92484b8a8634bb43a0542f83b2156aa16d245053150ae05183f4a7f70e1c23093fb0829503e0b0940ea85319f42485427820a0492048c091002d5096230835d284718740728452a843042424d936aa83f03a414b541d875a4f3e2c493cea837027ca0cc32727ae030aa0bc58b27be50569e385aca8031d6443253e7821e19ac16553b7a7ce2d741738ae902c6103c61b822b14d20144a008c2b27aa1ecc3a493b6a827180c35c5411881e101c61b8c4100a24b0aa07c49b270950361ab843ea817043c23d540981d20a62a03c03525b150161dd848aa8074e7c25b540184524f9a9ffc51525b14ff637f8326a7f731241dd842309114fe62c483f2a7ef147c1c153f584422efa9f9c10b09324fa6332847aa7cf314c9f382e715d24fa461581610e124f7c3d987b1102a20dc9c284b90926125c6278671277e31041dd8489084631242308405186d4fc61dd848ea7df13b49f6d2a927d74ac42b453e9860a4f9a9e8c16327a14f9e6298c570df60b9c574849b02c612dc9c293b9902630ac41b821f27714f9641d85aea7c70eec2d8c1150cfa123a2d5c5b10d9216aa9f0c163096d4f7e0b093dd8e120c9a9e0c40927814f6e050832727b303149ebc7490f654f563858326a7a715ec30586b8a7a34e549748126a70b1c2c9c253cf81420fca9e6d3c50b5d4f2e27b8536a79316241ae83f4a78f1ed441e53c5a77a12e29e1d35700c14f0662093bf8b1216ba9dec81510754eee3f08740a7734b3c5df53b78f6e088c5df53b58b2208329d9c51526954ec6062874b8e9616ba9d7c127018e4eb63a38754a7571fbc3df53a985fe093a9d3c66508f14e96050872aa747054408053a1896a4e7e34d939d9086203a9cdd39527334924062538781423102963d2c706494e1696383268f031f043af47618f021d829c1c4fb24a14d5e018803302b54d3e393875ea69b13d4299524ba4964e529a3c13d103d4cf606185ad0e971d2c41e5309843e2efa97dc4ef27094bde27a935ea5d70dac22e52c98cca4b42961c0a101894afe127829aa55f1bf424d84b48f4b1e9440c52a58bca093a94cc69909d21a6a945c34726ad496e0ba934ea4830cec94c41b382f606ca438c17b269921be0b192ea86a30cec1a8486d85524afa435c17b270521a6278928a90cf13a4957486186164b2242fc315270d216e035925a90b30c4499e485186324d1a424c30b26110d5619d835490730cec97b48178a924bea405c4f12549200e38592c2847f05dc11f418782e2061a194c30b0651082e188820a839f05d40e741d382ea074a0e8c17503a10ee619f83b88f6f05949204367867a0d9a140c30f0501068e0b981a2834305cc0d041a582e60692106c3110419081e1888206876b0cfc1da427d861e09f2104c311041106360b8818c839b05d40e6418f82e2063a122c177048909060bb8240864b0c2c192432386160c8a190c30b0641107e1a0841e86c70cf41b14365867a0d921b4c33d06d110761a0841c8e9b1edc3a647b58f6e1ed23d2c7b70f491e6e3db879a8e971edc3a5413d902e04f23abc8170ead1f9e40b87e68f53205c4014749902e1d22006c7a900191dbe3d4876e8e7f1ea439f47358f521cd2393c80b0e4d202640588088e7b202c39e4837907220da3f2c8390fc91f4e41c87d28f0f20e43c3479590a21e523f9c8510fe51f4642887d081c32184070484390c2217a3ffc8610ffd1e7e430879e8f2721843c9481d90d22072395c8690e551ff643487fc8fe321a43f847e190d21f823cec8690f391e5e4348796905f20bc42147fb905e1fea3d3c82f0f4d1f6642487d88e77212439d47f990b61fe23b1c8590ec51c6e42c871a8fd721643f546d590da1b52411c8710da9208643586d4903f21bc36a481d90ce1b52263c81f098d206e40e84c68ec7206c26347619046131a3afc821098d04f63b0813c8eb71d7c09e474d8ec604f2395c75b027903863a680e0801b1cac00647278e4e0032391c72300191c86390800c8e371c6c006475182c612dc40788610ea24dba9cbc3f707894a8e0b884e925450b1e18682c685930c3416442cb861a0b2a1d9c33f07650ede19f83b688430d04210537582d24dd29b3c31526cd49de2539276a68b0c4c9a2534b82f64d2a992c4a926494d4e0be9352a5e7147c979539582ce4c1a9c9c70b25814c7e2a4931e835702bc0d544298bca10a2954c4ed25514a160bf9284a5770c3495d52b3867a4aca965c4a7259549be18a926e843b0c6410e44038956100a244c4a709110f161a383c4852b0c5c14a4299862e0a6214dc31705350b9618a82e485bf0c5416f42dd862a0b720dac17b036906c60bd81b0836f05ec0db4c6182fa3182124c17f049109360bf824ca6fb0d2421441af82f606ba1c1c3450705117e254845e88bb12a422e445b8952116a149c31705250a5e18b8296849705fc125424f82fe093a0f0c17d03c10e161a2838487030d141c0437d868a0df21bfc34506fd115e254845688b312a422c433786260cda248c4a70921)) (q (ReplayFast.packedGroup 6 0x1a40465505830e53f66d78088a9f7000400181d30f1a0912a7cc5db049553de1758c1ea9e3019c0464db7857e36ce2a0932e9b5f1cec3b44d9f871e0d4a56dcadd15b60bb45754d9b805a0d9a6cbc6df0dda196a6c9c0232975357628983829a63174c06f841e9a170c5418b94f129f635746c986df062e1bb41898d311b6e096c6048b4d1a16365c15886570265342e18b831329f635746988db704b6172c6cf82bb01fa18cc685801b108d3646417876a9a6353ec6ae8317062634c412994f71b2d34c618b8d9306322ebc18a8c0729f635746cf8daf1b3607dc0fc81e51a6236cc6c892a903961da44138315062615a4a79c681060d36be18b831318120c5460382eb15b136aea7c82ba9b3f367c6db84f109de36aa6cfcdaf1aba13cc21e8d9e9b5f1f1c6cf84eb03ea36ca6d5cd5d0f8e367a6c9cdab01fa364a2fcc5cb0bf1364e18b8dab29f63574a7e863329e60c54685801b0492364c6d7864f1b6e540e27885cb108f17e442395018ede063a6d5d4fd0dbe1bb432b8d9729f635746d581bf1b5e342c18c831301a653fe2e1822c9b5753f4a79860708762ac45af849b1b5553f6a798317062604cc15d8d97054e0aa45a854fba4a213ec6d754f98dbe1bb432954f38dbe0c5c376831329ea364ca7c8d5d272236dc12a8d9724a253cc15d54f9a9ea364c18b831304a6096c6cb8db729ef0aec3278daea9eb0c5418b8248a9e713ec32954f18492364aa77c317063253b601a81aea9d7162c2d654e985ee2122a73c30d0cce2072a72d4e518420bb460b54e585e20bdc63e54e385da039430e8231053e09fc42487970f5550660b29418a9c32b7c61c82f3182d537e011834d29bb50d40c553fd8bc64ff2a6dc61504620a8c13e54d98cce1a6aa6bc6030c164ccaa4dc61308ca18e2a08c0a32821512609b80c49047125433286fd02c6512417d88228feb059c050949b09711fc605087f50fe21f9440683f50d9252fa94dc05725360632a6ac02b003a015ca69d2f9069d534608a867d0919533e38686070cad523637e948ca99b02940538016a9974f5c19454c98212199c164533b86064ceaa63c3030d7d5316316829aa9871bf424a84b6a9831c2ca5f4c2b82ce30aaa5fc167097152f630e80e50501208624d81268f3f1e7c41054bb89e60d4aa5cd39d0d3952de41b8754a96b465c31b9232a96733d4a59846319ae125466f54b39632126c6694cf588ce1184676849519e9117e078845ea9631994a0154af8c2618f2a56c3a90a71211642285f6a9130394a44540b84923e429eac16927a914ee335940a8a7314e4264853aa95702840af94492953492406154a783aa0b8a391c237046a1c8c3f78420a8bb517406154a58846116aa51c4fd0c1952860b19448a8f751ec092549f849e4a142f2848ca93b1b849428296a9370fcca4cc7e51025525e314824ea92b08c495d549384620b22a48c0f108b9523e075845ca91b12d4411d39d0d311e6e3cd8822a8071bf4a015487a90e108c370848ca9170d241a3848aa913187413f54878846122c22d83c1248d521640684b6a87f0f04089848e8fc750fc3f147e98e9a1fa2a41c0e50c3a4d1aa40c24f052d51fe3ab8124a75b03149d68124a8fb127c9f1547b8eae1e8aa3cc49b0ea151de07592eaa8eb08bc14b547388464a0aa38c08928df1cfc3e1546d8e4e1dfaa35c6e70d7d51a69ab8016a8cf4e7425a50939e12424c0dd900ca7e319c49f854658f52042c332813d088e11e2a31cf0d28c3425c0dd9010a8b3076c00b54458fe620429fac4a526294f0641b85aaa5e31ffc4074c5381be4d3a624c327024e30de3ab87b298570284061495ba86a0d4a099c95b045604ca608c1a7002d2efe08493f496bb162c96682258f0616b2099cc5325e204c409981691856256c2048c410b12104461b8707044a2efc5ae93c125c220c41ae92ed18924b3410680eb1822064c1599458a7eb0bcca2252f192b6102462092f101464fd2978cc5312b651846158409188216242088c370e0e08845ae8bbf25e24f0460892e1106220f41ae92ed0f6a3124106832901e218bc0c9829d053151864ad80d30e0e08945ae8bbf27820c4441892ed259a4af4608545f82b60a3c10e545d8e8e1d6aa2dc051276151663178298a8af1b6437086bea8ab15a4a29c73f105951460f081fea89f4c449ca544d8dfe0bb4a0c54218c4e1bd2a08c59107e54ff62ef86f4a7f716441055397a72e0fa29dcc7b3102a12e29dbc02101194e1e2ab81e0a67b19ec171530988461234370845a98af027c2c5933c989f0be49fe4c1da776030a574c7d1072529a6179942092bb027c061495b95d22d74534815f276e4ee462b895b081e101c2e285bf282230dc62093fb0e821d1c05087e1102612dc25986c90e1611841fa8c2b18920d6c25280eb08ba1b8498a495b94d22d749dc8c57276e25744ad8c530e0e4c24615822d270e0bac60e81d5267605240a581150222313c24b8861053a0a946088017034e0a64a25c6e904394c266298a6916ba4ee462b8711261216049fd53098e0e057c25b931126114ee60af86fd2892204c3a3941118a650e49dc54498936511e37e84b6a8730be4a0753fba76e124c24b86bf0ce2313a9c3ca6918a61c2c0af938527ba124c24b87b30f62313c40a87e7106e19c425c93fb287230dc0408405270d) (q (ReplayFast.packedGroup 6 0x3a2c2d386e50952129c6ab87f90ace20ac3e0883d092e27e467793230d7210f471d483d9d16169c2b3882b0e7a1b7437284a9165e1afc0f281f115c62af46e78d89030653c23fcc4a9094e125424d8b288f770f241eb83df1cbe38ec6ab80212ac91e7e3fc87ba832312a43cf89fd0956338c14e883d196e0acc15c832b043e089c5ce8c4718e633c470f8bf7153a18540ca809f0b2236c410681910f0a36243cc825704f920f625484a719d61c2c430849716551e7e14e84a909561e7c383883d19564b043d987b1102a20dc5918a9704422fec2d74b23894e12ac2548ce1272a125c591483d8e0e1e7c14e84a90b1216bc41e87b527262f6c541957115a12f6e14e85890e0e16bc41e87b5272620c4976879f0952088420880d316fe2f6c6508d250146083497081bb071636243e38e3aaaeb1c242c4816527eb4c3419452678e02499a3cfc32b0dca1e7c63bc58127e92fee25484ab0b1616245f74ad18e0e4c3c9ca479f8656387c113821f056612a45688bfb0f3e298c55082fb14592fee5ab8abd05f62e82568cad117720bec5fd479f82ce1c1c25484a7267e4c4463894c318ed19ae335879f292955ce3848322aae312a42539393196a125c587530da61a1ec2ab7c1690e16199424a82f729d255b6a2086988ecf1d9c02c556b869210a26a1cd4326ee34caab4c03706fd1a7637e869caacf19f408a82e2aacb14fc740c4eb1d014fde02093f6aac71c4c32d465d8e1e19720d0c02f0341558628a8d589a1701a4685555f8a260e02aabc2830491552e3388488a9f701a4044525786820374032871a9b0701a46bdc53f0769356614181b49aa319cc35d4d478506093269ec38906a5117e317845e9a7301a429f9257076934de00f801b1d3512f60ed811105b9062606f8257048a360c0c74187830e12f40c4876524be1e2caa54187848253ec3c7876b030d340e1f38317062606ec15d80fd0c9e348a121cd370486095c69e8d7b1aa2340c21a8d469a0713cc0118d031ac234d69d592a09a07095c69e82531a7207e46ac85d309e6008c19d83e702e611b469a92a10f7a1f0441385410aca1d7c2d3850725a63552121c4f300460f9c21a8d470ba6037c6818d3904e206e41214d039a9a13cc011818f0eda1f041a9838f01fa340aaa5c241047e130c00481d2aa3b1c2c25b4d8d89e6008c0c74243831a090c6c1c78b0ec931260b08c489ac3037c6b04d7b862a0c4c35a83069ac3174c2104c638012091242bc7b510ad0f565d8954b180d01c6a7a8d2d2a3a35b46b286e70dbe0c5c189955704b236341ea82f1057e08c41748d6118c601c421d86be87ab35b412c8d8d0dce0c5436f814d062610d421d8d7b091a360caaf8c970d7e0f5464182f51605557e18a831305ee0bec57d4c97992e125c5845557862a54746b694f51aca34b40f38d61057e0c5c60383e706322ec4aa5c195169d55064178828aa7f1c1431e8d7790ae1ed419443d58d620f546c1846d1aed54760fb8d2ca89b027c0b2944ca563135426685369d034a8494a856490d321a46c892a29ccf0c5418b94f89cbb08ac29a454f819e0182038c3150632153c0384e398a82219a685c46d076d3196958856498a70c64189822c87cf342ca77951d2a960604691801b18a639746328e8907ce3a02632d51d1a46314c72e8e671c7231943de88272ab60c6418985650b4e548e04b822c9ccf0f6c6294e5daa960604a8e954909da0f9c7444c53aa3a314c7448e671cb93a06aa08e39031e50d46324e67aa3a552c0c083d92a913976a8e8c531d12552c691801b1a1639740c795392a7e37a272ed51d0eda1f0463283d91c71393603483b498cb552c00d8e4c98a754746aa954b1a46006c276955b18ca39740348c530eca1db43b492650e7a1f0441383b7011a15a424c8e8107ae38e4726d55706a5314ea8e955b2a9613b468595231c9a00b400d833d02e20c5c18c92a9036254e42838de904b63a3421a8e670ba6314a632d51d1aaa54c46e683c72a3a38e4685954b1a46006c276955b2aba062ca9c8de9062e06fc70292a92a4639340a986ed2a7611741d58e73086a0e24733871d088608c4632555d80ce1d943b6876924be1cf441381d1011215942b4858b0df6499c42c555b8a8214fc6e695311cb9351615f94fa9a2f345c00e80191a7d345e68b80211a0534d669a95311a89552ea8e8d0b2a96361aaacc1b109924942aabd51d1a16548c1c58e4caaab0afc6df555389b60782aa8c06700d236fca988e288ec315243b0931eaa5b0074a96554f8ef20d4aaa6d25f03a5552e0bd831706320642aa4ce3909e6361aa86c0232a19551e06f871aaa8b53ac3c18858aa87136c30655419b0e54f4a9fc25703f23872a9ed4f51bd154ee18b83131b55256e011895aaa730c5418b83192a71256e4ad818caa73092c26a81b0aa6f00b402b407180e20782a9ac067011154b6a968352aa67006ca925531862a0c64a97c55900fa0782a96c7c30e6a015aa8ed51d1a1554ae2a483b4aa531fbc3e55527814604f2a92c0570ecf1cbc3b3818aaa470c5c18c95218a3e01040db551f9c0a39cc31b8e8caa3b0c5c18c9340aa3714bc329551989da063c9589270aa2f4a84a8087c2aa2b30dc0925513803613cc1c7950caa2301a43b6950f8e7a0232a86c95b031d542e01b8382aa1301ac2a483b6aa0f) (ReplayFast.packedGroup 6 0x579601092a0abc713ac93855278622549a9e9c4a527a525760b2895ca70b059c9c252cd86224b3269bc0231a6d532617994c8989f058462753f189464fc2991c33b2645205e0ba8816abc31c2c19155dfabbe57844cd82eb11c1578617682f91181577e4c289c705e62312a8bc4f32a2d577603395db8a820742aecc4ef1b3d52463179490abaf143c28886f4a73f126c9cf55d58c2a09faae9c1d52acd574625b949907e9480e903920308da47faae7c6e90dc6179c2c955cd807e0dfaae5c5510789572628b8380ab8f00ec0ad55c581420fc2ae1c32125de2162aaec5412ab957068ee825b2241061eadf83e71c0a37346f482bf04e2061aadfc3e703723812aded39124a213eca9d4243848634faaddc14f029a56e69fe824eab6f125c25a4e6188c63982adacead1dca095c78355b3846209a2ad8c589261956be2cd84e4ab5b027ca54939490c31c2c43055ab814216241fa55178046545aad4c6db0dc61ae2ad3c70d0ca556962c48ad0ab47042cacf55a182c60492acfc163024d398638194ae9ba339849608dd0ab3b129c58d849b19b1566e2218d30ab3312acacbc0d108295656372814f03ce0b92367c4790d9e1caaac9c5db0c1956460fc8e0aab1f0cacac354858e565212ac6c32b0575562e0ea933aab13083c17152ff895212ac97f4e4f895212ac727558785060aeaac2c4a90956377c9bb8d94ab0712a42558df926ee36626a1c4a90956350aa92c02b2a494a6e015929aab031f14959524b82ce492aabfce911d0e1a4c712557d849a0b92a6ed4dd049d33e667c8b36aaf736cc15e824eaaf31a342fb5577857a1c72ab8c33b1c724a5499154dd899a4942a20c7c30e7e54d267cc49719f12f6e5ed92a0a75b057c9d65433a4ca360a98cc7bf0ff64cc2693c0fd1a4d4bfe6af93771ae949f60b4870b06524b149ba4e8fa8de0d4a745ccd71d07125c58f47e98fd20fca73ac41b06c21c6a734c0a102ce397ea1980c49c9f36849bb8e269c7711c423793469c3f12a42558da926ee3922703c0fd075537ae25484ab1b724ddc7294dcf8952129c9be4db181a610526c4cdad26ee392a6b0d3bd0b59355e2368d609a4b0afc98f4cfb823e023264bc28324752f6e3e1873f01192ccea78946f06a91c8626183b6885300bc286836483fb1c843ec8d8283234d84320407380e6397c0fe853f17b638ec0c88e83085239a423687ed16663a3c2e484210012000c1db87d506a92cce9c88b331b111fb629f87ed0fde1f643df83b700020d52599cbdb1c76064474184291cd201cc72f846d03fa13ac29f802306aa1ee43de92650fd6209c1db8d6100d637ac6e785db049e0b343eb8e1e8853064474181fd17b638ec27580731cbe14fc21a8e8f1cea1a342149297069906460398e5f032201a41ef8d56832301cc72f81fd0a7e2f6c71d8c970f7249941db84eb067e064436e86eb085e10ec7348e750ca63a3c20d841908862ccc7278005003a1d8c6928507006e4bfa64bc1fd17b638ec275834d085239d25fbd27d076d2f6e2198e69087a3a3c0fe855d00e6397c0c886e50dba1bac2538e750ca610e474186b908da1a342318cfa83fb07f45ed8d568e4b1c943df442997ee0e2472741fd9d1607f421484351cd110a621d843d1c7600840398e5f1d0606440aa84a90dd612ac2368e750886393c9bb8bf7069e1ee43f58d611bd648ec2ed8299056e4c64214811f1c3d07f674581fd07ba3a0a620c46302652cce25584a90322110c72793771b6205cc3f585c900e6397c19f84210e36009401592ff1a4a132428380fd0ec6494470383af1b1218dc1308c4083fb3a2c59980731cbe124c747806907b238ec27792a10f861cfc046811f1c3e07f421f4b3380420f6471d4429894e118c59941fd8952129c1a484291bd610cc0fe8e3b1b120084277825b2a2d01ce25484a709564b046e78c971cd210cc21784351c764df47418e8f09b613bc1e280731aae008495087bd104e38e41e58e8a99c3136c9be4c97992e0f346ab4c97a5820f2c7458ce107923a0ca208dcf0dca1b740a3814f094e07c470f82e30d26047c64b8aeb057e0ba46f58b1704920acc19b54d58e3a0af4183544187960f2467086e50dba07c435f53fb88761aea670d2c1079602046c481ff258233846e752c1894e12ac671c07d0ab20f12670c3cb1d1633841e38e3a99c30d042a084ed26461c743e187bd057a1dbc41392a90ad21a04183832b1c0e09841298e8f1bd62fee2ed824e889f114422783ed87de0fb49a34bf7895212ac1c3838f06fe00dc6924bdb83f63a2a34bd4410d2d2e6e25484a72ad52ca625484a709560df41bf84d3001e0f12591c02329ba4a8254bc1bb29a927e60aa814700be04020c8c19107ba06441eb8e3b152e355c2498e8b0792397c19d93230f7249946c187c30e7e0084ab280690b1227e254ec0a327f52a5e1ef819183223a0c70384a9094e2a745918a971d1e181c594849719da0abc5cd4b29965a0abc55e4a978dca1b742f48a96964712a42538c45092e2b8a54ec7f90952129c3dd4a978d721af413081fd1b1127e65688707010e20f60b18563a61e12da0c8c1910952129c2b183dd0aea3a0c3fc87bb99de125c59745638322169c74587bb1d0620f41ed83cd1c76397c275853f13f20d543de88270ff2158a4fcc02303e6362241ece830dba)))) (q (q (ReplayFast.packedGroup 6 0x6e47625723ae4606f40df8fc0ae473ff4b90c1bb210d5c7e275904eae3b13b427991f8ae37146496c5719803a4bea02ac1bb00a95c5e2e585faae2b17242fd57139e16403c0dd9094ae23143cb87c4f50a695c3677b8ff90376420ab80c2eb2e01158e383856297132e3c2318b88ad0f119cb43570b82fe4d9c08b418d9fae06ec83040558056006c02a818cae13490c08040599072007402c550580ce5412a2ac54100ce5154044570789d64082b82c707261d4c36384930d27bd5c0ea4c9410ae03042462456ff8216125cad056fd91ae125c50456fb8e120ca2b7cc4f329bd4ef69de85aaadef4ee49c956f587163e729e2c70727895bce0b496f18e1612e4962d2c527a916a638485a8addf1c242d496eda78e4f72b75c34506860eaab74c6650216126423c4bbf820604823d2d4a10f4a2efab73d6e705da0be458356e796720bac64e56e589fa564ab2bc6432cad57ae38184632bd63982b71ca2715155abe0a4815100fe490a377c6f10dde154c0f096af00ea056aaead5d5026b04d4164539da73a4ce2b70ca8b05f6297a0d1c02f0345289e5138a2905e629cab6fc2ef05e22c5ab6ec2fb2ccd289e17682f9144d52be42b94aeadb7125458856d982d212e2b6bc3052dab160498a56d38afa139263bc30518ed02fe05f84b683231c0c309846303215b4677f838b22e15b3e0b39606ad9b5b3417b82f914455b3651a82f514d55b2e1bb8042a41b0e2c90656c9a54a4a0ab63c2f115f95b162a09240a8271b8c36d9412ad872ab424d8a32ac9b007cb2656c185de321ab5fc2ef18f95af60ed807ead5f01e4b5747d38fa60e4ab4bd697185232141778b12ad77125c65f40a7814e010a639c6130c2a31cab5ccc39092a30cab5bcae5092a2baab5ad1f504b6449ab59d1a5071e3c2ab58c2fb198d5abe2a981e0ad5b125c67b56ab8a2e0df2b54c6e30db6180c35d56a7962e125c66056a584ca1e4c3d646c7aca61b1a584c2e905ea0bdc58456a1ad42119c23189cea65b4cb428b83aaad47118459656a1940611844ee569f88ce118c650569d88c232e2b34c60b2b5130de0b082f52cd230dc090569b85ea0bdc59c569985ea0ba45835697ad2a2b9c1758c1aad2b0bd41748b04ad270bd417b8b36ad23232417a8946ad1f01bc036815aad1b0b3c124568b80760e02b44c23129115a1e2308b9eac434ef4b104cd199a233c42308cda99a3119c2318cd0ad0b119c31e568386920d0c21f5681aca210fab3fc0f12ca20a6ab3ec49f091159ee11882c6accf1994b335675822a59d2b33c4990216599ab3cc49702164a02b1ac49b2c6a2082b3bc8350c7d59d624f92caace70654a5e56718fce1ecaafec5172bf959b61ae966d097159be2878534acdb5264a15566b80220e02b34c16105ea0c92b33c1252803500499c5665852e0a5407692d8acc7109422d463d8df218f2b30c14924ed18f60b1863cacbf109c1dd8488acbb05ec0bf82948c7b0bec24d85f10c7a12d2b2dd4e70cce0bcc42e8698acb3143c299547ba9920bcc084947aab5f167cad75657aca61392b2ac45b08ae03bc1c0565386920d1422b565182fe0d242f284e4ac9f40b41c5901eac9b13b40c546c7a48e1172321c425264918fe32186c70c7d592e2129282ac930aaca745647816a056ab22c1631451590e251848eac83185404782312bde212c09787972ba918f6408880f109e210c31e86cb267158c6b1884b28fc7028c07287e2ac7f19940858699280204923f1c35d0c3a1f8ab1ec79904fd58ee38184b8a8cf03c414d469da8ce1a72b1cc7030be252e624d94a105f652e2b1bc6db0dd2194a335c30f0cd54dae9b584b6ac6b4ba425a56338e062ea2b18d2e92b3d58be421869cac5b0c04127562b861e18743cd94bcac533ac412d8ee88fc71f8c1fa562789360be49ba562582920a6a963c70b258d588e38384b8ac431c1c2585209a4123cbab0fc0232541587637886ef0dd20a6c16a815a8ecf006c3b3561ba4be4cbab0cc0f10531585e92f95dcac2b096c7bb561380460632909cf3923f20e2c90956118036008c76840bfa49202fa0d0c50d03410a063cb8280a51305848edc2f910913cc63ff87ac9e3b007ca9a8daf031504b60968f311e3a0e2478a412d825a476c1c691f2825b0e2c1c7920a82574a241db4129825204b4095560f89365284974812aa8f31bf4a3c560d807a06d2b05c2b90a715826952829aac0f1c0caf7560589461ae2b01c11505c94be602092d880b34be402c5601859e093aaffc49f084610faafacff12bea3a923e6d29506a91dce3b987cd256557deafb95ff1d520e2475555ff871a0e3c80a55f182d257c2afec3fd00820e02afdc73f29f557e675a838b206157de756901b071640a2afac38b1fe51f4e3e984b8abe71ee43e28366a6eb4dd496295e0abe31c2c9dc95e0abdf119c0c8c1910971023e30a86408117023c000808aabdb0e8401b955eabd74d8425c4835909e20d210dc21b0b49570e01b83808313174c0c44761867e1d82608c17f182149062759240aaf30594ae14243a9ea090aaa2c06719f553be27495789a7b008469e54b1892a52c2a0dc58b2a8920860b18820a82f1c24a0b450382ca506a0d9c503036551e6178947890e353bc43855e989d60d32adbc1632b6d56b60b395acab47125cad155e7803e062a32ec3150cb9) (q (ReplayFast.packedGroup 6 0x1cc06793831b0916ee25484ab07325f42067c5bb019e0f6c71b40cf8b7613cc0678d212fba36242d3807310721ef441385bd1d0a4a7c0f38dca9b13033c69097dd09e616ec41c94df0f8601cc0dd81bf0ede36b47018d8d0a2a4b4c743826303ee386a067c0730b7612ac06783a92fbd16ee6c48d2100e60ea40398e5b1c6e362469084f301a616ea6a9cdcf087d16ee25584150b4e38dc6a985bb1d0a0fa499192c10f7a372c413929e9cb701cc2e180730956362469083a71b6136266a9801f2fc23a1c27897e31cb636240c5876d0f820f1c71b97dd06a536266c483c71c6d36269608dcb00ce13c400f97dd1b12392ea3888389b135f7425584a9037636b49bb8e4b067a007c9608dcb00ce13c46c4817101760f2c41c8e850f721504aae924124be1c6c0e98d8d166608d4a3d57e3afc23a1c2788d53075a5f8c03981bb1b5a1454bf38e372fba20e43e1876f1b1a098c70d81f907d15f9e27c83a324995f8e034801f0956062cbf3876d1c6e1cf40398089016e5f8abf3c4f32fba537a6c4c4a9095600ac0168d88afcb0e8c03957e1afc210f471b57e38b860e8c20a57e189e65f74a6f8073037606fc6d68e030a2a170c96957df8b861052beec387095212ac1c580732fa2392a34ec6fd0d395f6e2e48420abab13cc1c794de8f230a8c11886670be257543c895b2abab1e5c3ce95d4afb3126c0b1948cafaf170c32d57d58c12180427257d386563fe2be8c51306f95f3e251943eaf9b044c00b57cb84520c1abe4c1150cfa0b82be3c2b92f8b05b419b52eb8c464baa42bc8570c755f0e15c822cacfb0efcb3e45978b2e59baa14c115285119d633a867909c95f06278869104c65c52bdfc76f2c995ef6288862709c95eee10792f8af73098ca8b57b7803e202abdac7132f115ece1cd827eaf634994bd7c82524e15eb62a093eaaf571fec3e557a9874e0182bd3c6232649016e02d9342af4b14fc1db5445ac465114229566b814659aabd1d2510992501a963c169258d5e8618b86250de90e060208380af3f14a429184e4a46b48d40db4f759ea2096c7ba564fac9e3ac21c0c51f07015e76315845c908f13c4423579b9dca3b8c1c48ee099cf33641ae8ce6af3317842ee86f4af2f175c2ea86f4a95f059438294af0651597e33a965ea76b028c9da4e0185f25bfa6ffce011bfe056abcac591032a2162b7bc70b2ded5e4e97387ad06415e4638496f782d25bdabc7c6210c3e1392b69c5712da5532e0b294ca906b20d4b3b578d8b124ec2078c62f01e15e2e15b9408af13188c32957878a5e558abc2d4fb24f6360aa65d4cb01895e062939780af071c1ca5f4d778e060ab46bb8e60af0314b496e577f8e1a1ae2bbec701013e4b36967878325995dee38094bf1022204c42788370c721b442d757798c461172bbbc2f918915dd62c5809f28b55dce1be96ab2ee3146c37a576fabae14c2b64d4e52d912f962c58be4a41b47d49068f32ada35b448bc576d82f60872a25d44b05355dae01d837eaed3162cb3b576782ca0c9a6d7cdaf29e15b2665482e9191d56c60b287092b620c9a933c58b24ce0832b3bc7010b5d59ae2c894112ec60832b04d6770b5d536ea6580c2a79b1364b354aa38b125bba3cdc8350b5d09fe01b8060826b1ebc3d587990f3a04d413f440b8ce21e6c552840b0c0e29de36b86e10cad102e338840b150a1e6c15c8aa48f3719c42058a8504521e6a292c5250a564b723cdc67108162a143cd8aa294df5b249484a558e024f32078c0f129224a0c97c96088f371c043388a550b1619cc53b830d0cbe299454d82b3148e29bc0ca86150f36536a54dc16d060a4d12205c40b063608b2205c67114aa102c552867111462284bb286e1151f181cad3440b951e102a54cc49310c12a3e33882b1148d102e38286710ce629dc186865f27722a3c2058a99272616443d987ab0fce2074a1586130c2a0d6c54d949114dd4ee638281692726119c9dc57658a52148c96e57638fce1e22a0ac709282a0c8abb0c513074214d241ec70710795d7e5868c7f05e632cabaecab7170e0bcc5b6575b8e0e1bf46624d3d89d634f210dc55304355c7e279971eae0f1574b8356638c4e598aa15c5912855576600e95d88c87189c32156198c5e586297cc51f25f11c8e1a087229ceb0cf473a5487a916521a5aec31116b9517e18c945ea65b5bac9965705ae0a588ab43d75b05520ac462d4b89ad0e2e22badcc69054a329aae4c3fd2b915c462d99710aeb3335424b8b1caeaf410c0dc90aaaeab50d49545753a52a0d32a20d44106a55d4628784f90a6959feb3f9282ae9f143c2d2574d86d652422fecd910bf95d2e24b8ca2ae3700d4b8d574982921232ba3c07b0906045aac0d5810f71069601781a4ae8b3cd482481bb21615d0e658941117c15d0628c81b0a123424478381bb20155cfe83d8eed03763fbab9ad7352df535863838d61096d086e28c821aa19b14fc2a090cc9d8f3ce40de90b69d673b1c7ff973f1d653b1eba0973f03723b1aba0cefd03764222b9fc1bf037a3f0ab9ed0b7209e06ec79c573b8a2e0ff42d256b3ad664712b9cc16902c62adab9bc38b24295cd69e385a8aa5701aca9557339ea606ec7b45731837e06ec845572f837a3f12b96c4ef20a15cae015802d1f6d5ca66c694351b255c9e417877cae4b5c8c7588ec59df6) (ReplayFast.packedGroup 6 0xbe456d54f795b62c24a7b57e1a7561082beec10f1b955ee65858ca92f5b1e9463e576d88ce0ab4af8571f85664d8a047c615011d5c761599618ad7b0444b5e5715957251e45b756d3956a2b143c88ab2acff2dbc3c88b90ac8f058c24b936aac830bb4a6c563b88ce1f4aa01c49b02c6500aaf7cb3f2bde2df2b17c07b0789589e28d86232a1557bea4c942aa90f127ca4351db8936476c17c962f0f59152e2a5854d0de956eeb138a1eaabb5a3cb23555586e218bcb3f555184c209748e455438afe15cc272550f8c4a533aa79c4cb2a85537e2519276a8e31ba436d865a8c0b5c74b8f901e8bff17fc30284e4980f1c54603546f85f632226a8c7111aa1519e991802128e150861a283712c961392631c2bf18c6074a4adc4f312b54fb6010806701121cdc39f925f0f86074425d8352a5e3075410e52538cca3a1e085823e9d0b028423093c929325e0a73ec163092e12da604c2a918112ba6b118ae9102120ce0b3963a8d2b20cc34a4e7981d25832739c62f28cd39c60ee867b05c9396e0158e5a863b0c749bb447f88fe045a731c1e30439396e0de80569caf0d6c1d54e41801e018271ec7352a6d38de01a928e9c530804aee4e1b87ee0e0270bc4d5099a14c26f2c5c30a71371e28a924c81c303843ae4d7f8b92211a6a6c00f251d340e312978a99f74954bd24c1f8c2611943204afb85d64f7a35ac56924a64c7a093c10905e6049a215c7152f8d08fe0b18497260e4bc423c419f847e385c0cf81f91cf1067e11f8e17033e07dc6a6419f9c7a35fc27686e7033e0c4c18a823f1c2e0c1c36f855d0d7210ac340815302ae05140a6831727da15a441682490ede3794b2682531a0637fa215c3150632150429f8dc72a5e395a0cfcafb1a9a0c4c18a823f1c2e0c1c35a8e7d0d6e39e42748681033e002c0f88d7f003e307c0c7876b105e10acb8a8e62983f0c5418b8e1a95f708fc0fb8e1695b72b6c58496df15f508fe0cf800b08720c5418b82491bca08fc73e825905ce1b9c36f83131ce21af43488c1f185a0bac575423f833e10f4005423780d233ea0cfc19f1cf207d40cf8e7903f2385c6bf94f51bca07be12b951683db096ca8b419f833e53d46f2419f833e38dc0f68dc709d6008c11b818f0ed2209c0f78e7d1b0a1a0411f8e17057e38a211fc31506260c1a11bc1ed1b8e008c0f78e7d09d6054c18a8157028a0534189825704a6385c6ff83071a061a04bd6818a833f07b46e38d4d1c8235fc72d8e1700ce00842a084eb06760f9c18a8313047e497c6d995dd033e53cc9f6419f82e608dc11a8763033e1c6a11fc3150626209411f4e5b9b6e095c92f8765255139066a681ed1b8e07c470b8e2f857e1c720f6ce2f0042008c6a681ed1afd38be0f28e1706320c54a978e5703de39f427581e71a9a38bc0f18d7e9c5f01a429f825725524fb43b6873d011a0bcc714c4350312398a0f7ce291b8e07bc6a693230f861dbc7178d7f1c7b4e0c7394e2f862a0c5c70d92a883df07bc0f68e172f7235fa714ce291c5e398a714ce3d1c52353271ed571085e39c2714ce291c6f07cc6bf4e2f9c5235fca7a8de50b96037c717932303e63532717c54109d60cec1f381730f72497c3b181f31a9a019caee819f00421c6a714c315062e545c70dc25b04923792707c2312201380e2549420818f51e409940c1818204c40634df588ce1c1cb2045ef8bde158434a4ddb8dfe042c24c8c489b9712dc978847a9b7f02849704dad837a19026b8c673262934fe9de93948f230bc43c84d2d85624e4a603c2b50c4a196a5e6c58b17871c1c98797829277134c26d824f2cc923be374971b0531090e1218d2c810f51bc043484b82fa05e40ff478faca653340ad477d89d613bc91945d189a6132c29945cd89ae133c29943d589b21344299431f82fa5db218ed283247d0c26a4892f92c31066e312829681af13e428983990a6d002e06b8d7107ce0c5418b83191b5a002c0cd8e0f04ae0f520cdc00b1b5a035c6b881e503ee07e46df8d3f1c7a36cc92f87652552593412d82531c82340c6fa400b9b5a035c6b883150626066c69f801f0016096c12b82531c82383c6fa8d0303ca07e46df8e3d09da59343b48827047f0c1c3408d848337079c0fb8bc2801736b406b8d71062a0c6400582bf1b7e54bc0f481e71c5238f469f853f09da4aa4aa893ed0eda0bcca87400b80160f9c06b8d7102e6383c0f281f703f236fc69f8e3d2aa24aa49828765047e066c0ca88ef0e3508fe06b8d7103ee34fc0fc8e3d25521d940f28dbf260a55441f38173062e24ec38d81971699002e18c831707ce035c6b88dad02e6002c11c823d175e08fc70781e503ee07e46df8d3f1c7a072c27692a90eca1d8c0cc8b4c847f36b406f8e2f06260c5c11c8c090dce1b7c17382bf05da36fc60981e9086a1aea06dc251180d035ea7a8ddb10960f9c18a8309062e0c4cade8df504e207cc69f81f103ea078c5e68e0f1c7a36fc62c82511b6e0c7418f820504061df43c7823f0482036c06b85d10b9a4d1a6d6d4f51bb5212eade884b29ea376c5e6c1f103c62f0eaaa8e0e909737d418a831706320c4c5e18bcd054a2cf23f1c4ed18ca5932140c0e9062e1bd414d82d92b7504be2c887e2811f119c38182a9032a023caf7884b025e0a026c4d6d30d7536162a085689a4305d4033871a819f))) (q (ReplayFast.packedGroup 6 0x1141a18347069226544a388bb017e2584179893f28526004b9491ee817f0d0c1a397ef0b0225441f48081012e10142078887129625640af849701421c1c05f499590ee09744d189952df1268e214834301fa45aa4cac87704ae09742148185132a26ac4d149af856e09324d5c42909be0d0c1a3834901fa45ac884834d049e1ef4a14882730025fecaf185812319268e214834701fa45f24cac0fd231121de4d18fd3135626bc805834520520d2481d8347206a0d0c80d8429136e3d3c0348995046e26fc8208ff9087603cc1a7904708b21ee412f81e924ca21dc4a690451b0639d4bd249958e6e1cfc93287c306a612ec6858995208126fe07e8428936f268c0f38fd2935f0d0c80d802103ce3d3a4d5c9a303ca3f4a4d1c34520520d2481d8347206a0d0c80d84df067205d4035854913461dfc98f82bd049e3f9415f900b1356037c1a787b924ca1fac38d83b506c234c24d5c343203600840fb8f4e93470d1c81a854900d60d2481d834320361f043ee83b708da41041a6899589d60f74822498b875214d247fc01b09da31940c545cd8dfa58d2214c5cd099e0d0c26b83450852493490444e3a4be4c7a22fd54f2bb910a62e68343120610a480d845f068626ac8f8445f86920d0c8f3834723c2251c26f896d049a449c12d823123ea262c236843b23dd10a62e68903128e137c1a38349085240d481d845f12da09347f28231131611b482084e31ff223fc805832b24fa15d247fcfe504b210ec82344e3853e09c447d92391f79117e2e68429128e117c27182ab11fd138e95e857488bf0d2448183431ff2117c2f4843f09c6124c93e445f92063fe422f969109c7133c26b8575056a14dc821445f92063fe44a3900b065615d413687950f5e4f52214c5cd120610a44ca894709c626bc4d1825304b6095c47f81bb135647148c590ab065607dc0f293790aea3e9487b820127da0d141a4845f139e0adca5789dc935f173448189950852138cb7c81bf037626ac8c58283215526ae26784d70a6a14dc111978a9347133c26b96f90376451c838853504464de2271c4df049a268c47f81bb09c641c24d1c96d128e08c44c5825704b6094c1a383491346463c8e4921b24460cac23693750ae9268e4b689470462262c12b825b09e60d141a3834908760d4c90187c30e6a268c4f186652fb223224d1c4cf09ae181ca9b81bb09c614dc85544298b9a251c26f834706923ca47908ead085225b41268ee504b608c44d18f3288533ab44d58ef709e626542e6894706860d1c21495b51dca096c79981f703f221f621d83e8885317341a2834908be273c1a38f211e523c6443e84df06720a0c1278ec3057a00bc4c5841b06a61ee43e2871b076210a24d5c3471e420d2479485cd128e137c13082531e663b9412782bd1347262c236843b1e59265600e80231d59256e130895a930f13cc0c5490b89d6159494a88389207133c92845cd868a0d0c1d585c31206242c2ba85cd08560c1417f899511b1242e1a283430756170c481870b2db220643da939312160aac4ac496b860a10aa481c70712065b64bc184b90aea058c113888092071c1c40988370b5e16242c588190f6a1044202889b1252059c47d96fb12060aac4a54945919a313c4fa49218e0e5e0c2c4930e918f11b4a8441a38a1a068a44ac6e10d7515d647d834506922484188896b139215d44a297f9118e058cc09965308125fbc44a8413135626dc4df84970e0e59b494089af01c611624a2c5750822268a44ac96b13925fbc4db810b118d15d647d822d12d627242ba870f112a1294bff980f136e0204207816713465fe4463810b092e58c417386bf0ce6261c177894492d725ac46357ed813e52a60b380c2a84b111423c527f82ce52a425b49c58b1635824b5d65312d6271437c97ed11f6248418883470692058c24d927f096a203440a881f29ce5092b29c8fb1242162c2c889bf080e26aa93fc4632fee26ba4b5d81311f6248418886fd02c6126cb2989af302226dc085866512d65fe4a3289a3080a26ac2c8881f088a113493f847892d7594c4d788fb12420c44b3c80e512d65e2e31293792f15604e47d8921013e028c44a8409135560461a383492852261ca3c8944b0035fecc0088e491f7088447d580f86860d1c1f4578d81425e32c06c1671ac1262e1a38349131650a44e8580b8aba16b2c04c7030e0e2852c03d73d2e8a1a4cb89580582ce4f1247dc21f11f5600e18286c0932b28644ac94791329600624b8a109f5341347f382551ff53dd67ba8fa8afff0d1c1a4954aaffb16249e24a6994d25282bfdc49b092a2352bf6c3452fd923ee11188faaff30d242338461138a5e9c4d74a5588ce2952bfbc34506925fce075845891f75fcc47d56538c46594aa6cc2f329b15fce44a97f3139226fcbf589ab02ce16241a183472fee231ca55849b010250ec6b057f789265692bf9d7f3137e2254bf589ab06860d14bfb805113460eac2e695a509265fc2bfbc9bf2fd626acbfac58901424ec2bf9c9bf112a5fac4d58589014201149d8c1670e0e4ec2bf8c6072d055fbe1a383490ce2128c24457ed8c1e184ca4789aeafd7168cbf55425930e1994a1489b68fe30d74a1284610fe15fae1a283470166100abf4c0fd0cb150c6615943115391b0e05986c2afcf098c7f253818c4a0a549c09664afc7) (q (ReplayFast.packedGroup 6 0x38480c91ed04c6007c27885fd101503860348339069200841a787b90f7e499441783b7076612ec26184c506c20fbc2fb871b1cda038202fc461068a0d2402f806909c600841a787b90f7e49943f5882f076e5e9425d84c30a8615142e783dd2381173e0b18493088611142108e1301ba04943a7843b103a46cc37e85f689c70d0c1a28349233e110c8ce40a989c65fdc009849302c625940548a0313ce5fac496943d05f20bac503898f0c0e1c34339935b0d7627fc2ae89c48153004cbfb84e312ca124c3ae80a9287a0bd42e740a9892626ac4f882f50ffe252c50e80a9110d28761a2834708061ba4a67829d10c127c6249943c93bb0d141a48f8b08863e324d5c09f08c21c2c18581630216124c4cc82f513561cac4068e7c93570d0c1a28349088e112c4ee4999aa2a5d9a3aec16309265a844f8840d2fd622ac49a809f0eba129450e475d861651943ae49658aea10acb50840513e1138ebfb8013092612944b288fb0aea138c2158a0289c708a41138999014210ac0b1810b126a2854c048a1d0622164433284e3088e08fa4ccc42b115525de17c870b02c6042c9b54965a87a1ffe17c82f512c11d763d98c4e89c704f43ae881f0ffe50920dbc42b0ae9017e1a28347069246a422191b480275fdc271801308c62342009c05f0876138c00984d712ca0c6c47d8977036e0cac26f824d06860d141a489990c6e419c8818f6d220a441c7ed802f0a1a0e244d584432be5266626f824d2222251c151897292ef137c9d482b3063623ec9bc936292cb0b9c2498575055a1c140b083250f661d5c231897689c70b9c24983470692138c14e832b0aea259415b88dd2bc21ecc3ab937116462664a148a0c92cb0cac2ba829d05ce124c4b288d102c25e4c4bbc34706924dc4591898f285227ea4b2c57505ce124c1a3834918ca522445f816106421ecc3ab937116462594a14897698cb15d417387970f565782591c161021604924e7c6650dfe1a62367c347069250a418344e380be0b9c26f834706921b3c126824f2852138c501862513f62344085843b0cae1bdcb2344e38876138a48cc0690a92074a271c4df049e0b3415e8343068e0d2427189190886485c7d0903f21e6227c8f6491986860d141a392011f3e477481890ef113f01a400f84f30a92273c95044e386860d141a3889f123213c413091731efe432c2719166939f55343dc491986860d141a39015204a3f3448c8f48913f0d0c1a383490886227c130901920663d347e8891989de138eaf284e30f71227e1a18347069245ec7fb8f81219e45a4034854903a60e243bc8d928d9f017c1a28349113e1b3c21d894704c224624a3c3450692450c2219138913f129402f8a0308764d444b98343068a0d24503889f0aea0a7c88891031eda441488385f52bca0e2498c489f940e234424982ff044e263c44f815f28f524668828443220d1b3e1a283491fc6110c7f0469d803e35fa02fc43b0926017c232d7f71299017e17384df068e0d2423288bb049a093ca14895108c224640858343068a0d244a389cf00be221c0af869d024a1d3c367872b088e27764ee91d492330c2c18888fb123127761a283492e52409a367c7fd0886112c36749cf82164af42ba89c98e16591a232c349139211944e7844313b9273e1a289ce93bb5ca47f149cfae523f82232c9c9068a0d2423283891fc244c47b8913909e617249c495e493930d0c1a28349224a110c89049bf829e1bd24dbc02309e634d46ab478d89e6584a122c6250529037e06f82bf048a1e3498f40bf920602fa4d5c4f32bc9265612e8d8c92b30974a8b487789e62c8a3f6c7370853499468540bf817e0e1c21480d30852004c030469d814226542e7c94b2fd62462228d7e329ed02fe05f887706860d1c1a48451094a10fc35981f707d111d641395e288a310a426f84cf06860d1c1a48451087e17a430680fd08ea278c2e7869d105660043e08d9323dd11d61738429068e0d2423a88c900be1a7444097fb11aa059c910921908e652322e7c42906860d1c1a489e30d3a60042e791ee8d3b12241d493288b9f0d1c90c95e303f2489a23ac16306860d1c1a4849b0dfa5f6434e91ef24424864b1f84b50b9e1fb4210880f25ce509a228c2e70852137c267849f08ea183407e8451117625844a886fd2dfe4ba4adb445189be0d0c1a3845104c2094c8a4921b23ea093c6c982bd059a1ee427190fa88a3137c1a18347127e45ac1278d93057a0b343dc925f08a111d624f849305ce26ac21d83490686479c1a391e10c6610a48fa85c901fa45ac32c8261128e22ec4a8884700be14bc23a801f110e4f444ac49ab8852137c1a396f91b26545c3dc925f087603f44d5824f049a0af41668d0308a24de415588fa9357004c26b9351036a24fc0dc8261215d24fe884825b231d11468be931f21a102fe43b8343017e46846c987b90f861ef43f5876f104e114449f843b069246f41a391b72386355cc00911713474a14244493f868e46dc1a191a10d02578c2c091c688a347241a191a11b1a10a413080fd22b902fe43b80bf08a2098c12e8429087603f48c74451928e129445d8343068a0d1c1a4896105e60be449f88fb285224644a88311132a268ca8b91d708a2479a4d1c6fd2cf1265604f80a3110e10344a54451868a0d24071845108b2253205fc8770852) (ReplayFast.packedGroup 6 0x8c416488e90f421b3e15086ce91ab24cc2f88914919305fc0be82ff26ce0b7416f813f0dae0cdc49b88c9116a245417d84e102f213440bd80fd0856183447488d1a132404c466c1bb1e1d232648a85f1057224ca34ec1150d39230e17c849b02c602fc70095a1123a24bc081869c917f17a430395b31266246c7308e73125522ee4b18afb117922de2ce821c916710d4bd348af9496118c52248ab8026181c37097812b4d229e0b485890b9d228e31085209137218461048978dfe55b4191488b89362182443c1e505c9220600986770cf65e7a3ffc8f3111a01444c4479f9182125c4c8475d9172125c4a74721803a4902369c2f318591b3e3cc96888d3b05fc0be867d05c91a6e21197a68d0b05840af88908bfb126c34d45cf8e124fd22bad1a507163c2a2a2c4ef06a5150e389951a89c70e2c8bb44df8806105226bc0a11cbd133e96294c0898b3b2c1388eb68977189414c44658e0612c21f7c02d00a50fb6339830326b50ece15496ce86c3129421f434982ce4e621a1c32b2e2506de2c8966c817f0bcc9b74013817e5fdc1b0801309be133c1a184d70692118c0db96a111ba10fc099860d2ffe28341d982e705ea15d40b68711066e08a407e92d32dd50eceb7f92e70f5a0eccaf082ab121d0ece3a987990aea05b447d893509be243c9bc834712fe03a415982932c5a4d121a3c2a12ce506de00984df099e0d0c1a38349036e10fc1f79251116617a445d88e507660fb447d8575116e4de415c8d03117e09341508195210a419c83f908120fa26dc7d843ed868e0d240b4964905561ebcab7879511aa09a4a14822f11864d4411888be87670b9c1d941b787da0b9c0db842b0aea0bd41f7896087db0d84230801306860d241f683ef087e17a420989e307da004c1a48343087e17a4209849702165684973880f07de058c983840f1431104e24b81630dfa58fa1f7c0132fe10fb61f783ed0e161bf438385750c0e08a450c43ef80265a0a1f6c6070bd20d84009834706920fbca14948b09120fb45fd81030cbe126c9a88961133a260c11880e50c3a244c16482a12c7a1e821f7c16300260d0c1a38a1112a2583ca5c808128750fb62f48347069250a4a45848917f6040c32f93512b421d3c3ab879d10c61a644b0899d2926260a1b0c01306860d1c1a488d1087e17a44a6816306c2181c503849b0dfa0becb1f89fb2852263c5fd947b26a208c44b9436191a2058c1a480130686253421f84df099e280c30687032ffe27ec08584971cfa4dac17a88fb0aea24b4114931113fd0d160fb842a86730be46ed401387be004a11fc2b72a1d037e2e980de81c30be4a1e40a98f3e0d3a009c9030025017e37f94ca802702a4207805f08c202a42208013045e5a849a884a5093e25b44f188c913a20c3c07286fd0216058c20384131cfa272c1f6889681530fbc05480e0836f0b9c17c81b681c3017c009822f09260d0c1a2846101c20eac2088405008a0ce40b39395102620643a387b5018a028404f8361094a251447d40e18e0e118422096a126a2129424f896d13c623244e8830f0c3a52840b18665101a038411f881c87df017c009822f08c6118450a89d9094a127c9a88a1911b2282c4bd810b061e03940b18411080a528445389ed07db4e9440643b98e1216ba054c05f002608bc24980a90672059c9ca880d15a2162cad2846107720d84bf588cc87731184249883d0b1608fc1b097eb093e27a21b0c929080a249211fc58b0b061b4c3668493068a0d1c085823f088e1cac04c8403094a27d4494897711f50ce62308463112e22ac9a884a5093e222c457888111460c3c30e866501c2101444d40e18e0e162407040a9882202a202fd7f700bd038619c881e80bf017c17380e10772280c468849f06c10ee6009805f01c20ee42ba8169140e0b9c117894d0d9e27ec1f6825529d21ecc46887572dfd0fb64fd8a072ade4d4414f897287732534117935112e608c417f898e81c30b9c24984a111a227ec0b1810b26d61c2c182857480bf017c2528a0680bf1a0402f8a0311a2127c070436186c227ea02fc8d1092610ac2ba943d05ea2532009d7f700be234402f8013094a2392009c05f00260ee41d9846311b90ee6249846311ba10aca1e8574876710ac2ba82f71175017e02f846300be5fdc252849f140e03864fd80e106c3281c0b1966708c90ce640a8e7c81c30bec4a640a9899e135c72e405fafee124c1a383490152017c4fd8163285212844c7947b140d017e0548013068a0d24230805f13ba038419c84431e92098c21d8f9e86733d34131843b1f4103861a1834901c2110c7a697291f2903861a183451f265ca47a4405f88c20d0c1a283470692017c070833906c25ca48ef844323a50d861a2834706924094221903286730d1c1a48339088640cc131843b242d0ce61a28347204a098c21d920081c31184070843b08860d0c1a28339202a4774131869c867301a426f834500420d3c3dc87c30f7e49943b7882f076e12ec2618339128e40c4a86899505ea45e412682b30ae90ce697d82fb0bed03862308343068a0d2421d80e1240a409c8ea811984c65ca2070c069023211840b183490892112c07086fd05f60ce40109729069e40fc3dc92fb24ca1c8219cc06906860d2480c8e2d23da007c342880b108e1d94261926507da0ee2070c3430692))))) (q (q (q (ReplayFast.packedGroup 6 0x21fa1f8c42b0a650c7e0b69344858f0b1c11084d7063e0fc4478431f89ae220c0b3831f07e25bc447b48d9aeae462a425c17b02f2212cbe9885d837a3ef2425c17b02f206fc195970c89af0b1c10f84d7063e212c38596d910321ed40bf817b27260a7415582451205212e163831f10ba22444d38929124226ea26bc31f058e21741f8884b07e2135c47888d9063e05e40bd81690e1612e440c87b52eae4e4a478c2c7124e23da26bc8d907e20c7c0bf817b09ae23dc48695f1053a0a9c9b188f091b3134426c88bb8b8614ca26bc3f1063e0b1c42e817902f6135cb92829d2be2212e44889a713861c0c4198813106e4efc45d44d787e20c7c163885d02f205ec02297572be222444d389c302ce1c0c26b434382f205ec1a19724863f0fc418f884b058e0b9c46c82232d2d24c60bf817b26c5240e47682a5127122ee11189ba90970b1c18f82e711b2247c163885d0b4e105418f8903124e0b1c17388d910ba0b9caef88bb0b020204425492785ce236447982eb1161240e2d382c710ba269c49b8903072e0e7c498490382ce1c1cbc68045124d0c7e163885d063e240c0b383f1134e24a420a89bb0e0e24dc49980452f1924de4dd85890e0e02840b3817b07aa0e7449695a50b5e340c4188967061e24d44d680e50e56046c462493581d65de2499c31f12060fc4163885d125210544dd835712630b1c42e89a701420eac1ad92e0925f181c32c492d8e0e16243a58c2a92070c7c44883f1843e0b1a18fc2c710ba1c2c9ea87b1106e24a41f8890301020c7c9df8898863f0b1c18f9418920724a41f882c727aa1ec441b870b12060c7e04c831f0b0616ba481c92907e20b1c42e841527aa1ec441b87b30fce50f4249890311324fe42d483ad0aba24ae1ab83e892074f543d888370f661d243d7884f287a1c2c0b482c710ba05e4268817b09b205f4a0c80c5125a4efc481853313de063415885cf0b561b442c295dd0c76497c4128866920701149ea87b1106e50f424987b30e1605a418582c710ba005426e817b02fa340c4b782a50b5e1b443668583043a24bc49583c512921a74481898c925f05ec681896f02a25de44f280e5027a046c465492d858e21749df89009253088c16343f1a7aa1ecc3f38749287a124c3d5870b02d20c2c18d82c710ba05ec0be841513d6229448480a1258630ac02280811252160c10e814302a204041f8892f13fa118c4968a131a0625e2497c17f02f639ccbbc82ba87e30d6c49583ad07e124b6072813d0236235a495c17902f60e5c1ce83e903f25c4a494c2c710ba27ac3f3817b02fa0fd41f9835b075a24a410e814b12561b8432f948f103a11244fe492b8926123cb7e4929875a0d6c24986e90dc6523c4fe844b089204f471d8103091e2822493c357075524960408c2a84ef125ca1e4275858609d413b934692470284a654903846204d245dc17f02f6240c17588bb1195240e0bf817b131a22ee61587470f624e4c48188ba923f224444682eb10fd24760b48d60922b0594b7d4853a782214a487c2b10b9d23660bf817d05ba0b7c0a586e3063d23560bc817b11935ccc74e48bb854a22ea461cf5d1e8606ec74b48bf82a2087245ac1651545217605985a3063d16a62c485a8858f22fc45a82c710ba247c0bc817d0e16230c49b891b0e1e15dc48e81ff01025c0424984970d7e19c449748c390ba230c48f48bf90ba247c45a8161058e0b9c2bc88c9126e246c387891d122a235419087af0f661e544278757094a23540bf817b2dfe24bc33888bf0d7123263408937116a217448a8307121e1a7449742c7858e22d22a3d1cd201a096c88c42c790ba247c48a82f502c224c438488d5064a1ec441b87ab0f3a1ebc3ca88d9123624740848681119230dc164826504d20b1c366854709e2019c0e8925f104a36142d4491b82fe05f418193669193217448f891505ea0584498870911aa0c943d9875726e208c448d817f02f6124c46c88c90b0203a49ae829a922707e435c48e98b021b02461c8b502c2245447487b30eae230a487c85d123e058447487b30eae0be408584990249235642e88d5123d232646488d890cb21943da8c4e92070a749b148fb8932273a46cc8d9116923a642e891f05ee05fc0bd8849053a0a7c9b1891a91b3217448f9439126d235615588e8919317a442e891f12621c2446a88b502c22364181891d122a232449188e905562bec3d7884f0c0e24cc4538d770c76249c495860f28ed232642e891f2eda232246cc8b51262217448f817f02f205f49b3891d11b2025c57d81ff0f6215749e048d990ba08b246ac85d123e05fc0be82e726ce247417489149193181c499485d82fe05ec42e971f1235217648a88fb0572236446a88c9123a08c454d8229126e24c445a86670df653243ce885d09361a6247dc91511f608a449848fb919224744998791126e08c446c817f0b4e0f54182911a91b3236448a48d5922a235446cc8c9123a0bbc45a48d5916a235449b8a9b11aa24dc46c817902f623a4182822907aa239607e971291b3235449b88d90926125c49788dd8ce25b5a46cc8d5126e058c2f4891511922474084817f02f205ec09287530e9e1e643ce82b91a06533c48d8623292a24ac4979689094209847d448d591aa232448e86670bd205ec681891b05721c54464891d0212195c311892b122a) (ReplayFast.packedGroup 6 0x3f2400889031d9e437403097a9070e364c86c40bd82fe05f40359367068626141638201045a05fc0be806b26ce23cc163888d013e23040b181790aee07fc04083d1040e06544b183d30f661d2405e8903086f0bd449e43d382fe05ec9c98d2d053a09144cb43d1858e223404f87890e9202f420787fe868701ac16ec22b044b160421b41998b161c1c112930a8313126c24a88d2820b0ba40824129930204a443288bc825322f44b188fb0d3a25d2082c29f1c1d01ae0c48343058e01ac08288f7033208ac21b89090aba505c458410583120d0caef806b09a21364082810788223972082c17902f6034cb89406b83120d0c163820102f205f4116857903fe020403588c511c204a4460406b83120b1c1008343045a0f4c0bc817d0af207fc04095df0b4e0414342806b133622b4084809f020e0f4405e890305ba542492a856687a31d0c9738120820f062403583432bbe125c1e8406b868606241638201045a0f4c0bc95df02f601ac2e98045020d174e1638891013e2614084868502f208040be822d0af207fc04080bd0e864b9c42185d280d70d0c3428189058e080411683d302f205f42bc81ff0102577c0828c4f1bb61ecc3a485f5111a027c05e89030a9201aca84925903a517d662787b30eae0d0c34284d7821204821e9c3432bbe23dc48888f307a622c2083c5c32e2504160c481070209066648882ed11e5041e1a195de820b04141a188c5020a238408281890332041a16ec17902f651820ccc081058e230404b8129a89a21fa083c1050dfe4f543d88837058e05e40be81ff0aba15e4a7588d6820b06241a182c702de577c16e84d7026e04240838105130a23cc43d8c4f09361ebc3d987ab0f2a1d5c97681290d9a198c330820d041606540cc819703a6258c3bf877b12621c9c40d829d127a060c2fa826c825305e40be89330aba04a40ff44d786860624aef82dd09ae1ecc4318c4f0ba64b9c40794a08ba705e40be89850cce1bf441089370bf9135e40a94a105b90f4e24d83d2886f0b1c100817902fa0f8ea9181fe87a7313c3d688430dfe04240bc817d2c8224dc62442dd86860624aef89c705ba50f21e8c343287a271a16ec343138e05840bf817b05ba26047398a0527aa1ecc3f382c72de2504423089f3080a278216ec343138e058448882c702f60654152908f06421eac97693b513e6125c1dd8a0e83130d0c0bf817d0d3a0b7c16e84d70cbe040c0c489c71222260450788e1054a0f441e9849708f50f4e40287b527250f4616381891222135c4c081950686271c47082bd07a20f4c0bc817b02fa41647d99097263e13b492f97ae87a30af40c4891109ae26040be83ad058e06541a1817902f607ec1f190591f663d7c98f932b07a10f8e0c48343138e23841e9c2f512bd0f4600f85d283130d0c3a98189118a0bdc45c4189858e0d0c0bf817d0ea6239426b8929032a0b7c32f869d057a05e40bd82f905f626cc24c818907a607fc21b83d10d2a3eb47dc8f3d263e1dfc1f1873d1f6a00842e9469585f605ec34a875924be1d946c684391ec11a5617c82c7003e15e42e989bb0e7a162c37d876d10161a523acc17b02fa3d6498f8f628ba70b1c100817b02fa15e411680b72a6a0224034905c886f05f417c81790d3a26cc24c82fb058e239426b8929032a0af40bd905f1f7e3d9c033801f086e1d943b6925f0e7a246499792c90b1a20043c38859011110de0bc817b1f7e3d9c00f8d8d1016427c21e90b487a707ec15e817902f605f47e1906321660f4c854931f24be1d9421c8d8d2145062634e834305f226cc24c82fb02fa05e42ae868f03fe10dc0c480970d0910de0bc817b02fa3eb482f9065086e545c82d418982f205f42ae81ff02f606241ef8fbe831315040bc817d0aba07fc04082bd02fe05ec276818920e641e421b906b1b1a1d9492f931f07a641b20c4c69d068626cc0bf817d05ba040c16f865f057a062423c88050eb2048a0c4c5d31a8a0622494c96705f222f2472c8f705f222c23a9c343058e23943a98195128923960bf817d05be197c26b869d02f2259c4ba892911791d4e0bd81791f6605fc83484d7068625143a982a104b641ec84c82bb0c9e23924a2c17f02fa0b7c32f869d02f223dc48388b11253058424c8ddb126e510a3a9c8b902f61d4c494909692670584a21492982f605e47d9951707b242323a9c49b02f20d0c34e817f02fa0b742ae81ff0102040c3a989b30dfe5dda3a9c17b02f20d0c0be8fb30aba07fc00881290ea606fc75e9293212904a604081288ea702046ed817d02fe0b740a4810305be197c37087530e9e1e643fe94bd08f226b420b845a8687089c1a144d782fe05ec0be82df05ba1b84b1243f182820cda1a1c22912660d0c4568a1708560b1c50d977d124e26021a1c933125208a426b84d109b20fc41a1895505f6235a26bc933125225144a384d70685251e11484d109b20fc24a2c2c70b161bf404f8167262252844a280810e96030a4a2c2c7013e05e40be81ff0aba2d7449388bc926708a44848933122124de2ae808103fd24ce1639313294222c2494c22909c205fc0bc84d10856249c3068933125223b2499c4d109c218340bf8179125223c64788884925303f47c848f1858e25544788132924f05fc0bd971e920705e40bd817d20b206ec7e448f1aefa24e226bc88505f6)) (q (ReplayFast.packedGroup 6 0x1aca3c89808ea70b1c100831b29fd1c8e49882c7032a089c4b389390556001c173822712ce1a5611589790e120c8c3d88837259e0b1a334c22b07aa034cb92466383ee001a30dc4eb06a1185e0bd817d02f206360c68ed88bfb00841a745d3829a26fa2e6c1630b99163e17c88fa89af0ac445343b98b160ee21d9c6150765114618d8450886f1c0460f43e58ce258120cec19d1d890f46230812e879f008c4c343438e165b62162c6712c850b0e279972c80b7039c02d42c18e165d6a13ec49f2cbd09e60098201058e4dea13ac1770e4509ce0b1936a84771264b1f4225803e54120dbc461036d081637e94b8839705d43b0419d837e5c82087c2e92dbd02f624a93e880d70b1c44688f313264cfc4b14007821e02f4003817f02fa01ac9b3899311ae0bbc4aa410f821e089c003817f02fa01ac9b382c702f209cc0ff8081033a56b4446887f05de22120cec10f044e05f40ce800702fe01ac9b382c709265b5c36086710f3e181c3ae82ef10fe22c4bbe88da821f043c00388c502fe05f403593670395080e1528860817b067400380bd02fe05f40359367058e05e41148577045607fc48f80810406081446088b1057e065415288030f5e1eac3cc92ed04fa1b4442c4205858e0bac47988030f661d244ae420382f205f4035857703fe08a42d3819d000e02f40bf93670d020b1c0bd88c5130a23dc15f82ef032a41dc7d78567104a20b4932876f1b1a41ac1e783e520da41cc24b9508833b001c0bf817d00d64d9c087819d045223140e5c98505de250a0cec225000e05fc0be806b26ce249c2e98962821f05f4035800702fe4d9c08784d71181043e0be806b000e05fc9b382eb086d001e0bf817d00d64d9c0bc810f000e258c45e819d12ce1c2c112870f0aee07fc04097010926125c35f867112e9067603588bd0cc60b1c11489790e0e4c4425b8e7d092623744ba40078cc605fc0be806b26ce0b1c00388c1033a072c4c28227045222344c9933f11e5072e0bf817d00d64d9c16381cb032a23ca0e5c2c727aa080c3d981370eae17f20cec17f02fa01ac9b388c1017a0b1c0bc817b0b1616441028993131a08a42bb898503fe4f5404087b30eae216cad1908f07762642003c0bd00d61a04163817f02f205bc0bd81cb033a41a47d9823b046209d42c5858f12aa15dc84b84ed0ad24aac41680072a0109d60bf817b033a41a411880bd05860b0416381cb0cc60c4413a82c5041a09e41a18229128509e63c48787027a09e436a42c580d616040bd82c7017a028c0bc8fb300d61a040be81ff212e13b42b48825105a49943b7952b1b1a423c1e7908c84eb05fc0bd819d20d208ec05e82c305820b1c0e583110e164f543d987ab0eae207430d8273212e05ec0bc8fb309da198c035868102de4aac2fe887284e716040354203a7aa4bbc106419d817a0b1c0e5866300d61a04188817f02f205bc1028203033a09d47ee82730d2a1c2c9ea87ab07a20424162858110e6207488e861709da4aaa1e8d3d50f561e74163819d032a01ac16486690b0205fc0bc8fdd00d61a040b7911d09da21d4955427382fe05e47ee82c7032a198c035831102fa1c44113822911622424441810907a209cc2c081ff2f8e0f6c476890d222637d4b7c4695858e065447b4275858e0654101820506220b0411882750e160d0c11488f68cc705a40b38163118a089c43f43438e0e255216ec625151d043e493817f02fa01ac9b3817905ba040c1a1858103fe020404b93d50f661d2433188c110fe043c61588d327e2232a331c10302fe05f403593670212042c446899118564fc44c64343930a042446242dd924e0b1c16e809f0cc60d0c4484663858e0b7404f89270cc60d0c43f466385ba4f543d98757026217f60bc806b02fa16040ff808102410b76493817f02fa01ac9b3817905ba23044c2870b0b0207fc040869518910b76493817f02f601ac1638311040205e40be82dd0cc608b42bb81ff01021a542fe875302c61cac071829b0eb31294a2b475382fe05ec73988c5119e4d542318d0311b517f63a787ab2b3e17f234ac06b02fe05ec24994570d0b03a414d466380d61604115817909a205ec26c817d03fe0334b898d030a6517f69ea88c485bb01ac16e88f70e165ce4458806b058e0c44100817f02f205ec0be822d27aa15dc3d981ff027a020407197010536124ca2b45f5892e4b421e8c7070e5604f440688310f464e542d682c90926157432f86be817b02f411480bd00d60b1c1e888b11212089c2c5870711064c2c3c492ed102a20c49ca8e7d0b5a124c483855d0ce24c521e8c0bd02fe05f40359367058e089c2fa8993111a162c383930b25da20c4c0583d08beb0b1c0bf817b02fa10ac49383d511e217d40ca823120a917d60be90dd0ba722f4177893887a302f4113817902fa07fc035801502f613641ef83cd07b65b5c36086712e160f442e992d50319174e035868102fe05e40be8edb1d423b2c7698ecf2c22095ca8c43d187be5b5c3728313058e08040088061080a05b454d80f72ab902f605e822500d60b1c0bc817d045615dc44881ff010250c420389a6817b02f41e882eb09af0ba445c43d1817a05a49ea87b30eae0f4411243d384b6540a112c22500d50f460be817900d61a042d3822b0aee07fc86f80810ace20ac3e083d109ae22c21e8c17d02f2) (q (ReplayFast.packedGroup 6 0xc1c34e8015138e104c4d940158bd2001c173801509ba058419087af0f5a1e6442194bd081a163c50289352f4e10c42169396881b22cc4fb43d5800e0c1c46288b911c21a74ab788d284eb246c4604239825209bc0b7800706560aec319812902de001c0fb81f900d60b1c0bf817902f605f411c82751eb641dc7d79055003e13a407e90711d7210348358433087241bc83985c907a910360338541071e242c99f8e4a84eb18cc0bc817b02fa172c13a8fad1e7a3f0c07e8fbd1d3e00641ea8fbf08723ed438e838f04624bea1eace392a8253ba13ac17b07a6007c00d80fd1d2908e6094800703ee07e4035817f02f205ec0be8fc520f23dac85d90650f364c8c85290b9074608ea094c00702de0cac14e81f904720adc13a83d512ce001c17388bd02c20c843d9875702521c341f296ff12e904a645e8967000e0b9c4c08129060e1a3434e8b2312e904a64b3800705ce0c1c15e812887ab08e40b7864f056e05e40bd80fd08765d1430388bd0936260213ac23902de0adc49c800703f201ac0bf817902f63f0c83b825b217603f4327973c847308e44be840d04ea01ac0bd817f000e07dc7ad81791e7a05bc73984d90266096c7b580fd11aa0f547b2440d847201ac0b7800702f605fc4be8e7303f205e426c8fc320ee04cc12d90bb01fa5cf485683d58eba4b4a13ac23912fa111c163806b02de0a74003832b138613443d592ed276a27bc0bd817f1ce60f5413a868a87ab05ec0bf80e905361b8436c84c507a909d62068274888f05bc14e8239000e0cac4e1844709a3001c17395730642284c0b2822b1151111e0b7829d00d61ebc3bb81c08473001c0b7832b057608e40bd817f00d605e4074829b0db21b8426284471f8113160b7800706560b1c10094fe888f05bc00381f902f205ec22383d501fa5cf21eac16f07aa03f430b444782de001c0fb80fd11a90f5600f84ed000e05bc19582c7040208b42d381f9253e2094415925f0f8236cc15e830707aa0f5c21e86b887ab01ac0bd92a1214108e60bd817f1ce6102411587030d2a001c0b7832b00d60b1c4dd89a7276a1e0c9df416f82de05e4035817b04723ec426883d5126224e21eac16f02f201ac0bd82391f621344157893112f908e60b7800703ee07e4035817f02f605f4262844709a2419c82b8f5d21121e6c11c800703f201ac0bd816f098a111c268908909da07dc7ae92a90ed2209c27083d5210d13860bd817d20ae169c94f44d185420aa409944c582de05e40bd8668888f24c40b7806b000e13840bf84d102f625f42238229060a0f5449c860d20ea096c1579198888f0b1c444816f12fa001c03582e702fe05ec4b382b102ca0c8438290672af21ebc49c86d1109e096c31d416f82fe05ec122816f098a1d8439184468ec3089c3b044479112111c3b0c967055624e2223c2c7013e05e40bd817f00d63ebc188800704520bfc4bc893912c622f42c582550212057c42c8fc50f1210d409e97a71f763ef422389708e4701ac0bf801102f606fc49c825305563ae483a8967044e4a32262c16f02f605fc122893900d605ec0bf824502de419c0bc8fb104b6422c303843b117a260424d90848473096c845843d264641f20b7c00703ee07e4035817f02f205ec0be816f04723ec483390571eba422400f95350e6e1cf492f876d0f0d08e60b782a1054a2214113894282df01ac008817902f602dc39182a10ec213140b7806107523f020b7c17902f605f40358fad00ce001c0fc8fc302fe3ebc05b82c7040205bcb928e9f0476170c023804b073a0e8c116884b1f6e47f417f833d1a7a24f43dc82390e35131605b87230ec2001c0fc806b02fe05e40bd817d037e1e7c75c9725098a3acc3cd823b073a0e8c7618ec11a7a3afa3cfc761000e07e4035817f002205e40bd817d00c20ea4bab907520c242dc1d2839f0f36428469e90a68ec3001c0fb806b002205e40bd8f3d037e3a549468f688e4702dc035801102f61c8c3b080608f371ee43e1925f0ede1e1e6d9823125511d861d490868e47001c0fc806b02f642240be90570a8207dc7ae81791f62007c163809f1d765c94028823b074641f4920890b0df64b3211dc4d109b24932035c00700d60cac3918761045626ec38382c70b1605ec0bf823b1ce626b414e80e91a060a6c4e1860f08c61e6c3204761800e01ac195872302f605fc11d8e73135a0a7444881671a0606444e14723847605ec0bf806b000e0cac39182c7040208b46818e73000e0b9cb79875d881e09d23a9d277060d1c8e0bd817f047639cc68186958d16104413ac27513b6118c4e6468b800e0b9cb79427588ce1184500423b800e01ac195829d058e065417389670d2a001c035832b058e06544b382bb053a07e41738201111208b40b283210f6620544b388bd0e1608eca50898084771c4c30383e51cfa25d2035c2c7032a001c49889390e46222403582ab12ce08a418288bd12f226040cbc58b09362b42035c931058e0654391888910f224e400381f90cc6065c0bf801102f205bc0bd817d00d65c9403088bd04763ffc7e38fdb1e86019c04283571fe20d5438e87b9046a1c6a11dc15f070e0b1c0cb800705ce05fc0be81831f0a020c869910d232e096c2a08357233245b421a843b24821c748c291910d1608ec13a406b858e0654003875312ce08a417f8305117a) (ReplayFast.packedGroup 6 0x105c5cd85c711ba14346da8da11b2a008c12d850291bb13c40b888dd2c3e38fc6ee825b0bf620fc3b1853f0a8238ac9608dc091bb13c40b887b90f7e1d8c41785fb04b6237429f854111c24b046dd4883919623143dd833d02e2124c6dc8e911c861434b83961f0f72354c2e388828ff3232c46287bb067a05c42498d530b8e1fe4b83868d1b72390c286961f0f72220e3b1853f0a8237423fcc493118a1eec21f84171b6a3a4471f88dd09e2096c3c681bb1a4d1eee36e86e509261ae444184331cd639ec22187f90f75220e0b884ed0dba1b9424986b9110639fc21987bb1cde110c3fc488386ae0cf425384ab0d1a1eec6d4850d086639942e4890319ce220c9608dc90a824aaa481c4a9094e33bc1e388828f7712a425387bb06ae129c230890199b2125c59048f389522396233846319a5231636e86e509261ae403988cb0952129c6c78d5f1b1613a446b81730d1a23944628d7911e60cfc3af87c111f635d44808d73086635f44488d81088633ba480c34d0712360247dc4a9095623c628988f0918b363c6c5868d11ae13a44628d75073a2ca2462c8e502e60cf446248f3895212ac283850d1aea23c61ce837c91cb14fc2a08d792582358a470c4a9094e3784ab58e5491bb12a42538ded2ad639aa3c6d61f286a1e3246bc5c70b92373c6be48d5946a125451748cba70601ca462c50d255522b60f2821c914b1e3427994352c3d228640a813d089612e244ecde30886377a44cc68d0d223882192c61d053e08c409a8324912335e42368d7c911b39bc12d8de2910b38646c082631cfd220e72c846d1cc921fe2e485cb1c622e6c6ee4873894a181c9ae43f1ab7e361a0cdc71507e2066a403c56f0af61d823f6d2f929211c962a487ed046d1c7e2e584e90d1e15042fd883f24be1e2c63145ad815a220a281c4ef0d1a1c941aa447189ee193cac940a3802a028c476446f9e863e2412d8f6c889312949ae427b8c46195a071c16502162662051c0a3080e038c00a8911058e0804116800705fe229445842758e0e16ba106c09f10c9066624c887281c70b1c1008275000d028e00382e7058e028c0c4850301c50626383858b25bd038e05181890b5a1c7c9e795ab03325694237847102ce0b1c04f8bcd06b61c1c163858b062205fc0bd85af24d220ec418860f0892549c97680e3041a09ec14d845d12e106662d680a303120b1c383858b03324f9238fc71f000d0666163800703321c7e4f98305134d06660b3809f0e92030c0628707102a12dcbc18311279e56ac034838d0e3e112c09e811b093a201c93297a52a12066238fc09f0b164b3c41892ed26160834a84871f256516b60c48007115a227418288908347108c22c4189831221fc44c888528f222320c4c0150146059c38382c71142315c04f858b0b5a20ec3a480c5003220c497687e71ac2126c00382e729624f14a0d81891196539cad588d708920e340d148a191420b1c460c70726225282452d47911e52286163858b013e1c1c46593e50abe059c40a87490fce530c06280c300324f3c0348bf6913b0b1c051800705ce140e9ea87b1106e0ee213ac3050459028e45280a3113a062413a82290a051a7698f8a9c8a07001c17389850d3a246c4d989c702161bf4b234275800e0b9c163870b287a4f5428184930936125c3d980810fce09d44c6899b1322504438785770ce20f941d683e90862122213ac69d1236283a0c4c00705ce230413a869d05fe2384462818928792276051887f111a226634e88a10216001c17382ff13922242051c8a5000e0b9c163831111aa21fc44c8163021208a405188912de64f54a1e87b30926126c24b87e7027a22b445094112856112c33883ad11392356452822911aa059c163809f000e0b9c38596f327aa50f428187b30f561d243f392ed018a005400c88b11202042424b942b276a549c46b838d0896068a44ec4890846227246bd41128562a74bca838d2a1238f43ef48a591ae0b1c45289eb000e0b9c46e8a1711ca26ec38596f327aa50f428187b3092602043a487e70b021edca08942b071a0eb449589d491cb0c1400348dd800e0b9c24d943d13760bfc4aa94791325236e1c48f9c91ab005447b48d382aa056402148cf807e571a45ec52d0a4e05ba45cc70727c122ce213843e9153093c7c84889a692145403948838162005a43dc1a7289521e625286c090eb108ca5284a12cc121ce08593a71e624a22435c10b02c6372a432c1672735189e22b94910c4e093226cc4d90a2a144c425c043002d14a629488810cea045a410c2d3060d202e33a82db022d20165658aed161a04bc58747738dd21b6c32a41a38ee6068a2ffc5151315145e28b97708027004c2ff48018026550a3ffc0132fa91eb60098d888ceb004c33a479f80265ef23cdc0132f991e1e00997808f07004cbb2476180265e3a3aec0132859149600985248e47004cb84469580265aba345c01328b119a600995ae8c2f004cae745938026535a2c7c01329991396009933289c3004c60844dd802651a2048c01301211346009886a898b004c2c9444780264c02209c01325b91036009926c87ab004c922426f8026490a11cc013248d005e009801682df004c2724129802649e42ab97d480d71a342b34015800e01ac0fc81f702de0a74195812904de08e42f482bb0c0e0f542f4800705ce)))) (q (q (ReplayFast.packedGroup 6 0xabc08380cf125210e4217894b1afa35cc4a2894700e5252e13081b91cde110c6f5475592920b9c4a1829d03da0aac15786eb0dba195c49480450952129c2558b15197232c465f81632dfe11843aa8ca70e8e27e49618a8892931bac14e86dd020e033c32b8929085e07b415782ab02aa12a40a3833716d232e414c8193128a098412e8e24928b35f422192fe92870a7444841ed9262041c06789431b1e07b497f842f1afa0a7436e84a90dd624a432b84430c6e2e7a4a1c931020e033c0f682611bd624a421c8e4307125be20f6c29d0dd624c436e89290cae0a74375815503260a6449881ed00e6250c6c78d6704be09244a28d6e928f05540a384ab020257b46ba83890f965eac998494585fe2da24a1c261127b041c06784391c865be41c3838908e2394a498c1070876033a494ce7f04c2360248fd37f0369244e61384951859041e0838072918b126c24a8ae491330984a8b478d895212ac3c641ed84aa094c6c7410783da0ea4083889182aa051c08047bb8fd6566a3c6c513070907b608384710f1a37e40a7815902aa051c6ff88911b321bac14c86dd0f7607b432b8435247637ec6ea854388861f2ca948d3083db1eec08384710f1a37e40a7815902aa051c6ff854303da494429c8d6b0b4e16f448f47bb820e11c43c68df9029e05640aa81471bfe1b7437583891bee10f42e186570a711e3608386eb02aa224414c86dd0f1a1eec44c88c51bca244c32b48c591221e3408386eb02aa0a640f694cf118a2a6cb4348998f761e3408386eb02aa224414c84710dba129c6d18d750372231432b88992476377c12994cf2d7123162548b889133041c375815505321b7432b8435087a22623c6c78d0f77150c928478d912236a42388e49020e1bac0aa82990dba36040dc88c50cae39fc13084f10f1a38d43dd89278b7a14e2489c389086a10f491d89131ae5247e0838e0b09261b9436e86810d72159c21e882b1bee1f040118389069d231621e923b1189226691d88991aea0e246b94899820e1bac0aa82991226389c44c8dde922712a41c48da11bba38c4138825308863032462ce351bce226627982530f19224628a854324991bce4988d1f071638d22a1c4f7124d041e08386f3123e0d5c1c38891095212ac083937709261bac6a985c7099a381c48988990a864d7c31988c48a87381c2a189289133244c08384a909564ddc48f83570926381c6a984cd087e2e6c37286dd094e103c1f0935f2b2a1ae415c83071132314424b8aea92730ae418349139122124c48f8357087e2e6c41f86e50dba244c49b483f907e389412b8dee926f1b940a7832b110f221c183491f80e6041c48f8515124e4932499cd2b04b63442498c38d07123462493c493099a13e46a9491f80e613dc32793649207145429a48919206224244cc493113255fa481c91f1206041c0c984930696354c2e384cd24a2363c97f8d8109de0e241a687bf105e17ec34889311add247e08386f38de61b9436e888900e613dc327853706ae247a481c9031123249c3e38d81020e064c97f8357086603f46be8d0908860e344484927919635ca481c4930696240c4938d53099a49446c789311736359c12c8d6e9263249c4998073020e064c1a584931aa6133492892ff1b020e246c784ef069a1efc41785c712624d7a499c10703260d2c24989271aa6133492892ff1b020e246c784ef069a1efc41785c700e624a4498c63329de07e46c54929881e4ac2493c34b123f10d4481c10709261bcc37286dd087e222403984f70c9e14dc207935e91e733841e248f18b7a4d32448c4a9094e333c1e3889088e312a425597d0820f01cc083864f08e23792470c495157d11c623880728b770874116447188e207ec2dd4471820e10d41ab8387119611c46af8d8b1ae635f46c084eb069a1ee43e287f98f96130647d8d7488e30ea43fc8471070e364c3dc87eb0f8a16ec0838435079a23740168a971b4e36a46d2844308da0d9c260841c91bb347c6868d1d0f97110c9594471820e10d41ab838709261b9436e8da11c6238d4017850d08860d9c3e587ef1a6237745fd94c708e11fe61ab838711f6389c6d18a9701fa346a2ddc107086a193c27b8357070e232c1ce83a90b76103c3fc88e111ba389c6d18a971a3523866998d41152e341246ec8dd11c2110c7188da7152e3472470ce351b522a5c68f48dd91ba38fc6d08d19256606ecbdf87ce91bb364c3dc87c50a664acc2838d9b1a191fe66af8d8b1aea35cc6978d7d1b024c8c22195808b77041c32784f70b7a4b4c26a85810c1907b6ace8497092a2c82083c1ed0ff201cc2dd84f50926354c26a8106918b5ca47218d41003e211a0f6c1ed06b616ec05180fd11a607ec1e58159029e07a4420c07f002d20fe12d82631bb11fe61ec85ba83db16ec1ec88cb0bee35d47298e27092610fc5cd81ed1bbd17de47d80728b7701cc25484ab0ff216ec4788e528b771fe446286dd0dca124c35c807309e2237447083570b763944219868d1c8e39242e488f30bee20fc42092650fd6209c4818e4508da246ebd280092fb5240e9608e391b85238625484ab11e2389a46ec7f900e612a425588dd0d1a23c472848dd918a13c4b0f87bf105e0d2c3fc80730926220c21f84a909562e6c4788dde910713c412d97168ff323143dd87f911060cf4249843f1aa6) (q (ReplayFast.packedGroup 6 0xd8c03982cd00a90d8e02a80fd0dba1bac4988656859b170ca564159806a4ffa0a3c1952cd5041e954801f29f9037626a84cd0a69033e2318c3080ab250c067805501ba5f9471a40dd820e347c4658d810036051c3b687c1297501560838d1f1196360400d80dd00e61eec71a84f302b202dc02a8da90a2a170c1b185351a9e13d473d975506a5056603984ab2fbd051e06e8d8c820f041c03940cf82b2033a083c7bb028d033e4658d0901ba033c3dd97291a31033e08380cf059a10e468c42cd86960e243aa4159859a056446580dd020e033c21d8439094e363a0f6c10b2c8d056608380cf0872224416680dd00e612a420f84f102b2041c0f6841d0a2a218461282b3043e06c220ec0dd0c6907b606e8891083a07b4620441f820e033c21788cb083e1d3c6b94635ae523682260c20f03fd11ce2668532883f041c067842f1af907b631982cd01ba107c327847300360e8c26081ed10fe211a260c0dd094f5ca47214473859a232c06e8d8f11ae5c643dd8d72883f1b7437589310ca510761668107019e1b74375841f083a10ec329441f859a0374083841f0b8630d456f84718b1220f220fc0dd095630ba20ec0dd0952310461843638b865662166c107019e0e341eb875483db0374b944159803606ec94d4155870e5ca20a7c5c326bd051e1c384710de61d5472440dd829e07c4253815902aa24c408380cf08720b34379847301ba363c6be8d731a1213bc00e83530f721f0c3df87c50fd61cd43fd87cb0d6d037608380cf08721bcc498814701ba390c68c8e31005a110c2e481ed26621fdc92f87c50fd61f2c1b3841f1b42141c004828303620924100820f057a07346e041ed829e051c31983630f9e1cd444281ec86c718cc0a781470f9607b6ac78da081bb041c06784390de624c40a782e7098207b401184f306a61ee43df87c50ff6037473782691a56110c9988793005a1c0c42683670a1618ea06ec4f30046041c06784390de60d4c3df87fb0f721f140a7814701ba347446e9331050618ccac640dd89e6008c1a987bf0ff61f0c39a87b924be053c0a3802d152e014c03980dd2662369c14182492682079415e820103ee371499a8d4881bb053c0a386330bd618d406e958f1b4d03763dc87eb0f8a053c17381ed020e12a42218363083e107406e92c72b4a591c5958229161d11ce0ac8107019e10e416686f306b6129c0aa8931098237bc6b38d011bc624cc6ee889d0b92006c01695d90f721f0c3df87c50fd61cd43fd836706c6107c20e80532662142428580a101b203740b386350fd211cc9a342cd82b2041c0678439094e24c426086e50eaa1e3416689331bba2a5cac2478d9c8634ac54b8dea8eab0e1c03984711a360e3c71342cd89e2041c0678439059a346472785f7803606eca9242cd89e2051c16685f7152e01cc3c695611b4517de68d878d00e50b3601183530f72497c3aa82cd0bee346a166ca971a8601cc16688fb11a50b360a78147095212ac9bb828304924d0415e82cd04024cd46e1475583ee053a372c159020e033c21c84a702aa24c46c78d7d1ae6342497f95d9071e1ee43e287f900e5129e0ac8d811a3e041c06784391c6a129c70f8e49152e0e1c2388072894f041c06784391c6a347c00d84c11bce053c0a384a709561bcca5d87b90f86497c39a88851b5201cc1419561049209349a0800f059a136c1008dc9078a205c72c415981fa051a0a7c9310eaa232c6c780731cfe13046f78159028e041c06784ab0872390c011893d029e34acaf68e53071252ec3dc87c50f9624dc6dc414f8eaa232c6c78073098237bc0a386e5029e06ec41f8db88eab1d5470c814701fa24a249bc0352ac124a63aa8107019e24a421c8e1092531d540398d15071e57643e18735119635bc2608dd9028e1b940a78885107e3672442c01b005606ec02b475580e6232c13187bb1ae613046b381471b0224a43dc87c5110a357c28a828326961d52494c1472bb203f4684488d80420d4a442c8cb04c636040ac87bb1ae612ac3aa95ed1aea0e243e5475584c6232c68481590f7635cc2608d67028e1b940a788852bb21ee43e287551abe20fe14193412b1209223aacd09071e1fe23a7cd092bb21efc3fd87c30e6a1ee43f587c5071e00743fc86b799fe172408392ff128a00b4998841f06c6014c31a80d901ba02840b3948482b3232c0aa8d7d1cde098c70a4155820e10bc067414783da24c470681471be6098c4658d6a828f07b4ac881ed020e033c37584c11baa05540a3829904920af421c8df703ca36f438e81f71a75051e0f681e51b7a24c403985150d6e080411181f703f234ec70595dd0efe1f040c9958302b2055436e8147029e1bac32b8dff26be34f427c8df68d6f05540a3940702011306260825904ae24c43aa8072898308bc3a781ed0d6e13040f88d6a8983041c067843b00e61adc3aa93831b024e0c08380cf085e35f407e8d090f7635ccaec87b90fd6566c26047bb820e10e40674755a706363a35bc25b020e033c21d81ed1c1a39fc117842f111a03f449981f71ab624dc08380cf08761adc74884391c860e3c9918a970f721eec6f5474f926220fc4658d6e83db232c49881ed055e0a8414e81550dba12a437584a70956195c4a482e70eaa24a46728ced18ea2cb414c96ff03261d3c97693b5043e2fe2494c29d03da) (ReplayFast.packedGroup 6 0x2372499c933074d066e15a819a95cb178c5724889832622226a2c01d1c95350e381963a92171504485491d8b1224726a0c701277d34f60b191da9a775554a4845ef8e0217ba345c17f0d1534d686391630a822fda262c22b01461312699c07500f21bd2698c26304b23f9a4fbc9f705ea0becb4f8cc68b6b0f94250843509110f5614b965d07a9004638985b500220d8a697d6b1162934ae6328add055e2c523aed65d0eb9349e1c6916685cb076c17240138026195a68fcb1b258e2dea68ed4fb28a64a9a68dcab917220be45bd4d19822255f2646cadf1093323458f46978dfe1a5c42446f98df217c431d4c15ad8204ca369c6d318293456087946e93ef27dc233969b162927de58c8463163d131626289f6991b2bf4590879115dd031e66f8b1f018e3232634cbeb032a31a2689c07903c116466508bd718b6327c37e85912c550f465bf8b7d16c20f4459f4d1195be308417c8c389a1b208c6514d09ad663416228975c9a0324d407595ed020127164e2836299ff1e0c2554cf98ec22a3a677c70f0d7d339e3b089e90d3e0d8a672c2d1049525b64b6816e99c3402ca8b91a098eb0b443fb4c6585560ac40994c63a5f25c9262bc67106c5312637186be986f3cbc85581bb208530c661881bf037a3eca618cea703723af2617d161201e06fc7854c1f9e1606f484a4c11a01e45840dc9094981b0f9c68981bb1ad93026056960126c52fde27597530ac92e6e8fe8eee96d306fc0dc8ec2969b59a45a64b5d832606c4444c3e711112d36a0984c4965357345944b2d8a2e2762594d2f9298a0df2591c7130b6e192444047ed8fda39ca0efc2e103be1382480c94512012c6e5c8849b157125de0a6897695f7052403f83d4810f008404385fc95cb0b641254aa38a520b7a089c113022219fa54bc6fd274129163829700945f008c7a149bf8c5626fa50ec1b9217116662cc971a8ff32da43fc4a1b800e004c35d4a198c0e5dfa01fc03f01d60e1250bc02d0c35285603d879b0789284e54e8ad494230dcc00b4a0f803a534c0294a0dadee2dea505cb5316f60a7c5b14a038e26194c3768a02941305f407a815b008601e400b4a0796ae2d3459d83d116a92816b798b8694071c4c32997b50dc21e4a500c38106fa5734a6249ff9ce60e04a4847f98ff204cc1588c0893fb1c3c35d49fb871e0e34ae049f98c52507a3c6c16d06264af498e878c93ef156c0b746778cf619dc45e49f58de64b4a320c7010c8127ce27784f32e0e414a3c6c5150f1927be0858c8293db33e424d84951661271e37486db0cad129e18a8363094e271a4f5c67705c9279637089e493d31d8432949e789365b6a4f2c55b0c51278e33e960293c31b842ad48478e2a211a4eec7bb2945276e94893f693b301541c149d5913a06ba4e8c6e105a20a6a4d5c6a51355273e37082d1052d27367cc96f51d39272e44481b493930a2c1b14627a56a189a2a6c54d138f19dc0b749c59c0618ac0b748db91b63e624e1d01f071240b24dfc3710a4126ee067920893670c6428b92f4935b52d491549ab8d5e0d8a4d3c4a507d118a6316862902dd267633a879b091d266e10082c70b4216743ff9636933315541b149978c8e19341b14995a2c2474431b91c4932746941c491ae932343a4876838b1db1263e3b086548aeb15d48d7498d83260f9c37282910a9605ba4c5c70d0d75262637086d70ca9261e5c2846316fd2616ba58b0a93071d8422349818d4e1eea07fc0ff01ee1fa24bfc0ff01ee056a4bed3372a6925ee0ee855a92f319d4244492992522ac2298c4bb0532144429849778dce123a4bac23908b125ce3119654819f033c09949718ffe01ca095c53f025525be03d80770de925b696583c492cf0b3c16a81fe8a531b9412640118022003c29185288e4b007c39241cb8b92072a243c48712c525962db966e92c715541e24961890a174a4afc6930acd257611482ba8d6b150435a495595b6114424d8c2c92a3047c56d494f96ae2d545a68b530fe228e21d3c3a701a65f7a48dc671022d220618a888106c5041e034810690374a942d8956a898f13a429f833f08da172440d84c70fb21fbc48d40cf88ce033a049c58f002e4df4049894d8f360f0403f494b85721c5432b494986c61ae418a830692532cec5aa892916bd251e1e38694928b126c24a8b1a9287044400b493d8cae187c126493788c23092499c4f9074e165c1e38409080602c403049319e0e0e2c8d54929ae065282056c31701d2056a052c0ad014a105247dc70302ce0144b1d48dd884659f246bc423093e5342469c36300aa5722467c4f32c3d232e13c821c913b00f401c815a912317946a348859c46096c6eb487f80f2056a438c66705e65f62426c0a10b12516a423c6230cb520fe41b82748ff32da45a68133054e2d4202ac055119d145e02a851682530154094454b80aa152a3c7c0550f1d0a0602a82808fef0154adc47eb80aa5dba3f4c0552d1d1f3e02a97988f770154bcb479380aa5dca3c6c05524691d5602a93c28e9f0154bd046f580aa4a1a379c0552bad1bae02a931a8cbb015432e46e580aa4ff226ec05509b91b7602a945e8d6f01549ab463580aa21c2255c05525f9111e02a84468953015493c44a780aa4ae220fc05524e9103602a840c883b0154939436380aa1bd20adc05502b501ce3b0865680ab))) (q (ReplayFast.packedGroup 6 0x3d7e6058c3516a6298499f8bb49ebb01a486d4f5ba9e202347acc0691f9d1c9612b8f73218244ec8a2872522813d26823972923e934c6698904d04ae453279ecf3d1e920964bf34f49a292095c8234f3da392445c12d900a9e671b8437486ed13893ca6710923f0d85396672c85649e3306c444486731e313c8626484d309aa093c4fc4f1983260f9c0d881af13aa2224007891a9acb06fc824425184a209746b24f07969e2ac41758b509dcb5bcc5a84edb9e765cdc8fd44918cea124276cd6f31309347e68d8d1e9da71a4c5624ecb8c6e3eaa762ca8b093628a2761c5410a7e436a760ca2303da299231cc7030c7101d602a815b00ea005a75ec26f00853ae631494089d6f508c5bf47cd8f9a159a19ccb5116be2ac419c8b5890ff01d443f48bf870627640078116897722fc25d4ea19f4a3a741c78f9889c745b42718efa9d033bfc1c791709ba7349c77b8e8122d535a66b482571ba53a7eb7b8b8691030b5c72744c58c421312077c7130456028c44087f6816303bc0584e9584c645c2748ca3f2b762932740c38b22e902c605896ca9cff5b34b708a289a2337246884e7b80423a0273ac0211ce315047404e59a52a0d4a071c5bf01c52bee0a88afa9a6b148425348e1803a008c752430989362382071ce5901c6170c111822925f239c469a83092412394a184cd350b86038c1118e71045239641844d358b86462c2e180e304464be44c78e711bc6396411485a7171239d40f181f1272234d443c89f69ceb18148cb916d17ee0d342a087bd104e159c34089f7185e07948694e718e2651c4994874f16b9396607185c30756388e11192f89a1339d48c54a418c06182c0b740e38b8608a4071865914824e44b9285c30cb21c4c32d931d28e21884994874f0456028c207923b0ffe181c7388a0b060e3422520c0e30b86196411485a72316290473a840f16f6181c58d88609c1b52a4615809f1685290671197251cea078c52040e38452088c2e180e3081e0c243fc8e531cb24822071c2290b8608ac2d3840f01c6078c8c58e75148345b48698e0d069a1ef4413929f232d038eb9280a323162e2498e94871cea2e3c5a98b7b14822ae45c5870301c539d68b6838f1df539be5bd8ab91716125c4304529a9ea14a2736c261241927de4fb80ce9cd73f7c12a90229ccb399413082551d45399677582531d6939662038e249cab440c7f8825b22e137ae5af8ab10f4a2d3a693cdeb1a4e3bba498c9312341394e7228b7b16a60ab45c743098ff20c240678b89055e0aacb4e8e44909701fc34a884a9a6b34d48aa4e519f8e415c0dd8ecc9b435b9c6d04e4f8aae19fa712c3811c493776b7c91549bb718a40d4940890fb37746ed45b58ce216d201fc03f07551c5e0b68717066d054e21e887c825305f40944145828a054c08044c58dc2187c2624e4b971e2d8c1518b528287050c9d14c4198822d5a724c51313b1391e4e384f72cdd39166328ca7055e3082071c49705ea038a721c1b91d7d38fe1b186f30b4938f609b82729c773fe4b94916a9c6b10bc1f44e3189b638b61e483bf1ac138ae379816e90bb2174b8648d38e2a0cbc469862313b1389e27c935e9c4b58641be95cd0a360a62711d18b1c4a388c7614e218b463882712c1bd1e5d388e0de90aa9bff462c6ff90429c4302cc10e4e1fac32054497a862d053138661b185170c6111a60078117113902a605484689c2b06f41c6838f2135384eb3293409c23144cafb4e0f84024d02706c4eb232d382e27b85329be752446f94e0785aa045a701c1bb20f5380624a94c310ca203409b87fd274d37fe0df8f2e9bf74ddc1d54c1dab56028460e4df9a3363ffc12d824d221d2da640d843e90bb2da442e4df78b062b426fad731200137ce91f960d2ef137be9fb8deda50648fc22b84590a3a58326f5c38f07123bc26f3c6252ac5378e18481af25f206c4077979c9bc33be43468efc9bbf144c29a485d90ba3ab26eed5512016097c8234ddb9ff24574131918e9bb3534495a97c8993b0bbc17d8c9c9bab19dc16f4da19b42321c1798cc69b93372465482fb161537468fb95172091373e8f895172085372617b82f5164137164f181e52f91370ea7296c918713706b5a901a9b7b5af400b4dbb8ca61f3c45e4db98b1616245674db5850a0b3c0ad4da9ac2a3eaa6d2cda51b4f098c12b912e9b4b408c12c8fde9b47449c8f391e101be43926d0d6e71629279637489e49b3b13249c549bf937e104a2cac5950a41366e8cc8d9984b644326cacb632cfe2e3a4e1c9c32085363e31286529b1b1bb436f8654954330e460b87a515bd263e4c7918a94eb29d451694791541362eb7b8b509b135bdc6104d818b624a9262bd38324a2140432c49998e22315a2a8c551133135fe3518d7293971d3c4e5498fa2da0e248bb457d8afa263a35ec70d0d7935f67fe972922d935e616a9553049535de31694069aeb134c26585349ae71b8436b86529ad735aca974d6f8dd21b8c2f386689ad75f24671447389aa11ca213c42712f122ce24f88b31001359e8d097292015339e3868ce69ac747bcb9490409ac34df421f4d5f8a7e2fda6adc81724b254223c6c1590f19220638988809aaf0e34a9b486b892e21aa6a9c0e9257d1c7e12c871e9a9f13b46c24d498e02526a599c021166533962f18ce491bb058c95746798cf2) (q (ReplayFast.packedGroup 6 0x193c3288527117a10fc45985c70bca1f3c6ea8583056a0de473f969712aa60321bcc2c11d823db40b389132dde27b215acf3d0a8e0ad4087845113ce322215acf6f1efe008425789ed2e6a279c4668b868157001c4cd821d015602bc00b428d82260ad4208828c856b087c15a8367835e4d049bf428d83260f9c08980fd03f2001c11682170afe15cc1ee84050ec20a341d5864f0ca236ec21f428da47e50849bb427d8756089615b923e82270a341128539044e105410f833506260f2c1ee85730b0203f40fc800703ea0acc13e81131ebe167c6ce84d5000e093421f85ad083e151c2018901090a145a13ec1f907ba0894159828d0a72089c20a821f066a0c4c2c080fd000e07d440081b10c8609f41b383790bae17544d99209171252ccba243798c8614e421f96b30bc217744d98f9d13750d9e29c8f5f12025d148e58b9105f62ae2112c3dd0ae615fc146858101fa07e400381e903ea07ec14e87190e620d9c05b8221081203540658539057602b468f83170c5210346ce85a505021b8cb9d8841139a2644b278f9d04490d9e14683cb0ae615fc0fc800703d20d9a089c59f09aa3e7c07a80fb0b5a056c20183790226145a420c5751c3a26ca3b5cd111202472a1b3c36705751cc62c0871907960f742b9857f051a03f40fc800703d207d40fd853905760c5c31483670442102406a80cb015a10346ce85a52e262324ba282811a22047cb9d8dae8b4b13540568889035a044e0898016881b15cc2bf81f9000e200420685a50f9e10fa1b3c629082a08b47108fb50d850a36208828c869f5d14b89895111910a362c0828d073a0f741e58405271a10fc2c08473269a144427a965925ee0e1c07e81f9000e07a40fa81fb0aba0d9c42082bb049a523c19a821f26fa25844258099069e31047b3434f9e7a151c45784af069e1d2441d85ab0ed62ea21a7cda71c1a031400c972b00ae1cc439a873b0f863d6c1a7811f1efd2106239934d0a224bdc2e884f503d207e469d937d2ace354a1b3c58101fa07a40fa81f903f610fc9a6850708e6144427a965925ee0e1c003855d053a523c07a937d10365314465956712ee1a1419a8f8112c2197c425809906ce04cc4ee846303223c440b3884093bb312c5718a631832311c179939e86cf3cf42a38f6b06ce1dac67e8b3528f232623b5c463165658e46794367895e16ac41d8831102a1d243f392ed06ce1dacb6147a789362ab23b5c0c50186012c2fe87c30e7e1daca508b2529e2284a3b5cce918f65e54602436788c629d406280c3008e17f43dc87c506ce56ac5f7977d18d91a4638186fd0e0e33f217ecf8906c50a361ee86910dc60a3419a83130b02277434886e305fa03f41d5828d043e0cd4189838703f2001c0f481f503f6157421f87cf079620041b8937d08d6206c70c8c410a8e369c807901f05860d343dc87c324ca1cfc3b587a68d230a3407e83ab07ba1a4270ccf3d1ecd1a461898335043e26cc37485810d2210fc22a85dd0566386217ec3dd01fa0eac146821f066a0c4c2c082fd0d221b8c4ee4691862626cc37489dc85fb07d407e83ab051a087c97c81f9070e160400381e903f610fc7d585e110020dc49be9567090a2324b8997450636527c17e82b30d210bf67ca82fd20a13eae10f83350626145c4d985dd08aa0acc31849b38a965cec1b1428d87ba160438c828d294608b418c85d50bb63eac3dd428d845a03f41d581e9087e0a3437188cb0bc207e4003851f10010a3611683190b021c6407e83ab03d23ee437485dd08aa38644d9828705160a34a254fb981fa0eac11683190b021c6428b854b06c6085c2bf96510d0923364669003108a404a466c8cd108a42340dd8f00919b233484c4fb785d22bf27dac1a92cae4fda7d7d7131f2a3ebc12c8fe89b4f5be46d38f7e9f5f3c8c8e8825b2235364669b84f1031e36444414f63aa2e361a6d3d6f91b4d368e36d85209acf359c7b197291b453eae11682170d0b1a1415d4cf1986e362a639cc7318f218746784fa18b1616245a14f9f8016067c1c78d229f3b3b6c131964e9f2b5c4c79190509817302cbbe8b529f275c4c5a08b8d16f63e362c59414910b22146b64f6b9efe3dac12c8f4e908b151427788449f1713d46ef4f89911216927a7cee120d606ec7ef4f4980165be46b6423980fe08e2756c39d00852106b948f491d5a3d3c7e984ef00ce35121ffc1bb1da10dbe1b783ff07ee21027c0c6f326993dfe801911304b6469a16cc15b05b2093a795c2c309e247ea4dfc6e3137d3c8e12b826322a136be2ba89cd2c9e3b6c4c88d371b5e5eda76bce2104592cde465822c936f46e488d91a5136e403a57ccf2b1dce3c2476b80df1e452b5e89490e723d2037c8f146918d22047c59b8ad7158a28d459c977d15f13dce806972923453ca6794822c9ecb3d94b7d4f71af4e4a0c15d4d3181d6116c36c8d309edb470c784900d2a26468a26fc3cb09bd2b96a9c8ae49ed7408c78b81bb21493c46788909d0376406a698c6e10dd227122a3cd310a8d2b960d889d515ca22227b3cb5b14722cec2c598049d473ad412c8ea29ecb4f1c2d54f63a0763f4c81a80df1fc92236161888c9ec3401ca958fc89e7f08b479484149a7b308456f8d3d18711e9e7a595091e7d1dae010811f1eb50bf6b9491f723f646947cc97b70d22047c3b587a705f9) (ReplayFast.packedGroup 6 0x3d6a11ccd651e69043e05185810af2043c459835702da0cdc36b823911e211cc9c6937307ba10fc9be943f002e01743914239814607a40fd85810afe22cc087816d043e15cc2bc81f504725b946ce89f91aa2528c2ec8d9d03621dacb7285e906ae15741c380a30876101401f805d079626744b8828d182225dc1578f8523222c0c4f6811f165e184c2f0428d9d2a26dc14682ef16f125c60998d6712e2374211cc10f02da0cdc2bf857303ea028c11c8f91169e4ad4b2892a51d7206b468a4b4f86ae0f7421f42398146043c0b683370dae0d5c459858103ea07ec0f4813307ba0f2c21f86950472040402e8017287e37446e7897188c634f2459c10f0afe15cc05187150a1f1d8432d852712e1043e0fa81e90146043c287857f0ae615e42c08387271a5b946ce876b06ae27e448f80930ff222ca287c1e903ea15e4087822d0afe15cc0518279169e23c497b850f04392d3e1ab838707ba10fc5a796511bb64ad25a7cf9113f21fe46be48b3982236ba087c8b30af208b42bf85730b0207d40f48387014610d421d83570c0222f427288cb26522d3c91d82df0796024c0878113116b403488c825322bd22ce0f481f50b0215e42b9857f045a028c3b089c714ee196429386570dee0f742ae83571aa222cc21f956b080a232c7c8935105be4ecc0498ec11eda244c46289ed116a310a6d5cdab1eb2097c12e904c969f1894a0f874f034e345412742ed969e2d7c1768b509d2b46946bcd6f9201d35a612991548d5b097474a457d8ae21ab42be480b82fa202a6a8cf332cad09461288d6898eb01e46bc49998dae31d23f7c707259d121e189899888430c046a8400580f6121a001c01b003200747a3843d1eae10cc7a685c900060f1c7a584391ea211b421087ef000200141ec8f55098e12fc3ed83b69ecf05fc00b4909814608ac484483f8b1220fa504c0fd1411246e339891a8023053400841df83be0b8a4c6c17f1319202e03c880a861f0c3ca4147ad800e1eb263ac6e318e9286e3868a1a9ec316142c387629ebf09848aa4425892e2e9211cc23908493d761268f90847305240a882389eb70d5c0214f59a01a09848e64f338db23cca7a4c16714bd318e63183aa9e570e742014ee184c6466275ec1d5049d386698e8e0d8222017400b4ddd82ce59126d7cddd1fdd36ae91b915e8a9b15341714da79f2212f40498995026528d613c822c807f00fc0804a27adc6289c53e82eb146916962d281329ab344548dd825b200d2fbe2c58bee9a7b23146254d3b834e232a697cac308c62af201cd23f0d8600e268ad23d002d210642082ba99e70b3c1834cf1862e36aa4c9c993238933a66a384d51ab10b0e79582c3203d327692f8771102e43840d0905a96070bc417d8495160531b614382d106c52ca61838315165130ee01092a10f861cfc3b780892a6a0f3c7ac432d865a1c6260bd79b224e0e2c8994c0d9e4a0e3c8f24b3988d24b62594c15b10420d8a592ce7316512c1e1c0857495b70b5c3fb4a759e2e096c770479f8f3e523a102c64d0409284e01d80b493bb118c62349c58d3e1a9c3f549bb9d7a005a4dbd6d3158526ceb8a8b9092ef327459c82f1160d25560b184b892a32eb424d8ac292333fa4807825920a123464df89c4919b069c15d4379ae720de2448cc1718420bac56f488da7ee4a0ca90485385d22ad2420c6290d0910969ac8425100106ae0d5822c85b30c5c1be8b290f2657341bf84d500760b623b5d32129451cc61c7838d22411c96142828705b2174c0ad46d3897a005a34bd4e10d2e5b1c590469785f60bbc647464d86260c54049428d85f60a322f0c70110a618ea2d2d69b1a5d167e131840d9e7606ec85c432599be0bec58f4205981a3d22089c9b7237d043e80797292349024e15a8adb08a23452021c11303f210ac04983870226160407e81f9000e07a40fa81fb0b3e0884065810f040a193c3248f8b01ba0f74021843e840b044c04983870b3e10241e583dd03f607e40fa81e901fa1604110810f0aba0a741028ea12d660c94ab3840d247610d4bd385a519e21c9482145a588c21694ba2886116fd169608f89ed095e36e4b9a8b0e881b35cc1a7c43f256a0b7a192c34f1a09081615b8112821f0e1c08784f51205043e97c80b7053a15d44e689912c9e34dc20684d50c420f2c20495350e6e1cfc92f87c3119e482415b824d291e11840878c3b188e229c612410f821e095c48c91228127044c0fc842b012502ae4688f6104b642fca95911480734be40d797410072100a049c0ab022603f40fc800703d2081432784f50c923e2c06e890307ba167c21f80cb0087523c07a80430125081605583dd0796167c204822103f2001c089857f0ae61d842c080fd03d207d40fd855d053a34447c9819307ce4be405b855d0b4a17a432682fd0cbe0a7415b948f1a221dac69e956705820c94654820516150c960b4869718d6323c1928cd28b4b0a746b9843f11220b7c6e185a518422ed47c68c348b4b3dbc7bf80211ede3dfc44687c30e7e0224a9a8f5c8b3f0f2c0fc800703d210541168f291c421b0c0d493f72c962002242cd112e25103615b81b086f312dc43095ee8157104405542b588a21b4c56d40ab822607e421580aa851b0bc455a40ab851a044c319858101fa07e400381e903ea07ec2ae829d07ba08b42b983190156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362216cc07900fa10740a9953a84374fdc1ad822b0006010c09681e5029a072c15b8221053a10241be83d109aa09346b583e902a6124c16088851f5e0de20e5c759151d053609681e502fa05ac00180cb044208ac02180f505760c5c0568079002e05340539587051606b40e58719000608ac2048d6b0436054c1b185051015072e00184091ad6269a0a6c2bb02d60884115800300864fdc0a6871908120b620a6c16b057602b40018409134e2c9416a952e825b000c065822b008603d40b581ff05fa04b420e86ed0dbe1bc44a3412d8456000c02181ff05fa0adcb46814d0396005411080f5053a02dc20483ef060e208415e8dc50222005c01280a703625d0426984d5132e58bc6b084930c36041c4428605141212f4871897c820f3a8409795f7025a041c606461b8c0a48249158d891f4a37041a8871d1da90fbe4398a8e85fb032c0b582bb015a000c0e5801505760c5c115804303fe181411080f5016e1024476832d060e208415e83ef0222005c01280a705160bf429e94f30c36033c097897d14130d44483497da03e34dc6d4897d21d1186e05b9209245647c430d8f2e91db0aec18184a5134e5d1c03d843f022e2fec47641cb8456000c02181ff01ea05ac06581cb083a02b437686df0de20aec4a3ca8f1651072e1158003008607fc4a382b72d1a05349fb829d016e10249e696ab06fa132426984d50a0e33e41838821057a37144cb937d2c5e072c737818d2e7a282446441cb8c0a3a840e5818d2e7a28262a08a078e3a25f400f901e839730ec4f58fcb2032405c0e5902293d73c7487443d1986e0f424a3c22b0006010c0ff8221057610249fb8b2506fa1354b004905a7ee087471096aa91fb15d447e43d187a2283247ed1cf234a3c2c50b91ae802b005411d88fd120a118490448f387d254c4065815a91db182c1df879b148206b442048698d1e484a331c07b090623ca048cda52321000e069886902d6000c08080e70cc60242434c35710d11d4ea68875290d305ac1108003087a0f5c20483c707b210cc02d9343263a05140a192e309160dfc11380e913aa1f1c4348017128e5af40f2940b10f2244404989eb10b921a60bf801511fa23b411d812f90d204ba4f5c9eb0e7250f4b5c84611a7927ae6d5890113d62fdc230829f18e2125c57849eb9dda0e348ab497185c23e440498aa10e72118469e943c926f0ae46b9977f060d229e82784e920a120164028eaa90d3241c1c688a680070d5c001472f90c230a225ed04f2466096c8a743ef862a05fc167858f083d000e00180d101960f643e38433087203f421e816b0456089c11081ff1ee21cbc1f784bd0d820a7466b8869110b218439c4869a28a3cb491392291f46470c82085cb003221a2397d4f50e5e24dc20e43ef8f8e000c1ec80d103fe0884219843907de12f66e2952f091612242ab8d1287df000c3e3843d0872151c79e8433044e3dc41ec80d103fe088436080cb01fa03d414e816b045624041ac840907de240c29a97d109b2282425e888487df246479183ee926f01e4703472fa50a1cba001c433087210f40014907ac523cea453d02d242a096c89b48059dc6096c78f412fa08648b412d9146800705ac1ec80cb03ca0cac7b880d10f8e03f41158003056e02b429c812f019e229c18394d1059e52cc40248a7819e2e2429c87c7114e2014ac39744914f333c338872f878e1222097c0b71f4a410c87b922d2456489400f84ed0d1a5152001c16b07b2032c110832b1ee20b9c06887c701fa0a7411580b7057604bc0018307062a534420e968d10421cbc4538cd71f4e0f1c824922f020e4872453c3ef12022012397c4f92cde12aa1f7c22b08120b0423083ef100a2fdc257872e900b4124918825b2295000e19582bb02d60f64065822105ce03443e380fd053a08ac181935d2efe0924ad386e70ce213e429a841d022e144c031840900061ce40b488a7100a30d2453c169120e11843974739926e3082001c22b016e000c39c9759095e2614402c8a717ca173a39cc4ad08c212bc1f7872f161e07b465a472f914e2fbc2e743ef965607b4675400392e23dd400180890e721cbc402838d07dd201689a902b04b64842097c32b057618cc17380d101960f643e3829d033e1074b468805060e53440978f2d228a48a47d1904100320f4a097c22b12021024097480584565dfc3388409025e3b645038d88825f5bdc4f588050e0e07b46568bdd18ba04bc65a4a07a28a48a412d904093d732bc5ef8c5f025e32da1e8d6f707a124465038b52920f118462348f7a56a37144f5937c916331d40ad4199802a22c447b8907033224426d2d049037242c26d1cf0b071a46ba25ec4bd0125335e4808d3d122627b42309790999f335c2338463199d35f624b8ba299db5ab459a4cd799ae3a0c24b96a299af335c2308cec9acb5aec58a4ccf9632125c6674d33a87a2d4268ad2b7050e5f225fbc9e72d4d2de67618bf6969f46948fd912b21d21c7c8fc4627a922189a597c24d1e792c0e6d28f7e80db01b405a49b7892e313203fd31d028601fa4ced17104b6440a1eec3dd026525c67578f3704b63b9a087c1f9021d23c624f943e916b1c5496b48b3a80e3c84a76476b8c9e4e32326c8b51ee5036e13880da8bc31b646d145d9862e19343fc8df087bb118c531428d9a66005a087c10f0af2) (ReplayFast.packedGroup 6 0x4ffc97c913922920e342c7806900ce44fc86281e5081235aa2c7c00f016e35142c7912e926708041078932965714543bd8fed0b7a13d429a8b2b037e44441d1804296570e1c3bd8fed2df20e8c8974b2586a602343de4af18a264932499d5dd21891dee9c191508e775ecc499408d80ce1dec39d88271b6602341798d8495433cec8fd838f24592a3e54782fb05f22d42547cab105ee2ada50bc66705e6500a508c3f707552836337942e94175bdc5b64a098006043a363ca110d8d16ee0f385ba912b1b6444a4929800e24a2354c1e3166d1a8635486a10f7638aa503c9050d85281627c890293f7262435c49f7803e5444af349f3a9e2514c6c249eba1323ecc12d906893bb16242c58bf293933ff431b905093034f9c64747258e4a09322d9c4cd1a8d15b638784f70d3e15b42d989811c55262e069827e8013172400480012fc24a824bed2b529a209224b8cdc3258e5ee245ac16d1169253623188328b1f163c11580d309b213e41d18534928f1c1cb1949378aa238fa494c7871315074e2a081d2920f008474793b687735bb41dc40138e1a201c2b7801291fb45ac47bc8771ff123ce36d8c4891db23b424d84971742108c5d348ed957a2b142118308816b00c405a437586ea117245fc38f07123c6a448c28b036115e62df804286f715e41bd48819d6e2d823bec77d1d6121ce90a838d1e75208697c8b24901750acbb18a9c900b096c83547ed8da2581a3c7c90110c11df61c6902c8eb3188cad345dd8dca22041b1445588aa146c2ee86308d971b6c37186ba8d635be453a46418d9618ea30dc2931aee507a300c50513d1174e27693eb2c9916d61c78eb08afb39cca6283848a9b22440ccc19905ea3eda00ad5f713f60052212c42515851406357832c897b4d8432043d1837e3c4a1dac6b10af90dee1ec804286f301a4bd242fd93e64082020c17b0082005a16cc00d0fbe0ed2140c0070a9908ee15e8bfa847308e48c8421b842e2722102c2b326c6502436c85df18120cda0edc77d23f613a48fc4199ad7e2c2a0bfc2d5049105ae36f946a8007034400141479d46095c1318eea80eb181c43c405b93ba04ca00ad79b2bee29d4402825b07124832001c015000e163c0698075002a001c0b58101000607a41e5869480071044001403fa70600fc928400380ea4c740b580ad002a001c02d801725c6000c0a3939103fe01f40a94147844e001c43c81472706494432c84c9099a1fe41c1824d131e1b4c6e19160828f089c11581ff028e076c124809319c205fc53b81c9028a25c20bfc5391b4d051e0ff81db281500fe264803e828b127c1e083e8802b034c0fc801480f32adc0f68b80802b01d40b5822100f20b9c001822b081207c402d81450202050c97180e903ca089c4ea841106fe005400b8695129a0eb41e4817f020e0c1c47b843f0bd2180491d8d190cbe06641028901287a2f5c62d8147193d081642e95f71a4e38540dc979b1d7e072e1299516833324440cc81cb1416347a0e5d5f71a4e118443b825317420c248944199ae722814b7989e7291905fe29c87f92e4a263c737417984e632320a6c1b92141041e43994ce80f3034c98e807581a6089c03a81790b1e05acade841d0442494428084cd0996078c0f881f52706000c11580791ee210bc3608107056e35cc12682df025b5d1c1f4410785761c643f694910c5e561cb9d828080f301d49288501099a13240f181f103ea4e0c03c82b7039635cc12682df0126000c05b841108120df447e40cbaae2474203cc07524a2140426481f103ea4e0c2088003081221e41be807913ee48246884079816e23f203ac00301ea05ac1158075008608847b88435085e108c03c8107057624d43118651019607fc0b5812d11e5032e0b58221029a08ac065839d165235d4b9d414d8d721b9c211800302d6032c096925c820f0c5c0a64079800601d47b88423086a105c0b582210456010c07a9663053a33c4282814d05765e2449a86230e1a06643c7810703fe01e408b801703ba0dec0b7410784560a7400180751ee2105c211816b01ea010c110843519e2053415d97890e1a066449a9663049a4be4b1b8d730a0a181421780b703ca24dc68c82bd002e02c41bd837302de14f42ad83ad020e2324b9e8a070319041e7378107125105363f680f10c5e05fc4b3878e825b08ac208840907d235d4b1741079d42041c096838f120d04b64f5901e820f370443b9042814f096c6c840879156262a03ac41102d608841158003008603d404385391aea037431982b70c9e09349a0812d02fa07942c78075014e005c03c841d0016067c68b8879020e0e3c102407582fa3574b9d800f03c20c5403a82db095504b61108087045614e415b934101ba093432786510c92000c02180f503fe04b4053814d060e37146b083c9019608ec6de414d8456000c02180870a72194432780dd07ca12946b0412d845614e43198d7502d6088400180b71aba5f44289973b019600941fb8e5d165216d42738303117e002c0cf8d17020e0e3c1a841079a1e34a41e98d06810f086c1158003008604b40f2814d03960adc0be816b0196088407a829d016e102416c8017014e064c0d8974107ce134c26a8621083a22c40f0810305b635ac4cb85d307d21bdc24982fd020e34444428d591ede2c0c0348273010d0bf614e9209165e)) (q (ReplayFast.packedGroup 6 0x1b4c14285c10dbe1b9c23985d1049e0b5c16a836302b61004ba746e7801616dc56d86ea8b83000c2e0833508e63af411646d38da60cd415d40ef801616dc07746df8016075410987f68da7093429485b708e517e600589f50d461daa2bcc7ed14a91026b9385f887e3188ca5243e79432181c338866d1ac10cfe1dd84028633002c36c86e10dd20b8c3fb43178b66494218ac931062a0e341c48f00862b46741c78f028627170c2b5427189f21022128c01f09da27ca121c5b92e7509064e4904283fb0ea475641cb9a0609320c3c0070da5002e0c3824103fa072c18c800b0dce0c5437886df062e1bb4189843d2a3e04cca0581f9129109060e5825083fb1f1c00541cb839610f400541cb863254ea0c3c439001501c619f806903f9002e18c8071030e348c0f88d87001653d407e8de9039638120c3c07103e2002c18c83e71b0e06ec43b407180e207a418c81870af238120c3c24306320a741f89549001638746c3802303161d943c594f504ba373414e83e71bd2061c13882bf09860902128c3191b2d090e0fa80718632002c6bb82431c3a3a24691807103e6078c7338d551b9a38bc6f4407180163a241f380711ae2361a121cd77272235dc18c800b01fa0c545fd82431be235b40e58dd684870c545fd80fd04a23d8a038c071048535de18c8d7700e235526bbcd7703c60c64744953b062a0c6418b940b2ab6361c7468e1d0d1e4fba6bbc319062e0c4c6bb953b1b1a1fe47044d779b9a556c7468e1d255a209492f8db72a7935c60dd8d5d89e6008c0c58d598eda1f049914d578a82316a18cc313063234f62e180d09a5314547094d278de6196a690c7110666083c78c4d1986ae105268bc2bf21f9344e262865292e324044b84d0f87d2101c6714d079cc608b267cc3e9080a338a678c691096d33ae0698ce7870e09fc4c9486d857e1ad21cdc03707364a3a144c28913a9021e30380868f2f4bb43cb886c84d709b4135829d28e91906362864099c308d4690454ba6ba569a1a0c16f0826152c35f429586820a52095c4ed02552cae2a98b2a801313bc0044cd789d64a9a503c0b3140d08160b68204884f13542134a8d8dd22a32030c0d300c122d615c88b48c570c046b843758c560dd2172c11105c926663738998991b05a40018ddc91a70c4c4694c75878e38c249dc93b2681316e2758e5895470c545514427899a109a3f5c0071ba911de332849508ed15ee6ca8b52802715ec3f586f30025314e618973e951f2a3c5c38b5f05ea2b12624ce25292130ee304852d0cb13036381870b194d05360a6901e98134ca4a38855a93ef13ec48145d3aa5649ec549412b80d25934095853f13ee12642e94bef846a0032214c42910491cee069873a952f0f243614a0d84a6010a4f0c665092a2a5a482d3f71c425dac48245d99ade100a14ac1772a8d0a4e9bb829481db03b414942ed8b3a28320cfc7130cad05ae4f2941e82af278422d40d1800608b2038c0d118a6170c36f86e703f601c40fb86bb062607cc18a83170dda194c67887f907e2502c1768df080e307cc0b5815707ce020421e80712a923e7c2fb8d2282d7000c07e816a82af000c18c831302ae193c0cf822d087a038a0cfc1570c9e05aa0abc157033e05ae0fb816a82af067c21e8156833f0c5c91d83e703261bb4189868482af0f9c0c986f102ae0c4c07185ba82d707ec1898319045a1bb40cf8e412f0e10ec0b585d8833f000c62986ed000e4e4400b805d006e523c0cf86ed0b860fc4ab18b8897b700845ed49c589fa15b44e24be580065f0a59bc00301461374391493da47624f2595c2132e9d2bee77f825b1db90ffe1ff905a8e4b1b943924a93803e54d2448d47119cd222637086d911122242546c6d9050e14a2502c70308ce014472f49cba65251c44e549339526118c546477b95f6279414c477181c614e2204c513073214d20d0c0d3074209fa044c5bd1f15010e04490790ef63fb402181b90376444407e8eea80871dec7f684090eda1f0402188cf225d010e02183db1ef1010e02191530ef63fb427684090ed2209c3b29265078e0f5c89f914d00d249c44fb84992f49010e1ec912f0b7e068402191108343022483c877b1fda45440d08eeb004610243b6873322920e3c72d41a18b7e10243b28771011241e41d480d301fa52b47c591390342080445a822c88131dec7f684091ef259348a983cf07b244ba204c77b1fda0f6c1e7912e85e300d42a740898ef63fb420491510a2a088c110858f22a613b44998eeb00360bc40448a05225e367c8a4408985e2454428a8409044608842c7915312663bac0448f790ef63fb4276838710720f6c89742f1a2a2145420482230442163c8a989331dd602247bc81f7223e1dec7f6801b041e43142a084ed04021ee43e187bd24be1dbc41381cf031e0bc46a749338812454411193b307524d4429c458f821e5c3a044c08922a11026204915080c30e9403044098ef63fb42048f790a2a06c49a885c31c4e14e4897838703ee5ca47c88003056608b2204c1591dd602263bd8fed00362cac8a9808925f2102489c9111037e59343b687331aae4522044c77b1fda2cac8a9801b041e24cc862877f24be019c39e87c10eca0224b2685c300a2364c897856b87462812204c40929fe145415981b0881315ac3bd8fed1656454c276817b0442) (q (ReplayFast.packedGroup 6 0x12fc28585090e42159492786fb106249a4a7386871b6614448ae43b7a2fa145439483eb2cd65774868855900fa4d4c671820f2cea0782086d2650676006429f806929f6335caf18d832a0e0edc38d80bb0b12493c17d810d093251fc41d48fd91fa2c9672f8f830032462c02281e303e2025c21890d122ba45ac2758b248a2307948684431812e1ca42e183a30a7214d41eb83d90a2246248c6843d231e29dc32b868d2efe1c54b7b8ca8812f462c72e809708623e0c1c383d7078e0f648c4917d231a170c21e918f09d21a3420a83eb1a7139761c38ef722d6038c72e4431870e3bdc1ed916b1cba462c0088770812f10c404b8f82886302dc77b801907b20f5c1e3918d231245f4a7d853f0e6e1cfc932882d1a16219c8c18431231d397e0fa918c9cbb1ca41c591751bbe462a72cc43d10f91b4e369841495f72bec752458f8a2a39e22b5cf43041e3f1c10085150442088c2c78fff2bba1dfc3e093230ad63fc2724c3c7075538fe07593089c63297c6148bcd176538be98b86ea9c571c341f24e1d8e0a1bfc67e4e1595ba2b1c5738165077127564ea824e9c270d8c168878a9c134be4ba24e0783ee1b02506c6910971145e1308a0c88d31bac28b83aa836b11a40da4e0583e2034c27d85ff2cde52b421586a89be31f044674de9842e5c6a6eecdaf1b39369628986eb067e4c5a2a8c6450aa236926edc021003a008c7494293a5220e1428d82929a03118cbc1484782da03ac15c92eb1a02211a6a8c42f2f4d1e7e00180a31aa2144c3cf4dd183ca3882286c39d0a71069628681a485972034409879d0e8e51241654a97952e10526e6cbad16d60a8c5af4d1f878e100a689c00301464b8c01b8e41002d228eb1082748deb10fc37a8d608023170c0088625056e558a008c1f303ce170c1e683db03f61c4c00885051a25004611481f703ce16e42e1840f079a0f6c00881fb0c0e347c11588a30e26028c2948dcd1326024c93787fe9b9b169c6888b79a39e2de48d24d1f8e26170c30383db03e6088c11481f7081e0f341ef801105e2347c45f8d11239603ec5728113886a044a68fc1fb0e26347c11186549a3f1824ab181e70989195632a89890c4a2d7240bd1e1102e4392008cd1f07b6101c20783811ba2181c00885c103e630dc11481f7151e4712008c40f080e0f6c00880e32bda3752008c40f0b82004468fc40f080e3732008c011081e101c1ed8dd10c0e08a414e838103e6344468f81f72e250046207840707020f341ef83db03f608ac0088dd10c0e375415c827f1b824e4430281e703ee5acc0498a8f1cfe0af4c03818d00a21ad47924dd78b720d8a6ead5632c4e038a6e8c64f2bda038a008c40f080e280c29195ed2abe5f44b4580e30c46004420f4dcd8b86280a6e0d1f9071e3ce22dac5b5203d305e01884028e635e6c3988c16867b0cec19e91d6954f539c99748d591aa126c24b8aa68baf0fec05a45d58bae175437346f1873209c406b871314ee09ec20386f09b7b04cc2318ae29b773c1c4298ab705de2db2429c2f510a536de94a8d4e9b6b5a7c65c49978bb60c0c12746a789ee1bac29a469fa4925e0a272c201058e13922b6c69f0d4e15b44cb4daf8d561a8c1b143d59ece0f523c9c79303691af64c486bc9b5346547fd825b2215369e33c8f329b4b13dc379816e92e7144c4b997d09b3f028c00b46b38d661a7c2544d978006105229bc6eb0a6d365693d950695e313dc57848a584c222926c8c037073e4a3a6c6c0211b1313ac1a94d87843e55623b5c7e10ffa0fd436684788bf31dac35585f89aef561c10b84aa91071a344414d719dde5be47524d6dabf2408a6aac9152ce256aa698c16529b522fe90488bf23b20e34789419f81ba187c0cf496f92de005a4e2c5f123311ace35980071389349e1be8bfb2989348ea2b8521068134567fa8ff708da3fea59bc4ed166d33fe412925f18db577486942c982120b2259cc3870a712cde2749000965b33ec2b34adb85123e120a6c14d22d927d682781b9216d0a267a981b91ed1002e005828893e7002c69340138016004a1a0c00b068125fe005897e93b3002c59b4891801622424e2c00b138903fe00580fe92df002c4b7487f801621fa350c00b0d4115b6005856c9397002c4e54937801624da392c00b0e4927560058db48437002c10d49ab801631b2146c00b0519265e0058f809307002c59c4949801634c2468c00b11a124c60058e4888d3002c2344129801604a22a8c00b0aa122c60058dba913b002c67f486980162cb23fbc00b13551fb600589d88fd3002c4cb47cf801627523ddc00b13051e4e005889c80ab002c02a45178016145a3c5c00b0fed1d5600587e88deb002c3e746f380161eea378c00b0f251bbe00587548ddb002c37a46eb80161bca373c00b0dd51b9600586e489bb002c26e46b780161ada255c00b0955111e00584468953002c254441f8016107a20ec00b08390d8e005836282b7002c0ad46df821e07fa369c3bb0d851776a5284232e91170601b854e8803126c0b194a125d2049a16ac00b10fe0782077cedb10d215d206ac2d5151a03bc32886df08020ccc06a822c8803002c0f282d50b822a340778b2b0ca21b7c20085dd01ea22c22e0c00b0ca212ac3fb86730b81177614282832c3a1bba2e0c00b151a14a43fb8d150bb90b560058a8d01f6) (ReplayFast.packedGroup 6 0x2ea2212c2eb043e1c5a175c807170a0bac18187312ba610943914731900e1cc406848078006292c17586730e622ea410f8b4926264e5424996d68e534eec61542eb96ee2b0c398894705d62e1463b81330ce20bbc0f68ba485d72b0c17587290006292a394c731270a5bcc9ea8493084a1ec43388807077610143948488900f2ea441f8b968e632b0c486822b0e1e292c2bb8229170a1c2c3988b7705d612945a693d50e461ecc21288150ce24f4c1b18da7297e103c5c447318aee19cc18184a519dd1ca62118b888e4750f456182f502651c5e5618b85175a254407046e7813a01c235ec1931ba11a9e1118de28d0f0bfc086466991b63e922ffd313272916f6a4b93628b3707fc36f936c8aaf122c2448149293909164ed82448aa7154c2ab84aa802b0054398825b2419165e12a8f408b2b1b844e7878b052d148e52f8c29184e3804616445785ce024c16dc1d503fd06ae2e180d303561054328864b0db2037407c8523067a115a0d5c5c301ba034c20a81ab01fa034c05189c70cae09ec2d6962708ae100a0d5c5c301a610546ba8e410146182435387ff0c0e59bc2d68da5002e1bb416982db085606aa2b2c1dd05bd156608a97ca8a4703f49478db11c8e1262288c6210a4616521ccc39912e5142e6ed8d371d5200647a34457878e0f241dd8d6088631c344038362884f028c2188414812f025c6d443a78cce500405f43838212524a0e9ce17271d00de07e81d3074e00dc1aec43d0cb100de1d287c707b210e421e86c103a60e9c4ca8433000e4a3c0078037006a25d46088b97175a2e7c5c7835d236646c434691ac83a70e941c183c703a50e0e1ec800706b219a4b5483f907ae109c2cd83fd0db61ba421e84330b2e27a422b91cb29664712086c717000610540b683370db60e0c080810d03a71264947410d82da0e0c08087170006105400383bd002e00d40e983c7085614e41fb898f13260cdc36c948f07760f2418f810d29662e240489391019e097c91843838e2e000c20a800704de0ef407380eb02a21c5c001841502da0cdc36d840307061354285842b000e1a540f4810d01d603a40a980cf03c63d72285c717000610540b683370db6001c1e6850b012a09ba285c16d0202153c24cc037182d117600b834f882a0ef4201410d82da0434080821f257a4c743e7833708561c5c29c831f0006001c391923d082a0ef404a86950392078c0f4972502a6502c6f5410d82da0cdc36c842b0e2e14e410f80010db61b5c18f8003000e390422e84dd021a09fc0a594ed09325d5c0f193910296000c20a840307920eec1e3834f022d126620a8499097f0f3420144998a72105426f8403079248947d2811f1da648aa22ec42b0e2e14e40e9816d066e1b6c0018415000e339c13f84318b5a347a0e9c717085610c40e985392389074e218816d066e1b6438b842b0a720cf45c481d3257a30bc10f93911b0e265460f8c6920f5074e0e9843188560c7c1db816d066e1b6438b831f08ba000c19e843088bb30e456f8c3529424c4c10f8bb4886310c42f882fb14562c6458e84632ef510c65c882af11ca00021dbc32502650cf60758d1308b9074e0b683370e2e10ac29c8003000e390426e81030dee0c7c19e8995272210f421d81d323950cf666f8b1f0627126c139410596a62dec5b1810516dd0afe2d9935e849700a409e4155830230c40df829d185e0c4c28a8007067a13dc0aa82531dbe176c5fd923b0522092c0b7867b0dce0afa0aac5c31e0213dc0aa8902867b06fc0c08c31053a30bc1898f0f04c2545c78042bf8a2a13dc00385db02de382c254867b17f5092e28a84f7000e176c0b7829d0dd213942a9893b263a4cf211ec1811862380c77641ef8712566c9d58d9283a7000c94780350a7230446738b1a821b4af471b9408819b03a41264097853a145c7d440899a2e4742017c6070d79006e01a80608003000404491888003006c01781f722ba079c86881fb231a025c7fc86931a9e2094414925f105e033400081d3057a0afc8848bfb231e5f042199182819b025c7fc802f03ce43440fd918d1a9e20b43b7801b09da07dc72c818e811310e400dc02f03ce43440fd918d0a8207dc8ae809722d602241db801b1dee00bc0668729070e09fc178854f131e00c42e185392cde0d142dd402fa31600bc0f2915d02fa025c7fc801b1dee1ca406983a90b861cec2ff80dd1aea3ae429c916b085608b40ea824b03de4422017c0971ff23e0c00f817100363bdc39490d101a6028c8c583a90b861cec2ff853501ba35d475c85392ec245ac841850722ea0cf4279802f021a463411e87b9119d08f62a0806724be1d8c38d8db3047a0af41259108821b0f2c45a8f3e812f025c00d8ef723160ea470240978b86462a044c02100463e0c0f98ff88037462c022843100361ca48c5916b011207cc02285c31206217447b401b811207cc1c38097231a079c0fb90d10a8204348b5915d1ff2006c1dbce3b248221f4349843b231104368c580450861025e0fd8089812e28248c580970b7a1ca44818045164a21747fc83d922d60f3c3b687c1011245d41c58d92812f462c0228431231a2c947fc804522d623f442e81bb012e38ec7c18019008a025c6c487bd104e1f0c39f87b90f8a497c8c58b251ff213b40b887291bfa170c481839d22ea00b408683b706ca)))) (q (q (ReplayFast.packedGroup 6 0x3fac06f903c852f5ca414b83ff1e9e037c8f542979e4e06ec854423b89ee22ea11bc0a10443162496f93f8822304441778a3315aa2f3459a411197aa32645e68a7a814f2ccc7664097887610f477782211d2e008477c80971dfa28241e581111de617f40fc87c31dda1cfc11b4097800210f477782211d2e008427b855d06aa0fa43dc85c3014e497c3e28387073a10442028ef1014608ec9af80971d7508ee293864b0aa215c496d8e291d99088677783e107be0f3477e8ef91de613ac0fb81e71dda3b34349886d0d6a08ec76e417b83ce3b32088caf11ba5029e27b83c7014e374c28980e30a69029e2e180a707963bf2053ceef1b1a1ee43e284f712063aec29a851300023bc404bc7cb086a3bd201ec03d012e0c1469e4097807a025c18284cd099605ec05388bd057603ec08840a7812e029c11182b70a71029e01e8097060a13e427a82bb247e192449a82170fee0f9a04bc03d060a088429580d107da133401e824f044214ac1c384490d0207dc04b84f909f615acb94910322e206ac0534097894a13e41f684cd007a093c27d84491caa07dc175802103ca08841c3858f09ea139c340935d012e0a5c1a98df90f7e490441785410ad6435c44190bc8443170c29c870d09ea08849ae8656844300f429c87830e1a1a943d682210b351eb691f95fd0e9d166e29c8a970f05112601e830507da11246f2870d02f612945ba444989ea1334265817b117a1fe41278449283d0f8e3a88ab6807b13d444a86cb07da13ec26684cb007a166c9ff800f0b8607841f1459b89f613d410781ff07be1b0201ec515043e121c9ff9341130600f4199948087db145433984f509960c0c50d83ed0d82108427d83df0006166a3c1c4cd0a2a1c349a09381049e19cc18187ac8a6f1c3c27b87830d4614da3c1c22b01461e0c2544b8da54a1a125c1c67726512dd64e3865714ee10c49ae4b6788c252fa5adc4612ded2d1e1d6835b2b892b0607592ea860318ac180837b26891b1636286cd0b5d2926116832b03fd26ae4d5852893f7024c01b49db9326570cb5946b3943e126c52643b5808e3382017c70d005e5c3cb8886210d66195a017c0a303f20ed40174909860621423c9c1d51c4102b610a80ad0f251fb6a85931d0fd921c638a89da80e71c5403943a79dd20e2c89b42118b0a49020d5c3a90355043e0878bab1582084417d8b5a84232424070821108c62e740878bab1582126c0018a4902ce2d6c1d396dd16ea235c5d1421193f6043c5d58ac10936242407088dd101a203c976884302da2e0c5ad82fb0be24ce415188710d9a19945b38b75174603a408a815b05fe0264ab381c90422082c5a34b83821e2eac560890901c218f45ad49fb9582043c5d594391705242656089091706043c5d58b5b28f223c45ba49099582043ca1c8baa8b4316744e385a10ffd23c617f842a821f23c45c1810f0c0e1c3448482e7158216041f28ba3092e2e5a4bad2e902c12426252810f0c0e23a2478c96b021d04865048974821f000c5c68ac116b604842528a05060a2dd45ad88f100060c7c08782b3262a1b045b394f90ce208c46be911891e3000c17789fb16e904865608b8305ea2e3c0908493258d04865c6800317062b0417a8b8f2bc21ecc08787e70eae20543d7884f01c229240b38909173e0c0cb7f8b7517460424338812101020d5c47889a7080a09bc1d68b9510665714231835b03462e725cfcac101c21b04a2b85e91cc22e74a1b816117452e3600180e1171a119c5ad8a49128e52fc406879d15822e7c5c184a50b0231dc54d862b0cbe0acc5ba838316cd2e7e17a976c8c83190499c4b9796b64b1c5c7c29d055a0a7c070950f16cd05860b084972a392e1665382f9163d2dde00781a70eb92dbe2c487070fe9034e02e80d31b3d0b7e30d94ec81b7119cb514089843e5e8c07e816d03e2078c19b86d90dae50249c19251099a093402182df233242e48e8808901b52d8e2e181aa96931e6c71f4b2b8cb20382592c4ed24652b0e252856f28ad166e28a822d041e166a525cf53037e3a7250ec6590265281625289fb821e18aa4f9c32b1f1d27a61ad88fa85a74a944ff4111844614e41ce94911c4e085c23981a7051627a428a84d102f602b408883070fee1e6c6b04111842e05ec08882d309560aec0d3801693d3145411192d2881b103482849db8ec2196a4e7d4ed0b2e186a42bc2b1121e0ca43688856858f080416385931b5d2676080805d12dd25ee6278f3127e525d625288ab143125ce0eb89518eaa1b7a49fc4172f4d24ee3708488921b304c5358bc12efa31520d5c1ab0a7116f64be83c4853316f414c48fd8aea593c12e84e291ef05a40b38a8887ef0fdc1f448db82ce281233dc517127d0e0e17783828baf19ec4bd41ab875206aa064c0c90bad22d6276929e8017052400548b38c4227ca043c007010d159633d856490e71c2470e485d8c0e38aa2b8c5b716550bb62b882ec807f1f1c01f483f81fa22ca403c1671c011cc628b899c8e4727d48cb46a189ee1a8238bc70d13f5186e074861a8b6b21cc916450f9876143a146c5b5208505f60be828c8b2f14a41488e12844f089c8cc4577844653b2237c70f0aee1ae2212c32b05d711bc28b85971ead089e50e905081c30bac4a88bad1586089c0708b84844f10945a482eb12a2089c52585ff0452) (q (ReplayFast.packedGroup 6 0xa743f544efa6461ef441387b909de078c86e80671c722ccc38e8d85052a51ea279c68b053a07d461781fb201e0f648d284f31f1e579c3b687c10f591a2e01b91a50e8a4e448e8868b0ef91d1680780371b22264c8d2972904c2032c8e8843b23951a2e01b91a50e8a008414e84ef0bd247144ca92a1085e1efc8df87fb1b221a2c99891ae89df13bc27491a507b2473a3f5d39102491f2e0f190dc8f5b403c27995e51f1d1e0e4ca8a1c8efb032c8e5468b806e33aa065c0cb201e1a2c8e880fd11324582345c77d0196403c00180fd01e603e48b08c112a2e00d4129928f22362fec7b3868b12a11df6065877190ee403a065c1f503e6078c9c891cf1f1e032c86e476981fa4582092c9951655007e7c7900f239e007c1e38d5d2349007eb268769104e1db439e876524ca13b400f91b9025601a429f94fb2a0e360c95385692f4a057c0858589024a1bc6a5b924e88eb473c8dc91cb23a21a3437884750f791d160f98f8e8de3233c0f9900e8dd736dc1aa46d3985e0dec8e79713087a10cc21c91c523a246fc6f691cb0d821a34369839727ed1b4e6d191af08860d5c66946b596f62c6c68d943c8bb3176465346abac4e558a351c335056614a2350d7dd1701193e040927e8c9b50f451f456fa97e5264ae240138006028c61a8b1d05ea50f4249849b2eb23374338870d14324f4c1bd80130ade2242325c2f5186919162c3925a8bfb2c7c58c8463068517e69da822317ad179e20385388bb32e14a078b1e8bab4f5c961427182fe000c07d8271087a19644e386f1084d172617d81ec84e310f40bf80fb0ba905fe0bf840503af000c68c417f800610f42fc817f04e2109a0bfc5d9087a35cc2f38433057205fc9a8843900062f9442884150b920f1c05981d70912045c20f45e78bb20ae40bf93510006179a2fcd7512c6d179e0f285c98b9210522ecc5e702fe000c20a83c7087a000c051865909f210cc2d697a70bfa1762019c033251d05fe0bf8003087a10cc32c89c72f4e17e421385fd8a261fb22fcc17f0bcf10f42eac3a30cb105fe15b82b9000628d420f817f1a3217261e38f288b6f1ae467286c089e313c459245a183723b222cdc0212881164eb9e81f1239d163e18394508ae3056c679829a8adb39541c78afa8ad7363441c8e968acb5bb42d540a79dfa3bbc0538e968aa719443248553116115462358309092e2b12299c5c929dd14ae3be90428a4b13e49b2451f8a3e134227dc357120113de036837b0dc616dc6b785710bce139452444ad856e4d043288515000e085c10784ab0a5212b433a81b489cf07fc007938689b310e436044ad96461fac48144a985060ccc19a8ae4894f0cac215449180ce51b4aee445da79e52649ca4459860e27ea216c42d08b511265258f84882307544f143ff825645fa1fcc003014625ba1f6c0fd1536000c947803507da0fe4252928f006a07e411681e52b52232a1fcc003014608b40f2859311950fb607c8003251e00d413f80f301fa028c9a284a511d210f421a93910c0e116429c858128ae23cca04852124761fe45208001053e263c2b28199019d0f9e3778e41022d0ce616b81fe852f2ef40ca8c0e84775cbc6fa41d3a72207fa094c6712f9d04462c5809f2761039e9c885c309ee039c0888dde81cf039c0e98111087a01b4094877083a704445b140e782222d8c088843d0006028c03684f712ca1dc4325864501ce145448184a704462fec69440e7822201b42e181d31a0648ec3258143263a000c27b89650a6a039c11688ad10be06ac71740e780da050c00180a302da0404073845c8357000c36941298c8a533a088c1ab022201b454d81288357044411d82970006028c27b856d08760f9c19c935f0a6608b4289827903ae06ac4dd43e784760a5c00180a3022215b403684f7087623cc1d4814303fe0ce49af85ba86731494677423b852e1aac35186eb022208ea14bc111025313dc9c685d50c1904461c38003014601b427b85270a5e192c3228a0907460e741d4931d028610d408885510952111c795849117062feca0f8129043e2fec04983070876054c040864d13da235414f82970672244c46282a518250a7e000915b220245548ab81ef1fdd0a5e5fb892d053e0aac5b241298006028c03681110a4e04a432585510a5e0e741d4822d0f1a0d1414b411180da14bc3258645073a0ea400186e3022208b43c6842b068a079414b83f9126d0a5e0a1931d0006028c425411180da037e00180a30b4101b62e1864f09ee596432785c3271a01b432785c30006028c2e886a080db193c2e185390b86193c9c684f70a664dcc2e884730bf24d7c9c1800301460dec2f483a9080a10d407a806d029607f426c8a1500de24aa036c0fb080a000c3408357070e0dec14e841d24ee026413c822d18ee0acc502824d18c2292404083cd00da009408880df07ce0a5c63984ad29521d14427863b19d90a5e14b85890b1636e424b8bf0852f0a5ca5443e7881612bc24b8a2d2bd628ca14bc749107609d206fc0df021e3e8456888ae81bf424c14b8af901be2b5c390972924c10a5e14b8eaf04ae3b9a14bc297209640749308720852f095c0dd907282230e1c14b95b50222038408789471f425822088d0911e220444507863f10aa205441943e18e0618ec9b084b6852f0e1c1e68d6681bf518c14b8fd924c6) (ReplayFast.packedGroup 6 0x40bc7e1903d0a863faa0d6c1ad0b7e381a0d6c0e7081e06b417885c103ee08ac38780a30b7e23cc379860b1a4506b60d682d987b6038a169c5bf060619cc67741ad8c1607dc008822b014616fc677841305a608a404a82bb035a005a169c5c300221c3c2df88f30de633bc3399457080e103c11580a31a4608ac0518229012a0aec5c6826f264a349a0cdc3a7225504f609e829d04520ca209ec229027a2c2c0cd874710260b6460682d285b304f4a50823f1951066e16e82d9080e0b7409e8c9f191a066c6068c49027a2c2c169880d25da20444278ca716f65a7c65086131b5a17e216ec13d1616101c64f8c8d056e3034653822317ae0b4c40687e128560d6c0c8949119410b4e65389551cfa5a7ca398ca28337000c53f92c3080e327a09ec19b027a170c16e413d867a5bdc4308493033616fc00180a3027a2d34387865d06c619c46679283080e0b4a09ec70b067a5bdc430849303361a042df80030dd2515c317935d0a6e24cc203813c867b0c6c14e83299ca60b662e18de68337066c001870b01ca50e418d8e530bb22184b7b8463128a51cc58c419b86361ad4001870b01ca50e40b482ab15bd05a638980030e1603940b4831b0652218444587af09261e640cd869b0d6a2c6416c8625056e5f5a16ccadf15de25f4a71834715fa1044566419b928a2182072c0e5152904f60b2831b1ca60ca43d98815033604f42fe419b99962534664413d82ca0c6c72983290f661f9c18580a1124634c40228083044604f45c480cf05ea066c2318beb10c250ac08dc11b1141066e3d592ed0f661f9c40a85bf0b4e2f9c0b09411276a2cb40c98592827b0c6c72996f681cb03943c7813d172103965c88407199a066c34d80e5027b0aac61c40e599a602840b2830b0652218469887b309261f9c590811b027a228407295c518d60eb49a8881b1345066e0b2831b1ca6337c19487b3102a1f9c0cd8407199a52fc43088e5092603aca1b842303461b845a38488840f127c71f419b8636394c3c74171a73a511a061c16d0c460cf205bc2b32475004e61a80c302da030c0cd817100265d6458e80b70602337417d842b0a72472a0cdc17100265d6458e80c3016e322c177810f040e08bc1188c670336336c15782b322bd081e0099759163a322c1778cd502164aec3d187572b4105c658e80c3060a0bfc1cc8cdc818732940098b1d2eb230d417a943c816f000c5488167002633542528cdd0cca1bf44e989d7082a530c1f5880d1026206458e92ed0ffa1d1c3da810b10d629a4b748c4f10b6329410f8be90622027c103874d01860314105802b01b2020c042858d05b1004e0b880b7082a127c0098cdd27c62c741ccca691915004e0098ca5062f0c1433884a12da9004e009864b1639004eb79943d09260c5c1cc8cdd0776552c211801319a10e660b881670e160c9c3d9881529422c7218bc171016e10520b8c003152104ae2df84de8227282408640d790ee3ff2003c00707b24042003d00b006e3a9c2199009000e0e341ed9005003e3d1406b83c707ae18cc1cc9007201a0fac6c187db01ce20bc2999012800f10f4219900902261574003901308724034360868d13be007c27c83c7200e131c236850712f23362089c3a3003d032e0958f04803f1a2436983b51e160c5c8078171022613cc8b0837b239e032c8e5801f234a008419d847509de011c99180bb0f721f0c3de92650e7e209c1e491b900d255946c195072bc61c6c2c486f1284d1a261da8317003e1a248d246d3876a0c5c00f91a52e261a26b598d7889df044c00f91a5004213bc34491b92bf61f7a344c3b51e16044c279916106f6473c00f91a509d613bc8dc80691b0635141f58b0689df032c1e491ca88eb007c8d2811309e645841bd91cf070e36343de88270f861cfc3dc9265062e403cb7c83b51e1605c40658021067611d48dc80692aca360ca8394fb2bc616240af8047249e1c6c41d8757284d11d600f91a5062e403c1c396f90196472c1da971307562844217831c862f13cc8b080fd003e5acc7858113062e019c3e54317803e469408984f322c20dec8e78317212a00ac06591cb004213ac4838d4502be4e4421791d109de46fa18bc4f322c2032c1bd91cf0226007c8d284eb06760c5c88d817703c643740338541076a3c2c9c891d10b964714b5995d90e42242c2cd89070f721c743448f61017602fca5b85ae876b13cc3b440cb803e4694279916106f6473c08983b523a255c486e81e301950ed69c880cb803e469480780cb0ee25c4c1da90dd2f761b4c23a91d08da7007c8d2811309e645841bd91cf0196403c3b89713076a4374bdd85751b1a1ef44139729041e000c035825b0b4e446c254822c88eb46bc00f91a509e6458464b91c5223607bc21a91be876b032c08984f322c20dec8e7801f234a1dc4b898f0b201e0084275833b00ce55c46ac91d12552325cb59911b1b1a351438e83b50f71032e00f80cb2349007e01b8113010213cc8b0837b0f8e1b4c00f41139f1e0f3408983db2349044e1ef81f323960d2c279916106f611d406587712e26325c089468b82ca1592279c68b053a13cc617900f0e8a469478595d523891d1621e812489e713cc3e391a489e71a2c27991cf0e8a07cc7c781e321ba019c9c891d11e1655c48e5877d085e46fa3bec01928ce02ec02384ee8e8b))) (q (ReplayFast.packedGroup 6 0x8a4b054523929a148a298ce150c2513f6371859489eb399457d419f833e4ac226fc5bf1a1d0d3e1c385a31b2d0b0e04c819311590a062e28dd6848f00440ab40a5814a0d3a0fdc69f295107a6708828c82570cc470940c7842e165a01cca09018e16fc29c80c709ea16fc01c837b1f1635d4039812b01a1031e50481f906f604341408a09140a031a0c7c035002d044e28b856d0cf5031e50481f500720f64161837b0cb2031c10f81e903f607e42858f910f0604cc120818f0eda1f0408985811a21044e32c8aa1117e241494887f9000245b4aec8efa807307e41bd81130b7e03442df81e9048e282401c42818b7e0342123c0c706f613f42b988a4818f2824063837b049a2814124931d099a13540fc81e90501031e50485e10b7e0dec2bf80c7120614c4b0c8149028205444988927138e137a063c5810afe15cc0fc85e1140a16fc1bd86591426285438c8a0f131a2004b288217048e22341ec88bf1b86031a50aca052579284e1bd857f0ae623a22f0c5bf06f613f407385db0b0207a4ac9932928e21d3c6038801141e58642f0890501a1283e0d480d08073365c01c8e20940b16fc1bd81f9021a03444c5812a93fb36ac31b813286930d24bc149fb9f0a3b2c7d24637a32248c431b922490df21bc09b927e80730f2c01c412b9b2e168c059812a800f001c80149f991c2060c7f843d38e2a0f4a4d1c41310c736044d148558f8e038a320c5f110aa218c32049e5821e50f455d95b10d65278e03484951b2a5e922eac10f0baa1fac55d8ab705824f6a2eac9e3170e17f45cc85d527bd278ea1c87df16fa028424d88648e9b0c4404f874c93bf39c486946f9855e59dc36886f892db085c06843b591e625b20abc13d12b9028e05181568007000c1da40e580060392095c0030255154e05185528c9b000c326494f8006253a1f3c00307cd1b1e05186c689ef028c00184f693af000c5094871814621c2039c0a300e5274e0518e18937f028c5c149bb80062922359c0030d6504860518120805f000c01748f7800623da4b9c00312e52436001890c933b028c4ce49af81462d224c9c0a3137510c605184308a47000c291460181461802213c003084d0d3e001834e9307000c7184979814638324b7c003152d235600188d48dbf000c36f44df8006137a4b6c0a31a4525960518da68683028c1a0495b8006341a4a1c0a3128505ae051816a8b77000c2dd4933800624ca3bdc0a30ef51aa600186a8816b000c05a47a780061e9a1eec00307b925460518d34929b000c7a4450f8146143a41fc0a3107d210605188409293028c4a44945814626fa49bc0a31e65234605188d086df028c1b7491b80063a42489c0031d89242e0518a4091d3028c75c48bd800639fa458c003144d2276051889c915f028c4b648ab8146279233bc0a30ced229605189f88c53028c31447bb81461eea2d6c0a30b59228605188bc9133028c4554801814620023ffc0a30ffd19d605186748f37028c3cd440b8006102a3c3c0a30f0d1d8605187608ddf000c377469581461a52449c0032d99185e051861689bb028c26e44478146111a137c0a304dd22460018892911f000c447488b80062972441c00314d521b60018a5e90bf000c530485b8006296a428c00314c5005e05180169097000c51b483b800628e240dc00314751fae0018a1e8fbf000c51f47db800629e23e5c00314e51eb60018a7c8f47000c51e416f814605ba3c0c00314411df60018a4e8ee3000c52c4769800629423abc00314851d160018a808e43000c53f46fd80062a52378c003153d1b4e0018a868d13000c533464b8006294a313c00314ad184e0018a228bfb000c52645f980062ab22ecc00314d916860018a288b27000c518458d800628922a8c0031465150e0018a2a8a6f000c538453580062aa2299c003155514be0018a828a0f000c54444f9800628b2279c003151513be0018a64898f000c523447580062a92236c0031509028e00180a2882b0dec42e44138aa20c245d343d381ce196a1d3c903007b039c01e427f89d615aa11dd72501ce08ec77f85a11d6908eeb98823a845b00dc4c9415583e205520abc1571291055607e8003021a05549c1939103ea09fc3e3822d067b344400f422d8cb2000c673898f151e169463282af135a119c616868f2459031e4ca80c682ab03e4001939103ea0fb472086ef123627f2065c01f02aa08b406583a31e020e741c393831d4e01b4787972904b63b7c1e6862707be2da20aac0cb07460e749c181551d4d08b606583a3073a4e0c753822d02ab3bb40aa8413067908b61168e9901960e8c780838727063a9c1bd806d0b863c347878d8d2e521ee412d847324be0e9c76f422d81960e8c780838727063a9c001842b0a5e1b7c116820f2df20f4c62940cba7063a9c0018de50856170c20a8f0109f2032c1ed83d907ae0f1c0aa8e991e1a3c2478285351dda14fc03481ff00da1944a7f81d51e1e1b04717886708d633ea1e9c0e71e1e4e0c75380230c660dec1e981ff01aa3b7a20ac0e71e1e4e0c75380231bca170c31984151dda03741e989af1dbd10560aa88a488273c0418a895a876b078c76b43a7849e0af46d980d51d9d0e6619d87811b19032e1ed83d907ae0f1c74c8f0d01963c2219ec0e71e1d0ca68cd825b221d06b625281ac85bb0aac15680e08457) (q (ReplayFast.packedGroup 6 0x35c407692a30475029e1a580a6882b0d2c0f2808c8233386c6e940a783c6023204bc26303ca032a046c0a71dfe025c7668e971dde008427593230f7a023406581f11d4a03b40ce8876814f3b347778e972ae2019c01084eb0aba4c8c38e80a728ce1ee43de810924be0234aee809f275903b60c98eef09d63a5c20a85a71df6039c77f81191d9a35740e2877525da113c100858b01a24d0442c80ed070e166a227d5dd1be21dfa08cc20f03ca0344065842b1672046220ace971dde10547528e751d9a5eec0f280cb089e257c94e8ef908763bfa227ceef10561f046e98d92882b3bbc01084eb03c63b342a0929f18b620941c3925f2bba080497c84e30b8627da076c16d257a04346a6928f0dde38dc3ae80ed0bbe5802061c84701850d9e159821f06cd0b2e2f982ca875f379445f439984a6066a1c1c5c3117d0d7e3f685130a36196a165c5eb255509460c495aa82232824017977f0f0e35fa083c107070e0d5c165825115ba0884614886d0222127c61384a5185a19947438417092616240af80a10e0e57441ad845d075e042c01c89412fe630941af84190886113c73b8d4b1c6615841cc42518072041c1288add082a125c61381110072041c1c18c2d026a04cc1ab8221185221b41d683bf16de118c612937304651056083822118521c1c088803910da02841dcc45d075a193c4954383820e2b74088803910da0884614849b08ba0eb4128c2cb1255041e4368add044230a40888107185a08d624d95a4826b226450c4111984608d42028221185221b46108087185a2b74088813529422ecc40686c30ffa06ac1d693f3184d08d6611825110da2b740af8c21046a04cc1108c2914aa1b3456e80b30b4608846148c210e0204440d58403184e0eb443542358266088411a43479786588c36884bc84430d1c616886d129a2b742078c212942204c3a38407184608849614347868e21b40438133080e308c05088db16a10d1e2078c20859702044368add059630a40d68407185a52ac61142cb879a02042d382cb068e30846cb81110d850d1e0408405184624b443642cb8e0e21b45d9858b0e965fb2110c05116a1041e2528107184e308443680870266119c614977b1066204c41b85ab09d217a46a086c5101e4b9c40687fd00721a0436082e704422b7469c85f48443568c56e4107984221b4043813308ce30a4bbd85e9129a2954368898300721284083935d03f604e4a1b8c25288a0d6c0d5410795ba00e442e8133129a02042508c29020e0884611840507763084361823588ce260a110c70710da02842c48a55184224ac1d68220820f30a40888107184208d4128c405184508d61ad886d01021c1c4a6803901421624ad595d10fc2124c24b880d184e34041ab892b184a0efc1b88233921657fa083c86d18520d6c383894d007204cc1198c2301421624ae8849b092e041a119c111080a3082118c7292b550446088886d010e04cc1ad88fb16a104461ad886d129a2d440288d43022204ca09ac86d0e0e2534bba8b50822321b4614838706b61c1c4a68b5100a21f4c39c97a7082e108c2914107985a21746134087820e0adc1c3802f0c0e1c3409a8087156e2bb4028841502222c4c99f97f515962c3405985a3115a48fc03a893512de1bd2088c6070b86101c3ac8b0d0fe22c3a043c10706f6217409a8c8d020e0adc14e802f0c0e021c5b08b511702125c0888b7f0eb25e9c2e18417021e20f43668e868223125c23084b310221e64181968916d9021e09a8387191a041c15b802f0c0e01440438c2718ba044424986a504621d6465a87f108c232b425988110fe61e64a11834706b62f74203896e8463170c2558df719790446613837b053a00bc303870d26ba1ae4ad486530cbe19cc44e8c83197a0e0c08897f50f422f74656877704a1021e028870d026a0e1c6468107056e0dec14e802f05ce181c24b84a526ba1ae4ad485b70ca6197c339889d077208c461480871d0e24fc442423182ee042c24b93af010a08c462c896918be08d469f820d11722194165809d092108c60bb8085092e08c41198c851a7e569438388650dce21aa1dcc0c91dcd04d608382b706f60a7401786070e1a1a0442e84cf094a1ae4ad4865f0ce6323417383210f561e743d988150f5e1ddc09a868b0d3e56c41dc82e72be211840b086bd0a620e0c6388c6f0cf624d2298cb730a62324235ecbc707062f4234fc2e706421ecc3a488150f5e1ddc0878051038a1edc0628193013222b40b08bfc8d171a2c4db872e8d170b9c19087b3102a1ebc3bb95b1077205845ac8c3d177614c602882518d7a071209acc8d05ce57c4230869f04a204d45738ae30a6256c449a867b15c1094619087ab0f3a1ecc3a487af0eee2bd45598af30d1601449f380c104a2071a34fc2e7160a2c04ad883b9126a2bfc564867ba47e374209ac3210f561e74a4a8231166204d436885ce899f041c1bd85c307dd10c6303871713121dcc21841078072041a043cc8d0ce2021c24b810b26d212ca043c4ef099e309a03acd97078e1b0a017c08700ea0dec2df802e8bc34c4c25b41dd8e9e0d8c55181dd0ec1165639d95628b0326ac3c544fd8dae13f22bfca09125113162df84c481870ae406141418ce6242204bc06d012d03261d48b6280ef01dc064400b8282002a2b9c5bf19dd021e50480868adb) (ReplayFast.packedGroup 6 0xf240aa804502de00ec38980110b7e169c03b932903d61d3c459863513ea0d7414440778b721c4c3798607000a05542e184070fd2191c15b80f7093e10b4ab4860900ee15dc4a84077802216fc1838e4f03fd00160aa805f02de00ec2e185b9080e1c4c00885bf07d2074c0489329000a088c03b40918e9e1fa431a809083a705bc00885bf07d2170c0f0893502aa1c4c22c405f82de170c38980110b7e124c1f481d302aa078449a805f08b331d4300405f83a605bc00885bf0b86055401d87130b72169c02f93290e9e22cc31a872315b60d760a68e7b0a7a1ffa02fc5b902de16fc24985c306fe017a0f0cd4d0b72170c20386ab2c4e55a450187e9286e258a0e9c5bf0b86124c1bf816f0b72101c1ae8a0301c6017e3f4805f002216fc1f48555044611641e0867d03c2074a22cc0110b7e137c0e9405f8b721fa432f8647053a17a401d84070e260b9c18392b70446017a1aec5c302de22fc09e80110b7e124c1f48901044605141df835d0ffe25f42888dc52ab2163a1aec5c302de1c4c2df860103bb07c419e416f8b861c4c1e381dd06ba05ba1c6c5032e890d760ee82e708b20d743e3829d0b8616e41eb8407078e00ec2f486070fd20c1c32f82230b62017c704838d02d30a7444d80e502d23434585405f991a2fdc46a849106421ecc3a4805f0f6e4b0c5fa405f8dfe225c02f89230936027c56741dd887a1c4c2e18d73003e00bc2dc809306b2077222cc0fd06b900ee01d84cf0b8610c6547801e807700ec21e85c300760f1c389816f8ca607940b7437f8c0e152a0b7c359098900ee01d85c3080e088c49a84591bce244449786b506fe2a3c22c85c30446101c218803b02de1c4c2dc80110b4e14a4a768511131e19a44e189db04a61f8c0f285412185116607e837e886305541bfc0e30076170c45f85308077101c2e187130b7210c4ab48dd506fe57341be8531007618842678a8f01f62ca4b5944318b865e9c21a97b482df148c07e85230b8616e42df86ab0a7e0f1c1eb8e370b2a10c4288861f08b2175c0b7453f8a4616fc2e18155209e21dc8fc45238a46038c291835d8b860d72291c5c30b7e14c429f85230f8e370229fc29d099e16e474f8d8b0a62101c38982b7191a2a3c48d853f16fa2adc5b089e10fe251e45c08b7f1416188c95b453f853a5bda298c29d099e05a45bd45238b8616fc6e0843d0b72170c20387131b1e5ed4501894f0a5204ba206c68f0819146e78995651e49144e1c780511a3a4792281c223111113b608489ee8987119c07044bd8296221a1c6c38d241d01de03b897e89331474a03447f8022142c8b685bf0b4e316c8cb42cd89021d4a123c8bf0279051e0a380ca835b0274062415ba6ba0c0c23f4011848e08a400882cd035a126425e8a8f048e103c2e083db02aa270c07e83db048e103c0aa82f1008a056c4ac814c897b12642078229035a344224cc247081e079c0fb8011059a0f6c1e685c10b7e169c1168b78875f025400b40e599521c2c07242d993fe2802123c2d90452004415d809501f6103c11182d907b6091c20383af13ae20842dc85c50e491246480805111a910a65478d32882b319411041118c0e04420b7c35902dd0f3e29f84ed254e23fc416876f079e029a1c6cf35071a4892149c293247d0f2eae980d0878b01ac1e483c507960eec20a83ed12011056053806b1c6e10521e5cd97078b01ac07c83c9014e0f3420383ff082a01ac0bd83c7079618141e244159ff60244b7c43c5a51e1adc00285a7006a35341a987bd104e0f14173895f045215cc39186b4878b169c1a987bd104e0f147ff8fef253e07947e343c58b4e5be43918c1118b6159c29e86810ab20f121ffce3700d507ae0ad80ed014e16fc2d3817b22fe55948cb417b804228ba0adc0ed014e01ac6c8815b0b4e16fc0d6840f079a0bc4114834b131e1ad43918d5f22fd056e1e6806b1b22056c2a78d9709321b0c36d81f72f8a03420adc09501a601aa076c0c900d5029e03580c922da01860358061074a055204bccf509f5023610082bd107d0186046806b0e7610f432c800108720f6c1e3806101c227244fd83ff0c6d018639d801b087a0e6c1e3822706b210ccbf98ffd074a000439d843d0cb2033c00d80f901e60184018815b07b60f64131825b006e44340f2877b2d190236035873b07b2465a035c06b1dde02341ec8efc811b01ac777808d078e3bca046c06b1dde025c75284391df207cc74b853f011a3bfc2198ef50852219a04bc06b1dde10f477f80971d2e1574276806b1dde10e42198ef91bc23bd41e38ef30a7e5ec4685409780d60f6c777408d80d610f4777406b80d600e477e406b80d63bfc9c8809680d705ec74b8021082a3be41aa87bd104e1efc41787c30e7e025c1a5808d09d615746f0886700d649c426185a703d63bcc28194ef019601f412c8633014e047c76e838701163becb6789f71c2e183c3ae824c812f0d2c0bd808d1d4a03b424880972a2d05ee20a8ef903e63a9447081f701961a4c375817a882b0f24779841503e610ec75288e11dfe233c3dc87c30f7a497c3b788272546032c0f38ecd116a1bac98f95170b4e1a0415e84f5049e0c1c77d834508e510561e48ef30a7e3a5c21d93231dfe1ef441392ad082a032a248ce971d4a08ec6ae40a789d60d2c2b587c30ede3a5c01080a71d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x51ea051c005057d025e0028be4812307dc03bc4a5012200e436080e70c06182ca2b88f300ee079c01780fb012a005c04b821f0e2218ac24392bd06823c6408b80550a41025e00280d11a760aea048c00500721b04073945711e601dc0f3802f03e60c7c068843d086a4c74465933b17f6507c91f87f9075622fc2a6829e80ef01dc04a80d280ef001401c802f251e0bc42e085390062001443c84a50c16180c47983b50e2216ea01dc97702650046275929706a9003e12b8042800b103c002400b881a5cf2002c5c30446002c0078229007600144ae828b05060a742e285b902ae03bc07e81f125f204bc3798daf0c1a13fc45f400f845200ec71b803b04464be42e1931d00ee00ec00580050b7e378c04887f92ab206c40d7800109aa147400780cf03ca093404b88bf08fe101c1408011079210ec8668df8802300442df83e9059a258a04bc433087a10e48cc812f04721d4c7458d990481024601d8de3263a01dc005800501d213f412387c7086610f46ff843904721d4c237809680ef00ec00280e100ee00043fc8e530e0632340488e232922028c9c185150a4a088c2f393cb2bee39b405a40a3800a323407087031ca61fe445f94910f8e10f420382230a5616d413080b4812300ec0058599044612644e786d7050101de00286a7171100ee01d8091000201dc0718407078e002c002801103ca08a43fc814300fe38944c94091807601dc07183c7000a1f1c2e19725001616fc5c4961901d6190c1ac843d0866093430b81e5014501de2e1800500ee03841148c8d008a00ec00582e7044602443fc8e532c32130c3818407016a5db43ef8e6916f9024603b8155008a00ec06b80a680ef055401d80770b86236203bc0450076002c04880ed03ca01da048c229007600146328e450ff258642308db480ef16fc0aa8723008a00442d380a702f6277a01dc5c3001607c4002895d027a00ec07e88bf044601da01dc223007601de002895d080e2084143800b0b721714709403b878e00ec00585b90b8a160201dc229000a257407e829d001616fc34281e5115613fc09780ee8017101c005813d0122170c03b8005002216fc0ff822900760a7407781690c5a18bc143837d01ee05ac31484ff01fa22fa0b5cac329e505a607482810536178c16b8d5281df00140b78132807708a4002800b01223234111813d2c3200ec099822108ce1c1405a84152ded02d659d8b57036e2d5201dc09100164d8ca0480770b7e02d401d80e3078e0f5ca2b843d134636aa01dc00b012202d411494090dc2389409e85c3045a00ec54740b5801602449b18223002201dc2df85b90b8a170cb928d4d016a1e2c4b386ec8123170c0058407027a0e04077816903360a44140816b0452074c04888be83a719cc5fd419b833605a407785e9080e08a4005813d000a04cc948846704421c14a0f8c8d0c1e54fc20a8b551dca36ec5ab8a8f036e050459d419b800a05a4099800b027a0a74114816fa77208820b5c43d01dd05a607784070702002c09e85c302d210f445f4169801601dc2e1813d080e0e0407780fd1c6e10f447e40ef880e0e04005813d0b8601dc07783d702d605a41418e3711f905ae03b85bf0b8603bc1eb85050792101c1c0800b0452066c0e9816f05be083c0b541d384420014099800b027a0a749dc419b880e0e0407782290b721714005829102de024432e878a82df0f5c005838302790246005829105020a3c1418005008a0ffca4e8415012103be00585b90b8a01dc2df86c102de0a0c148828101de1b942df8011067222a20b7c5bf0d82101c1c0800b027a170c03b80ef02d33e4407bc0fd025d03be11484071c6e00140998381001604f42e1822101ca2a3c6d18ee481cb0ac49dc4091882610a203ec42f1bdd01de2e19251099a4e44005813d0f8e055400885bf0b4e01dc90989cd1db615d407781e30ace2644412871f24be55ec0cd407780ee002c09e87c702aa00141ad96b304522a3c2d288fb117901de2df805fa72221e201dc4a50ae5002e2e18407000a257400885bf00161c3c11487f900ee017c11181ff0b7200ec03e8045012101f611480e307ae0b4c6dd405f844600442df800504521fe4387805f0b7203940ff405f8e1e00442df8b5d035e19cc273400b880e00144ae80110b7e08a43fc805f00ee07fc2e285b9044601f400580e5880e00144ae9723012307ac2948d6a80fb017c03b8223000a257411487f900fa5c8c1e281ea80fb53b46888c2e80ef00144ae807680bf00144ae805f00ef055442a405f800a257411487f9002216fc0ff8223151e00ee20380110b7e169c8b18f7b1fde0f3c3f191590a7a0f2403e85bd1ad50016114800480170e041ff804500a230bc27188b1078e0f5c8c885b111a9001601d85c3002216fc2d3816f00be001404886050a16002cba28c3711925cf41e480770a26146a03bc5c3000a024401d800b00ee181c242807702de001407186470c0e17a402f85b90e260c1c95b8168801716e403b85c302de001407187e90cbe0a74303805f080e064c1c088bf027a039411181b100165e74430859081234e4403bc5c30b7e0fbc2e1807702de00142038a03117e077203bc5c30e26194c0b78005080e280c45f8659053a35cc02f803b0b7216fc30083ef071a0f2424f855b0bae07244b840058b865fa42e185b9000a) (q (ReplayFast.packedGroup 6 0xc26653809112550b1608a8149027e04a4251850705020efc1dd848319623a14653940d133a2fec305830910810746140870711ee141c16294df27e20eb465880a10b122dbc9e787e10fca06244188be12b16108c6438cb9061a04243ad844d0d8a1b520a9c58901420c3c30e8103103e123c3f3941c811b329ca2d80e080c70114053808914120e1c02e80f301f2054c7ff8d932df25ca43dc925f0742466c12d910f1ece267404980630eaa46041d490d51f0e1c8c2a4889f011a07421d0c387008a029c504808902a63ffc6c987b924ca03cc07c8435230e2674049843b23024354463919282a70114053838709d602240a9834d0f72499402e83a101f203cc00b899d087610d40318ff51a2a5e921d0c3a1008a029c1c384eb069a1ef4413815301120174af183f91fe90e860a9808900020e841d48659139204ca1d0c08902a640043468ffb008a029c1c384eb069a1efc3fd80010be23ff41d08ff3266210bc7fb4153808a029c27580f901e6017450483870046005c4ce80930eaa4334b948c5b0022054c1d48659138a24ac03180450926148417d84930df6022424f886103da51e465f8c9505fe1b7a290c55117b6492a0a9c0f901e6017400b8755141226740a94089a7220222171d5dd0ef2363201dc633005e00ea044c1e30111024e02e817c811307c407e80888077024c215803a8113282417194dd18ae4e0c43c8535132a1484049941f043e148c04445358076007a299cc05041a17e2291c9ad132a1a3c268825f04b24432268c4cf16bd0b8e02e8979030e0b8c37086d70dc60174291897924a214a4264940909a21bb2291cce90d461162290c6d9112a5f1404943c386b608c21a3d6d104b64412190c88300a22d7a0ecc1d9116d0aa60b293d90641080e10080d080671bf41018045002600cc1068bed068e0f0a019c2a90072124c4808533040601141a38c6b0dfa020406087470f6200cc0b68ca90a424e4a019c2a9040600cc37e8045010203043a192e71642059c3aa8c3909ba0d146e48bbe84070d1c63582030a6a0aa461c849312021a6c2918cd28a6b080c24982a9263a24041c183bb280a123c21a8a768a6709c4298c3d307d1148e15486fd00260a7415c8ca9272655d43d78ccd0f324f8cb448c8e8407004c1a38c6b05521c1c590820311e210ac64782e70ea114861528b90868f0aa49a88b210a4233641a38ca90a463444a1e45238926218c1e9c3bb07050dde15b8d0301d238dc0804347856e18941e9894a8553337c154852311ca4a0c2118cd90a422c82154ccdf18d60d1c1548b90868f31ac66f86fd0026059c5c8977d1bca0d1c5f688e501d61bf40098b210a423364a5281a30dd20d6c91f83771b7e33321bbc0b31c420ddc2988793115a370c00f453181d605b443f80168a471bf40098cdf106620643da870717224c44696852317d9148637e8013092e14ac5f6852107870f0c635452b892e17fa290c10b092e004c38386fd02ce14ac2908dca8a57004c3838e7d1026149641b86c48a43004c743841725061482291c21f195114861d680130e0e39f4406879d0a421b0c1c14521920a087c0e481d51b8626021e1c21f04072e441018ca886130aec176c1a7002d046e0878c8d0e0e046c3038111005e1a94357892f138e124c17388b30a5a1eec32693852b4a2b445be86cd0b162cfc1768303075a0f0c3508b6c8237043c1848707191a2e1c2fe8ac506161484209869b151e2e849ea87b30e921f9c2028b99014256ac08d8c2a8a430c245c3810f0e0e323425b943d05ce341498989d3137e529c5a54513915a0342184cc8d021e1bec3408521156e144c1f5830909fa0b9c682869313a626fc2f094a7155d13f627e8ab68613043c2c486812dde24741738d05000a0c22290c10f28721f7c11a851b880a2df2289d439080a2aea288cb510a1b50e455843cb882e5fca002c00507950d3e002834e8a0700144b64501800a175227fc005141d13f600289e480eb001403a43a7800a0e9a009c0050025000e002800284e30014138417f800a05fa1f6c00507d90a5e002829689cf0014acb44df800a26ea087c005021d133e002890c884f001421340a5800a0292262c00510e5130e0028a0c892300144b741ab800a06aa243c0050a19075e00281d6890b0014678447f800a256a239c0050b7511be002974e88b30014354442d800a251a214c0050a01016e002805a882b0014668432d800a0cb2207c0050d21037600280dc881b0014b494407800a11ca1ffc00513d90f3e00285d08583001416043c5800a5a521c6c0052d2d034600280d0870700146cb4381800a1c621bec00515cd0d760028c0e86b300143ed4355800a306a19cc00517bd0b5e0028bbc85a7001461f42cd800a32ba15fc0050da50ac60028688853f00142c9429b800a2c4a147c005188d0a060028cc2848f00146424241800a32f2114c0051801088e00285348443001429941eb800a2f4a0f0c00518a907760028ad283a700145e441b7800a33da0d7c00518f1066e00289b882f700144de416f800a254a0b5c00512ad05a60028cb682af001459a413d800a3312097c005193503de0028c0281df001467e40ed800a3132071c0051661035e0028bfc819f0d5c61c40bb8d1e007a05acd8d0f7a209c3e1873f0f72497c27495710b3636cca788d850176) (ReplayFast.packedGroup 6 0x21d4163935c81db033c02d80f10266036430981630efa162c07640d981e204cc067861300b61c1c083814511060c5c2778e7d102620dc06c8134828b03c409980cf0c26016ca508813106e087c09ad7690ef903c6067861301e2220c200888b11e250e408340f1819e184c01c896b005e217408382e709de25d4ad140ed921e20ea067c13501a2016c0d480f1085604cc2c5816714aa033c54d82b31816056c0a280ec82b72ac4bbe8ad8828b06a402d81278e0e124ca2740ed819e0c5c0b68711026a03c454d82b31e320a740b3842b026600e4b6b86c111e619bc2f4860b01ce57ac46880ec819f016c0d4858b02ce03c4215813314aa049c09a803915d600cc29584d1019e31440ad8095028903c60d4812702ce016c3838039060a2bac5af93112eea4e5473e80330926314407881330e2a0d1415c850f077e24aa078c05b0e0e06a4093830516be4c4417f8135099e34040788c4a835304d40938bc112d604cc388830502ce016c01c8a9b053a15e40c88bb51772190c9b981a1894a21e4a2b860b0681049e09a816700b6068448b8b3b035a04cc0b68ac70936528456895a51022203440786d1176e1f443bb92e71086049c5d882ff03522ebc15983370db248f4a04815b03262ed40288467072a545c0e141a9826a0ecc0d441ad826a068402d8ac7093623c40f08bb0835310145da41a18352016c2c581670e0e2ac4bba81a127c906a60cb805a8343016c40a87490fce4e54a5097ed0926231404081a0826b087c09a41a1807206844958ade83430eb41dd830e826b016c083828f0926059c3838039056206b4a1c8497026a0a5c62881a900660c844268c4327c6114418381ab0196068400f41a9851e125c02d943918a2124c2028c432aea101414e82a51876304c07493511a06218c0d483bf0782267409f88ae826b21740438135186506b6158828f09260ad404381ac856b0a3cb5b81070562016c14784930e0e0a5c575869b15c60ad41528ad926a2218c1d683bb046e2b8215ac05b051e059c48a8b5b0f661ec456f87490fce20dc2028ae1061e4b0c61585a90096278a158c2b102ce0a3c083805b02661a04249870700720ad417383032de64f7423384630f561ec43ce883705ae243c42b85ab0d8a16142f484e90ad24d7441588290f822024417834d0bf65c5c2e382c905e603aca47845b090e093c219912a85e704cc2318dbd092e3112164c46b286e12741648c1885af04cc2338ab118822d4c24b835716b20b4e16395fe856b059c147810700b604cc15884930e0e00e436094570bd2215c558849716b2574ca1b8dbb18825bca158c13300b6041c14781670e0e0a5c63284d710ae3d949dc868d0066101462142978a222d7a147c05b272a20643da8297043e041c9c28915051e3194547428f80b6087c083938505ce4e5440c87b5051e0a5c48a829d056a18945bb82a71286529a153d32901ce29da14bc05b272a20643da803901220a5c10f8107270a2454173802f18ca36ec0ea958b03fe022498e429780b64e5440c87b5053a245406c428f843e0a3c14b8c13020e4e1443082e7005e1fe214bc28f15b250e406c428f80b64e5440c87b5043e041c9c2886110060a9c28682e7026600bc5af41e1a72a203c9738167017d049e3ce8707024e199ca6494d929ce0bcc3d285ef264e172c322416b8abe05ac383875f0fba0784a55927f013635ea0f0d5a51c9906b60888ade82df011c0d6416b8b0e20f2076c05b10a22ee42958c4481b3087c083405b80b6041c06c830505f2078206cc31b0266016c08382b1021e087c16b809f11b603640f0831f05660d74076979505a6101400940ed80b6041c158831b0266087c08780d903c20c7c159829706ba0a741be870302ce00e43c287890f322054a5e84b71cfa0a3c24983a101d9036618d8133021e0ac402d8107043e0b5c04f88db00260df4381816702de05ac24d94a114d249fc406881310320d54042808325da1ff43a380c5008e0d0cab380ed02164fccb74874d01b21c9c202877f0d3a0b4a1a1c2d703922a7420282d28637016c215810685f30bfc1aa8a6906f9016e02d81e128720df202dc2f90266016c40c87b51a5a043a02dc1330e160d0c02d846701d6004c9ac837d1cfa03b433c835704650be618d82b105f24f54a1e87b3092620541dc81e1010e044400943b9a9420df217cc2e7005e078417c837c874319c4a2b85dc8733028438383b8858f0b1c3058964861f184c1be93cf15c10c263339268858b20d421b41d180c601aa0a4c42307e20524245415b81a64af20aad23b2c6e14a2094c37b1c42137a044c08902a904561cc964e811b02346638281162a5284383811526222f8208ac08d198e0a0458a94a1101e210c406879d09361c1c100849f022a321c6d094790f4a285c3338401059257742b084090d3104560468cc7162a126c283828127c616c465883ad08b9023658a81150ce2023465c94370cf21b649e98936811b141c1408be10312027c2518039011a32c4ba193c9075a0c22046c50717c2027c140858b0e0e23dc202808c822b074408a8c150252128c3388039058a32e421194370cf212244a494570c16056a162c8f70a0e0a0422082c5061e588c40987470742329c7428cb10d86281c24381e5003d0e8625180390a0e1014495892519610c3e251803908c2))) (q (ReplayFast.packedGroup 6 0x10146584207817a023404e8507009600e46b284a5080a0e64658403d807a053a05ec0bd0e060274002804b00720d5c02d82af080a323414b8191040e0d5c9b986790465081e297820719550a5e64680390096101404e80050e060d5c14b8589040e158c2d0849708d90a5e6568b0d134a26a473e88111026213c41b8070840f08dc49683ad0102269a05ec09d009602f4022820709e65fd41084207800a0274103804b017a2fdc3818c8d096e204c41b880d0ffa2044427835701121be46a083a91b9e118c1cf8405195a32ac58683cb2dd1081e02580bd00ba0224022809d000a1e6c1c38357080a127c1038c8d056a5fd46598cab161a126c14b42b5922614bc14bc46303220abc6b140bd813a001402580bd162e1684646805b1a5617c414b80eb056a124c4f381a306e626ba15acad10da20f8205ec09d000a012c0b180bd09e6016c157819119760b1c98e82b4858f0274279804b00720aec7b8974d28e610bc6598bf707310ad61038bf705035694108c405196502f6002849b2942205405e805a834b101465640bd855e0bec320409d800a0a0414d805b055e027409e8a690c7a17c41238463104602f40b4409d8502001402d82af0096084402287030072024404e8001263a118c0b4829b06ae1294103824119f207b499d838c813b02440258211008a0a6c1408703057e00e415d84a51256101415a83ad1c920b341ad856f08c605a40d2809c856b0a04002805b055e0afc0b38487032252440b4421185020afc10881690096059c15a829d03210ad615a80048423012c140800504220ad60e882b1855e016a108c04b05021c0c14d8405034a0b3404e82ba834b04240858247017b235c120409d857e0284a399491250609041ad84171cfa125c3b5880c80e302742d5404b80e202f402d80050096059c15781912d9e23ec2bc860f06b6523c0b4404b9bca02f402d80710096124c0b38005055e0644650898507a650dc211893a813b0abc2d786f90da216142c382cb0c75012e0b38005055e1c0c25b881110261f443bb884f0e8e20dc04e804b034a004c4cf89a115a21be436885850b0e0b2c1f041a580a2119c1ca409d82ce1c0c25b8813106e00e400285ab245e004c06889e90921012e0b3816f055e064402580c1038a03149618021013e0274b6788fb076618441b4926b0349012e028804b013b004c56886f9042101c665380bd00b600140b382810e0e2134028977517c232c42d180b31962023465f82810e0e059c4e08b151aca39f4432924b107a34fc408880f013a021436685850fa24b9c43583ad00e2100ca13835b05f600441c8425f813e236a0a2c08905e20a9205ec5070e420afc002805b055e32342bc4079a5e20342024d30521d100160248005170e126c55b4005809200141738145156d012608787df00924e544098837017a10146a08b7c800b043c024870104be0ac45b6800500f10ac612f8ab70562126c0a28b868563043c024870107c5051601c80bd009218cc3ef810f092e2e041ab8091080a269c5be83ad16de05144c3425f821e1f7c0b380bd009223d447c825f06062adc02d8b872c72126c2b081710cc210145be816b08b9097e01c810f0fbe02f40248633156e0c1c252809106ae24ac20283ad16fa02842c4845d16de0fcc24b898703122e041698b3e817b01243ef810f16f6119cbbd810f0fbe01245bd81670af2016c02487df16f618cc55b80bd16fe119c419880f25ce1fe412f94732dfe2e0205ecab700b6043c024863316f6119c3ef8bcd167e3a145be85a3016620cc408884f1a92059c0c88441101e4b9c6f2825f003e5bfc4568b8127ee06aa026c5f100b5012607088f50fbe043c1588b7f0e0e059c15a8b7b017a021c5b38e85009201345c3880d101e2df43fe92e7156e126c02d8a8f28f2509c5b6947d17024fccad1807129610ad655b851b01c2043c3ef823502422e1a158c0e1126a0d6cbd384410fbe043c383816705620dac5be80a10b125744249811111d90ac608787df01c25e9c20b80eb0c462dec0438b87294a2adc9298b80817b2dec3ef80e1010e2e1c08780bd2f4e105c4038423170102f65bd87df01c2021c5c3810f0e0e2dfc2308b671d0a0d24408880d16fa04dc04f87f30ffa2cfc05e835b27ee340c44040bd8d8606ac1d680bd17010a9626080d080ab01541c24297991a2c54af58b0e851f27d40448ec684ef39543988e6a83d71f5472641d387ee0e0a0e1cf9100b506b61f692e28353145c194415b9c420e0a09ac4c909a6145428c851d10e23772099cc090ffd047e2f28360820f08a407b81eb0f22074a078c5a3016612fa076c67318ed0366a50880f25ce033e24d80be80b7033c30980cf00b60364083821f0efa162c076896b1106126c41e40ed80b6033c06c8107043e1df42c5883b02c604ccbb488312e0a158c3cb83dd092e216ca3984ee81b3033c07680d9026a218206cc0cf01da04cca1c888301b2124c24b811f09de5bcc1ee8467084603ac0d1867910be50341b8890a81db033ca1c8883007200bc42e82e704ee13ba06cc0d901e2033c07696f7026b319441d40ed826a03b4067861301b250e444180f1026600e41ee846710be05142778497148a2184445829d13a6562a0a2c4a1074104d607680cf0c260364a1c888301e200e4173943d2de6124c24b83dd09de) (q (ReplayFast.packedGroup 6 0x8da043c49f0d36059ca50880d10261f843a3808714d205a4166824708c24b0c2d89675002601141d683bf06ae57144508e56810f528424d849f0d364c44ad28cab17b2118464f835700b651e463f867d082216c4b3a943f12fa0efc0698d03114237ea027c047001a012c15f804f08da021c1198720810f118404384230a5d013e2d0804709e6199415f800d00963a1c20b8087009e1c82043c461010d013e02384f302c6530c40687e10cca0b0415f8e87082e2054006804b080a1d142c4804f010f5e9c297404f888611141fa813b103d011e0258039008e168442e846d057e1c1c01782e703d9011e02580470072021c303870d07ca048465140478096021c02381210025011e043802f05ce1c1c09081ed16150036006804b005e32341738039008e0afcb118303101a016c3e5879d10ba11b495d9495045e4d442ec4047801a012c0178c8d008e013c24b84b302160b9c9b4404f810e04845854047808e012c00686070e1a00e41f2802f05ce09045888cad0e0e5e0c9888303047e2dbc406805b190613b462e8d5b0f3a59ea023c00d009600e400286070e1a0f94043802f0482328cbc18303158208fc408805b190632d43678c5c801b013c002800d191a011c0458cad017a026c1608bf7096a09049888bdd102620dc660809d136a26c4588874702de203c97380bf24960214067805b19060bec0ea94270e361c9c3dc877f2542073487283d721e902fe09b80b90246173205ec241069201442028ca28117011c1f580be808f0b04646800d17ee12d44098747000a012c027816f101e210c40687fd008e066c0bd813d053619949f996e9082e022c1668c2b07620214bd3816900b6106c17d871b13c24a6441292a68117011c09e82c1191a00345fb84b5101a1ff414d96e9082e4fcc1d6804f14d2091c4098747080a00140098051018a027c19c86c31bde1e4a023c04f001a2fdcad28139008e013c1608c8d001a2fdc25a8813106e1d1c40687fd10221f440028149017a16ac02883952646022c3dc943327e505261ad82c1191a00345fb84b510261d1c002804f02de05243e487c50fb21ee41608c8d001a2fdc25a8813106e02740eb80d1069a47bc1ab807483af00e41eb83df07920d348f091f31b0657a47cb414986ca14244514139808e32341608005001a2fdc25a804f101a1f8401c95ab018204e4903920b07ae0f7c2af83c923ae3e6c8ff81eb2bd104e60028c8d009e0304160800d17ee12d440687e12b56011c98887fd0272327c5858bd72dd2105c6f78e210f260724bd64139991a013c160800d17ee12d440687e12b56011c3fe8405161a5ba420b831d161a00141cf839d186e07c48e2812385f6016a023c04f058232340068bf7096a20343f08005008e56ac0608cb3080a00ca023c047162e0b04646800d17ee12d4409804f106e56941ad82c119661b0c1d686c510d503060288ae8817f0034120804f17ee5694656404f8b420b04646800d17ee12d440687fd08da13cc9f983ad057e204c41b880f25ce001406083eb080a1c843f785ab0ed21b0c1ad8ae9009e5e1405f40c18b4200345fb8149057d02fe0858122817b0144060408b858212c4409874710221f44002808b057e04f40288665258603141668099026e027c6e58339075a168c201835b0725022e16084b1102620dc40687fd000a1fbc2d597050b1202f4448888f09e6022c3b48745013a1cdc9328f611b0611dc29d841708321f2c2978ded0f2502f6b8285850b1212c440988370d8a20443e8805106920e5409b809b1b964edc93d8e4c813b15842d54065920e01940348dca801b001404e800d017a01440b382c1002612e49888bd7101e4b9c0198b0b019e31f4ae981f7011a51f40eb40bd85820afc2798c8d0b42244c25c9705101e1624973874528fa02fc3e5400d817a168405e800d053607ec0508206817b003405e813d09e607ec0508210817b0034139849b058221ba006c00d01a1011e160813d09e62f8c9889782801b0b0404e8273003211ac202800d053602f4586400d8582323404e82730972203c9738005008e080400c83870072020c09c819b02f604f4534849b048e0754ae982e7284e003439387c30efe073487c90f51b1a0f2421c8816827309cc0418405013a006409c8921196504e620282c1191a12e44098837101e210c973809d000a09cc023849b17861b14ad28587134a26a409c97d90b0a4a6402d94270bda4d3a139c2bf046716844898405029311c43a240bd82ce16243fa97fd1b2a0de204ec0bd029202741608e69040f1014586409d858205240b380bd0972204440987d10e8e03040408b0b013a0e520a4c5a1017b0b040b180bd057e13cc46e8813106e052439087d30fde0d6c0d58768829302f427988dd102620dc15f84050e8a162413a40bd858239a40b184b910261d1c062809f017a32cc5f183bb080a1b0c019835b0fa502f60b182c10972204c3a380c5013e39a405e8149080a2f620a4c2c11cd2126c25c88130e8e031409b840504e604e617395d32ebd02f624d804b0582058c25c88130e8e031404f8e69017a0e0c0b184b910261d1c0628139013220443f983bb067e0d6c3e980132e0a1b442298ca1093e052205ec58315a20b342d18338813b0d2c046c039093e14c2025c09d009602f41038cc7011a32fc24a85072b4a) (ReplayFast.packedGroup 6 0x1a1c5e28bed0f222f3a080c0632e4a04043e381f303c600fc5088694826f012c0688a9b02162b546028beb05f6018cb9281f122c104c615782a1179504ae068816d0072042c38a842b01860d140bf932903ca07c45ae8adb029a1c8c08e8d8d0f72497caee8123a1a63f5c0dc9060823b23640bf814d070e0e241af90a722ee06e4816411581a2024e074816d257a186c477809328120a6436c82ff066d024e044816d1c6e12640c7809302561d5436f410b81a2212c0b3810f11ce23ac557811501c2016c0858b4b0be2126c06c963905f6208c59e856102e22d14330947d02d611745a1410b822a2abc18b8b45092e012c5a0884b0216043a08ac0d11096059c4b58b4b155e03644788b3c821756942028b428213189c32582b10322058c3c040738212039c293852d1412039415389c703ca0e7403980d102165de46f981511159042e0728a090a5a039c08482a703ca01cc00281f7138e0b9c2938405021604544f883e8822b039c4e387bb054e03941e4843f0cc65944443410b9412136c2ad83bf07924df4a064073938e1c54039827b09b638b42ad410988560344084820f0a4e14b4504810b054e039c4e380e503e60f341ef81c30ab65a02085c42b0212034450493830981042607389c70856034401783a91412050c08d847f08e6115c62940ef81a201e40a594a681cb0e8c07240eb829e0f3c42040e584e2379206dd2b512fa10fc27d80cf84e2012a060cc0501ee35045fa40bf843e1f3a005c00b2e2502f6167808e8143432443b8fc6813b53444be952f0aad02666f280dd0395023e14c8248809f13d413b838b009e145c1a3408b822a138a027cd6d2bea09547f0404d800a0b7402d404b8096013400280e5009a0014646804b009e0ab402d404f8af2043a026c04b0116023c026832b013a2a6c087809900b501361c38de50096023c216801f009e0acc026805b066a00e404e85e904b2225436086cb085e14a49928b89228d0276025808f0116043c23385792ef6058c3f5404d88ce013204cc5790be2058c562408f870e023c04c809b81fa043204cc387011e022c0b6832b03ee0bfc02280a70696023604683e6811f022c1c38de5011e0cac77d8051043e07940f881f721a65c941c18ffd1f0a4be41f585d309c60f1c8bf408f80b6022c0258039070e379400f84670e06023cb4282ef02c615e404c881112a902663bb884f0c7e17a413181c700a208842108358811f087c04781dd04be0a7a047c5790262059c3c0858b011e499c162858d03265c7427c408b80960ac4045404d821e01343598bcd2ef652fc04c868d27790136087846511462044368858b109e18e40268099843e2d2a045c387053a04341c3808b03e20a740b68de525c64af45c486872086092402d8253228d022e14e816d00960e1c6a683ed09ba063c38181030296043417382b100b608141518dcd06262aca027c3870219012e04d8005070e022c027804b01c2379404c841501b6027400f93dd261a1ebc3d985830eee1d2402d82ab0142118437840a180a2031416181c4813b001417a805a8133026c00283870116013c07080391bca190c04c801f00b631942d282f52d3202440ab81412b16259c2e7813f0296160c0d68d4708fd026604d808b03e207dc0f282e7000a03841c38de518ca4e4c3d787b30eee205404e8f710846028402882a9038a02640c9834f043902862a8816108e902761008039070e465c8698f851ffa0e0caee8dd10efe064c39e81c500a22a4a04dc21f0117012c06880e10116026c114822302ae01440af809f018a1d043a392ed102612dc24286c9153621641598195035d026e04580e1070e379438384610136154456a81672ee9026e01c883d02c6162c4ee862717f2014432180eb06ea026c29980d917aa0bfc091801e81371c4418281a0811703840458157092e126c0db831701dd022e38384af01161544bba8ad481171c1c24984970936022cbba809a811717e4043c40b2dad012e07083871bca012c0688087011602f405083050f4e057c04e40bd81c2021c41e816309661b342c1858b13ba203431387fd00a203041a4835b0132100c19f83ad25a22ffa050c01f010e022c08e809d892e126cb82858b0137301418b8bfe811715445e68ad4810f00e41148223013e01440b380c50e8e204c26184b30e220c1424986bf0ce206dc24b81568097012c10f80e118ca0012027c21f11ed012eb7b821f0095011e1e8916c801b00e40e94005813a021c0278047001a012c00282c117ee016c05e809b082e5e9c04585c9014102f65fb82c11982328c1208b1105f6014471e88648137059c16084b7102620dc3a3880d0ffa026c01996e91615026e02880c5026e026a050cb0b08c22c3a04ec087009e011c5fb809d048256940d2409d808e021c5fb804f008e0274140813c813b013c02382c1080a028404e829a81435694586809d824607b204dd3a708f21b1409e408780961a6c02780470582003401c808705362c3c2308b0b080a2c3404d83ad046d026e14d8405161a127c49580811259021e025869b009e011c0068087080a51f4045849b013611840b481e11901026e24d801303c231f2045ccbb08c200ca043c49f0d36059c1608039010e04f465d8cb308c20284019808b075a24ac2d88081191208c4186810908965172045c13d0582)))) (q (q (ReplayFast.packedGroup 6 0x196416e800101a2036410b80c7052203b4077c303070103b695283070fee10fa06cc01b03025c94b0c8b8881834a945378307087e4cb43fb40bd80b6006c55082611a11026e32c8133086a4a0c9454047803606045cd91fd1c8500de74d8f152bba3b4201ac01b008d00c607c801713b200d405e401b81fa00c402281d100b6006c01b80310036023e060811a806f021416e821f000900c60188e3700b60114079843d01fa03e4030825d0a2e00dc04782cf0ddd00c607e809b0062034e07e81f7021a079c71b80d101be232a04dc0fd0036023401840919536087c3438093009615ea046c0c91c6e03e407e892f28e24ca41bb865924760234048898b151e03bc1168104811b03e407e868701190246443830700f3052c03c405d8122021a024cc8d0a0100c600d804500965be40538e4b01b2394a00dc0c90072006c6a6805d01a203f4018818107da063c22b8c111ba20e0a00dc05d01a203f4002801b006201141c381d114120aac064972904020604024814c80bb03f402e8d4d00b605b426e818f131604340a582052d1a032404d81b901d9026e02280a7000244348bb825b03de466421a918480bb0604018801b00b603f402281d10372097404d825300ba00e407980d301da023c0be83a9057a053485b8f690e3a4182076c2530a2e039c83a40d386620e1c01c8de903ca034c2cb82df218644ac7bb914f04020b8a069c21f02b1026e064801e8093083c8fc80491f31006e02d80d30136011400d80e50696060419580a704c210f411340d381360f64072834b0062011400283a51c6e03440f2820101a603f405340d383020a741558289051e4c14091409b81a60e9404d40d3873603441d28074806300c4076804503a203fc069403181fa07dc086854f00620bc406884730b460e0a076c0c903ee007c12e805a81b3087c04940d7a4c21f5a043c10f00662ae404394a0818b087c02740c1843e015a043c21f2626013a010c0c101b20e9438a80d90cb6183c1c3808903ee0b9c10f80d7010e0794091806700721c8c2a0804f008a18140a68021120e166c6c68d572482057c04f80c50f72162c37d874124be2a9a06cc08903ee0b9c10f80d7010e07940918067009e0cbc4b580390e2a05fc0618605029a047401980131182241a06bc715006a272a060c715043e07c4b928655180e04d40d8408793e62b6a042c0d100af013c08780870e0e030402b87eb158a2acc0b3808501c2035c55a85e1179a104c46b8d2e81af18542c5870706220c22042c057021e021c3f58167009e162c56280c115661c1c188871511e210ac061809700e6101432d8ab505ce2ac41538abd1576183c333866b0bfe2afc249815280af021c060810f0e0e013c2c5803900ae1c54478842b012e01cc32c865b03ca016c2f4860f0c42021420280d703122e649e783ad0265035e0879479046a2dc2042c5fd0d66596c3d1405782c6043c383858b0622038402b85fd0d66206c30a80d7101a4bb4a73881d0f46199417f84c72ace072454e84050ead015e0768163021e162c1c3809f01ee126ca5080d9301a56b4106880d0abe0214015805725da1cb4b0d820a81ef043c383858b06222dac30a80f7101a204c292881c81ef043c9ca8d0111da2e8420297f317320d6c12840ed82c6043c2c580ed10b24bb4418827481db043c383858b062217f4359881b0c2a035c40692ed29ce207410487a30cca072417f9567098d03061598092810f2a6c159896b085a0384182804f021e162c18880c10fd6206c0b180870c2a1c440878039260e203440e865f27f64c52043c493092e021a06bd307021d03060b6871115360acc78c829d009e043c01c8127021e06240b3896b01c20c1438896d7300619bc33685e90c16039c48583b52bd625141ad836d28562e4a055c039087a1362029c87d00b5013e068804f0656014c00f804f01a2025c195804b00b6014c05580fd06ae0eac1ad84050072035c9c8887901820bec0ee87811b7e2b3a06bc04f0216034404b832b0096016c02980ab01fa0d5c1d5835b080a0d9c01c80d70182002ec03843b0015035e1ab80390122129418b8cf909bd03065fa80f71b7e1dc2055cacd003e0bbc17d8bcf01da00ca029c04f01fa013c068856d080a025c203816d0566093402d832b01ce4e0c0a3804b01ca00e417e8b0310721f0c39a801d01ea042c43c80ab087e124c1ef849f09be21fc00b802500a6103c0b384851022204c4278837018204040ee85c901ad0406ad286f917e502ae0688039009e0cac073887902021b842b68097090e523c20284070566093402d9383028e012c07282fd160620e43dc92652682042c9be847d0902371408380ab021104060278097080e0344159824d00b60cac0739383028e012c072803905fa2c0c41c87b924ca15b49a083cf066a042c35d846902020d8c3188405090e5fccaff842f0a8e0ffc46a80ab19c60f3426f40ab87d202040f3892d01562fd417d8ace82031014237404f82020324068809300b6040407380e5153605b4972931d2706045438a88f1054e01cc49e8869009e2fb45669479179d045607280d10072039c9c182fd2682042c759805b009604c420389f917363d74126835303ca07dc21287b92c2e3942080c0d102da045408094ed263a1f3a080c10b00b604ac098804b01a22a6c0b681370202) (q (ReplayFast.packedGroup 6 0x5aca03ac097009500560f280751bca060426f80cd0656001417381e500ea00540c084df03560e0c06c83a7025100566f2806d01ca060426f805b019a004400d8181002901d60c081e509be01d406680f703ca060426f8075120a0cac002829d00220aec16c92831ce618bc2d18433001a10a43fb821b060e19f43c740f783ca060426f8075019a012a076c42f001903360089351247e056a03ac32b0302079426f8075003622fc06683ef000a0b9c008830708220366480943c819b0cac03a81e50576060426f849107060fa409483bd05d901d60c081e500ea137a063d29f254e43c2021c04321fe349490f40c1840235aa05ec0bd04ae35a205ec0112226097488140b7802245bc129912c8133039404c40ab8036032c12e806a81474324aee916e813b004400d818102265be413b409b84ae443204cc43d0022145c6cd40018022000412e8253222d018602d8011003e095c89595d5228d014e1bd84f100b6004400d86b12df217dc40291fa801f0044131800e802300441ed8011087a014c00880e50302018404c803908661964055843913fa012c10f81ff013a13ea04cc06100a6016c00880e5015610e4159801f01b6098c918407f866a0a0c25482170a510186029832b0135014e008843d00b60044072801b0302014c1bd806101a21304055807f0b3e007a03fc0e508610186029837b002203440f28061050e0a14141843904f2232cad480fb0ae1018600882710575014e00880e500a603b4068405380b60044072822f0036060417381f909e210e421986590096034400281e504020b7400080531bda031c37b83230f5e1e541348061089208e48cb90d319fe38e2030c06101ca54cc5c4802d072e45da029c6590036067446580e10dc656a498e8637091a104a011d2bd0f9d004602d801101ce014c03f8181004602646f28407016e083c0518f5d0dbe025427040b78022008c04c84071bca016c029807f030202dc07d824d050a25cc7b3827903f90266008805300fe10ac04c80d9002201fc029818100b6039c00d8073054e067c12688a9263a077a04cc07f002200e402d80530036060405b80d503fe026404a8279073a264a05bc01b030208f4131823a8047016c00880e700fe02dc025802301460302011c011016e101c06680e700fe379402981810046035407d824f151a559c4b986df0d8e0f7c6b040b78022014c03f842b016e02f406cc5b32aae35dc33b8dc6817b01fc00880e7005e10ac547801b0196060401c82fd01b20e1c05e40d98132004205bc42b00b6039c00d818102360a9c98e819f294e22a2008c05b01ee014c03f801b043e001400892f32b0e00bc00f82f505ee0eac45f8b20802303dc029821f016e016c0c1800506f601fc00d81812e265cf4077859f05ee176c75e818d0a82004205bc053043e03dc03f80b7057600bc21840b780fe014c10f818101ee0dec3028283056e012c05b85db1d7a07fc03b8a8f01b102de03f805b03020dec30280b681ef014c03f801b0302087c01c80ed24762fec0ea81ff263a0c645bb809507a903b602d80050036060432c82dd01be3b8461740df824a4c746dd958b151d02de07680d880a7014c00d80d1016e025c20392bd049902de02980d109520cd402d837b00fe060430280df0096036405b80ec81df03bc0dd90a081df006c78940ed84c6006c2cf96f91e2e17dc85240df980e055206cc01b0302032cb8980bdadf20362029c07f01a2014c215840701260932029c1810036043463180568047016c05e8023030200e417e80530036062c3b680df04ba098c035908b1d0217da06fc7c10e66032caec838f2132396c8b240d98bee4232060d6f9017b1ab47af91a6816709e420f40a1880e01cc06e407f803601fc546899906560344050824d256a5a3415d84d5264a107c97a80b3043212ac1d58382814301fc19580d1017a028420380fb04f2275205ec07f053a016c173822f06560014af087af0f2a09a42f480d105060a140f28a8d0072060428280fb119609e4272811f0ae1028603f82831a0501fe03f809b85fe087c049824880ff07940fb805b045e0014068807f2476093495a84d5099a026c0508073117502861c3803903020bf400d8659123e0b74b9280a08137016c01c818105fa067c32c80bd05ba4664023843f247e124203fc0d1000a07940fb805b00720b9c11781810136039c17e807f070e01cc20382dd049e578418187af0f2a09a40238381018d011e00d806b1a6e0604050804711863acc05a8e508143006c03596f90bee41f203fc09b01ce0344002801b03ca07dc02d82e7045e03746f2824f0c4a543c06f82bd191a195c5bb86f7064e1ebc3d88795106e12ec00b807f01420aac1348119002600cc2b2868d10c1028601c818105fa080400d8d37021e062c2d787650b0a497c0e7887701420984875409b81a2006c0f280390182265c06c83ab01da069c06384ff01360e02076ce1f115a1ba4a0440d9818210d494185db2c022fec168843b091a006c4cb85e900b600e40c0860501a2080400281f71a6e0794173822f120a22fc00980330e12036410a82170dba057419387af0f2a09a415586b481b3006c0c0972503165be455c8b8b0eca32744bd40c181a2006c01c81810cb2141406c83ab01da069c063829101de0302076ce1f03b223a206cc05b000a) (ReplayFast.packedGroup 6 0x1e543bb87b301a20854185838700b60aec074828b083e09ac08185e9114e0d5c6468023002a3d4c80f80592a5a02e412540238002064c0e0401b8002413c05d9050802b3ac4000c0390001004632886490656085428184ab165222641d3400f860e512c4e884bc80170e1c0e988be8003004401181f703020004005802303ee00541ab80270022006c0c0805b005201b4296800f028e06ec4f580fb095900a6005802303ee00540f38357004e016c0c1802f0102006c1d5801f080a0f7c1ad8029043e001445e8c8d05ee0bd42068c1d164d009e01783870022006c0c096f90572016c5478b03019601b40304015804e0054011809503ee002c008801b0302016c01a806d001e051c0dd89eb06ce005c46680d0806b009c02d8183002a008c04a81e703ee002c008801b075610141ef8029043e0aec020826f005900a600d818125f20634b9e80ef300e1baa013c015004602540f381f700160e1cb7c8085043e09bc008801b0302016c15d8b0300da0eac2028036804700440c08027004600060e180e7002a0002011c02700160e1c00a802300e6023c04c97290069008e013802900b6002c1c381e5002a011c011821f00220604202804901ce00f40d482eb04ee535406140498022006c1d5937f0525008e01180d0808f061400d81810476096c1308046805300540f2802700160e1cb7c80850402087c002805b05ba02dc7be964d2606028a013c29d0016004400d818100b6009c0148015009207fc0178083043e13040ea8005010e01b40078109028d021e00d801f07560ba417b840506b6324c3d68d55025d020e04b802880eb19dc1834049801610140148049001600540f2818109be14b43248011024224e4208867709560b9427b95cb1c6901260c081e509be080400a802900b6009c0c1818500160e1c00d83ab044a006c0c0818d01de5cf422f88c88053009c02d801100360604014804900da003c0a381bb13d6145426081b1257a0a92024c181005207fc00a805b004e060c0c2800b070e006c06c801f0bd2095c1d5840506b65eec077973d11920d4c3dc92650092087c0ea80052d320f14646805d8e02215a024c1c90022013c6b5880b1b0644f2014c0110302079419584df057600a407584c901f6012401e81a7015a014e4a18306809307940c084df06560aec074801104f2512a01bc2ed005b512c057857c80530cac00d800b002a0aec074818103ca137c100802701f60eac2028029042a085c27f828b063a02b4016832d165100b618187f7025900a600d8181031a03bcb9e844f1191009e02d800b070e004400d81812df2009c04b9351057208041ab8d37005218141d5818b080a48fc3b2805322563e6492f860704ae012427e91a50ece17dc04181e520b6576c851402780160e1cb7c805b0302021410f8005002a00a401381ff03aa214c8d24029870e004400d818100da0bf453a9533005a0e74ae040278016021410f8005021e0384380829d05ce0c8c3d581e50036005469b82bb01d20c2c10083872df200440c0860503161d9492f80372a661d9c0128027005205943958103083e0eac20282150af900561ab800b8022060400a81f70016070c073843d000300440c0801b00b602ac00080bc8017005400582b903ee00bc02d805d012a079c008801b0302034403a8d11003e032c03681bb13d6010407884e680eb016c08080110036060407b80d100b6040400d80cd117d002e00a81f700ba079c0088de50096007c07d8075066a087c0088de5003e01d402d810101b2060c00d81810566021c6ce80330362002a043c01b03021a0478c818d01de5b14b9e407580b634449b3819880bb079c0fb805d005e10ac547800500ea2ae4a1c803280eb025c00d807501ca033418a407587b65aca02ec05b009601740258ab91bca07dc00282f5003d005600a80110036060402d8075010e070c05580bd01ce000600095d5185e06fc04d4087803601d469b805b002a00440c081e50116004c0438185013a0264073851703520bac13b827f0f721f0c3de925f0e7e209c06195dd29e22a4c0cb8d848187004428b90d704b642f204cc18503ca006c69b8181006a11240108353000a03443dc82ab0402497c04c409d80b606140f2801b1a6e06046f280352e4a11241a987b924be027410f802380364c740b68022813b37940688e53040202666369196810f022c03a805b002a004400d81812df209dc073931d0132181c9948087110d026600a805b00ea022cb7c8181002209dc21d809107d2394c1e98e6e811701d402d80150022006c0c0804b0132044c2f480e70476022c122923e813301d402d80150132039c04e40998096016c008801b0302022c04c816d0662030c1af40998036016c00881810116012c0f280d1120a03b4bd34075802a026402d401580ea0054008801b0302016c07f810500da15b40078b03028e0a94b7c8109837627aa082c075002a04140178033030207fc04b821f03aa539400f410581fe016c03a8181002a07fc6f28605020a087c0ea81078332007a082c0d100b6379406c801100360acc00f8257020a3ba400885f720e904160688d211b3a06c2080c0e5003e10f400740ff887a005402d80e501b3003c00f40758096060400a80110036016c0678075043e036407bc06d1606051c1c78f3c81b300bc00d818108ae))) (q (ReplayFast.packedGroup 6 0xe1c581814705fa005c0128351010220e43de88270f7249942a383cd05fa00a400695092a5611ac49683fe801b017c06180588013000c0728a0900da0bf41c3805b000e0cac1998407056609340a38b0310721ef4413801d165e03141b380f5079e07fc43f80b10842371467c8493085e005c202802501820d441ce81fd013e009c0a582e10cbe00240b3840f0bfe49fc03280e2801317fc3e692a705f60162003c0030752000c00a8007012a080c07a803c800f005402d800300da003401f857f0c6600141019383053a0394504838703fe142c05b80d50116032c0118035000e0134af08f6f006e00b42a984ab2bb205cc01587b30b9600ec32f87b90f52211414a92570d1a0024034847a802b000c01f852d0a4e00349c18a09054a140c25580950cee19d407d8015036900fe0018203001a03ec15d938301ea02e400a803d802e02740fe40158406010400b400d801a07dc001864905ce0a7402d80052bc21ebc3ca8061045e14b49c1801509ee080c0438a09083e010c04280e50f3e10bc33183e8802b14b42938649088e01d4255400d85ce0a7402d8003000a57843d7879500c208bc10181e52b1a03ec07580f50992003404e809a801b080c01e80ad0082014a001ca09001a0054001842b0042023a00ac03f002a003454d806300b603140498057055e0a8463d8537035e065c57b403f802a02fc006816d263a031402b972503e61f1c0f1803f06de0eaa05fc015001a05b498e92bd017d00565048002801b0034504800b0cb24e440068a090029013e1178060801b282400640118022013a000c0010519030e00080d680af080402b40938402024a05ed4a7009d02ee00081e8815b02b402740b992e6013a05bc457009d02ce6e8804e8163080416a40af9196013a055c00113850296100878c814708043e7409d84f2013a04dd44b009d026600095f6812f0874027408b8426013a043c219009d02162ce804e810700047f8407f80023ff203dc0011e8501e60008fee80e300047ff406f80023f1a030c00104c9017e000903880bb00047d640598002401a02ac0011f6101360008fb280930004800404783aa013a021c5a3009d01060d3804e80770004804403780023f7201ac001202500b6000900a8047000480840078002001a006c04d01a20014005800d00c6008c9c880df27261ebc3d8884f106e007c02d82f705ea21e426285a5081a238c46f8070804700040058ffc80370b74002400d83e2003400ac05b0002002c002808f05563ff2007c001000a034416e82011ffe3f1c7a18ff12bba1de42b5400d80b60004005800505ba3ff2005c0fd001a002c15c804a801b002c00a832b00be002c15c80150016016c001832b03e61f1c1598d87001a00cc24980130df60a741c185ad083e040c00d89430162003a00dc69702f100560058015094a0ccc1958003262a0c0436088f30ce210f41c185ad083e045c03781d30149005600582b300060cac01980150876006a00ac001003e1a5c6ec89012091003e00f83b705f617c42a18b1902ce57aa005c003001e00540f987c703c6034401188bf0016012c6a889048047000c02f833c802b000400a80cf05190056007800300b60cf408380d100ee0b6a006c00d07d20e0c1fd83bd1325003e00081f105ce000c02d829d000a03440fb95e103ca1ebc3bb879501ea09b413280b304f217a4117800f005a21ec15d801515320004146837f00461ad2016c017128601ec4d38306801f03d40f280d104e210cc21c8f71001e24142818426800703f40014027800208aa00ac02701a1000e016801500b6087c0279251099a13240f193910f8e0cd4195800305660ae41268085006a068424983870792076c5a7834d0f721ef492f8827081e00dc063858b0b5e2b4441e88310aa21e5c2c64037a29e096402140358656007a00ac003087600b415983350656000c00a805b043e02147d7824d0a5210e426d8243075500b614e800315320012013c99b1159000e001832b06660cd401381f30f8e0eac9c89251043e078c36084c909961334121843f05660ae4126845506c600b433f8d6106e6061a016c9611c7e0dbc02a402780060ccc19582b301ea087c0428027262a0c0433782d500ee137a013c001002a601cb9e838700b6009c21e923b0c0a407caf487bd104e49c46c29037031a28446b54027ae8a036c7d74003804e005402d80f5006e1f1c001939103c60eac016963708b100b600080d1000a0a7415d8035005a578411796a4806f009c0688005002a016c00f82f705ea00d401d811104e21e4c206889308ae0eac5938081078500d6068829d006e1b04a2b88f30bd21a1401a807917f500de00282f705ea10344498b090f2655d4593403580020a740028c8d27261ebc3ca94572b161a141178267071a5a6402e8dba804f00040688005002a016c14e82e703ca57843d7879504da09942f4822f004e03d40074027822258dc6b984bd0439003e0f280d105761a149ae800e802b009c2498015053a49440d9821f10c20012014c0011fb23f2406b8fd4804f00543e383ab0a3e07cc07d841d008201ec1f44015805200540fb80268053005401482b7247e0f6c1d5402981a2005415d81a7075d005600a82a5004f016c03f92bd247e0eac21e80011231005600a827104f90056000829d05ce0cac00295e10f5e) (q (ReplayFast.packedGroup 5 0x14086804b1bca080c00f91971f0a002c8694005800207c4001802f08560014019800d00b5001600081f1085600140178089000e002403587c727065acc54780511125003600282f72706007a005c08900d60064aee877f0e7a1f046c6916d07ae55148c84009800207c404480070006016c3e393830012012c00d8a9b018a024c00f8e4b055e0c92004c02f085600141558a8f2d661ad2000c00b00060004009800900b600e4003800d08562a6c4788033018a26cc37d83110126162c01080e71c1e3acc11d894b0d06183c934400d8002002402d800700060014006802f1b921ad41558078801b002c000800900b607941738203000a000c0098007054e4c740a18c8d27ba1ebc3ca800d0c0e24bc4e383a7012d003617380050d6a221c155804e8017002c00180010012016c003800d153623c44d980c90041003610181e50006353400480070192063ca3880ae80030024007842b0406003402d800700060a9c98e80bd0002037407388a8801f07dc0068009000600e400382a7263a050c13880bb0132074c1c183fd11a601f4289400b800600e4004842b028a080c017800701a6002c06480b718210036004800304e203244c580aa80170024001827101a60232004c04b000637940038009021a002a004c1e503ee000c0048d4d0096004c6f2804500b6001c07c80f307da063c018898b00664d8c00686870122031442483e711b2126c2ff81a31265003601c8e53060e01c4053807b2aee01ba004c00900063792004c04b0006001c004800b9ca601fa004c007263a000c95e8091018a05b405197248003033c000400781fa0dec005938306f6002c0018de5056e15b402d8005061618cc07380dd01ca0a7417e8007005e2cbc126814716060cec1c7801d0026372401995730e12008c01a80370d0617b43d5855f0a8a05dc05487b91ec21d8c30c881c800f0dec00580031bca15b410180f501f6004405983828007000c1d4800301ce016c00380032706028400480c5001a024c7ae400d8012031402d800700064e0c05080e505fe07940fb824f084a13d413b800301ca142c02d8009000e28241c380a500ae08ec759800d037a095405a805c801300241d480028013000c9c1805b0012001c00180e7038601cc0728a09070e001400d80a1040601c403c8083049e0bdc470804724821504037400d8a160bf41c381d100e2020c024807b00de15ac02a833b02ea1c7405a80670f8600ac5f7400983e2016c001800700e603945048387003601c407381e503ee2cdc007400780060ea400384a700064e0c004809503ce016c0018007080e0cac03682b3049a0394504807707be) (ReplayFast.packedGroup 0 0xc003800103e207d40f981e30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39585 : (runProg 6 (evenMask 217) (s39585,get4 s39585 0) p39585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h48 h52 h74 h76 h84 h86 h88 h102 h104 h106 h108
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39585 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,Z7237,(R u1 Z4 1)⟩,⟨Z1129,Z4686,Z7775,Z1129⟩,⟨(R u104 Z2013 104),Z5506,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u106 Z2994 106),(R Z6476 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z247,(R Z3980 u78 78),Z7337,Z247⟩,⟨Z1366,Z4851,Z1366,Z1366⟩,⟨Z2338,Z5657,Z2338,Z2338⟩,⟨Z3177,(R Z6690 u52 52),Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4222 u84 84),Z7567,(R (R u76 Z616 76) u108 108)⟩,⟨Z1530,(R Z5132 u78 78),Z1530,Z1530⟩,⟨(R u113 Z2576 113),Z5902,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3269 63),Z6829,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z864,Z4466,Z7665,Z864⟩,⟨Z1814,(R Z5263 u84 84),Z1814,Z1814⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6216 u108 108),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3525,Z6976,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,Z7255,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4753 u78 78),(R Z7833 u108 108),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2108 u42 42),(R Z5532 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),Z6528,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4030,(R Z7359 u52 52),(R u15 Z309 15)⟩,⟨Z1396,Z4893,Z1396,Z1396⟩,⟨(R u106 Z2380 106),Z5711,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3209,Z6749,Z3209,Z3209⟩⟩,⟨⟨(R Z692 u10 10),Z4328,Z7588,(R Z692 u10 10)⟩,⟨(R Z1627 u24 24),(R Z5156 u78 78),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6016,Z2645,Z2645⟩,⟨Z3321,(R Z6858 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z940,Z4515,(R Z7692 u108 108),Z940⟩,⟨Z1854,(R Z5302 u84 84),Z1854,Z1854⟩,⟨(R u127 Z2850 127),Z6256,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3593,Z7026,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3845,(R Z7283 u108 108),(R u65 Z130 65)⟩,⟨Z1257,(R Z4774 u84 84),Z1257,Z1257⟩,⟨Z2189,(R Z5564 u90 90),Z2189,Z2189⟩,⟨(R Z3096 u52 52),Z6566,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4142 u78 78),(R Z7418 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1464,(R (R Z5070 u78 78) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2515 49),Z5746,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3228,Z6770,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z743 79),(R Z4377 u90 90),(R Z7618 u108 108),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5212 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z6064,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3392,Z6904,Z3392,Z3392⟩⟩,⟨⟨(R (R Z992 u24 24) u52 52),Z4545,Z7721,(R (R Z992 u24 24) u52 52)⟩,⟨(R u102 Z1906 102),(R Z5430 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u88 Z2903 88),Z6312,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3639,(R Z7185 u52 52),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3875,(R Z7304 u52 52),(R (R Z190 u66 66) u84 84)⟩,⟨Z1303,(R Z4816 u90 90),Z1303,Z1303⟩,⟨(R u48 Z2247 48),Z5606,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3125 63),Z6628,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4186 u78 78),Z7444,(R Z429 u10 10)⟩,⟨Z1496,(R (R Z5107 u78 78) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2538 113),Z5823,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),Z6808,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4420 u90 90),(R Z7640 u52 52),(R u15 Z761 15)⟩,⟨Z1783,(R Z5236 u84 84),Z1783,Z1783⟩,⟨Z2764,Z6174,Z2764,Z2764⟩,⟨Z3465,Z6922,Z3465,Z3465⟩⟩,⟨⟨Z1075,Z4586,(R Z7743 u108 108),Z1075⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5462,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2955 113),Z6420,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3680,Z7218,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3747,Z7242,(R u1 Z12 1)⟩,⟨(R Z1151 u24 24),Z4698,(R (R Z7788 u52 52) u108 108),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5510 u90 90),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u106 Z3005 106),Z6486,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3998,Z7341,(R (R Z270 u22 22) u38 38)⟩,⟨Z1375,Z4857,Z1375,Z1375⟩,⟨Z2342,Z5662,Z2342,Z2342⟩,⟨Z3188,(R Z6702 u52 52),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),(R Z4242 u84 84),(R Z7573 u108 108),(R u15 Z621 15)⟩,⟨Z1553,(R Z5137 u78 78),Z1553,Z1553⟩,⟨(R u49 Z2606 49),Z5964,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3273 63),Z6835,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z886 u22 22),Z4474,(R Z7678 u108 108),(R Z886 u22 22)⟩,⟨Z1820,(R Z5271 u84 84),Z1820,Z1820⟩,⟨(R u63 Z2814 63),(R Z6224 u52 52),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3542,Z6981,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3814,(R Z7260 u108 108),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4757 u78 78),(R Z7845 u108 108),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2135 u73 73),(R Z5539 u90 90),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u127 Z3057 127),Z6538,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4042,Z7375,(R u79 Z335 79)⟩,⟨Z1403,Z4901,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5716,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,Z6754,Z3215,Z3215⟩⟩,⟨⟨(R Z696 u10 10),Z4340,Z7593,(R Z696 u10 10)⟩,⟨(R Z1631 u24 24),(R Z5178 u78 78),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2684,Z6026,Z2684,Z2684⟩,⟨Z3326,(R Z6869 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z961,Z4523,Z7697,Z961⟩,⟨(R u104 Z1863 104),(R Z5310 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6276 u108 108),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3613,Z7033,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z148,Z3854,(R Z7287 u52 52),Z148⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z4781 u84 84),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2197,(R Z5575 u90 90),Z2197,Z2197⟩,⟨Z3106,(R Z6584 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u104 Z386 104),(R Z4152 u78 78),Z7424,(R u104 Z386 104)⟩,⟨Z1470,(R Z5090 u78 78),Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z5762,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),Z6778,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4390 u90 90),(R Z7626 u108 108),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5220 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6080,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3397,Z6908,Z3397,Z3397⟩⟩,⟨⟨Z1023,Z4552,(R Z7726 u108 108),Z1023⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5440,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6332 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3645,Z7191,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3881,Z7321,(R u1 Z201 1)⟩,⟨(R Z1311 u10 10),(R Z4824 u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5615,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3137 63),(R Z6664 u52 52),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4194 u84 84),(R Z7450 u52 52),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1501,(R (R Z5113 u78 78) u90 90),Z1501,Z1501⟩,⟨(R u49 Z2546 49),Z5837,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),(R Z6815 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4427,Z7646,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1791,(R Z5245 u84 84),Z1791,Z1791⟩,⟨(R (R Z2778 u22 22) u38 38),Z6186,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3491,(R Z6929 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z4632,Z7755,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u102 Z1975 102),Z5470,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2965,(R Z6438 u52 52),Z2965,Z2965⟩,⟨Z3688,(R Z7224 u52 52),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,Z7246,(R u65 Z26 65)⟩,⟨(R u88 Z1158 88),Z4708,Z7793,(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5519 u90 90),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3023 63),Z6496,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4006,(R Z7348 u108 108),(R u86 Z276 86)⟩,⟨Z1382,Z4865,Z1382,Z1382⟩,⟨Z2347,Z5682,Z2347,Z2347⟩,⟨Z3196,Z6712,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),(R Z4250 u84 84),Z7577,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5143 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z5980,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3294 127),(R Z6843 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4494,(R Z7682 u52 52),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5276 u84 84),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u63 Z2826 63),Z6234,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3563,Z6991,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,Z7264,(R u65 Z115 65)⟩,⟨Z1236,(R Z4765 u78 78),(R Z7850 u52 52),Z1236⟩,⟨(R u106 Z2170 106),(R Z5545 u90 90),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3068,Z6548,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4122 u78 78) u84 84),(R Z7392 u52 52),(R u79 Z344 79)⟩,⟨Z1412,(R (R (R Z5059 u78 78) u84 84) u90 90),Z1412,Z1412⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z5730,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3220,(R Z6761 u52 52),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z728 15),Z4358,Z7599,(R u15 Z728 15)⟩,⟨(R u88 Z1647 88),(R Z5184 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2694,Z6038,Z2694,Z2694⟩,⟨Z3353,(R Z6876 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z965 u84 84),Z4533,Z7703,(R Z965 u84 84)⟩,⟨Z1886,(R Z5419 u90 90),Z1886,Z1886⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6284 u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3617,Z7176,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R Z7291 u52 52),Z160⟩,⟨Z1289,Z4802,Z1289,Z1289⟩,⟨Z2204,(R Z5580 u90 90),Z2204,Z2204⟩,⟨Z3115,Z6596,Z3115,Z3115⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4168 u78 78),(R Z7429 u108 108),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1480,(R Z5096 u78 78),Z1480,Z1480⟩,⟨(R u113 Z2529 113),Z5776,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),Z6783,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4404 u90 90),(R Z7631 u52 52),(R u79 Z751 79)⟩,⟨(R Z1735 u38 38),(R (R Z5224 u84 84) u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2738 113),Z6086,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3452,Z6913,Z3452,Z3452⟩⟩,⟨⟨(R Z1046 u22 22),Z4572,(R Z7731 u52 52),(R Z1046 u22 22)⟩,⟨(R u102 Z1958 102),Z5449,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2930 49),Z6348,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3654,Z7196,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3886,(R Z7327 u108 108),(R u65 Z226 65)⟩,⟨Z1343,Z4836,Z1343,Z1343⟩,⟨Z2304,Z5638,Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R Z6674 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4202 u84 84),(R Z7465 u52 52),(R u79 Z557 79)⟩,⟨Z1507,(R Z5121 u78 78),Z1507,Z1507⟩,⟨(R u49 Z2550 49),Z5860,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),Z6820,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4446,Z7651,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1799,(R Z5250 u84 84),Z1799,Z1799⟩,⟨(R u86 Z2788 86),Z6194,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3498,Z6962,Z3498,Z3498⟩⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),Z4644,(R (R Z7760 u52 52) u108 108),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5483,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2978,Z6450,Z2978,Z2978⟩,⟨Z3716,Z7228,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,Z7251,(R u1 Z36 1)⟩,⟨(R u88 Z1165 88),Z4728,(R Z7808 u108 108),(R u88 Z1165 88)⟩,⟨Z2095,(R Z5526 u90 90),Z2095,Z2095⟩,⟨(R u63 Z3035 63),(R Z6516 u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z300,Z4018,Z7352,Z300⟩,⟨Z1392,Z4878,Z1392,Z1392⟩,⟨Z2358,Z5705,Z2358,Z2358⟩,⟨Z3200,Z6720,Z3200,Z3200⟩⟩,⟨⟨Z679,(R Z4316 u90 90),Z7584,Z679⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5151 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z5992,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R Z3316 u112 112),(R Z6851 u108 108),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z924,Z4508,(R Z7686 u52 52),Z924⟩,⟨Z1847,(R Z5291 u84 84),Z1847,Z1847⟩,⟨(R u127 Z2841 127),Z6248,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3575,(R Z6998 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7270,(R u65 Z126 65)⟩,⟨Z1247,(R (R Z4770 u84 84) u90 90),Z1247,Z1247⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5550 u90 90),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R Z3092 u52 52),(R Z6558 u52 52),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z354,(R (R Z4134 u78 78) u90 90),(R Z7396 u52 52),Z354⟩,⟨(R u76 Z1439 76),(R (R Z5063 u78 78) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z5741,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3224,Z6766,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z735 15),(R Z4370 u90 90),Z7604,(R u15 Z735 15)⟩,⟨Z1659,(R Z5192 u78 78),Z1659,Z1659⟩,⟨(R Z2698 u84 84),Z6054,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3373,(R Z6881 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z972,Z4541,(R Z7709 u52 52),Z972⟩,⟨Z1897,(R Z5425 u90 90),Z1897,Z1897⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6292,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3632,Z7180,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3866,Z7296,(R Z167 u12 12)⟩,⟨Z1295,Z4812,Z1295,Z1295⟩,⟨(R Z2237 u108 108),Z5587,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),(R Z6612 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4180 u78 78),Z7434,(R u1 Z421 1)⟩,⟨Z1492,(R (R Z5102 u78 78) u90 90),Z1492,Z1492⟩,⟨(R u113 Z2533 113),Z5782,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),(R Z6790 u52 52),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4412 u90 90),Z7635,(R u79 Z755 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5230 u84 84) u90 90),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2745 113),Z6094,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3458,Z6917,Z3458,Z3458⟩⟩,⟨⟨(R u86 Z1053 86),Z4580,(R Z7738 u52 52),(R u86 Z1053 86)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5456,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2946 113),Z6408,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3665,Z7200,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3923,Z7331,(R u65 Z237 65)⟩,⟨Z1357,Z4846,Z1357,Z1357⟩,⟨(R Z2318 u47 47),Z5650,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3164 127),(R Z6682 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4211 u84 84),(R Z7481 u108 108),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1516,(R Z5126 u78 78),Z1516,Z1516⟩,⟨(R u113 Z2570 113),Z5867,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),Z6825,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4458,Z7659,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1810,(R Z5257 u84 84),Z1810,Z1810⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6204,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3517,Z6970,Z3517,Z3517⟩⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z4675,(R Z7766 u52 52),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 Z2006 104),Z5497,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2989 u42 42),Z6460,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3726,(R Z7233 u108 108),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7238,(R u1 Z5 1)⟩,⟨Z1141,Z4688,(R Z7782 u108 108),Z1141⟩,⟨Z2029,Z5507,Z2029,Z2029⟩,⟨(R u106 Z2997 106),Z6480,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z249,(R Z3982 u84 84),(R Z7338 u108 108),Z249⟩,⟨Z1369,Z4853,Z1369,Z1369⟩,⟨Z2339,Z5658,Z2339,Z2339⟩,⟨Z3182,(R Z6692 u52 52),Z3182,Z3182⟩⟩,⟨⟨Z618,(R Z4224 u84 84),Z7568,Z618⟩,⟨(R u86 Z1535 86),(R Z5133 u78 78),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2577 113),Z5954,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6830,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z878,Z4468,(R Z7673 u108 108),Z878⟩,⟨Z1815,(R Z5265 u84 84),Z1815,Z1815⟩,⟨Z2806,Z6218,Z2806,Z2806⟩,⟨Z3536,(R Z6977 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,Z7256,(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4754 u78 78) u90 90),(R Z7836 u108 108),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2110 106),(R Z5534 u90 90),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),Z6530,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4032,Z7360,(R u15 Z320 15)⟩,⟨Z1398,Z4895,Z1398,Z1398⟩,⟨(R u102 Z2382 102),Z5712,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3210,Z6751,Z3210,Z3210⟩⟩,⟨⟨(R Z693 u10 10),Z4330,Z7589,(R Z693 u10 10)⟩,⟨(R Z1628 u24 24),(R Z5166 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2678,(R Z6018 u52 52),Z2678,Z2678⟩,⟨Z3323,Z6859,Z3323,Z3323⟩⟩,⟨⟨Z941,Z4516,Z7693,Z941⟩,⟨(R u104 Z1856 104),(R Z5304 u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2852 127),Z6260,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3595,(R Z7027 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3847,(R (R Z7284 u52 52) u108 108),Z139⟩,⟨Z1259,(R Z4776 u84 84),Z1259,Z1259⟩,⟨Z2191,(R Z5565 u90 90),Z2191,Z2191⟩,⟨(R Z3097 u52 52),Z6568,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4144 u78 78),(R Z7420 u52 52),(R (R Z377 u24 24) u40 40)⟩,⟨Z1465,(R (R Z5071 u78 78) u84 84),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z5750,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3229,(R Z6774 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z744 79),(R Z4378 u90 90),Z7622,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5214 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),Z6068,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3393,Z6905,Z3393,Z3393⟩⟩,⟨⟨(R (R Z993 u24 24) u52 52),Z4546,(R Z7723 u108 108),(R (R Z993 u24 24) u52 52)⟩,⟨Z1911,Z5431,Z1911,Z1911⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6316,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3641,Z7186,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z3878,Z7305,Z194⟩,⟨Z1306,(R Z4820 u90 90),Z1306,Z1306⟩,⟨(R u48 Z2248 48),Z5607,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3126 63),(R Z6654 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z512,(R Z4187 u78 78),Z7445,Z512⟩,⟨Z1497,(R (R Z5109 u78 78) u90 90),Z1497,Z1497⟩,⟨(R u113 Z2539 113),Z5825,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),Z6809,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4422,Z7641,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1787,(R Z5237 u84 84),Z1787,Z1787⟩,⟨(R Z2774 u38 38),Z6176,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3467,Z6924,Z3467,Z3467⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z4588,Z7744,(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u102 Z1967 102),Z5463,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2956 113),Z6428,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3683,Z7221,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7243 u108 108),(R u1 Z16 1)⟩,⟨(R Z1153 u24 24),Z4700,(R Z7789 u108 108),(R Z1153 u24 24)⟩,⟨(R u104 Z2062 104),(R Z5511 u90 90),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3008 106),Z6488,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4000,Z7342,(R (R Z271 u22 22) u38 38)⟩,⟨Z1376,Z4858,Z1376,Z1376⟩,⟨Z2343,Z5669,Z2343,Z2343⟩,⟨Z3191,(R Z6704 u52 52),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z622 15),(R Z4244 u84 84),Z7574,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5138 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2608 49),Z5966,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6836 u52 52),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4476,(R (R Z7679 u52 52) u108 108),(R Z887 u22 22)⟩,⟨Z1822,(R Z5272 u84 84),Z1822,Z1822⟩,⟨(R u63 Z2815 63),Z6228,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3553,Z6983,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,Z7261,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4758 u78 78),(R (R Z7846 u52 52) u108 108),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2167 106),(R Z5540 u90 90),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3061 127),Z6540,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4044,(R (R Z7389 u52 52) u108 108),(R u79 Z340 79)⟩,⟨Z1405,Z4902,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5726,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3216,Z6755,Z3216,Z3216⟩⟩,⟨⟨(R Z697 u10 10),Z4346,(R Z7594 u52 52),(R Z697 u10 10)⟩,⟨(R u88 Z1643 88),(R Z5180 u78 78),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2685,Z6028,Z2685,Z2685⟩,⟨Z3327,Z6870,Z3327,Z3327⟩⟩,⟨⟨Z962,Z4524,(R Z7700 u108 108),Z962⟩,⟨(R Z1868 u108 108),(R Z5311 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6278,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3614,(R Z7035 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z153,Z3858,Z7288,Z153⟩,⟨(R Z1283 u90 90),(R Z4782 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2198,(R Z5576 u90 90),Z2198,Z2198⟩,⟨Z3108,Z6588,Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4158 u78 78),Z7425,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1471,(R Z5091 u78 78),Z1471,Z1471⟩,⟨(R u113 Z2526 113),Z5766,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),Z6780,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4392 u90 90),(R Z7627 u52 52),(R u79 Z748 79)⟩,⟨Z1712,(R Z5221 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z6081 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3399,Z6909,Z3399,Z3399⟩⟩,⟨⟨Z1038,Z4560,(R Z7727 u52 52),Z1038⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5441,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2921 49),Z6336,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3647,Z7192,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3882,Z7322,(R u1 Z213 1)⟩,⟨(R Z1313 u10 10),(R Z4825 u90 90),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2295,Z5616,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6668,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4195 u84 84),Z7452,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1503,(R (R Z5114 u78 78) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z5854,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),Z6817,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4428,(R Z7647 u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1796,(R Z5246 u84 84),Z1796,Z1796⟩,⟨(R (R Z2779 u22 22) u38 38),Z6188,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3493,Z6931,Z3493,Z3493⟩⟩,⟨⟨(R u86 Z1107 86),Z4638,Z7757,(R u86 Z1107 86)⟩,⟨Z1977,Z5471,Z1977,Z1977⟩,⟨Z2969,(R Z6440 u52 52),Z2969,Z2969⟩,⟨Z3697,Z7225,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,Z7247,(R u65 Z27 65)⟩,⟨(R u88 Z1159 88),Z4722,(R Z7794 u52 52),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5520 u90 90),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3024 63),Z6497,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4007,Z7349,(R u102 Z277 102)⟩,⟨Z1388,Z4866,Z1388,Z1388⟩,⟨Z2348,Z5686,Z2348,Z2348⟩,⟨Z3197,Z6714,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),(R Z4252 u84 84),Z7578,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5145 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),Z5986,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R Z6845 u52 52),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z917,Z4502,Z7683,Z917⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5286 u84 84),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u127 Z2834 127),Z6242,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3564,Z6992,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,Z7266,(R u65 Z116 65)⟩,⟨Z1238,(R Z4766 u78 78),(R Z7852 u52 52),Z1238⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5546 u90 90),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3071,(R Z6549 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4124 u78 78) u84 84),Z7393,(R u79 Z346 79)⟩,⟨(R u76 Z1426 76),(R (R Z5060 u78 78) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z5731,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3221,Z6762,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z729 15),Z4362,(R Z7600 u108 108),(R u15 Z729 15)⟩,⟨(R u88 Z1649 88),(R Z5185 u78 78),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2695 u84 84),Z6040,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3357,(R Z6877 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z966 u84 84),Z4534,Z7704,(R Z966 u84 84)⟩,⟨(R Z1893 u38 38),(R Z5420 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2886,Z6286,Z2886,Z2886⟩,⟨Z3618,Z7177,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3862,Z7292,(R Z163 u12 12)⟩,⟨Z1290,Z4807,Z1290,Z1290⟩,⟨(R Z2214 u47 47),(R Z5584 u90 90),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3118 u108 108),Z6600,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4170 u78 78),(R Z7431 u52 52),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1483,(R Z5099 u78 78),Z1483,Z1483⟩,⟨(R u113 Z2530 113),Z5778,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3245 63),Z6785,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4409 u90 90),Z7632,(R u79 Z752 79)⟩,⟨(R Z1736 u42 42),(R (R Z5225 u84 84) u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2739 113),Z6088,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3454,(R Z6914 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R Z1048 u22 22),Z4577,Z7733,(R Z1048 u22 22)⟩,⟨(R u102 Z1959 102),Z5451,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2932 49),Z6402,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3656,(R Z7197 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3903 u78 78),Z7328,(R u65 Z227 65)⟩,⟨Z1349,Z4838,Z1349,Z1349⟩,⟨Z2312,Z5640,Z2312,Z2312⟩,⟨(R u127 Z3154 127),(R (R Z6678 u52 52) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4206 u84 84),Z7478,(R u76 (R u74 Z593 74) 76)⟩,⟨Z1510,(R Z5122 u78 78),Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z5861,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3262 127),Z6821,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4448,Z7652,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1800,(R Z5253 u84 84),Z1800,Z1800⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6196,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3505,(R Z6966 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z4646,(R Z7761 u108 108),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5486,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2980,Z6452,Z2980,Z2980⟩,⟨Z3719,Z7229,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3765,(R Z7252 u108 108),(R u1 Z38 1)⟩,⟨Z1168,Z4730,(R Z7811 u108 108),Z1168⟩,⟨Z2096,(R Z5529 u90 90),Z2096,Z2096⟩,⟨(R u63 Z3036 63),Z6520,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4020,Z7353,(R u15 Z302 15)⟩,⟨Z1393,Z4889,Z1393,Z1393⟩,⟨(R u48 Z2364 48),Z5706,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3201,Z6721,Z3201,Z3201⟩⟩,⟨⟨Z680,Z4318,(R Z7585 u52 52),Z680⟩,⟨Z1606,(R Z5152 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z5996,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R Z6853 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z934,Z4510,Z7687,Z934⟩,⟨Z1848,(R Z5298 u84 84),Z1848,Z1848⟩,⟨(R u127 Z2846 127),Z6250,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3579,(R Z7004 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R Z7278 u108 108),(R u65 Z127 65)⟩,⟨Z1248,(R Z4771 u84 84),Z1248,Z1248⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5560 u90 90),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R Z3093 u52 52),(R Z6560 u52 52),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z364,(R (R Z4136 u78 78) u90 90),Z7397,Z364⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5065 u78 78) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2510 49),Z5742,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3225,Z6767,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z738 15),(R Z4371 u90 90),(R Z7607 u108 108),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5208 u84 84) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2699 u84 84),Z6056,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3375,(R Z6882 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z973,Z4542,Z7711,Z973⟩,⟨(R u102 Z1899 102),(R Z5426 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u104 Z2897 104),Z6300,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3633,Z7182,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3868,Z7297,(R u76 Z172 76)⟩,⟨Z1297,(R Z4813 u90 90),Z1297,Z1297⟩,⟨(R Z2238 u108 108),Z5598,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),Z6616,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4182 u78 78),Z7436,(R u1 Z423 1)⟩,⟨Z1493,(R (R Z5103 u78 78) u90 90),Z1493,Z1493⟩,⟨(R u113 Z2534 113),Z5786,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),Z6791,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4414 u90 90),Z7637,(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5232 u84 84) u90 90),Z1765,Z1765⟩,⟨Z2750,Z6100,Z2750,Z2750⟩,⟨Z3460,Z6919,Z3460,Z3460⟩⟩,⟨⟨(R u86 Z1057 86),Z4582,Z7739,(R u86 Z1057 86)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5458,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2947 113),Z6410,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3666,Z7215,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3927,Z7332,(R u65 Z238 65)⟩,⟨Z1361,Z4847,Z1361,Z1361⟩,⟨(R Z2319 u47 47),Z5652,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3165 127),(R Z6684 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4212 u84 84),(R Z7482 u108 108),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1519,(R Z5127 u78 78),Z1519,Z1519⟩,⟨(R u113 Z2571 113),Z5868,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3266 63),(R Z6826 u52 52),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4460,Z7661,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1811,(R Z5258 u84 84),Z1811,Z1811⟩,⟨(R u102 Z2796 102),Z6210,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3521,Z6971,Z3521,Z3521⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z4676,(R Z7767 u52 52),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2007 104),Z5498,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2990 u42 42),Z6472,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3729,Z7234,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7239,(R u1 Z6 1)⟩,⟨Z1142,Z4690,Z7786,Z1142⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5508,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3002,(R Z6482 u52 52),Z3002,Z3002⟩⟩,⟨⟨Z258,(R Z3994 u90 90),Z7339,Z258⟩,⟨Z1370,Z4854,Z1370,Z1370⟩,⟨Z2340,Z5660,Z2340,Z2340⟩,⟨Z3184,Z6696,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z619 15),(R Z4230 u84 84),Z7569,(R u15 Z619 15)⟩,⟨(R u86 Z1541 86),(R Z5135 u78 78),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2593,Z5956,Z2593,Z2593⟩,⟨(R u63 Z3271 63),Z6831,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z879,Z4470,(R Z7675 u52 52),Z879⟩,⟨Z1817,(R Z5266 u84 84),Z1817,Z1817⟩,⟨(R u63 Z2808 63),Z6220,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3539,(R Z6979 u52 52),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3810,Z7257,Z88⟩,⟨(R u88 Z1216 88),(R Z4755 u78 78),(R (R Z7843 u52 52) u108 108),(R u88 Z1216 88)⟩,⟨(R u106 Z2112 106),(R Z5536 u90 90),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),Z6532,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4038,Z7361,(R u79 Z328 79)⟩,⟨Z1399,Z4896,Z1399,Z1399⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5714,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3213,Z6752,Z3213,Z3213⟩⟩,⟨⟨(R Z694 u10 10),Z4332,Z7591,(R Z694 u10 10)⟩,⟨Z1629,(R Z5170 u78 78),Z1629,Z1629⟩,⟨Z2679,(R Z6020 u52 52),Z2679,Z2679⟩,⟨Z3324,(R Z6860 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z943,Z4521,(R Z7694 u52 52),Z943⟩,⟨(R u104 Z1857 104),(R Z5305 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2855,Z6264,Z2855,Z2855⟩,⟨Z3596,(R (R Z7028 u52 52) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3848,(R Z7285 u108 108),Z141⟩,⟨Z1260,(R Z4778 u84 84),Z1260,Z1260⟩,⟨Z2192,(R Z5572 u90 90),Z2192,Z2192⟩,⟨Z3099,Z6572,Z3099,Z3099⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4146 u78 78),Z7422,(R (R Z378 u24 24) u40 40)⟩,⟨Z1467,(R (R Z5072 u78 78) u84 84),Z1467,Z1467⟩,⟨(R u49 Z2520 49),Z5751,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3232 63),(R Z6776 u52 52),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4380 u90 90),(R Z7623 u108 108),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5217 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),Z6070,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3394,Z6906,Z3394,Z3394⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),Z4548,(R (R Z7724 u52 52) u108 108),(R (R Z995 u24 24) u52 52)⟩,⟨Z1923,Z5433,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6328,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3642,Z7187,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3879,Z7306,(R u1 Z199 1)⟩,⟨(R Z1309 u10 10),(R Z4821 u90 90),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2250,Z5611,Z2250,Z2250⟩,⟨(R u63 Z3127 63),(R Z6656 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4188 u78 78),(R Z7448 u108 108),(R u15 Z531 15)⟩,⟨Z1499,(R (R Z5110 u78 78) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2540 113),Z5826,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),(R Z6813 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4424,Z7642,(R u15 Z766 15)⟩,⟨Z1788,(R Z5239 u84 84),Z1788,Z1788⟩,⟨(R (R Z2776 u22 22) u38 38),Z6182,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3488,(R Z6927 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z4626,(R Z7745 u52 52),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u102 Z1968 102),Z5465,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2958 113),(R Z6430 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3684,(R Z7222 u108 108),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7244,(R u1 Z18 1)⟩,⟨(R Z1154 u24 24),Z4704,(R Z7790 u108 108),(R Z1154 u24 24)⟩,⟨(R u104 Z2063 104),(R Z5515 u90 90),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3013 u90 90),Z6492,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4002,Z7343,(R (R Z272 u22 22) u38 38)⟩,⟨Z1377,Z4862,Z1377,Z1377⟩,⟨Z2344,Z5670,Z2344,Z2344⟩,⟨Z3194,(R Z6706 u52 52),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z631 15),(R Z4246 u84 84),(R Z7575 u52 52),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5140 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z5968,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3291 127),Z6837,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z888,Z4482,(R Z7680 u108 108),Z888⟩,⟨Z1827,(R Z5274 u84 84),Z1827,Z1827⟩,⟨(R u63 Z2821 63),Z6230,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3557,Z6986,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R Z7262 u52 52),(R u1 Z92 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4762 u78 78),(R (R Z7847 u52 52) u108 108),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2168 106),(R Z5541 u90 90),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3062 127),Z6545,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4046,(R Z7390 u108 108),(R u79 Z341 79)⟩,⟨Z1407,Z4903,Z1407,Z1407⟩,⟨(R u48 Z2466 48),Z5727,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3217,(R Z6759 u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z726 15),Z4348,Z7595,(R u15 Z726 15)⟩,⟨Z1645,(R Z5181 u78 78),Z1645,Z1645⟩,⟨Z2687,Z6034,Z2687,Z2687⟩,⟨Z3351,(R Z6874 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z963,Z4530,Z7701,Z963⟩,⟨Z1871,(R Z5312 u84 84),Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u40 40),Z6280,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3615,Z7173,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z154,Z3859,Z7289,Z154⟩,⟨(R (R Z1285 u73 73) u90 90),(R Z4783 u84 84),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2199,(R Z5578 u90 90),Z2199,Z2199⟩,⟨Z3110,(R Z6590 u52 52),Z3110,Z3110⟩⟩,⟨⟨(R u88 Z391 88),(R Z4160 u78 78),Z7426,(R u88 Z391 88)⟩,⟨Z1478,(R Z5092 u78 78),Z1478,Z1478⟩,⟨(R u113 Z2527 113),Z5767,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),Z6781,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4400 u90 90),Z7629,(R u79 Z749 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5222 u84 84) u90 90),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),(R Z6082 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3403,Z6911,Z3403,Z3403⟩⟩,⟨⟨(R Z1044 u22 22),Z4566,Z7729,(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5443,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6338 u52 52),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3649,Z7193,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,Z7324,(R u65 Z221 65)⟩,⟨(R Z1314 u10 10),Z4827,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2300,Z5626,Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z6669,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4198 u84 84) u90 90),(R Z7458 u52 52),(R u79 Z555 79)⟩,⟨Z1504,(R Z5116 u78 78),Z1504,Z1504⟩,⟨(R u49 Z2548 49),Z5855,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),Z6818,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4432,(R Z7649 u52 52),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1797,(R Z5247 u84 84),Z1797,Z1797⟩,⟨Z2781,Z6190,Z2781,Z2781⟩,⟨Z3495,Z6959,Z3495,Z3495⟩⟩,⟨⟨(R u86 Z1108 86),Z4640,Z7758,(R u86 Z1108 86)⟩,⟨Z1989,Z5472,Z1989,Z1989⟩,⟨Z2972,Z6444,Z2972,Z2972⟩,⟨Z3701,Z7226,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,Z7248,(R u65 Z29 65)⟩,⟨(R u88 Z1161 88),Z4724,(R Z7795 u52 52),(R u88 Z1161 88)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5521 u90 90),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u63 Z3025 63),Z6512,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4008,(R Z7350 u52 52),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1389,Z4867,Z1389,Z1389⟩,⟨(R u48 Z2351 48),Z5700,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3198,Z6715,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),(R Z4314 u90 90),Z7580,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5146 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),Z5988,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3297 127),Z6846,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z922,Z4504,Z7684,Z922⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5289 u84 84),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u127 Z2837 127),Z6244,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3566,Z6995,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R Z7267 u108 108),(R u65 Z117 65)⟩,⟨Z1241,(R Z4767 u78 78),Z1241,Z1241⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5548 u90 90),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3083,(R Z6552 u108 108),Z3083,Z3083⟩⟩,⟨⟨Z349,(R Z4130 u78 78),Z7394,Z349⟩,⟨Z1427,(R (R Z5061 u78 78) u84 84),Z1427,Z1427⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5738,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3222,Z6763,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z731 15),Z4364,Z7601,(R u15 Z731 15)⟩,⟨(R u88 Z1650 88),(R Z5190 u78 78),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2696 u84 84),Z6042,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3359,(R Z6878 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R Z967 u84 84),Z4535,Z7706,(R Z967 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5421 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u104 Z2891 104),Z6288,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3619,Z7178,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3863,Z7294,Z164⟩,⟨Z1292,Z4808,Z1292,Z1292⟩,⟨Z2229,(R Z5585 u90 90),Z2229,Z2229⟩,⟨Z3119,Z6608,Z3119,Z3119⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4172 u78 78),Z7432,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1490,(R Z5100 u78 78),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z5780,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6788 u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4410 u90 90),Z7633,(R u79 Z753 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5227 u84 84) u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R Z6090 u52 52),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3455,Z6915,Z3455,Z3455⟩⟩,⟨⟨(R u86 Z1051 86),Z4578,Z7735,(R u86 Z1051 86)⟩,⟨(R u102 Z1960 102),Z5452,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2940 113),Z6404,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3661,Z7198,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3907 u84 84),(R Z7329 u52 52),(R u65 Z232 65)⟩,⟨Z1355,Z4843,Z1355,Z1355⟩,⟨Z2313,Z5641,Z2313,Z2313⟩,⟨(R u127 Z3162 127),(R (R Z6680 u52 52) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4209 u84 84),(R Z7479 u108 108),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1512,(R Z5124 u78 78),Z1512,Z1512⟩,⟨(R u113 Z2568 113),Z5862,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),Z6823,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4450,(R Z7655 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R Z5255 u84 84),Z1808,Z1808⟩,⟨(R u102 Z2793 102),Z6200,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3508,Z6967,Z3508,Z3508⟩⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),Z4648,(R Z7762 u108 108),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5487,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2983,Z6454,Z2983,Z2983⟩,⟨Z3721,Z7230,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3769,Z7253,(R u1 Z39 1)⟩,⟨Z1181,Z4732,(R Z7812 u52 52),Z1181⟩,⟨(R Z2104 u42 42),(R Z5530 u90 90),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6522 u52 52),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4026,(R Z7357 u108 108),(R u15 Z305 15)⟩,⟨Z1394,Z4891,Z1394,Z1394⟩,⟨(R (R Z2373 u38 38) u42 42),Z5707,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3203,(R Z6728 u52 52),Z3203,Z3203⟩⟩,⟨⟨Z687,Z4322,Z7586,Z687⟩,⟨Z1618,(R Z5154 u78 78),Z1618,Z1618⟩,⟨(R u113 Z2635 113),Z6008,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,Z6854,Z3318,Z3318⟩⟩,⟨⟨Z935,Z4512,Z7688,Z935⟩,⟨(R u104 Z1850 104),(R Z5300 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2847 127),Z6252,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3589,(R Z7006 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,Z7281,(R u65 Z128 65)⟩,⟨Z1254,(R Z4772 u84 84),Z1254,Z1254⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5561 u90 90),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3094,Z6562,Z3094,Z3094⟩⟩,⟨⟨(R Z374 u24 24),(R Z4138 u78 78),Z7411,(R Z374 u24 24)⟩,⟨Z1447,(R (R Z5067 u78 78) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z5744,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3226,Z6768,Z3226,Z3226⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4374 u90 90),(R Z7609 u52 52),(R (R u15 Z741 15) u47 47)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5210 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6058,Z2700,Z2700⟩,⟨Z3378,Z6901,Z3378,Z3378⟩⟩,⟨⟨Z978,Z4543,(R Z7718 u108 108),Z978⟩,⟨(R u102 Z1901 102),(R Z5428 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u88 Z2898 88),Z6304,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3635,(R Z7183 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3873,Z7299,(R u76 Z176 76)⟩,⟨Z1299,(R Z4814 u90 90),Z1299,Z1299⟩,⟨(R Z2240 u108 108),Z5603,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),(R Z6618 u52 52),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4184 u78 78),(R Z7441 u52 52),(R u1 Z424 1)⟩,⟨Z1494,(R (R Z5104 u78 78) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2536 113),Z5787,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),Z6806,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,(R Z4416 u90 90),(R Z7638 u108 108),Z758⟩,⟨Z1770,(R (R Z5233 u84 84) u90 90),Z1770,Z1770⟩,⟨Z2753,Z6170,Z2753,Z2753⟩,⟨Z3462,Z6920,Z3462,Z3462⟩⟩,⟨⟨(R u86 Z1058 86),Z4584,Z7740,(R u86 Z1058 86)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5459,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2952 113),Z6412,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3668,Z7216,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3934,Z7333,(R u65 Z239 65)⟩,⟨Z1363,Z4848,Z1363,Z1363⟩,⟨Z2327,Z5653,Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R Z6686 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4214 u84 84),(R Z7487 u52 52),(R u76 (R u74 Z605 74) 76)⟩,⟨(R Z1526 u22 22),(R Z5128 u78 78),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2572 113),Z5872,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6827,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4462,(R Z7662 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,(R Z5260 u84 84),Z1812,Z1812⟩,⟨(R u86 Z2797 86),Z6212,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3522,Z6972,Z3522,Z3522⟩⟩,⟨⟨(R u86 Z1120 86),Z4682,Z7768,(R u86 Z1120 86)⟩,⟨(R u104 Z2009 104),Z5500,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2991 u42 42),(R Z6473 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3733,(R Z7235 u52 52),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3742,Z7240,(R u1 Z7 1)⟩,⟨(R Z1150 u24 24),Z4692,(R Z7787 u108 108),(R Z1150 u24 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5509 u90 90),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u106 Z3003 106),(R Z6484 u52 52),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3996 u90 90),(R Z7340 u52 52),(R Z269 u38 38)⟩,⟨Z1371,Z4856,Z1371,Z1371⟩,⟨Z2341,Z5661,Z2341,Z2341⟩,⟨Z3186,Z6700,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z620 15),(R Z4234 u84 84),Z7572,(R u15 Z620 15)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5136 u78 78),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2594,Z5962,Z2594,Z2594⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6834 u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z885 u22 22),Z4472,Z7676,(R Z885 u22 22)⟩,⟨Z1818,(R Z5267 u84 84),Z1818,Z1818⟩,⟨(R u63 Z2811 63),(R Z6222 u52 52),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3540,Z6980,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,Z7259,(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4756 u78 78),(R Z7844 u108 108),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2115 106),(R Z5537 u90 90),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3056 127),Z6536,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4040,(R Z7367 u52 52),(R u79 Z331 79)⟩,⟨Z1401,Z4897,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5715,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,Z6753,Z3214,Z3214⟩⟩,⟨⟨Z695,Z4338,(R Z7592 u108 108),Z695⟩,⟨(R Z1630 u24 24),(R Z5171 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2681,Z6024,Z2681,Z2681⟩,⟨Z3325,Z6861,Z3325,Z3325⟩⟩,⟨⟨Z960,Z4522,Z7696,Z960⟩,⟨Z1860,(R Z5306 u84 84),Z1860,Z1860⟩,⟨Z2859,Z6272,Z2859,Z2859⟩,⟨Z3602,(R Z7031 u52 52),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z147,Z3849,(R Z7286 u108 108),Z147⟩,⟨Z1274,(R Z4779 u84 84),Z1274,Z1274⟩,⟨Z2193,(R Z5574 u90 90),Z2193,Z2193⟩,⟨Z3101,Z6580,Z3101,Z3101⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4148 u78 78),Z7423,(R (R Z379 u24 24) u40 40)⟩,⟨Z1468,(R (R Z5088 u78 78) u90 90),Z1468,Z1468⟩,⟨(R u49 Z2524 49),Z5752,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3233 63),Z6777,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4384 u90 90),(R (R Z7624 u52 52) u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5219 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2718 49),Z6078,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3395,Z6907,Z3395,Z3395⟩⟩,⟨⟨(R (R Z996 u24 24) u52 52),Z4550,(R Z7725 u108 108),(R (R Z996 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5438,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2912,(R Z6330 u108 108),Z2912,Z2912⟩,⟨Z3644,Z7190,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3880,Z7320,(R u1 Z200 1)⟩,⟨Z1310,(R Z4823 u90 90),Z1310,Z1310⟩,⟨(R u48 Z2259 48),Z5614,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3128 63),(R Z6662 u52 52),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4193 u84 84),Z7449,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1500,(R (R Z5112 u78 78) u90 90),Z1500,Z1500⟩,⟨Z2541,Z5831,Z2541,Z2541⟩,⟨(R u127 Z3256 127),Z6814,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4426,Z7643,(R u48 (R u15 Z767 15) 48)⟩,⟨Z1789,(R Z5244 u84 84),Z1789,Z1789⟩,⟨(R (R Z2777 u22 22) u38 38),Z6184,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3489,Z6928,Z3489,Z3489⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z4628,(R Z7754 u108 108),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u102 Z1969 102),Z5467,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2961,(R Z6432 u108 108),Z2961,Z2961⟩,⟨Z3686,Z7223,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z7245 u52 52),(R u65 Z24 65)⟩,⟨(R u88 Z1156 88),Z4706,(R Z7791 u52 52),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5518 u90 90),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z3018,Z6494,Z3018,Z3018⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4005,Z7345,(R (R Z273 u22 22) u38 38)⟩,⟨Z1381,Z4863,Z1381,Z1381⟩,⟨Z2345,Z5671,Z2345,Z2345⟩,⟨Z3195,(R Z6708 u52 52),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R Z4248 u84 84),Z7576,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5142 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),Z5978,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3292 127),Z6838,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z889 u22 22),Z4492,(R Z7681 u108 108),(R Z889 u22 22)⟩,⟨Z1833,(R Z5275 u84 84),Z1833,Z1833⟩,⟨(R u63 Z2824 63),Z6232,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3559,(R Z6989 u52 52),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7263,(R u1 Z104 1)⟩,⟨Z1235,(R Z4763 u78 78),(R Z7849 u52 52),Z1235⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5543 u90 90),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3063 127),Z6546,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4048,(R Z7391 u108 108),(R u79 Z343 79)⟩,⟨Z1409,(R (R Z5058 u78 78) u84 84),Z1409,Z1409⟩,⟨(R u48 Z2467 48),Z5729,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3219,Z6760,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z727 15),Z4350,Z7596,(R u15 Z727 15)⟩,⟨(R u88 Z1646 88),(R Z5182 u78 78),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2690,Z6036,Z2690,Z2690⟩,⟨Z3352,(R (R Z6875 u52 52) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z964 u84 84),Z4532,(R Z7702 u52 52),(R Z964 u84 84)⟩,⟨Z1885,(R Z5418 u90 90),Z1885,Z1885⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6282 u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3616,Z7175,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z157,Z3860,(R Z7290 u52 52),Z157⟩,⟨(R (R Z1286 u73 73) u90 90),(R Z4799 u90 90),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2203,(R Z5579 u90 90),Z2203,Z2203⟩,⟨Z3112,(R Z6592 u52 52),Z3112,Z3112⟩⟩,⟨⟨(R u104 Z392 104),(R Z4166 u78 78),Z7428,(R u104 Z392 104)⟩,⟨Z1479,(R Z5094 u78 78),Z1479,Z1479⟩,⟨(R u113 Z2528 113),Z5774,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3240 63),Z6782,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4402 u90 90),(R Z7630 u52 52),(R u79 Z750 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5223 u84 84) u90 90),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R Z6084 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3451,(R Z6912 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z1045 u22 22),Z4568,(R Z7730 u52 52),(R Z1045 u22 22)⟩,⟨(R u102 Z1957 102),Z5444,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2929 49),(R Z6340 u52 52),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3651,Z7194,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3885,Z7326,(R u65 Z225 65)⟩,⟨Z1341,Z4833,Z1341,Z1341⟩,⟨Z2303,Z5627,Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z6672,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4199 u84 84) u90 90),Z7460,(R u79 Z556 79)⟩,⟨Z1506,(R Z5117 u78 78),Z1506,Z1506⟩,⟨(R u49 Z2549 49),Z5856,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),Z6819,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z811,Z4438,Z7650,Z811⟩,⟨Z1798,(R Z5248 u84 84),Z1798,Z1798⟩,⟨(R u102 Z2787 102),Z6192,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3496,Z6960,Z3496,Z3496⟩⟩,⟨⟨(R u86 Z1110 86),Z4642,(R Z7759 u108 108),(R u86 Z1110 86)⟩,⟨Z1990,Z5482,Z1990,Z1990⟩,⟨Z2976,Z6448,Z2976,Z2976⟩,⟨Z3703,Z7227,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3763,Z7249,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u88 Z1162 88),Z4726,Z7807,(R u88 Z1162 88)⟩,⟨Z2083,(R Z5522 u90 90),Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z6514 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4012,Z7351,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1390,Z4877,Z1390,Z1390⟩,⟨(R u48 Z2352 48),Z5701,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3199,Z6719,Z3199,Z3199⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z4315 u90 90),(R Z7583 u108 108),(R (R Z669 u73 73) u78 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5147 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z5990,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),Z6847,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z923,Z4506,(R Z7685 u52 52),Z923⟩,⟨(R u104 Z1845 104),(R Z5290 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2840 127),Z6246,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3572,(R Z6996 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R Z7269 u52 52),(R u65 Z118 65)⟩,⟨Z1242,(R Z4769 u84 84),Z1242,Z1242⟩,⟨(R u106 Z2179 106),(R Z5549 u90 90),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3087,Z6556,Z3087,Z3087⟩⟩,⟨⟨Z353,(R Z4132 u78 78),(R Z7395 u52 52),Z353⟩,⟨(R u76 Z1430 76),(R (R Z5062 u78 78) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z5740,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3223,Z6764,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z732 15),Z4366,(R Z7602 u52 52),(R u15 Z732 15)⟩,⟨Z1655,(R Z5191 u78 78),Z1655,Z1655⟩,⟨(R Z2697 u84 84),Z6050,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3372,Z6880,Z3372,Z3372⟩⟩,⟨⟨Z969,Z4536,(R Z7707 u108 108),Z969⟩,⟨(R Z1896 u38 38),(R Z5423 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2892 88),Z6290,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3620,Z7179,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3864,Z7295,(R Z165 u12 12)⟩,⟨Z1293,Z4811,Z1293,Z1293⟩,⟨(R Z2236 u108 108),(R Z5586 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6610 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4178 u78 78),Z7433,(R u1 Z420 1)⟩,⟨Z1491,(R Z5101 u78 78),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z5781,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),Z6789,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4411 u90 90),Z7634,(R u79 Z754 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5229 u84 84) u90 90),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2744 113),(R Z6092 u52 52),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3456,Z6916,Z3456,Z3456⟩⟩,⟨⟨(R u86 Z1052 86),Z4579,(R Z7736 u108 108),(R u86 Z1052 86)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5454,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2943 113),Z6406,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3663,(R Z7199 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3918 u90 90),Z7330,(R u65 Z233 65)⟩,⟨Z1356,Z4844,Z1356,Z1356⟩,⟨(R Z2316 u47 47),Z5642,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3163 127),(R Z6681 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4210 u84 84),(R (R Z7480 u52 52) u108 108),(R u76 Z599 76)⟩,⟨Z1513,(R Z5125 u78 78),Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z5866,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,(R Z6824 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4452,(R Z7657 u52 52),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R Z5256 u84 84),Z1809,Z1809⟩,⟨(R u86 Z2794 86),Z6202,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3510,(R Z6968 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z4674,(R Z7763 u52 52),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 Z2004 104),Z5496,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2986 u42 42),Z6456,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3725,Z7232,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3771,(R Z7254 u52 52),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4751 u78 78) u84 84),Z7817,(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2107 u42 42),(R Z5531 u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R Z6524 u52 52),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4028,Z7358,(R u15 Z308 15)⟩,⟨Z1395,Z4892,Z1395,Z1395⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5709,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3208,Z6748,Z3208,Z3208⟩⟩,⟨⟨Z691,Z4326,Z7587,Z691⟩,⟨Z1619,(R Z5155 u78 78),Z1619,Z1619⟩,⟨(R u113 Z2636 113),(R Z6012 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,Z6855,Z3320,Z3320⟩⟩,⟨⟨Z936,Z4513,Z7691,Z936⟩,⟨(R u104 Z1851 104),(R Z5301 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2849 127),Z6254,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3591,Z7008,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,Z7282,(R u65 Z129 65)⟩,⟨Z1256,(R Z4773 u84 84),Z1256,Z1256⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5563 u90 90),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3095 u52 52),Z6564,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4140 u78 78),Z7412,(R Z375 u40 40)⟩,⟨Z1452,(R (R Z5068 u78 78) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z5745,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3227,Z6769,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z742 79),(R Z4376 u90 90),Z7611,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5211 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z6062,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3380,Z6902,Z3380,Z3380⟩⟩,⟨⟨Z984,Z4544,(R Z7720 u52 52),Z984⟩,⟨(R u102 Z1905 102),(R Z5429 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6310,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3637,Z7184,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3874,Z7303,(R u76 Z185 76)⟩,⟨Z1301,(R Z4815 u90 90),Z1301,Z1301⟩,⟨Z2241,Z5605,Z2241,Z2241⟩,⟨Z3124,(R Z6620 u52 52),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R Z4185 u78 78),Z7442,(R u1 Z426 1)⟩,⟨Z1495,(R (R Z5105 u78 78) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2537 113),Z5788,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),Z6807,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4418 u90 90),Z7639,(R u15 Z760 15)⟩,⟨Z1782,(R (R Z5234 u84 84) u90 90),Z1782,Z1782⟩,⟨Z2755,Z6172,Z2755,Z2755⟩,⟨Z3464,Z6921,Z3464,Z3464⟩⟩,⟨⟨Z1063,Z4585,Z7742,Z1063⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5461,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2953 113),Z6416,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3670,Z7217,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z244,(R Z3978 u78 78),Z7335,Z244⟩,⟨Z1364,Z4849,Z1364,Z1364⟩,⟨Z2330,Z5655,Z2330,Z2330⟩,⟨Z3175,(R Z6688 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z608 76),(R Z4216 u84 84),Z7488,(R u76 Z608 76)⟩,⟨(R u86 Z1528 86),(R Z5130 u78 78),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2575 113),Z5886,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3268 63),Z6828,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4464,(R Z7664 u52 52),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,(R Z5262 u84 84),Z1813,Z1813⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6214 u108 108),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3524,Z6973,Z3524,Z3524⟩⟩,⟨⟨(R u86 Z1127 86),Z4684,(R Z7771 u108 108),(R u86 Z1127 86)⟩,⟨(R u104 Z2010 104),Z5501,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2992,(R Z6474 u108 108),Z2992,Z2992⟩,⟨Z3735,Z7236,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39585 ok39585)
