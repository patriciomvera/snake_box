import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s29933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 8707809066472044118084) (lf 57349)) (node (lf 1466531) (lf 837761893560287248) (lf 1466531) (lf 1466531)) (node (lf 15637995657) (lf 1004384089891045384) (lf 15637995657) (lf 15637995657)) (node (lf 7584211049) (lf 972852292208754696) (lf 7584211049) (lf 7584211049))) (node (node (lf 11342651529) (lf 3539327) (lf 11342651529) (lf 11342651529)) (node (lf 3020251173) (lf 756688307798474776) (lf 3020251173) (lf 3020251173)) (node (lf 7852499027) (lf 972882532805312532) (lf 7852499027) (lf 7852499027)) (node (lf 113643749955258445950812216) (lf 9003074034455920082956) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268876933) (lf 92363473387560) (lf 10268876933) (lf 10268876933)) (node (lf 16308986035) (lf 9298140883638609985564) (lf 16308986035) (lf 16308986035)) (node (lf 68725718605853) (lf 1004423674591936554) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 115454224302116) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 1135012667535654956) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 990902981514461258) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 8117513241818613563434) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3375457) (lf 8707908146763358076998) (lf 1597579)) (node (lf 127005875314855) (lf 7516553232) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519692063694914) (lf 1004413776705437704) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880275) (lf 9002983960264349253640) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957921293) (lf 13086588944) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124849165) (lf 819738702581776408) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308438262711205908) (lf 103360468844580) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389615731) (lf 882786895388934164) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642899) (lf 1116999921246863400) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 7084333443002902364200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12986944728738600517664) (lf 107764957872184) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958111) (lf 990899676335603748) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 105564055928896) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091037) (lf 1135043453861691436) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860028456) (lf 1098993770618060882) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326247) (lf 1044938474622779448) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 9003074085033454960744) (lf 10000343173)) (node (lf 57728185999399) (lf 102261024309264) (lf 57728185999399) (lf 57728185999399)) (node (lf 1941701) (lf 1004393985764278284) (lf 1941701) (lf 1941701)) (node (lf 139104933028069) (lf 6936723446222775697420) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 138551552344080) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 1116976278525575192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401625) (lf 129755190755364) (lf 5973401625) (lf 5973401625)) (node (lf 16846119099) (lf 8117450179329202356244) (lf 16846119099) (lf 16846119099))) (node (node (lf 119307280507029) (lf 119859854393388) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524816023593) (lf 92366493712424) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 1004418178241675324) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 1062970465587003428) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319055) (lf 119859854442586) (lf 1319055) (lf 1319055)) (node (lf 140750441922748) (lf 1135007169977909302) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906726091) (lf 1099005867393450088) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 1044953867785797688) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 127554691580040) (lf 1135026961187029008) (lf 127554691580040) (lf 127554691580040)) (node (lf 7718232147) (lf 1044957718492545036) (lf 7718232147) (lf 7718232147)) (node (lf 16712130743) (lf 7305757406889440149516) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1116999920173121560) (lf 12013707411) (lf 12013707411)) (node (lf 7583670289) (lf 1134992876326191132) (lf 7583670289) (lf 7583670289)) (node (lf 67626072694859) (lf 1004418176765280294) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 990883183660941348) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 864786796906020910) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 981884780365135916) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 1044957722250641476) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 9002956955159259398182) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 864774695634010128) (lf 6509830173) (lf 6509830173)) (node (lf 1613957) (lf 136347495825486) (lf 1613957) (lf 1613957)) (node (lf 16980484331) (lf 74770549080072) (lf 16980484331) (lf 16980484331)) (node (lf 3375425) (lf 9002956967253887303740) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 8707836088069808390212) (lf 155655)) (node (lf 10773348921001831055364) (lf 92365419511824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143173) (lf 1004393985495842824) (lf 15638143173) (lf 15638143173)) (node (lf 13577380161132323242088) (lf 1098953083654176776) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033271307) (lf 107214597963811) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 837753097467297816) (lf 33538124898341) (lf 33538124898341)) (node (lf 7852417045) (lf 1062954525352886292) (lf 7852417045) (lf 7852417045)) (node (lf 136905775554777) (lf 882786895388770324) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1677910035) (lf 878301994170105896) (lf 1677910035) (lf 1677910035)) (node (lf 16443220147) (lf 783718697226567720) (lf 16443220147) (lf 16443220147)) (node (lf 8389369885) (lf 105015306289202) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 129749620293668) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 107214598438966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 117654187327532) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 1062972121162809418) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 9003001993354556440618) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3490145) (lf 9003002010946742485066) (lf 1089541)) (node (lf 8486285992611741450374) (lf 837765192095219728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 1004421473286946824) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 9002677717688710758412) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997286160605188) (lf 102265520603152) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 864774698855563288) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 122608834625572) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255332443) (lf 990873288056438804) (lf 8255332443) (lf 8255332443))) (node (node (lf 1253401) (lf 95662008287276) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 9150404808059149271080) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843877) (lf 122609103093816) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 972886377069330468) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939724) (lf 117660831105102) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516155) (lf 864786793483468846) (lf 516155) (lf 516155)) (node (lf 16712016101) (lf 1062972122102333528) (lf 16712016101) (lf 16712016101)) (node (lf 3309867) (lf 972885277557686328) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882786900221427845) (lf 3309933) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7046766629) (lf 105559559241744) (lf 7046766629) (lf 7046766629)) (node (lf 1941645) (lf 122604942196748) (lf 1941645) (lf 1941645)) (node (lf 1135043461982863588) (lf 6936741460621285212172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2214731785) (lf 783715955561054232) (lf 2214731785) (lf 2214731785)) (node (lf 7583686701) (lf 756690506821730332) (lf 7583686701) (lf 7583686701)) (node (lf 8120967257) (lf 860280998456541222) (lf 8120967257) (lf 8120967257)) (node (lf 68727732019261) (lf 7969939277134040809492) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 720660063086346376) (lf 10939662380) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11511308769138242404392) (lf 819750793317302316) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925283) (lf 1098983325056270396) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 7969759143044550311974) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 10939662432) (lf 1269903) (lf 1269903)) (node (lf 1597507) (lf 102262098362426) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 6936606350433440595976) (lf 15772246187) (lf 15772246187)) (node (lf 3522871) (lf 1062977062656868408) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747504683) (lf 136347495825424) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361377491) (lf 122605478903828) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 9002857861673805905932) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 878297595318222876) (lf 14161436819) (lf 14161436819)) (node (lf 7583834129) (lf 9150404801462079504412) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357961242) (lf 1004423674323501094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653533) (lf 846770192460890148) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 95668451147822) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 1135007169977434156) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 1099000917779185732) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 846770192461004842) (lf 3244301) (lf 3244301))) (node (node (lf 4362346513) (lf 1116976278524854288) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 1117010363386036310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 1044909887320260616) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 9003002003250161090620) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 9003002007648207601732) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 95660598984720) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777801) (lf 105012487716872) (lf 1777801) (lf 1777801)) (node (lf 7852679219) (lf 7748515291257270468616) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 107212584452112) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723179) (lf 981868287690637336) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852466245) (lf 122606686879780) (lf 7852466245) (lf 7852466245)) (node (lf 136905641238745) (lf 1062930883167944724) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838659603) (lf 107213658636328) (lf 5838659603) (lf 5838659603)) (node (lf 16376103090) (lf 92364211585064) (lf 16376103090) (lf 16376103090)) (node (lf 138553297944732) (lf 909832140035276850) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 909830483788398628) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 963877535123947578) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 119854284357676) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642343) (lf 1004421478253002834) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 7231970451485188653106) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 8707836095766389784658) (lf 4630585349)) (node (lf 2751782949) (lf 1116988373152940048) (lf 2751782949) (lf 2751782949)) (node (lf 1941707) (lf 1062972116733624328) (lf 1941707) (lf 1941707)) (node (lf 8121131123) (lf 846753699786424332) (lf 8121131123) (lf 8121131123))) (node (node (lf 1171471) (lf 13086867472) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 963853890657894424) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 122609640030244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 7231970434992514236436) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846101) (lf 107214866432044) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 8043645199630836695080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 122610042732600) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 1044946171204288548) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 13087146062) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 7084387493895012302902) (lf 1564859) (lf 1564859)) (node (lf 1117020816129425576) (lf 1044957723861254236) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211569) (lf 1098986069003108408) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 3825541129) (lf 6443089936) (lf 3825541129) (lf 3825541129)) (node (lf 15906611341) (lf 1004411577950584844) (lf 15906611341) (lf 15906611341)) (node (lf 8121147479) (lf 6936777489418304241676) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 864780748853870616) (lf 1812111379) (lf 1812111379)) (node (lf 4362461201) (lf 837755296490553372) (lf 4362461201) (lf 4362461201)) (node (lf 16711885015) (lf 860290894061338662) (lf 16711885015) (lf 16711885015)) (node (lf 68727329235005) (lf 8117540251321749930004) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972865490711134344) (lf 136350381572140) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 33539064487979) (lf 95663954444332) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 1004413780731969604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 8707709970787567370278) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 136352529055856) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 981890278326222912) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 666607515399782408) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326265) (lf 7969876248729490063420) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9740061028098951421958) (lf 3506557) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 129205167055019) (lf 8043483061248158040088) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089988771729391762) (lf 122605479067668) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393785) (lf 8560172032700990390284) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496389) (lf 963877533110681628) (lf 15944596496389) (lf 15944596496389)) (node (lf 1466419) (lf 837755300114546716) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 1099000915765919782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 1044928579017981988) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111115) (lf 1116988376039227438) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 1116994970222805036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 1004421477447696454) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 7231970447087142141994) (lf 3457297) (lf 3457297))) (node (node (lf 12953329821) (lf 783712100156669968) (lf 12953329821) (lf 12953329821)) (node (lf 14564253893) (lf 1135043453861691504) (lf 14564253893) (lf 14564253893)) (node (lf 7449927759) (lf 8560036922513145774088) (lf 7449927759) (lf 7449927759)) (node (lf 3293509) (lf 8707755023276515573828) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 8117513257211776352326) (lf 1204359)) (node (lf 100617059377319) (lf 5234851856) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1004410478170505224) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 9002893888271801679880) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 107213658325008) (lf 11476885643) (lf 11476885643)) (node (lf 7315234853) (lf 1134990677302935576) (lf 7315234853) (lf 7315234853)) (node (lf 6241689621) (lf 12818251812) (lf 6241689621) (lf 6241689621)) (node (lf 1121531563521933528) (lf 8707628896098669903892) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10268893319) (lf 92366493253667) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 92366493286440) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 1044940128856637490) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 1062952873400696868) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638221) (lf 107214866874426) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021021) (lf 136347495694380) (lf 139100906021021) (lf 139100906021021)) (node (lf 108807751488355205487820840) (lf 1044957723190165586) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 8117513246216660074546) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 8707908153360427843666) (lf 2483200005)) (node (lf 3825541159) (lf 100062001020944) (lf 3825541159) (lf 3825541159)) (node (lf 15906611403) (lf 1004384090159480844) (lf 15906611403) (lf 15906611403)) (node (lf 13724936103172250681444) (lf 990868890009763852) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154239499) (lf 13087014928) (lf 3154239499) (lf 3154239499)) (node (lf 855780147877691534) (lf 9298140881439586730008) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 120959097602084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 8707709960891962720276) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210772) (lf 107215269134380) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772715033) (lf 963862685677174824) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990885) (lf 134155384815672) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 1044953867785797668) (lf 8657969217) (lf 8657969217))) (node (node (lf 516119) (lf 117658683834454) (lf 516119) (lf 516119)) (node (lf 4362575929) (lf 864791191529979958) (lf 4362575929) (lf 4362575929)) (node (lf 8255266891) (lf 1099000919389798492) (lf 8255266891) (lf 8255266891)) (node (lf 3195187) (lf 972892974139195448) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 117655261069328) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920488879339945998) (lf 1004421473555382284) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986667575) (lf 972854491232010252) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 981891931351760920) (lf 3422773267) (lf 3422773267)) (node (lf 3020234769) (lf 981870486713892892) (lf 3020234769) (lf 3020234769)) (node (lf 136354006220952) (lf 1004411579695415334) (lf 136354006220952) (lf 136354006220952)) (node (lf 114852675792889672658288700) (lf 9003074038853966594068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378251) (lf 819750800632234030) (lf 1946378251) (lf 1946378251)) (node (lf 67623924949019) (lf 837769590141796396) (lf 67623924949019) (lf 67623924949019)) (node (lf 7047258149) (lf 1004421477313478724) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 8707745999584586399782) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 83565836697616) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1116998268758130752) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 8707529810309797806088) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522875) (lf 9002893916859104002108) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11342520455) (lf 3408255) (lf 11342520455) (lf 11342520455)) (node (lf 1053944579064422562) (lf 756688303235072024) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5973368901) (lf 1004411578487455764) (lf 5973368901) (lf 5973368901)) (node (lf 66528305946681) (lf 8560235083095773691916) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10268876947) (lf 107212853608476) (lf 10268876947) (lf 10268876947)) (node (lf 12550856883) (lf 864776897878818844) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057755) (lf 1004410480452206634) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 103358120001572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237069837) (lf 878304194132918326) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 981890277923356716) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986815079) (lf 1062972120894373958) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 8707746001783609655338) (lf 3490073) (lf 3490073))) (node (node (lf 352291) (lf 1116978477548142608) (lf 352291) (lf 352291)) (node (lf 1908935) (lf 127556167467103) (lf 1908935) (lf 1908935)) (node (lf 16040911023) (lf 846751500763332616) (lf 16040911023) (lf 16040911023)) (node (lf 3293511) (lf 8707773037675025088580) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 9002956971651933814852) (lf 90117)) (node (lf 10773096719422698307588) (lf 864783491727163408) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1777861) (lf 105012487553032) (lf 1777861) (lf 1777861)) (node (lf 7584194665) (lf 990866690986672136) (lf 7584194665) (lf 7584194665))) (node (node (lf 756688309476966532) (lf 13086515216) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4094009387) (lf 9150341748868272947224) (lf 4094009387) (lf 4094009387)) (node (lf 6241804309) (lf 1004421474092253204) (lf 6241804309) (lf 6241804309)) (node (lf 113643749955258445145505848) (lf 765693303332306964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312389) (lf 107213658357800) (lf 10537312389) (lf 10537312389)) (node (lf 102816619585683) (lf 85769423945756) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389402717) (lf 1044940128319766570) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 118753161838628) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 981891933365026870) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 6443089964) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040927463) (lf 1004423676739420234) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 8560262121186212380714) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3408225) (lf 9003074066341757288518) (lf 1335443)) (node (lf 100617059360903) (lf 136347495268368) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 945860934235734024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880243) (lf 666609713080860684) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 95668450738192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59927477723173) (lf 9150404799263056248856) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262711091220) (lf 107764957872164) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8389615723) (lf 891794094777892884) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 1135014319756378152) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 783718701655769128) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 106390194929471084095537184) (lf 122608700391480) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 1044942872669356068) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 107215269527616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135012671898730652) (lf 7084369475098456277038) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16712016103) (lf 1099000918718709842) (lf 16712016103) (lf 16712016103)) (node (lf 3162411) (lf 1062952873400696888) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 102262098051088) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613965) (lf 860280996711710732) (lf 1613965) (lf 1613965)) (node (lf 16980582645) (lf 8560036924712169029644) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140973581) (lf 878294296514854936) (lf 1140973581) (lf 1140973581)) (node (lf 3154485289) (lf 1134990677303492632) (lf 3154485289) (lf 3154485289)) (node (lf 66526963769431) (lf 129757338239012) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 8707745989688981749780) (lf 2072701) (lf 2072701))) (node (node (lf 88520954912905) (lf 10939531308) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023577) (lf 1134999473396383784) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 1004423675799896124) (lf 1892547) (lf 1892547)) (node (lf 141304157634752) (lf 1098999263142838308) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1564833) (lf 119857707090010) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 864793389479493690) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726059) (lf 5460866824533992112136) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 1062968266563715128) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 127554691580040) (lf 7516979216) (lf 127554691580040) (lf 127554691580040)) (node (lf 5839151123) (lf 1062954524816015372) (lf 5839151123) (lf 5839151123)) (node (lf 16577880279) (lf 7969840193544191967244) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 1135014318682636312) (lf 14161191059) (lf 14161191059)) (node (lf 4362412049) (lf 783712104586002460) (lf 4362412049) (lf 4362412049)) (node (lf 50033349713947) (lf 972882534013272102) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180253) (lf 1044926379994693668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 107214061289518) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 100062001020972) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 1062957277017636932) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 8560262118987189125158) (lf 3326217) (lf 3326217))) (node (node (lf 2214797329) (lf 963853888912556048) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 117655261151318) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 846751500763168776) (lf 16980484325) (lf 16980484325)) (node (lf 3440961) (lf 8117540273311982485564) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 9002983993249698086980) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 92366493253648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564237449) (lf 860280996443275272) (lf 14564237449) (lf 14564237449)) (node (lf 1990771) (lf 7231970428395444469768) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 107214866432035) (lf 5033385995) (lf 5033385995)) (node (lf 24741897609229) (lf 864774695634173976) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241853509) (lf 1062972117538930708) (lf 6241853509) (lf 6241853509)) (node (lf 136905775456473) (lf 945837291111481364) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1677910023) (lf 878304193193394216) (lf 1677910023) (lf 1677910023)) (node (lf 16443138197) (lf 819747494782402600) (lf 16443138197) (lf 16443138197)) (node (lf 16980353243) (lf 122607492333618) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 134148203675684) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 1116999922186387510) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900736126696767532) (lf 117655261069356) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16577781927) (lf 1098989372571549770) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 8707908131370195288106) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3514795) (lf 9003074068540780544074) (lf 872488965)) (node (lf 8486322021408760414342) (lf 864786790262095888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173196812426) (lf 1004423672310235144) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224480056519836713138) (lf 747674506507878412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246859) (lf 107214866432016) (lf 10537246859) (lf 10537246859)) (node (lf 3154468903) (lf 9150449835259330035736) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 111063492804644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255266907) (lf 1044916484390191124) (lf 8255266907) (lf 8255266907))) (node (node (lf 48929945346057) (lf 107214061027372) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161190) (lf 8043618178033072422952) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876645) (lf 115461539381304) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 1062958370958917668) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414155484147122316) (lf 119859854393422) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516151) (lf 95665028595758) (lf 516151) (lf 516151)) (node (lf 136904835899561) (lf 1098997069152944216) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326251) (lf 990899676335603768) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 105560632983568) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611397) (lf 882810539720867852) (lf 15906611397) (lf 15906611397)) (node (lf 2023543) (lf 7969759128750899150860) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 878297595049787416) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362461225) (lf 9297915703657241051164) (lf 4362461225) (lf 4362461225)) (node (lf 6510288921) (lf 860285396503117862) (lf 6510288921) (lf 6510288921)) (node (lf 70926889492573) (lf 8117513229723985657876) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7969714099905612644488) (lf 7516741676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11511308765289750265880) (lf 837765192095219756) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990851) (lf 891820491177246788) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 8707628905994274553894) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 13087146080) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 1116994970223247418) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 7231754255613330292744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178809) (lf 1099008059235991608) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 138546787516432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410953375891) (lf 860278798225293332) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 7305793435686459179020) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908652483279650832) (lf 7084387479601361141788) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 9224371956933029675210) (lf 1044940128051331110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 882798990016725028) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627475) (lf 107214061436974) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 864793387331960876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241477) (lf 909835989198389318) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 972870983906426922) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 1134990677302771728) (lf 6509830161) (lf 6509830161)) (node (lf 15503909063) (lf 1135026961187078234) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 1062924286098178056) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 8707908141265799938108) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 8707908145663846449220) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 100059182366736) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1908873) (lf 122604673761288) (lf 1908873) (lf 1908873)) (node (lf 7986896979) (lf 7969876220142187741192) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476770955) (lf 89620666875920) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 83569326522392) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973254165) (lf 105014769303588) (lf 5973254165) (lf 5973254165)) (node (lf 141303956185305) (lf 1098959680723779604) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838659591) (lf 963877533915988008) (lf 5838659591) (lf 5838659591)) (node (lf 16376021140) (lf 963862685005742120) (lf 16376021140) (lf 16376021140)) (node (lf 794719) (lf 1004421476105519154) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 972880879511109668) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 981891933633462330) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472891) (lf 1117012562409111596) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642341) (lf 990907379560972370) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 7748479285549995622450) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 9002984000946279481426) (lf 1409392645)) (node (lf 31338833174565) (lf 1135002771930857488) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663117) (lf 1098983321566609416) (lf 1663117) (lf 1663117)) (node (lf 68727597867109) (lf 882782497342259212) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973575) (lf 117660831105040) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971431) (lf 9150548914451132366872) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191327264458147414166) (lf 118753161895972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 7453331363877431509012) (lf 16980599019) (lf 16980599019))) (node (node (lf 48930482233353) (lf 105557411594275) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953558569) (lf 864783494948585512) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 127556167467064) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 972892974139195428) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 138551552344142) (lf 221207) (lf 221207)) (node (lf 1564855) (lf 837769593765707830) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 1062970471157170268) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 972886377069330488) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 7046897705) (lf 7516831760) (lf 7046897705) (lf 7046897705)) (node (lf 1062970471896088716) (lf 909832137485139980) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147447) (lf 8707664920497642422284) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 878307490654584856) (lf 3422724115) (lf 3422724115)) (node (lf 7583834159) (lf 864776894657429532) (lf 7583834159) (lf 7583834159)) (node (lf 14564384921) (lf 882810541465698342) (lf 14564384921) (lf 14564384921)) (node (lf 68726792364093) (lf 8707836061681529323540) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 972865490711117960) (lf 136347495456812) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 67624059232307) (lf 95665028186156) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876069) (lf 945863686705791044) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 7969876236634862157862) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 138551552344176) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 981890279399964736) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 6936642379230459625480) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 8117450201319434911804) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061028098951421956) (lf 3539325) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 129204361715851) (lf 702645111196188696) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089990970752647314) (lf 882810540257738772) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122617) (lf 8707745985290935238668) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1946361877) (lf 981891931620196380) (lf 1946361877) (lf 1946361877)) (node (lf 11289920815357227327522) (lf 9297996768450533867548) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9224371956382669815962) (lf 860285396771553322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 1062942977795899428) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698373275) (lf 1116999921649516590) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 1135009369000722476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008067021611204) (lf 990900782491205702) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293461) (lf 8707709972986590625834) (lf 3293461) (lf 3293461))) (node (node (lf 12953329817) (lf 819740897712504848) (lf 12953329817) (lf 12953329817)) (node (lf 15637995717) (lf 12818571300) (lf 15637995717) (lf 15637995717)) (node (lf 7449927727) (lf 9002758780282980319240) (lf 7449927727) (lf 7449927727)) (node (lf 3342661) (lf 7969903274725300846660) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 9002956972751445442630) (lf 1597575)) (node (lf 96218610196615) (lf 117653515894800) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 891817738707189768) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 8560235080896750436360) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 2953076752) (lf 13624500363) (lf 13624500363)) (node (lf 4094009357) (lf 7084333434206809341976) (lf 4094009357) (lf 4094009357)) (node (lf 7852498965) (lf 14965735460) (lf 7852498965) (lf 7852498965)) (node (lf 1153058410315186392) (lf 7231925398996240449556) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282175639) (lf 92369916395560) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 1116985074618040360) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 1062954527366152242) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 1098981670956531748) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 1135014320964337722) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 138546787385388) (lf 12953559197) (lf 12953559197)) (node (lf 13282160193960349040680) (lf 1062964973599031378) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227943) (lf 9002956961756329164850) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 9003002018643323879512) (lf 4630683653)) (node (lf 2751782921) (lf 100063074762768) (lf 2751782921) (lf 2751782921)) (node (lf 14832722061) (lf 105012755988492) (lf 14832722061) (lf 14832722061)) (node (lf 139104933028083) (lf 1044912086343516172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 10939662352) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260774) (lf 83570400690200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1777753) (lf 122610311200804) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 9002857866071852417044) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210760) (lf 10939383852) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136297) (lf 963862686750916648) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 882810542942093372) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 1062968266563715108) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 117660831318102) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 9150449851752004452406) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 1062977068226936936) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 990907372917112888) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 11342758024) (lf 1117010363385823248) (lf 11342758024) (lf 11342758024)) (node (lf 12322920488879339913230) (lf 990896930777956364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130803) (lf 1062926485121597452) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 107212585041944) (lf 5570453523) (lf 5570453523)) (node (lf 7583670313) (lf 85768349777948) (lf 7583670313) (lf 7583670313)) (node (lf 51133398278219) (lf 909832139229970470) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 91263223513124) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 878301994572759086) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 864791188308672556) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852630117) (lf 990899682979577924) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 8707755006783841157158) (lf 3211529) (lf 3211529))) (node (node (lf 2214830105) (lf 783709901133381648) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1135012667536048192) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314407980) (lf 9002677715489687502856) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178813) (lf 8707755018878469062716) (lf 3178813) (lf 3178813)))) (node (node (node (lf 92919001325701) (lf 3441023) (lf 92919001325701) (lf 92919001325701)) (node (lf 1053937981793255562) (lf 6420223625954293252120) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852466259) (lf 909832138022010900) (lf 7852466259) (lf 7852466259)) (node (lf 70926621024345) (lf 8117540246923703418892) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537312403) (lf 1135014318951071772) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 9298023790048298139676) (lf 12282388627) (lf 12282388627)) (node (lf 53332555816989) (lf 891817740988891178) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513899808129212) (lf 107756703383588) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 105559559241772) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 1099000917913403462) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 7969885246033140170794) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 92361929850896) (lf 417827) (lf 417827)) (node (lf 1630345) (lf 860264503768612872) (lf 1630345) (lf 1630345)) (node (lf 131407344877742) (lf 882780298319167496) (lf 131407344877742) (lf 131407344877742)) (node (lf 3342663) (lf 7969939303522319876164) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 8117540277710028996676) (lf 286725)) (node (lf 10773348923201055662114) (lf 92364211552272) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1908933) (lf 122604673597448) (lf 1908933) (lf 1908933)) (node (lf 8657969261) (lf 1044909887320424456) (lf 8657969261) (lf 8657969261))) (node (node (lf 1138699) (lf 107213658325027) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 783709901133545496) (lf 3020251149) (lf 3020251149)) (node (lf 7852417093) (lf 1004423673115541524) (lf 7852417093) (lf 7852417093)) (node (lf 113643749955257345633878072) (lf 81367618846740) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 702645114753925252) (lf 878297596123529256) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8929061901273685835922) (lf 1134992876326617116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321693) (lf 1062954526829281322) (lf 6510321693) (lf 6510321693)) (node (lf 1007727) (lf 120952453529636) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280076) (lf 107214598307894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 7516831788) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577798375) (lf 1044946177043005514) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 8707836073776157229098) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3440993) (lf 8117513259410799607882) (lf 1597587)) (node (lf 6715398561535624495238) (lf 138546786959376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519691862294538) (lf 1004418174752014344) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315731) (lf 6936642381429482881036) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652990688889487364) (lf 107214061027344) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 837753101091291160) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 122608700391460) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 945837291111645204) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 95660598984739) (lf 14429642887) (lf 14429642887)) (node (lf 100617327796375) (lf 7084369471799921393704) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 108864469516344) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 1062957271447273508) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 1116998271643877440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564735) (lf 819750797209681966) (lf 1564735) (lf 1564735)) (node (lf 136904835915945) (lf 1004423677678944344) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195179) (lf 891820483057057848) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 3825541157) (lf 1116994970222805008) (lf 3825541157) (lf 3825541157)) (node (lf 1941725) (lf 860285394758287372) (lf 1941725) (lf 1941725)) (node (lf 16712114405) (lf 8707610877302113878028) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140973577) (lf 89620398571544) (lf 1140973577) (lf 1140973577)) (node (lf 4362461229) (lf 756690502258327580) (lf 4362461229) (lf 4362461229)) (node (lf 53332287348761) (lf 134153237332004) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727732084845) (lf 9002893894868871446548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119307817394325) (lf 13087014956) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279021593) (lf 1116985074618597416) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 1044940129527726140) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1062977062656868388) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 119859854573658) (lf 1826977) (lf 1826977)) (node (lf 1153027620231151776) (lf 864793390553235514) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943787) (lf 630578717038575624) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 1098997064119550008) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 13745036271623) (lf 13745036271623)) (node (lf 15570641032) (lf 136347495694352) (lf 15570641032) (lf 15570641032)) (node (lf 7718264915) (lf 1098983321835044876) (lf 7718264915) (lf 7718264915)) (node (lf 16577880247) (lf 8560136003903971360780) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 107212853051420) (lf 14161207443) (lf 14161207443)) (node (lf 7583834153) (lf 6863008536317934354460) (lf 7583834153) (lf 7583834153)) (node (lf 67626072629275) (lf 1004421475300212774) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180221) (lf 1062940778772611108) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 100063074762796) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 1062972120760156228) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 8707836071577133973542) (lf 3178765) (lf 3178765))) (node (node (lf 4362346521) (lf 83569326358544) (lf 4362346521) (lf 4362346521)) (node (lf 56630687948871) (lf 1117010363385905238) (lf 56630687948871) (lf 56630687948871)) (node (lf 138554371817700) (lf 972852292208590856) (lf 138554371817700) (lf 138554371817700)) (node (lf 3506497) (lf 8707836083671761879100) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 8560280149878373056580) (lf 1106053)) (node (lf 1368103) (lf 1116985074618007568) (lf 1368103) (lf 1368103)) (node (lf 15637979273) (lf 860285394489851912) (lf 15637979273) (lf 15637979273)) (node (lf 8255348851) (lf 7453331357280361742344) (lf 8255348851) (lf 8255348851))) (node (node (lf 5033517067) (lf 119859854393379) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 83568118562840) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852499033) (lf 1099000914557960212) (lf 7852499033) (lf 7852499033)) (node (lf 141303956283625) (lf 972858889278357524) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691192343) (lf 864783498371137576) (lf 3691192343) (lf 3691192343)) (node (lf 16443220117) (lf 837761893560320040) (lf 16443220117) (lf 16443220117)) (node (lf 14832853149) (lf 882810542271004722) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 882808885621522468) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 1135014320695902262) (lf 103914386186389) (lf 103914386186389)) (node (lf 11658900736126696652828) (lf 1117010363385823276) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15503777959) (lf 1099000918181838922) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 945853783786061874) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 8117540285406610391122) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 95663954444304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663173) (lf 1044940126038065160) (lf 1663173) (lf 1663173)) (node (lf 2007157) (lf 765688905285795852) (lf 2007157) (lf 2007157))) (node (node (lf 10537246853) (lf 105564055535632) (lf 10537246853) (lf 10537246853)) (node (lf 25841409253391) (lf 83570400542744) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 122609103093796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 1062930883168108564) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 100066497314860) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107989974220161174) (lf 837761897184313384) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942181) (lf 122609640030264) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 1098987168514752548) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615890572) (lf 13087014990) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516143) (lf 1116988373153480750) (lf 516143) (lf 516143)) (node (lf 15638241449) (lf 1099000919121363032) (lf 15638241449) (lf 15638241449)) (node (lf 3359023) (lf 1044942872669356088) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 1116998268757737488) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832672909) (lf 1004410478438940684) (lf 14832672909) (lf 14832672909)) (node (lf 8121147507) (lf 8707628891700623392780) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 878301993096364056) (lf 1204243) (lf 1204243)) (node (lf 3154452497) (lf 783712100156801052) (lf 3154452497) (lf 3154452497)) (node (lf 8120901657) (lf 105014500982822) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 8707809040083765051412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972865490711134356) (lf 13087146028) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11511308769138242289688) (lf 864786790262095916) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1990819) (lf 1004411581708681284) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 972868784883171366) (lf 3252619) (lf 3252619))) (node (node (lf 1826971) (lf 136352529055840) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 105560633098304) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 8707493781512778776584) (lf 1941613) (lf 1941613)) (node (lf 3211577) (lf 7305793462074738245692) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884532266470469812234) (lf 1135043453861691408) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970954113218) (lf 1004393986301149204) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 7748515293456293724172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 878304192388087836) (lf 1220629) (lf 1220629)) (node (lf 11216124835161132335144) (lf 8043618171436002656284) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8191345281055680184474) (lf 1062954526560845862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 891806189405683748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111123) (lf 95668451278894) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 102261024309292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443613413) (lf 1004413780866187334) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 1062942977796014122) (lf 3326221) (lf 3326221))) (node (node (lf 6510092321) (lf 756690501989793808) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 136347495825504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 1098953083654012936) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 7969885260326791331908) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 9003074065242245660740) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 102258474057744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143113) (lf 1004406080123928584) (lf 15638143113) (lf 15638143113)) (node (lf 8255332403) (lf 8117450172732132589576) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 107212852920336) (lf 13624254603) (lf 13624254603)) (node (lf 4094009381) (lf 83570400264216) (lf 4094009381) (lf 4094009381)) (node (lf 7852466197) (lf 105015306240036) (lf 7852466197) (lf 7852466197)) (node (lf 1153058410315284712) (lf 7969741118750436147220) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838921751) (lf 981891932425502760) (lf 5838921751) (lf 5838921751)) (node (lf 134153036513428) (lf 981877083783659560) (lf 134153036513428) (lf 134153036513428)) (node (lf 778331) (lf 990896933328093234) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 990895278289027108) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 107214866743354) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107357) (lf 1135026961187029036) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642281) (lf 1004423677276291154) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 7748515314347014651954) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 8560280157574954451026) (lf 2483134469)) (node (lf 22542605918217) (lf 837769590141796368) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832722117) (lf 1099000913752653832) (lf 14832722117) (lf 14832722117)) (node (lf 8389599349) (lf 891789696731217932) (lf 8389599349) (lf 8389599349))) (node (node (lf 3154255887) (lf 119859854393360) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 981868288093667352) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 118760074313764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 7748479269057321205780) (lf 16980599003) (lf 16980599003))) (node (node (lf 48932092846089) (lf 105564055535660) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 9150449844055423057960) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 129757338239032) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 990907372917112868) (lf 8658034753) (lf 8658034753))) (node (node (lf 221199) (lf 981902379597906006) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 9150422830154240180278) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 1062972122370768988) (lf 7315742795) (lf 7315742795)) (node (lf 3326257) (lf 1062958370958917688) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (node (lf 7046766601) (lf 136347495546896) (lf 7046766601) (lf 7046766601)) (node (lf 61028197556295) (lf 945860934504169484) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896951) (lf 846753699786588172) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 963859940656201752) (lf 5570207763) (lf 5570207763)) (node (lf 7583686673) (lf 85767141818396) (lf 7583686673) (lf 7583686673)) (node (lf 136903762043033) (lf 1004410480183771174) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852675792889672658419804) (lf 9002983966861419020308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 136352529055788) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1116988373152940076) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 1004418178778546244) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 8117450189224807006246) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 702645106632753168) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 9298140903429819285568) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 7231790284410349322248) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 8560172059089269456956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325703) (lf 3359103) (lf 92919001325703) (lf 92919001325703)) (node (lf 129205167022219) (lf 702645112269930520) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056095482002) (lf 1004410478975811604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 8560181039900245147660) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182728842672787832836) (lf 107212853477404) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11289920813158002606098) (lf 8043645193033766928412) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810525) (lf 105014769418282) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 1098971775351734308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 105558351282220) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 1004423676470984774) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 7969876238833885413418) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 864776894657298448) (lf 303139) (lf 303139)) (node (lf 13356277897) (lf 105014501302310) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 765686707202113544) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 8117477227315245695044) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 8707836089169320017990) (lf 1204363)) (node (lf 127005338443943) (lf 119852807585808) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033081278475) (lf 1004411577682149384) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 8560262102494514708488) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 10939105296) (lf 1155085) (lf 1155085)) (node (lf 7315365933) (lf 783709905562746904) (lf 7315365933) (lf 7315365933)) (node (lf 7852302357) (lf 103358321360932) (lf 7852302357) (lf 7852302357)) (node (lf 1153058410180968664) (lf 7748434233061047418900) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14429659287) (lf 92366493474856) (lf 14429659287) (lf 14429659287)) (node (lf 65424767508531) (lf 1134999473395957800) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827031) (lf 1062972119552196658) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 945863679390810148) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 105564055797824) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123837) (lf 136347495825452) (lf 16980123837) (lf 16980123837)) (node (lf 13282196222757368004648) (lf 1062972121699680338) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260711) (lf 9003001997752602951730) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3228009) (lf 8707908156658962727000) (lf 4630814725)) (node (lf 7046766631) (lf 1116992771199516688) (lf 7046766631) (lf 7046766631)) (node (lf 15906463885) (lf 122604942032908) (lf 15906463885) (lf 15906463885)) (node (lf 16712114419) (lf 1062926485121433612) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222795) (lf 13087146000) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 1116976278525444120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288983) (lf 127556167467044) (lf 6510288983) (lf 6510288983)) (node (lf 16846250203) (lf 7748515297854340235284) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107194376) (lf 13086867500) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136281) (lf 9150548923247225389096) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 1004410481660166204) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 1098997064119549988) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 1117010368419266646) (lf 1319067) (lf 1319067)) (node (lf 141300197728417) (lf 100063075106870) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040960235) (lf 1062977070374420584) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 1098993765584617528) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 15570641062) (lf 119854284357648) (lf 15570641062) (lf 15570641062)) (node (lf 1728595) (lf 1004423672578670604) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1098955282677432332) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 89620399128600) (lf 10134659219) (lf 10134659219)) (node (lf 4362444817) (lf 85769423519772) (lf 4362444817) (lf 4362444817)) (node (lf 67626206978123) (lf 1004413778718703654) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852565098911132447113276) (lf 846767993437601828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107144219) (lf 837765199141748782) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 100060793061420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 1004423676336767044) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 9002902911963730853926) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 819738698689216528) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 119853210615886) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 747672307484622856) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277117) (lf 8117513251714218213436) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10268778629) (lf 3473791) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578863022218) (lf 6715371531134182948888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5973368853) (lf 1004413777510744084) (lf 5973368853) (lf 5973368853)) (node (lf 66527500640313) (lf 8707836057283482812428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86321931657349) (lf 92361929850915) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 981870487116922908) (lf 16308953267) (lf 16308953267)) (node (lf 8389369947) (lf 909832139498405930) (lf 8389369947) (lf 8389369947)) (node (lf 9335178535360133824700) (lf 108856349229092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569877) (lf 878307492667850806) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 105560632983596) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 1004418179181199434) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 8707755008982864412714) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 783718697226534928) (lf 1368227) (lf 1368227)) (node (lf 15638143175) (lf 1004379691844468744) (lf 15638143175) (lf 15638143175)) (node (lf 62129856946281) (lf 909801896486043656) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162443) (lf 8117513256112264724548) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3490127) (lf 8560262135479863541828) (lf 548869)) (node (lf 88255274378863047984037892) (lf 981877083783626768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613961) (lf 860278797419986952) (lf 1613961) (lf 1613961)) (node (lf 8657969257) (lf 1062924286098341896) (lf 8657969257) (lf 8657969257))) (node (node (lf 2885787659) (lf 107214061027363) (lf 2885787659) (lf 2885787659)) (node (lf 7315234859) (lf 819738698689380376) (lf 7315234859) (lf 7315234859)) (node (lf 5570600981) (lf 1044957719029415956) (lf 5570600981) (lf 5570600981)) (node (lf 136905775554793) (lf 846758097832935444) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 819747502097350696) (lf 1237015) (lf 1237015)) (node (lf 12685041813) (lf 1116978477548830748) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057693) (lf 1062972119015325738) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 127550328602660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 100066497790006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 136347495546924) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 1062960575552520266) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 8707854088174666743850) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 9002956974950468698186) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 819750793317302288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772377291) (lf 972882532000006152) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 8707529812508821061644) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997285959254020) (lf 107214597963792) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 864774697781821464) (lf 59927477723149) (lf 59927477723149)) (node (lf 48934106587207) (lf 108864469516324) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 972858889278521364) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 95668450738220) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418983) (lf 819747498674798632) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450662432) (lf 122608834625592) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105473) (lf 1098986069003108388) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 1116999922857476160) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 532543) (lf 837765195719196718) (lf 532543) (lf 532543)) (node (lf 15638257833) (lf 1044957723592818776) (lf 15638257833) (lf 15638257833)) (node (lf 3244331) (lf 945863679390810168) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 981890277923356688) (lf 2751766537) (lf 2751766537)) (node (lf 1810573) (lf 105012756152332) (lf 1810573) (lf 1810573)) (node (lf 16980549861) (lf 765688906225369100) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140957193) (lf 107212584615960) (lf 1140957193) (lf 1140957193)) (node (lf 3154485265) (lf 756690505747988508) (lf 3154485265) (lf 3154485265)) (node (lf 66526426882073) (lf 134155384815652) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727732019293) (lf 9002920916466635718676) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 119307280490633) (lf 7516553251) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511056563710617518104) (lf 1134999473396514856) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1925315) (lf 1044957721713770556) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1099008059235991588) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 140750441922720) (lf 9298023806540972556346) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846250155) (lf 630578718380752904) (lf 16846250155) (lf 16846250155)) (node (lf 3506487) (lf 1098999263142838328) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271621) (lf 3244411) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 138546787385360) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 105013292859412) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 8707709956493916209164) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 783715955829489692) (lf 14161240211) (lf 14161240211)) (node (lf 7583637521) (lf 819740901605031964) (lf 7583637521) (lf 7583637521)) (node (lf 104575551798932480008470554) (lf 990896932522786854) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224719085) (lf 93462246801444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 981891932828155950) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 1116992771199516716) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906709733) (lf 1098986074036666436) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 9002983976757023670310) (lf 3195149) (lf 3195149))) (node (node (lf 6509830169) (lf 83570400100368) (lf 6509830169) (lf 6509830169)) (node (lf 12027736546106338197510) (lf 1135024762163822678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 990866690986508296) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 9002983988851651575868) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 8707854102468317904964) (lf 1138821)) (node (lf 30239724216359) (lf 1134999473395925008) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908953) (lf 1004400582565707784) (lf 1908953) (lf 1908953)) (node (lf 7852679251) (lf 8707709954294892953608) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 13087014947) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 963853888912719896) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241853461) (lf 105014500835364) (lf 6241853461) (lf 6241853461)) (node (lf 141303956283609) (lf 990873288056274964) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838675991) (lf 878307491728326696) (lf 5838675991) (lf 5838675991)) (node (lf 12617924756) (lf 864783491727196200) (lf 12617924756) (lf 12617924756)) (node (lf 16980353181) (lf 1004410480989077554) (lf 16980353181) (lf 16980353181)) (node (lf 2105567) (lf 891816085010481188) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 107214866595898) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559227) (lf 119853210615852) (lf 12953559227) (lf 12953559227)) (node (lf 1908841) (lf 972892981051457618) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 972875381952938034) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 8560262143176444936274) (lf 2483101701)) (node (lf 1384489) (lf 95665028186128) (lf 1384489) (lf 1384489)) (node (lf 1810635) (lf 1062954524547579912) (lf 1810635) (lf 1810635)) (node (lf 68727597867123) (lf 76969572335628) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85771370446980) (lf 107215269134352) (lf 85771370446980) (lf 85771370446980)) (node (lf 91277957943849737030778894) (lf 963853889584152600) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215052822) (lf 115461539381284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114248065300118170422165562) (lf 1098959680723943444) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 48929945329673) (lf 107214597963820) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989974220062870) (lf 7896071247040891846696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 827459) (lf 118760074313784) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 972888576092618788) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 10939662414) (lf 270363) (lf 270363)) (node (lf 1581247) (lf 1135002771931398190) (lf 1581247) (lf 1581247)) (node (lf 16712016041) (lf 1044956072647655516) (lf 16712016041) (lf 16712016041)) (node (lf 3178801) (lf 1062957271447273528) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 1135012667535654928) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906414733) (lf 891817738975625228) (lf 15906414733) (lf 15906414733)) (node (lf 8121147495) (lf 9002776796880513089548) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 878304192119652376) (lf 1543675923) (lf 1543675923)) (node (lf 7583686697) (lf 819740897712635932) (lf 7583686697) (lf 7583686697)) (node (lf 66526963769369) (lf 122606687027238) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366077) (lf 9002956945263654748180) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972861642219094152) (lf 136347495268387) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1531963) (lf 981880382318559276) (lf 1531963) (lf 1531963)) (node (lf 1597603) (lf 909834889686761540) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 7969840207837843128358) (lf 3260675) (lf 3260675))) (node (node (lf 1237135) (lf 138551552344160) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 963875880890449984) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 666607514057605128) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277113) (lf 7748515319844572790844) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740061028098481635332) (lf 3441021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 702645107706527768) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380672499858) (lf 105013293023252) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 7969876222341210996748) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 107212853329948) (lf 15944596496403) (lf 15944596496403)) (node (lf 11216124835161132302352) (lf 837755299040804892) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 9224371956933029675162) (lf 1098983323579875366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 972870983906312228) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627467) (lf 107214061568046) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 102262098051116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676933) (lf 1004418178912763974) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 1098971775351849002) (lf 3375377) (lf 3375377))) (node (node (lf 10805813401) (lf 85764859985936) (lf 10805813401) (lf 10805813401)) (node (lf 1630405) (lf 138546787516512) (lf 1630405) (lf 1630405)) (node (lf 7449960527) (lf 747672308692598792) (lf 7449960527) (lf 7449960527)) (node (lf 3227973) (lf 8560181070686570725444) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 7969939304621831503942) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 105557411594256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874094915720) (lf 882810539452432392) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7718199347) (lf 8707745983091911983112) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 92369915805712) (lf 11476787339) (lf 11476787339)) (node (lf 3020201997) (lf 1116976278525018136) (lf 3020201997) (lf 3020201997)) (node (lf 7852499013) (lf 122607492284452) (lf 7852499013) (lf 7852499013)) (node (lf 1153058410315284696) (lf 7231889370199221420052) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10268893331) (lf 107213658783784) (lf 10268893331) (lf 10268893331)) (node (lf 16376103060) (lf 92365419544616) (lf 16376103060) (lf 16376103060)) (node (lf 778327) (lf 1004423675128807474) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 1044938474622779428) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 102265521045562) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980091067) (lf 7516979244) (lf 16980091067) (lf 16980091067)) (node (lf 13282196226605860044900) (lf 1044950575089516626) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 9002893911361545863218) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 9003002015344788996178) (lf 4630618117)) (node (lf 57727112241189) (lf 864791188308672528) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906463941) (lf 860268902083624972) (lf 15906463941) (lf 15906463941)) (node (lf 8121131109) (lf 972854491231846412) (lf 8121131109) (lf 8121131109))) (node (node (lf 5301739535) (lf 10939531280) (lf 5301739535) (lf 5301739535)) (node (lf 131403384938639) (lf 981868289167409176) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 122610042732580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 8560136008302017871892) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054144109948558278664) (lf 105557613084716) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023607) (lf 92366493564968) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 134153237332024) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 990910671452045348) (lf 8657969249) (lf 8657969249))) (node (node (lf 188431) (lf 117660831187030) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 9297996782744185028662) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 1098999268176199772) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 972888576092618808) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 117654187327504) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879339946054) (lf 1004418175020449804) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986798647) (lf 882782497342423052) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 963877532842246168) (lf 3422740499) (lf 3422740499)) (node (lf 4362444841) (lf 963856087935975452) (lf 4362444841) (lf 4362444841)) (node (lf 16711884953) (lf 891817740720455718) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419772) (lf 9003056024455457079316) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378259) (lf 138551552344108) (lf 1946378259) (lf 1946378259)) (node (lf 67623924949035) (lf 1135002771930857516) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 972885284470063172) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 8560172046994641551398) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 756688302966505488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 105560633245760) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630956) (lf 7969660047360073564168) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506491) (lf 8707746011679214305340) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10268778631) (lf 3383707) (lf 10268778631) (lf 10268778631)) (node (lf 837765199679471754) (lf 9297861658262689251352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241853523) (lf 891817739512496148) (lf 6241853523) (lf 6241853523)) (node (lf 66528306077753) (lf 8707754992490189996044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321931657363) (lf 89620667564060) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289920815357025861650) (lf 864776896805077020) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510321755) (lf 882810541734133802) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345131196) (lf 972875381952888868) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15944730714125) (lf 1135014320159031342) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026797) (lf 963875879145439276) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449944167) (lf 1044943978019749958) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 8560172049193664806954) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 85769423388688) (lf 319523) (lf 319523)) (node (lf 1777863) (lf 107764958093380) (lf 1777863) (lf 1777863)) (node (lf 16040943791) (lf 8707628889501600137224) (lf 16040943791) (lf 16040943791)) (node (lf 3227975) (lf 8560199085085080240196) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 9003002008747719229510) (lf 1335435)) (node (lf 100616656707719) (lf 6442811408) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829174300683) (lf 909832137216704520) (lf 58829174300683) (lf 58829174300683)) (node (lf 16443662515) (lf 8707836055084459556872) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 4496654352) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315234829) (lf 7084369463003828371480) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262711205956) (lf 105015977410596) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2056315) (lf 846758097833099284) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 107213658914856) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 6715398561528040243240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695256) (lf 1099000916571226162) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023615) (lf 972885277557686308) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 107215269396544) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 138546787516460) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196226605860044840) (lf 1098993765584617535) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309863) (lf 972880879511109688) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9003074076237361938520) (lf 9463472261)) (node (lf 31338833174537) (lf 1135007169977434128) (lf 31338833174537) (lf 31338833174537)) (node (lf 1810629) (lf 860278797688422412) (lf 1810629) (lf 1810629)) (node (lf 16980549875) (lf 1098955282677268492) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222791) (lf 136352529055760) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 1134990677303361560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120901719) (lf 127558314950692) (lf 8120901719) (lf 8120901719)) (node (lf 16846250171) (lf 7969876226739257507860) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122774184073) (lf 117660831105068) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 981877085260431400) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 945860937725395004) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 1044956066809085988) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319063) (lf 1135024766928781398) (lf 1319063) (lf 1319063)) (node (lf 106115624304800) (lf 1116992771199991862) (lf 106115624304800) (lf 106115624304800)) (node (lf 16846266603) (lf 1099005865245966440) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 990910671452045368) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 127554691580040) (lf 1117012562409111568) (lf 127554691580040) (lf 127554691580040)) (node (lf 6107619411) (lf 1044940126306500620) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7231970430594467725324) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 107212585173016) (lf 10403094675) (lf 10403094675)) (node (lf 7583834157) (lf 1116978477548273692) (lf 7583834157) (lf 7583834157)) (node (lf 51133398212635) (lf 945860936248999974) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792886373586534460) (lf 972868784883023908) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107127827) (lf 878304193596047406) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 963870381587218476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 1044942878508122180) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 7969939287029645459494) (lf 3260681) (lf 3260681))) (node (node (lf 4362346525) (lf 837753097467133968) (lf 4362346525) (lf 4362346525)) (node (lf 1876165) (lf 7516979278) (lf 1876165) (lf 1876165)) (node (lf 13429788193594314358828) (lf 765686706262540296) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3350935) (lf 8560235109484052758588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520453) (lf 3506559) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 7084306412609045069848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241804357) (lf 1004418175557320724) (lf 6241804357) (lf 6241804357)) (node (lf 113643749955258445950943320) (lf 8707908114877520871436) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537345173) (lf 92369915838504) (lf 10537345173) (lf 10537345173)) (node (lf 12550824083) (lf 981870488190664732) (lf 12550824083) (lf 12550824083)) (node (lf 6241869853) (lf 945860936517435434) (lf 6241869853) (lf 6241869853)) (node (lf 9445872510601273245884) (lf 111055640920100) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569869) (lf 107214598160438) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 1116998268757737516) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449927719) (lf 1004421477716131914) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 7969939289228668715050) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 819747494782369808) (lf 1400995) (lf 1400995)) (node (lf 14564253833) (lf 860268901815189512) (lf 14564253833) (lf 14564253833)) (node (lf 7584211053) (lf 945830694041878536) (lf 7584211053) (lf 7584211053)) (node (lf 3244363) (lf 8560235113882099269700) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p29933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43de2c385b0a1eb0164020808296533b14805847d200511c6314847095072ca454150f3991a368c2438d689d773aec7f084871fb111c60748470a1e324844d3833f11c143be0ae845f09cd43b62a1801b04550dbe1d8836e966b06f40e381488f5716dc043853304d620dc3ef87aa96532cd419f833516512cd659a833917752a8e0e281d302912a0e5518a8306662aaa875d0d703de071c0d350e981c611ca873c0150036020a872c58b21b1438e020810521c3006404150dfa1be11fc23b8f1ea1bf3ccc2458f1ca1bb147426c50db860a009c137816f06e1436602c822a88db146c28e846c8b17162c2c4872485eb07ec17a50d783de052286ac3d901c611c279ac6b706dd3a2e79a8e8b08fe3a3a79ac499090e3cd2869c3d908e143462bd80510b3a01bc867c83f0ec3207c3b0422783fa161c11343c3875e07cc1ce83c286e30ec41b850cd87621adc1b850cb82ce06a2864c5c9013609f215fc3b5057d431e1d781f1077d43162ab859ca1870aec860c5f90bee1542136c1f9010e09b285fc7130e121a6a85ec72b0db142ee08e84b48fe3207c3f850b9837a071c0a84773903e1dca85bc5670b0e422a85ac4c90a450e7e1cf873f07891cbe39783baa167144c39b8524a1630f2c2ae83dca15f157c2db81f9010e3dac13587a30f1542b6845873d0e4942ae09a812f1d413c9e046826a8f6f218c3db415382a6158c2af901482a73c942ad8f26829f053c0df8152a15303a423a431f87560c7a853c03107ba01ac852c5d70fd9428e01883dca13b009c0b181d68f5b21dc3d641818a2614940c0909b90461df6436877ca11f07cc846c11d02a141d62679074a1171acc3588550845307f411443c7875e1d041e34fb7875e0f1a7a6c7e5105320ac41448478086037c01341ad823607cc0a841ab835606f40d6475b8ab208223aac58100a60fa23a6c20700da1a763c685d790ca1d6a02dc55300b63f042b58f031f5207d401e85d70416016c7e08f030ace422a2ebc05b1f821e4c3aa87f10ad63ea41e58f03007a426a02dc05b1c023c0c12790a3213a3edc2a9869d0ade3f0c2da8299040e1e3c3a688471e9a180c2eb4f4d8d3a15bc7e1908d1e9a3f1234ec05b1c023c0c12781f52146154c104805b1c023ea4851909d1f6e0f3c2a9908e8d331a743858698a14700bc781509da13a10b47d450a1a12a1e3a84fc1f5049e082284ed08d07b6163c2188572a137154c1ee5099849e081a843c6cd0bb941b63a688470bb1016e836805b1f8542061248281040d1e9637983a280b7154c8468fc500b615bc7d490810fe21d543c98f0303ea426c3d2508187960f7401b8e5901224202836c5cd211a163c20385729f7f180c2ec405b80b6101c7d44f6b83ea00d48434f4d8d9a10fc7df474b8b6a176202dd08d1f8a016c020849d1d4d016e02d908d1f8a14f429d874b004d1e9612482088e971274753848501c63ee23a3c1ef0299016e3a3874b1f3e14f429b8d2f1a623c0c01a8e5900b63dac84c827c80b71d1c78180591e9a08dc84d8fc303ee016c7d9857b00960aac3d2906ca13715bc781803d1f511d2e3a380591e9a07dc2a98f03046e00f47d4856f1f861d2c15182048f2f02bc0c5819303ad1d1e3a387971e05426602b8055001a424c1b281d6a12f0f742ee87ef212b215c4234191832202ba849c199015d1e5e02c8f4d03ee154c3cb483b85023daa3cbc23704111d1e781804b00b63ecc3c587470f2e01647a681f70af608dc10a883b05563daa41dc05b1f6615ec02c8f4d0f161d1c3cb804b03ee08dc10a82a90a7a14dc13d474b80b23d3411b85530f1a1d2c41d805b1f6615ec848c6030b3542362a985711e063ea41e5803d211a423e3c987550fe20f72846cf030ae23ea401e855321123c0c2b6908b85323f0a844c249040d421e152820aa10b19ac093832ca107031c70047fd8ffa218c3c5508187961274753801d001e34bc69883dd092e00dc0188fbf1cb238040ce808f020a41fe0a1813f03ad41f63358127096941ee0f081bb0a461e0c43b88208d0f1a1c3468724a0f31de44158860a0ef07040df82bf0e360cba83ac3ab021a194c19086830f8621dc42c4dcd8d6a13ba349c69305320a5c6e646939b8a0a7c6f5468b812602ba2efc68b0d261c922edc5df0a56176a839c5b50bb941c6298859ca0df1afc1b640df81be03740eb506d850e000a834c57d20d21674833d0670f2d1bfe1da82bc8dfb1bf438486fe8f43046c0a447578eae1e823fcc81f0ff141ae43187fc8feb1d1c3fa5069800a00042be8214a0cf218c41c47a390c61e8a001c005000616dc13547d18eae1f423dec74b10751d463a887bc8f331e6443287b88f4b1e9410a506590ca1e6215cc3b505711e963cc88650f49418e39886808f4f218c3cb477190ae1e9a092c8510ee104860908125004d4186091811f004d417e08c8117004d0f161d783c4a0bb1f4c43b88689c9b0a6414b82811c99416e79d829f1c6d41667a3829f1c7d415e26584c9156712f45595055837e071c0d4505383de046c0a8505183fa006c2a1822ca09f07040e481a8840f07d4103504da09a25bc16888bca09b0b4c17488a4a0971c44387904980ba017c0eb50478236053a822c47909163b2a6e1d0451b8600ac0178e229b8741146e780351b854116016803300723712821c1ed0775) (ReplayFast.packedGroup 6 0x4ea866c167219945de293813da23e04f28bac70b0e261bea8b9c76d109545c63318724a2df17d422c46238c461c928b6c1f1219545ae2ce91698f7a1e328b3c70d057d45963f291639052149a8b0c6bf06e1457e1c09140a2bb141c3968524a2b71c541b8515982b6455e353835ea2ab170c13c515381fa03dc013512984d20d7a0dac0b1036a44a28a8c527223e04ea86dc73721b642ca422c7bd1089453e15c82bf0bee09f28a6c7950fe5452e0e78148a2230eec888813aa293418419751478176116a8a2c6c109e5450e32c8115095d4506353815b0752141c39681e10a26208441187d30efa214c1af835d0306061436d86d90ab6021c2db861101a6176442187a30f6e20bc13582f50cae17cc419513f82360cb289ec6db10e71e04439513b82360cba89cd0db0a4944de2c38228a26b1df40c451338bd61162898c55f054a44be7b5912da1421772893c1e1224d44ae0798182a2530d7c13386fea24f42cc892d09b0309448e7a68524a227056c0c251118ef21f9287fc15d0d4a117c27450f18d4a13a2877c1cf02a1439629190db8db6430e42988228f0f0f743f88786a16f1d4c41050b583e23eda857c05500ae075a853c00b0f0d428e2b385b0a12f07cc7db5093837620da843c017010542062b390f6a0f71cb483bc5070a4541d61af87d98fb220b22adc6d90ab61b6a821c20121b50ade1da82b68f2f010c3cb47ab83f21eaa793c51320f53a2e1e59096857b07f415e41b18ca206c2598c3b521852ca60fe90e4830307840c04a838796429a53ed10d1651220628a90ee90ff1ccc85a487d8ab6421a43dc33d20e921e616b911090ef145487f486d876a3a2a435cb3121e1219653e8a8290c707f485b472f874e1cba42fc2a5215d215e1e590a290a316ec793482b838641da3adc1f50eb5207e01f9092903b1564840420383ea080a135c1f904d51496289852487d30f341f4432187560c8210bc1f7042d084e0fb8212842b07dc10a421183ee0842191c3ab06450abe1d682ae841307d4104420583ea0812105c1f504150bde0fd82f685e707ec17947e9874e410a1ddc3a707750f761e583dc87cf0f341f344e78a2a139a22cc51908b11e163f487848fcf1fa43f347d98fd21f623e4c7e90f9106ee41581ba8eff20ac3bf48079056201a3efc82b10391de641587788f6b1f7c3da47958fbe1e523b6c7df0ed91d8e3ef87628f831f7c3e0400b903e002a3b5c81f0ed5213e428884e900b2144402480d90be2032409c85f1025214e436886a903721b440d480b90da202a3eac86d0fa920ce43b88328ea721dc3a9481990ee2062407c877101d200643b88008fa721dc3e947c390ee1f0a426c84d10a51f7642687dc8f9f21343e746af90ae1aba3ffc8570ffd1ece42b87b28ed3215c3b447cd90ca1f323d8c8650f6120be431882e8e8b218c3a2470790fa1c1a43ac8810e0d219e43c8706906f21fc383483590f61c1a419c8750e0d1abe43386ae8a6720cc2994831906214ca417c82f0a651e2641b85328f0f20d429941bb8f0e06ea3c2c78903751e0e3c281ba8ea71e0c0dd400b8ea6002a3a7c74f00151d263a4800a8e8b1d14005435b87520d6a1aec3a906b90d7e1d4835e89d3145427444ab8a2e12aa256c517095912be28b84ae88af146422b445b8a32116a211c3cf084510961e7842488430f3c21045238a26148a28fc5130a3d14862898520a08b124c82250ed83da444a78ec3b11e39373628d8dcca1b307f486c50bb8a3a42ea79ac3b11e6943a61ec90e8a16707ac85950a98c5242a27b5c55f1ed51d561e68754a0df0ec483742bb876a0aea160c3b5058109de0ff827684f707fc13d427983fe09e2275c51b09d510ae1eb842a86570ecc195432f87660cba198c3b306610dce1d8837286db0ec41b6436b87620daa115c1fd045508b60fe822c84fb07fc13e447587b211d2237c3d908dd08960fe82248973147425c44b78a3a12da25ac51d09690ca61d98328865b0ecc196430584020c1213fc1ff04fd11ce1ec84728963147425844b38a3a12ca1e0c3af07810efe1d783be89e7146c27944ef8a3613ba276c51b09d913c628d84f087db0f541f6446d87b211b2864c1ff2191153e2a790ec873f07c41cf507d8a3a41f2842c3b32109448609c911f904a1dde42f8776857b089411585890579205641588148f8b217c3e2511d83e20f1288dc1f307890ade39282b703ad0fb6030858d07d91ac610086b70d620c1288cc0bf017a009a88bc543003608a288ac3b30cc2046c19651138a261cec291511185b20b6c525510f8e76132c28280f314fe426c885510da21a11ec24a84911d7944368868489090a3afa886cec9093a3fea238c3d908e1442e0ef83792213056c0c141b18e66145c87f845f1032206c43b886d1042204485a81b10959441e39984c90a0a29fc882c1e1220720b40c187818fd21e02880d10113f60b7c505510185ba0ba458c50ff82c21ab422f84e89e3b1adc1b64e8b84e20db2744ce8b1e3a3a242418f208a4f144c2934b39899212fc59c4aaf899a132425f8aaea1fb0ecc08d8328a1f7058c0134a9f904a217642f885c94ff144c0f085050a4529f654f90fb14fe0cdc53e50fb86860cf45924a9f868a0cec1a08a9e96632cc44618343121d2cc61a2834111a52cbe597845f166143e65e7845f17a5)) (q (ReplayFast.packedGroup 6 0xe36647817d0abe33b42b28cd3015203b40e181cb071a1f74897844f034944be647817d109b1594669855f089633b23eecc8f0abe33b42b28cd3075e2bec22583af19ce140c57b438d991e05f42af8ced0ac633bc05480ed0386072c1d786ed0dde069c569417d991e02a401c83af04161e443ee884d19de47d4897817d071a33441d08ad282fb323c01c820b0f1e42549138cd102fa339c3769218a44f1bbc90ccced04da17728fac6c3225f21346778c8f015200e410587910f9e1e4c3b9877b225e338c90c91f501e944be054884d225e33ba910c5690926121c6718cdf24371a4430e864897eb15a490c8bf519c5486609784932432301a8fac5690152323c0798ccd23ea338c23e849319be334c30e86490cde0d34125840d180d47d6054912f8ad22fd634886490c3a337c2439220909b02a424e8cd3092a486a3bdc0d501a6337c66585f387620ecc18ec0e90c520c12054cc6b109a33b464780a9061a33bc2b185f3063a30fc152912e8be70c3467783b1075e1b0c36683a3033e339a18ecc6b109a33b413680a9060e332c1868cef0c22323c2b18ccd06ea2fd438c83b10e220e941d9871f076a0ebc04e819b248e0e8c66486c30dea0a3427a8b4d126e2dac5ad8ad306ae0d5418e81870ef617cc31c8b7f10aa1a5c3ca8409041600f466945f38ac607d4339833b106608142f991f4909b323c426923d243b0a04664484da46e02a41838ccb061a33bc3088c8f0ac6082c3c8884d244e18e436180a9061a33bc1d887110e3e0ebc5bf83a30d2e067c204921d19cd489e054830d19de33341d983af0c6a2d6c5c0833b067a1bcc5878a8b19ce489c90ec49719a502a6054921d199548de6478035007a30fc2278cd2a43b0ec41d980e1060a18a466f830b19de121423d9244a25f09b48978c8e84db16dc91b8cc88153323c90e8ced0abe334491f8ccd048a08143c587a3249a48746768cd1247e323c1d883b5075e30fc01a826d169a2dac66480a9246e0b54928521da43a3342929c203246a029290ed23f07620ebc5b5923d243948fe64782a3051248fa054cc8f0abe3dac91b87930f1e1dac84a80a907021772928cc8f1ed61e3c84a855f0bb1493e5ec833d177149361d883af16d6491c90e524b8886334a924c3b919a1491e1d883b5245549169108ce2a4871104676524196fe0cd45b3523f99da332491ec3b1076a455291dc1470d2d48e604380a6a46f0ec41da85b30b6a09fc04d8cda84db0d442db826ca46b1da43c75233a45e0822918c75b245f1e4c916c7f107b948ae0498276a45315ec02883e8a44f07440e1808108120542912c57b2189488e040815099af0ffc862857b19ad48862048cd2a43f33b41528c3ea43b0d44664521b8812338a90cc40d19a5485e3c9876105a201ca90ac61d21d108961d983b500b208928fcc4c723f1484e1d486a7106548463e187e09d2f00f401c8e968c4f07fc0fe82ba8c47189c311520f8d4e1b6a906c039040545be05d916ea36707ac05b91b30a4d482e0f983bea41300bc1258563240f01bc34e8208a40b079c901c1390eee2094293520182e61b0427751a78e5a469a1aec15b0d4e0d720bbc72d09f21492092c1dd1042209c3a9812502ee032a825c70d20960afa8ffc659022a0c828acc38904d245628fec38907022dba8fdc507030947e60878651095947de78c82471c1d47d63ca8788862b0bc43168314a3e747cc702513d8a0e0e0489e51f384a609147a24e059c0a09541238f069c0b38141248de0a3e3418401382fb0659211e04981ff108d47be0f0815d09f64496892852281cf0cf407350758d4e056c83a51ed96ca47ae19e810d0ca60c828f4c29f053238ea8f3c29f053238ba8f2ce5b052e3c22820cf45052e39fa33ac6751f9219e482046758cea19f47e551e3a3c62e5427d8ae0a3c713e42838ad8a3c343240ff84f3013205b413e8547004d416e82d8299052e39f28efc3a90d4e17ac41951dd8ba61b7a8edc127097145460f3915094ef13e453b51d98d4a44e28ebc1e7027547563288680a3a304340878b5e81cf04348e840e581ce03940eb51d3965a2d1c8ac8ac8a3a31ccc0f384cf22a1473e2808424a39b059c1ca81a2a3971a9427e90bca3930ec40b381d6a38f059c1b8442782d2109c27851c58e6e174c35284f90db5468608a91a0a387024c8e0c5c304f543361cc90cca37f143c37d51bd82ce3cd2111c0bf04460afa8ddc03f015d42de28984c5021e42dc29351b9809e085a8dbc2b9039e0cc28dac5c704f946768ce8182a36711648d8c805104d46a628181e7235146be09384b6a35b047425b51ab85ce0b8458d51a98996469e29190c30db144e63969138a34b446415f44ed87b20f5c27651a38bce06d28d0c659063d10a6214817109e1467e7db870b0e1a46428cec77f0fad44f60ad86a7227a06128cdc0430d15466602180aea32f0ea43e9875306ba041c178832ca32b0574274518f84320aec15c871b231d464e0638188a323086415f918f839e0cba8c6c76d0fe5462e3f983dca313002c3d451878f7a1fb28c2c063041a163c1315183808242bc0135181a15e020a8bfd0c30a4504f60f084cb01e604f453f480f9036208a3a7c1c10789042e40788210a4d0426085810905ea1d443a7517d84ce455e0ad9156a2f7058c0b28026a2af0e048ab5179821a) (ReplayFast.packedGroup 6 0x1b42cd92370c061124660404b8386012c633840519461274647404b838602a41d983b50b0e08b40258227045e0964613826d0aca157c60f82030f2614bc3b08c7317fe31bc20487731901307e054817d052e0a049248c43089e3412297c0a903860ecc1da822704da158c623855f0aca14bc12c8c2703ea161c1168019009608bc3c58793189e31dc60b8c2f0e8a113c21b8bfb0112307a627c76119bd311e1d983b5044e08bc12c8c1119ea311c34e920c84db0ecc05483b5044e09640e18c27045e09b41044c278072332c5ff426d84da070c05483b3076a161c1168019044e09641c681d10e3e1e4c3f88c4f17fe30cc01c83dd182e102425b8c2708fa308c30e90d298ef034c06a92451819313e3c987f110ae02a40e187930ec2311c1d983b5044e332c2c3822d009608bc1c6907118ee31cc0638443189d311e1d983b5044e332c117838d2442311a136c1c3076602a41da8227045e353c66582090386353c3c987f110ae1d841d980a9076a089c665822f071a09b4623cd210886311a136c26d1a9e070c05483b3076a161c116804b20e231ca136cd4f038602a41d983b50b0e08b4025822704b218b4204920904d9353e0e180a907660ed4113825917fe12742028c1683870ecc05483b5044e08bc12c92510386158c2028d4f182e492c9194d4f838600bc20292510ac602a41d983b50b0e08b40258227045e08243c9878f0ec21fc484a806d10ae49240638c4b089210cc2238d631a9e356c3669072a41304d490441c3a4a202a41d983b50b0e08b400b804b044e08bc12c81c3193e49342028ca2a49b300c2b0924b07ba1fcc3b1806d246e2aae0cd91988387326460183b903861024651856124960f743f9876300da493491b41c39932300c31681d10e22070c38f83af02a21a5c65a8679026a2aaa07ac6d301e9494620292509a6f0cd45094d099a6e0c2c6845251a4a202a46518d211ace49241858d0d061a34ec1dc83b1075e05f45b5835119ed49469288565076602a41da822704b2492c1179232a4ab1e541045251876602a41da822704b20ebc6018c99198a494491b8c3b061a327c1dc829b142d4946928830d193d49461d980a9076a089c12c924b249b10cc2238449195632e466085b50aba1b4c14e8e8aa49700f40188c02a4930a040be8cf6a48b0ec41d985f3060a187c6d0521b861e0c4c2b486f12435323e6338cc50ad212642498487197232d465786910be618746475243810e022491fccf719a2353a91bc0c71875489e917820699eb0a040be8cf4a4430ecc1da822704b2304464c803d0aca161c116804b045e31bc9108793041148863b0806f025e103c6974d2584ae00c43f987ed0ec61ef4037833d2189338e19e834316b5313e61b8ce3189d31de036807300a204b463b4c479a4a311c0288cf282fb0ec41d983b504f205f413b521fa43e15642ab8ca2a43f357c2b28cbca43333dc1448d3aa42f0ec41d9920781c20c128fac38d194e089411792250cfa104465a51cf828e0674082516b890e127424c8caf198a32e430e856d0dda1922675c03d19d608228b1c05100dd41c601c812d0496481a679c0c700d933be30e90d499db207491e8cf299d71e343de922499cf334c1044ce380a2337e096806e99b7024c13f4cd7810e029260dc38d07660ed42ba857b045a016460d4cd38f261fc442b4cd187620ed42e4809b04fd3336017875a999700bc0168c669993458c3e34c8f861e1bc43244c6b989e31dc0bd8d72987f08b42a08304980f15648b5875a94af131c2678a5694b7296c4f484c514c92fd634e820693bb277419b89e0909b185c417438d87660ed4030c58d00c208b2136cdab184e32046978cb5025a48220bec53f002e08b207ac55f0416428483940a98152334c0be8ce7191e03d461f8035071a1e2c3c9878f20d61dac84a8441085a33b466d855f04da0a948398089239e029a1c6cc8f01ea30fc0548cd31ed6490a07ad24b015305f467380f518d602a424b838c8ef7159401e912e82fb05f40548c8f087e1114223842f19a633b461f8cdb0aca00f41368f6b01121e4c3c7876b212a029417485d88ee704d4037438d99de0c349248ccc84c302245d140f581ea33bc24e8cd3093647d207ac77b191e00e45fa826119ce12642478cd319c6102c1c687930ee603d40bd8443187d098613085530ae2334c42687930fe2323c01c83dc84c33334664884d0f1a1ef45fa80ed191e10fc669848719be18742f9830f0de248843248ceb0cde093466b826094f702342dd842484c3323c6668ceb049a00e407680a903a2070c1da8c070292098490b8a7a9993338c249921897eb03b4666812d0262301c671840b19a612642438ce719be2fd42f9830e97eb02a41a1833f0ef6323c42686f10f161e345fa87b70f7a33ac664855920e133260548309199a332c19a82f4909b05f46478039109a082a0becc8f07620ebc91f817d19a23324146828b19da30fc379921d83420e8a1c6cc07191e0e34123920ca43310fc66951f5887e339a897d22f04152e8e3c9876b014d1f761d983b5075e2e8c19e8a9a8153333464780a919d609341c683af161e02a412e438d871a323a054cc8f01520e3690e817d991e491c91e921e815305f41c68c8f0abe33b42b28cd301521f742258ce68fbb323c2af8ced0aca334c0bd844f187d))) (q (q (ReplayFast.packedGroup 6 0xc14066801d003208b429f827f011a1764152817b079e022400580a700a231aa0bdc00517ee1104221842d087e17cc06c802f009602a43ad878b20d60ec41d981d1060a00741da8019045a14fc13f808d0bb20a9490b87930ed633f46c0817b18f5074600280d9005e2fdc02580a90eb61e3c84a878b20d617cc21f842d088611041d883b3076a150430585450c3e08b400b827f011a176415281d119fa36046c585b710f917666cd8d871b66341404485bb0bb1074600282a50f1e42543c9876b0f1641ac06c802f009615640fa80a9071a0f3c2da8089084a177441780a70a0215ec6b9408d98c631546298c5b188616d404685d881b302a41d983b5103a03645fc92170a8208b402c81d097f3001401a8039007a31cc2218c368c1f02242ecc4db0849036606c80a9000a2fdc025875b0f1a1ef460d8559212103665fb860f087e110c22080d9000a012c3ad87930ed62fe42ec8bfb18c636cc0bdc17b2471183e0028bf70096183c3ad481d97f22fdc0038005009615646058c0d1a1a0f743f98795040e207467682990bb13036605800717ee0014025855901b2110421682071a3634443c786030b6a41b2605c007000a00f401a8d0d088631125fdc00701520ecc1da8d1b185e322402c92170a8208b25fcc00701520ec41d983b50a7e1514116801900b20c146064817803a0c122ecc00701520ec41d983b51a363414617827f00b2007461f42279082070e3ca82048183081485085d8800f030422181c3000e0014025855901520e341138bf7040e205c3c79095189e16dc2da8cfb19a235aa5fbc04b0492001240bc04b0af6089c0e18007000a1564103878d0f7a42423e4c4250c27029c2809072844f089c63181c30182001c002804b0ab2092410387930ed610b46c38089014a031c2038c2e844f110406041c3818203661ed82270009030600280a9038603040be80d90502310a06cc297000903060e18007000a012c2ac81f501520e341d2861300c6093c103878b0f261e343fa87610fe21ef463b8bf71a96312c29783cd0af6458c92183e900da16740f1810f0e8a030406c80db0f0a205c8fc4613800e001402585590416001c307c005009615643c987f107ba1e343de80a90096306c0028559182e08941178d210822355c33e859c8387001c002804b0ab202a430786130e3e305c112822f03851c7e02580050ab2093c0e1c2070f1e425422481c28c27183c003800500961564844800500961564917460f800e02a421d860f044a08bc002804b0ab248c2307c007087602a40be8005009615641ee860f18160a342248c2e8c1f1fcc3ca8007000a012c302c24f0eb510ee05492490009001e0038005007a089e14c8c1e800f001c0028035007a11042248c4a800f02a402580050ab20744112822f000e08120e8c005005e00d401e8c1708862fea003c005006a00f4025878f212a070c221800718c5070e002804b0ab2358c7df85b70b6a48fa025cc2d01520ecc1da822700b208b42ba80050096309c6dd855f03ea070c1c68d77079a10ec112822f040a1e2c417878f212a177435085d90bfe18146998bf903a20e9438f83af1a3217cc25c8d970c1e184c6df887506121f246a283b916ee2d6c08a8322985b10ec0258c271b76070c002855f0152089c112822f040a1e3c84a85dd0d860ecc1da8059045a15d40fa838d1aee0f343c5882f0a8214d4388871f0c2236fc616869b0c9130b62088226984f309c002804b007a00d46af844f18bd309e21d80a9044e0894117804b000a080c3c98c2d0fe2317c613844f191d30b60258c471a06021c002803508761e2c3c9906b0ed6029c21884451b0a36bc2dd84ff084910ee02580a9000a0a0465542278096089c21d84491b7510ee002804b015210ec1468caa8877012c6168227184e329c6af8c770fe61e54002802f0875329e2218226984f0014025921f0abe113c6dd42278096089c6dd8ca70096317c6138005009602a41458cab82fa340a653c04b0882487a613c04b044e36ec0028c2d005e082c02587930fe2309c63bc005005e0f72113c04b18be0014616802f0abe0a940e182271b0a022463b878b0f261e3c835876b0fe2425421280a70bba14046d7843f191f0f746af4c779ed60012113c04b000a317c152855f185a00bc6688d03044e10ee1238206844f021c3c9876b018e02920e1c5b70b6a340c6688d84800b089c0e18005187600dc2038ca2844f00140e18c03005630ea003cc4f0b6e16d463b4005800a070c9258c8e800b323c0548225044e012c65e86030aaa0ecc1da8059045a15d42a0838d194e08bc0e180070002001401d8c670b3620e43de87f507d2129486a8caf08c211fc4188cb90b6a10ec655422799821124113426d9072166a113c1c3198230ec01b8226838709b40e18c8f8886328a640c2c705ba2ea23b3c7670bae01b263bcc4319a2314a627c5550152180c2ec8287053e05f46214bff8c060a7c2ec48498af6166a136c26d00960ed41d78cbd187633042aa8c47192616dc149860316a62df42ec82d117fe2122623c17d015121162cd88450bb1309e2208d5e97ff1dac66b452f982e01446a5426d8386089e2208ca283870f6c02580a90386487c65e83dd0fda1ef48fa8c9883870f6c02580a9071a487c65e8ca7180615ec028825510ae1fcc3f687630f7a) (ReplayFast.packedGroup 6 0x21546cc851b14e211fc6438db10396351c378881c839732fc2b2803d14ee072c6de4a77997e159401e8ab910aa366423f8db114e2321c2288c6114ee44ba574c50f034d2ae655c8d611b822dcc643849515d12dce6e087dd1b3211ec5744b25953e1a0a58fc8130f052ae66e0849d090a2ae46434ae98806369a2e4c55d1d15026e28d809b0b9210aa572c6f10a212afe00b80ae95731f746cc4ab590ba1a0a432c51d0a362192110c32d065e0bf411085508eb71d6c55f8ab50a0e2ae255fc4fb0a022afa53bc51b054a0a846de8d470dda2072539c037245929c624e84871b8221546cc4a5ba31a15fa43ec47918ae1f7628e851b10f91f263e487dd18c1215630e846c8fbb21543ee487d81c611ba432c3d9215121561248c3c903b067c28847dd8aae0f743f987950fb90aae2cd82ab00d91f761048c3c8fa331441f68c408f9300f461e47c18e5a1b7a3ddc6c102e60dc230ac6150d4e0bda3d2c1fd04b91e2628985030c6a21fc54f86808ebf0e5c79a475b94e229dc5394757a30e166a38cc255212119ce52b8a5a8c730d3c13e45f380a608522ecc6b509d515fe04480a48a5f05a427943e78af601441f3452da0ca1d2221dc6470ded0f2e33591da874b00d40178dca86af41943c6435585ea084e3db878a811b02343c582090a5a14a417a8799042502363d387b70119035e06b8cf685e7491c67b42ad825e01ba155c2d504290a462b2803d07b90a262db85dc83970a8c897417b85ee1f043c440d785560012025c38716e5001e0038ca3193230ec06b804b07620ebc0bd8c670932487465c417b87620ebc0cd83a281af035c64a800506360ec41d983af193e0c3c188817b195e0f64071861d08e6072c1448c928397010c002820d0e32072c1d983af03fe334404984f1004e067411c83b9020a2c9403a825a82f7001418d861701b60bd43dc87cd04720ee41a4404b81ae3254002831b07620ecc1d7817b193e0c3c188804b0c8632bc5da8bbb08fe0de465c819d15d1012e64f8c9507620ecc18783110c862ed42ec83510096324a0bdc6c302f632bc1d08291061a190c297429181ae3254002831b198a0c4c2b08611092218e402180e3196a215408287d10252051c1a5823f180505ee242847f198a1bc465c40d7992a001418d80d702520d0c3ee83b3075e0ec45d8924716b609a464940d78cde14bc021843b1982157464a800506360f2c5f9817b198a18442428491092e19cc3388caf196a32e4071819d020a051c601924b009e08fc9238c930b6e01bc002831b03ee1d643af87a70f6e20bc3e7821105ea15fc1a380d705e6001415683a507660d541ab8269106e2b3c0ef81ba82f733042ec8caf0c2e036c23f82f519721eec0ce909505220c3464f85f306a2324c0bd871f8a6e1c462a286488be70ec41d983af17622edc1c38ae48523157436186f1193e491c64985b7052217722ecccc10e321c440e580e30c3a11cc2238cb909e2334464985d9061a1bea2ecc3b107660c3464f86d306a22eda297cc67090e127424c8493195e331465c8cb50a5e1bc4187452f8c3a3254002831b041a0ecc1da8649243614dc65e817b0482324c12e82ab163d10ee337843b22d6319a21dcc9507620ebc21d8cc5092e32e40ce87a5062110ee0258c93000a0c6c1d883b3075e0c3464f828986a20ee45d841d18eae1fca046c2130a620bd2003c5f3000e328c65781d1198a0c2c04641d1800e328c2f98485195d02362438c66800f17cc0038553243e15942b1855f1aa6359c6b1830b0c3e31cc241847d1ab6355c3768288800f17cc003808d03a210ec62a8487186d10ee21d852f0be6121c6cb452f8a5e12742f98493090e363c3488da08a5f00f42f98005090e126424e8da11b2615a430f86491a561b0c37886ed0466082469f8d9b0f1e0a8c84a85dd0b6616dc0bd8cfe887731bc0028233071b00f491942898d2219220e8cc4b000a0ed41d7924719ee0a0415580d994222d341748b52811b485c2a28307011a312c6908d3b02f633dc144817b19ee34ec00283b5075e0aac1dc8b4c811b0c2c2f9808d18aa1214632408d81c20c2c2f980d9011905ee1d883b519b5036602180d91b4211e423f8dab239e36da06cc0430922121424b8d8f239e364a046c043007a0c1c070830b0be605ec10480d90f221f3c046838d090a125c69f81d11b250e3601e817b04121e443e780431b42352423f8db703a30674082812907720d320bdc005046608d460840d98cde00f41d9830b0be6001410683af04121e4c3b0808d01b2013c037812904b6219206ccc23090a30ca046c5f305e234242428d2a800f001c01e8005046e48c2003cc4b000a08dc003875b040a00e46399247060e4862003cc4b0f1a1ef42248d630c0600142be82370b1e08341d78599000e359c1848d3b1a4209741dc8b3280970ec41da85c319b5001e33b8d20800b0014025855917ee03640178007011a1d6c3c987f118ee312c21d871e81530a94103408d800e001406c802f00c62fdc025855901520e343ad87930ec21fc463b852f19e5001e00280d9005e2fdc003804b0ab21104221842d087e023468d8c451a22345415285b50112081c3c587930f1e41ac3b590950f9102365fb843f085a110c220800501b200bc02581f501520e341d883b3076a17cc3ad878b0f2641ac3b581d1242e)) (q (ReplayFast.packedGroup 6 0x2fcc01c85590c1e03b41f6834d0a3a146c24e849321e633c46d683d9215211bc2368d1f019a007400c85410c1615142158d8d0f7e0bd418c822b045e33ac33784d907ce020461a43e78ab207d41e68051213e1e2c3fa8745105e107c1f347bfa45a1efa5f9c60f16e72dcc652849d198d2dce5b9885519612ae669680ed184a2a8c55c4b738c1e121c6524ae595ca15542228d6495cb306401680ed1546348c55cd0dd04ae04b433790d08c1f10fc201860f10aa1c646dc84951b491c6624d848f1b59183e3078613891e120c6c8460f9b2a11f46d245758e1e147438e8aa30d2a136221ac855091e120c2018d9087db0fb428e8b7287e300bc2ac8719053221043ca8ae487db0fb43078c1b15723024017824f0ab215d424384830c26137c1f884348c1f2fcc42a860e97e70fb424a8613093a100c26fc51d09bd0fb62c783cf0fa22fe428e87dd18362fcc1f68c171a9a11fc2238d74982f163c1e784430fa12fce2c78bf90fba306c1e787d117e6335423f844719d12fce66c844d19d20fc423b8612886b35346ba844d086a112c3e88d6d1af20a945f980a88aeb125423e857495730fec2088613080e35342c78ab917f21f7423c8c1a95730fec55c46398f6e07ec41782f70b6618e255cc411080e184c2498d4c956745a4104475d8dfe08b22bac60f10aa306a233c6430a210d362bd857d0b1e0d343098575079e1f445598c1b08ee11e4233844d0eb92ace2c785750fba2fe22bac1d3038a0d34076814d0af615f43098c1102621c742c7870f0d3619f455e851d15650d362be857b069a219455c8c171836121c3ae83f10ae9306e28e8ce107da35ba60bcab9069a163c5d8c30b17f12ae62c78ab9182e2fe255cc70f0e3a163c34a8ab90a3a03b455184d895730d34432857b07fe35bc60b8ab9090e102c3ae434d982e2ae41a6803917610d361a68bb08aeb15ec42a8d6f090e100c3ae434d8afa15ec608824d0a5208243c687bd0f221f3c3c987f10ec2305c2ba8ab91836302409690dd0cde16841a682e900e5306e294840b07ba1d722bac1d30e3a0cb42bd857d0aea2a8c1ff8cd901024362604c51d183a0fb46044c178afa15ec608858f01da2ec412683cf0fa2305c01e802f0eba0fc42058c1c982f14a410487930fe2305c221875c982f14a41ee4c118a3a349c1f68cce981b093c66647d18a3a1f42605c7a70eb1300e11b824f18112ec628e8bb097ff024c13d47fb8ec61fea5fcc3cf18722fe42248c8a97f7146c04a842a97f331a41e78c3903962fe42218c7497f3156401e83dd0fe61e541248299040d2e460a390dc907b362426d8d9c8f930f3c22487c908823132295c0db0c2e05ea1e7c52b18d214ac1e7842f197620f42168ca4907b1f7423f8cb08f031e0443a45dba30e4312295c3cf08620f3c04d81cb17ee1e3c84a87930ed60a5c01a8559085e176c6da8d0719ae031c618842d082214ac2458da88bb7146c3018fbf0bb62e5c5c885b709f23402295cd6519f216dc7df43cf83960f3c2958559006a11145fb87930fe220f421f83dd1ac920f60e58559006a0a5c5fb878d0f7a09243018bf3107a166a5f9c5b501122fca5fbc0350ab20a5c844452b879e14ac2228cc28a5714ac0e587dd1962180c28e851b053e2e2c22f8b9097e7146c3c9878f0ed6425405385dd177705d43618510976f15f4027824304292b962ac9098833f067c28d8ae4976b170c13e4bb18afa15ec5b9cc9107da32a2295c3cf18fa10fc63a80370396155c1ee87ef212a111464585b517fd0f3e1e7852b190a3234538ca71092e31d255cc51d0afa15ec63683ed18f129c664684030fef1234641452b879e14ac3fb84030fba29c423b848d1b4529c66d684811b2120f628e857d0af633741f68d6c8fef14ac1e787f70fba20f424b8da2907b14ac1e7847f0fef1f746b484811aa91d7628e857d0af6137e66a83ed1a99137626f84dd2125184e28e8ce507da35c2307c51d19e20fb46bd452b879e36e43ee8d95013a14ac229840308f63692295c52b08823572295c7dd090a3652233c51d0afa15ec232cce907da35d21e7c09d03962154309875d079e02242958d951aba155c01b84530c1e11e46d2841118560f743f587f320d61e5441e842508ca119c41787450af61fdc6ba483d8ada16cc65d824f040e0a842f286ef1a851fde28e83ed19d20fec0278c2a8c1f07d465d452b8eba022455c87f708fe11dc6ac860f082229c460c802b08fe183c044852b014d183e14b8ca48a5711fc3b2876b20d61e4c307852b194a20f414b8206907b093469147f790aa35543fb8557006e29c441e4ab98112215426d84ff1aaa1fdc2ab8a77806e20f6053876d23151ffe2e185e48fef0a5c658475d90aa35f46c1847f1aa1184e42a81cb0882100c20383ef0c2635f46bf84771b05184e42a8a770eba11dc6d48c291ae21554015857b0c2620f438c475d9b3a36446128d6f0aaa00ac028857b1572184c3fb875d07d1184e3ff86128ebb1d7441e806f0ed3131c2ce46138ed2184a55cc24f196129de42a8da51b2a36d46158d750aaa01442bd84a707d21fd441c871894e3146c2828b8e8c27425404485b50c1e109430982a51961184e0448612903b0c2c64b46f18dde17920e5c81d1b4e072c6b0843f0de236c240ec1cb08063582378cab910aa11dc6cc41cb9572) (ReplayFast.packedGroup 6 0x27ba644c2e713b2287c2628a1a990f2c5c53c84c5162531f6329868298f720943298ab498f331ac5c04c6d98da2c62427c031109d31565a386cd088e3c52622c2dd05b22cca61dc325173d30e65018a1705ca27ea501c2e705d22c3a427c06d0e43429442b46d182ce0dba192cb1d05ce289215bc6cf1e8a16b415b4057807e1c8c39083170622038401380570f2d0ade3678f1914063c241dc870d07821c5437b82b705063bcc1148ee50472213c59942b79e123d1c1dc870d07821c5437b87210e362df45c08b0f0da20c5c1888251059e08e47a08deb169a3b9411282f9064a2dac1c08ad3032e063c15b4a038ad23d12427c70d05b630e462a482798da2df2304c827109e1822367c5370e1a163c1e08a030c061b3c14e828718be3be4774809304a609ec159825d22022cca367c6030e1a0f042c78b7d0d9e31e477c8c7b04ca097402c85350e2a1c343238c45173e30ec11683870566471c56e4c7b8e1a0f045be8c791df2163c38a8721163208f47028edb044a311629b870d0c8e30ec17c8c4498f3163c1298b1904ba19145ce833716ca086463bca2118e70b445a946cf8c061c341e08b7d0b1e1c5438d86f70d2a2e7c5ce8c7307721b3c7854c739e3619dc77c4c6d85c62882501c70d0782163c29b8c6d1e32317c784828304a60ee4779809304f60acc12e8b3305c2280a637c2df05c20b6c5014c6d8e1a0f042c7871b1e323c2412983b9161e0994208869b1e7619f45bf4c6b85d22892633c03118cb013c5db8c0b00d9318e3db82f68eaf1d5c1ee4c6189323a4262fcc5f053a0a6c71e4c5f9c620a7c78c4c5b855217ea114c5370a6a08a262ac2e1141e0e244f64c53a2022c3a628c507162d313e42c868098772e7c5b78c3b06f644745be42ab809e1fac3f987ed0f4e1d8c3de82aa988f1b3c5cf4229856608a400b827a988b1c541b6836f0566026413d4c43856609e2620c9ef142a0e045124c3f81a618440bd4c3b95ba47f45cf4c39a20244745998a0305c22c3a295c3d10a5503062af80c0986f079c8bb4c3383ce42da3d5c2930f55118627b8460985f00dc1ee47898e521e22616c4f923b1309e2ab8cea984747a48204c218e56477260fc1e123f52ca639691a88363130c0d84225844a2ca255ccaaf1571042e261810a815300d40544c1d8072082260dc1f30291305e05f904a981f13fc87f488189fe220243fc51310fd21ee399887a84d70a4c135421f8246087a1d2c03d07490d761c0835c884f14342134c0983c24572436c6bf10d921460fc88508fd31cec3f443c38e7e0f0a5fdc55710ad2fce702824504a637a2135c0870b6e09aa5f2d14f04ed2ec633591ae8b07160c2c287249723141c86d478989921e2218fc653063d2cf6049808f0dfd2ce629291b108b52cbe35c816908d21434277421f843e0cba572c2511c09235e2be821491ab235446b855087cf130c1f34abd899614147684ab9a0ae2af482b84c117c921f605b85eb08b5213630f8648903b024c13e480f8e1a1c5437a47bf8e82425a307c6b705f20e5c1b781c7065116ce31a8b9888db11f424a84931ad221546aa4461897a21dc4078520885707840c1417783d605da1f8c2df05d2287a1f3c73323a9042e39981e7021647e21aac35507ce21541f8842b18b2364421f858f079e120c6d2442b88560fc41f3858f08c203b41e7843f18b911862c78460885711dc21583f188860f9e1aa83ed079a0d342c783e70aae03341e78bf90f921f741f8846d18b232dc6d48d911a2607d401e86170f0e16cc2da8bfb1afd11b62c780cd17f20f3c1f3887d07e2163c0668bf90fba0fb43e483e70aae0f341a6843308da07d401e83dd0fd61fcc3f687950f7a183c3df824d1a5a34a46858d350b6a21323dfc34d0a3a2ce4862460f845e0822236c4791961107e0cd919a87e3163c0668bb087cf03341aa8d5907da163c5fc87c9194a1f746aa84a707da0f8c2c784171aca356428e83e70c062f8c2658ab087cf3564387851d0e3a163c34d8d230cfa09340408b3c86ab163c1aa840307ce359406687c887cf0d542018ca5069a10441f88c1886ab0d5420f846d08220f9a236c5570b1e00c406683cf19ce30f21f3c58f07ce2ff220fc46d049a107a237c361065911b61aa858f07ce312220fc355083e30f2215c8550b1e0f9c62b435587da0d5406685570a3a163c5fc87dd196234b401e824d041233ac669866f184a051c26c435588560fb41aa822f019a155c28e858f17f21f24661803d041233ac3c9866f0ec21364094814722c630c21aac42b07da155c387851d038a146c2c780cd17f21f24186830b198634d41e28d1d007a0934597861701b60824675833706a9119e39991ee88c303345fc442b8856094c1248c9a88570fb42c780cd08fe2fe4215851b006200f46028cbb17220674233442b8aae0f341a6842b08da1fd4230882f03ea07ec40e44618aae0d34230861707d201441858c0f192e2e443378cea88db1fac1ee442b8aae16cc2da8bfb195a33ac104866f19a62e44610441f8b1e0f9e1e780cd819a21545f9860f07da0f9c20f8d55090611f46ae8ae51ab1107e42a80390ab2124c2438ab91b210f9e066885517e600e42ac83e7090e34b4126923287cf033442a860f1aaa11f42088d58819b183c076851d0a3603346b484891aaa0f648548312819b)))) (q (q (q (ReplayFast.packedGroup 6 0x3edc0df857104b634541598c4304f60d8400b832d04592eb65d682c714d115c6591870d1f6e07cc2b886930d9a09446858cd11501342e12882e113ae334609a880f881e416a2b8c2c30552154c3498d1518461b34128822918de2edc2be87a71072342c506867720b215c42cd82e10c06203a506ca0d05c22d12640ca0b14d22ea61a289e696473424622456b8ad6295e72d82851ed91b368f38f088ad70a7c1438e4688eb296c02b8c811a121c347db81f103e606fc0de85390e2a1c6c5d4856b088e10cc1fc840f09e212dc36680930d16466400884751d111b362d4856b0ad2154c68d8b231a8e34ec0288cd10d9a29a452b89e699a30b8416d8a0d14ae2a0a5d4c70d1f6e07c40f981bd013a0dd429b85530e2a111c219844309e2353c68d8ba916662c8c01883dd0fda1ef46688b4115022b2459f8c370b4133461708cd10c0e275c50489ed140e04d48f74d4f871e2072640cd091a9d28ae64082df05c20b245154d5380be08aa694c2510472377268acd151a51353e6228a5a9a9707948884d4980a6235a591cb231e49351e77682871e5535165d782c714d5064604881909a8720741c8868a9a5729a416e8bd899ab3c9414f8e3298df3b9414f8e2a93fb308c17082db1a56180c4eb822919a90b0e16182e105920b6c4fe4c4598de3112591c2871dd52c8659182df05920b6c5904d3f9a262b042658bec9a3f05cc1b94ba99a360954599cd1f1e892c8e5d48b33058a2c8a11ecddd047a37a259dd0a500e5203e6338f248d9b0b645a2871b16820fe436684cf09862a048d68b3a8d9b416c79d8f3d088e203c79b86cd168d34ee79d82871ddd34ce79c86031e7534ae61186031a533bcc1428e3c9a3f0a1c7784cb9817a32e268ec57d176e419c2cd4d1b9bd634661438dde9a2b0a7c1438e2c99b71cd40f28cda9a2713342648aba9a23194c3c44cd985ba2f5c5e68bd903d602dc399845b2362149a161ccd914160b0c5174cd9858e0b645914ca993ce0b1c54e4c819902292c1628a2e97530b5c1618ba8988b311443c8a0a98cb00b46324c6d82ba441a61bc4cf08cd296e02b83750e1a296c4a5894718da30dc2d6808104ba288454a81e319522df47db8b9703e22b746668b9d0e66133c665c38f073a2dbc5cf85072282148a654c1e305a22d4c10c8b65066a33345ce873519b232aa61bcc6d00c61c3458c8a2119962e746548c369a171c3438d86450d2931b66368d098b5a0992636c70d163231b45be8fb703e6288454a80691bc22fcc65485a91739341e2678b969a0b3ce411e8ede904f209c58c4d038e66079c2678526957f003455f4cff8b5a097a67eca9309862a3a67dc67d19e133d650f82e7162d33ce26784c7171133c654b8b99098a2e3266eccdd059e0b9c5084ced8f3e1fe43aa4cdd93f60b545844c9783da325a66acf451dca15f41fd840708223cac7928f3b00a6235c3cf87a70ff220e43aa84c72189296e02b83750e1a33541c7839d07363edc0ec81bf03e6296c2d68cdc99d7276416a8a8499d32d2416a8a1299bb333438d826519a2337430183fb08223ce4673c4b715713396184832c99bb0dd466e8cdf93b22a2454c8a6f17222a4a66ec407082215cc79d830d02623a4252dc325197e296c209870d0e36334467084110d3632ba52dccbf0aa6337c66e85690ad6296c38d8ce10b5232ba670ccbd068a2c345628b1713f61a9c0ad85131812141c89388210186465a52dcf0b1df6378436680311e0a111c71780c7085e215c52d8efe99bb3c246f5825119b9337e6688cdf0c0637a41288b0d158a2c5c4fd815b0a0e031c8934cdfa3e633765868ac5162e27ec5c8c6a71721335661c85ad19a9336e8f58cd9a4220eea66acccd04ca097466880810876316c65a821919c5334e19b8a8699a33c243018f06999b1c3438d86450b561a52665c70d0e3619142d48694998b08ac15c4cc386ca09f265fc9d905ce29e265ec33d068a2c2a65cc093057132d654582e913b132be8d58a22995b32b416982e5161132b658782cf169932ae106821923d930de38682e316fa3edc5cb81f303e21ccc54a8add099e03cc61b4ca986820d145be90971529329e5858b1b067a29e264fd0ed1e9a1fa264bc73b22ca1fa264ad0cf00d93246028884e98b72dfc62ac2e91445311e1ba838f073a2c349078b1c96ab288c592c2d516a914ce35785328f532d5c16a8a248d9f0074057443b88760b541698a1688772d341748a10856f0b9c2ca8a2280af14ec29b87150e1a1b3c15b843b053a0a1c62f8f171df23ba42b480930dee09ec15982b50f52015c14e82871dd214dc62f809304f60acc76e82390ad23c6c38a870d0dee315202bc05704b51ea61e082df05c2174c527443b8e1a1b3c15b83c10e2a10ec5be87a907723c1c2b486f7188e3c2a3d4c70d0e2a3c5c2b486f71e362e7c3d48b190b5618d45ce47a99df21c341e08b7d0e36094419f83411bc62a545ce923b062d10ee38683c10f5210ea539cb250a4d280e0938219065d1ea62d68c388877324438683c10e2a3c1c1dc87a908762e023d4cf0707721c341e085370aa614d43698f3f087e111c2178f231c763cc401b8a0304ba316c5a682b31de209ac53987a89407280c587857f04720b3c3b28ee30f4608a41358ef09923324478b4c93843244ea648c5ad0e1a0f0461c4c8f85ce) (ReplayFast.packedGroup 6 0x1d6e01e820887bf16dc1ef884b07f608bc21d85ad0ed2154c01a82070f1a1ef40408cb505521dbc103878d0f7a1e2c3d3875b0ee2333480947718af616746a48411099a3d923add0211fe23d6c208857d0eb640723b7c081196a16b411788431f923ebc7da9225082213347e14769810232d42d6822f1096154c73f8e73007a081c1fd84110f1a39dc73e87bd0af61d6e26690c48d0b081c054803d1ce116de2db8e4d14560acc67f45b7845e10ec15485ad0ae7097c159855307be33341d282070f161e4c3d187f10ae6180c6a3826b1ce115ce7bc8e731c2e031c3fe40cb8c6a1a12060cb7505d22862001c47500ae14dc29a80c1000634242b98299050217ec2d6822f0aa60f7c3b482a90e1a0fec06545739a1216dc29a870d00f216b438d83df0ae609741e08fb7045a06fc67245b7876e08bc2a982a905da1ec43c68204800711d402b80c10a7614dc29a8d0900f2339c00185fb05320a042d6841107f60b24386822f07be111c06582b31ef23e142458f86819700fc29b8cb911ae46ec6a1911c8007342429b85350bf616b43869097045e14dc2a987150e360aa41ef8ccd0b6e180c1fd8411088e10cc7f79007201a13c47fb80cb05663edc34d8f77037e07c400184b70d8633443ad40cb855200fc65c8f5723761604029911d042a350c3cd80cb1eed16de2a9822f0e1a33341ef85ad212e1c6c1fd8411202640247db8faf0d3606fc33e84b719e1032e3b88850800716dc00185dc818314ec3ca847500f2339c04080cb018228ac154805705020a6414a85ad045e14dc38a876f197246ec1fd8447086613c446b881d148e2c8c16e8a6314ba29ac0f68c2c9647292c5eb8aa917a62f6c0f18c2c948f1c5438683990df5235e7a58f8b1a363df40298b230fd51dbe1ef822f0aa61da61598d1b1ef21fcc01e92548197030402b84751a1214ec03c8ce705c20b7c04089e105320a542d6871507be15cc2238433149213c40f38a47185a191c52740c188ea027411780570bce1e54031876916fa28840f48b85016e235c065876f100211642da80c091af020454a822f0822101c2a98ccd172e132c80447698ed2212e301840708220fec21d82a9010232d42d6822f0aa633347f7900710963d5c2c08053042a1e7c3fc8755098a3372425c8431f591da621d82a9010232d42d6822f0aa6212c67983df199a0fec20890131eb23fc4804857d00a6235c3cf87a70ff220e43b4875499e710ec15988431ed9212e21d82a9010232d42d6822f0aa61c6c133884b0572073c1ef8ccd20263d641fd8411086612dc8048cf319a2081c3379068999b00f4913484b88760aa4040822f1086154c1ef8faf007a10cc6798206908710ec10c8cd7196a0cf46668c5a8f2b342423a40039086212c3d187950006081a6a3c3df05223dda68dc3df05223de2679c78b0f261e8c3f8885105223fe2673c03f012243ec8dd45f38b0217ca670c0ff233133761f88b7a99af2d6c1748a1299a333cc6784c21964232b458c47fd806a335c91a8206884b1ff42124187830e06bc0c4485f8072081a3c0c5130f02307a23ac05708ea3084118885f0532393414b82291c89217e42f846f03ea1c341e08fb7172e07c4637cadd06ea252c1c7839d16de2e7c8a08c0890bf308436682a908de1c3416d82e718de209c1e08fb7143e07641ba838f073a2854192815b0d4e141c60491391042208c3e9877d22ae217c60f4cc5897e4312647c1b3030531be2378c398e1a42d2610c46f0e1a0f047db81d903e227b61ba86cd055211bc1c7839d13da209c6108299052e0b845008a09141e1cdc89e4c2193f62c5c58683250a0e30240ad86a71042449c86d87d310be455a599c29505320a5c733447588ea015a52dc5071812430c61047918f8a0c7a391c5071812426c0c444758d9a11bc29b870d0e360f047db838f037e070440e8475065a0c24237870d07823edc0df871b0d9a070429b838f103a11d41968307073607641ce837519a21c8c1ef879113db2c645a38b2d15922d0414c87cf8d4e141c89c472388de1c341e08fb7037e1c6c36681c10a6e0e3c40e8475065a0c1c18c839b03e607641ce837519a20edc2a983df0ae616a43918791848a091c7048dd1093a37ea391c9ed0f261e443f887cf05221c8c14c8325197e32bc58b8ce1099e103c7d447239f5e385c761812d068d11d615c872308ea003415e49ed841208141408e96904f209c16d8c8e904f27b41708ac48d9b0b0c66e8b1914420b345a944758a6e14d423a839b1a8602bc00b80bd198911d6391870d078a44740e0868b015e0ae400b82bc88df311461c882680af1c3402b8a5b08ea1b345998fb7037e339c68a8c6f0a6e14d438d80590566310c237822c99cf1c347db81bf212e14dc38d803f1a8616b41fd84110d36339c69d4be997da2b042628be898df16b412e4b3394b611d436685ad14561c3438d825d05662ccc63784110d3634ec33e8d2b1a170b7c1708a4c98df3c244fec2871dcd1b3623a8a5b0e1a342c6228fb703e63454366822918de27f411c8569082a16a482c905b0cf228324fec2c31a2a08a441586cd0552018c386871b184627f41298a8116822c9c0738b4508221a6a685c47514b6015c3868c4519a300fc7db81f3210e207a591c7a711ad15c639a8d4a88eb296c02b85370a6a1c3438d84751646)) (q (ReplayFast.packedGroup 6 0x2fb40f18519016e2d04599825d07822ef4106838f07360eac08691eb17922c0c3e3815b037514b611480030ada159c1f88cc50b9a1c3428981e70d5e2ccc13283c100c60dd41c7839d0736246448e83ab021a14b45348be117e22c1c05b8c0901420494391452d8006173411481e70ace0fc43578b330e1a0f041ba838f073a0e6c48e833d0a5924765e08bb30f9e2b9a296c0030ada159c1f88cc50d5e09943868fb7037e0974159852c92332d940738b9c8d5f079c11480030ada159c1f88cc5025214dc4f68b9119e61abc1a2833d164d1abe15485530bce1aba3cdc10d0eee217448e813a8d5f079c2898733099e149c41288210f8a21745ed8b27166e282c48c83ab021a039c3d18c7d0ca602dc8d986c3063e2edc34088330ea616e4308879b09ca0d643574bdb83ce1ccc2678527104a217416c8a3b01ce247612a8c7c9233079c39984cf0a4e2084400882510ba1f142898b27166e247448c8a0b168e0eac08687a318fa194c05b845924060c7c2be8681242620cc2dc8c3e972328845b28b9d163201a407349ed8b9a1c341e08fb706ea0e3c1ce839b1056310c47e89ed19020b645968b470f9e2b224f6c44919d123f64a38c6e845314dc29a85fb000615b42b383f1198a173438685e7045223f44f6826504ba3edc15981bf0a5a296c1708a65067a28e252dcb99067a2d8a296c1290e3614b24f6ca0d19fe342247ec22907e2000c2b385cd0e1a179c47e83c106ea0e3c1ce839b13da099403181e717220b8452d8a4514da1f3c4fc4a5b867a133c4f98a3f17b619dc52d4b9198ca039c5118b7117422e4456f4c6594262da45ac8b91159d27b65068cbd19fe0cf417089fe91fb08a4154812907e2000c2b385cd0e1a179c38d808b04ca09747db82b3037e14b620883fb0892016c25b8ce919a1022e0f38737141a33fc2678a0517b6022c17089ff021a039c3d18c652405022e0f38737099e149c41088010a2627ec47e8901161646cc05b887d0756043407387a30ea617cc029920300ce0344045852c84530fc400185670ada173438a870d0bce1c6c5998cc507823edc506839b03b206f40df882b19fe209c4f6832d0452342418384cf17b6355c33b8e931e7a10440968dec9aaf10c4222844909e23c1467484fb1629352e88285249a932eb45ce4ce799ce2e5a6a3cef5050a38fa6a1cadd05b227da68dca6305b22e5a502ca0505c22c42684ca0905c22c5a67fc2db05ce165450f84cf17b5283665782db141933ee84d85228ff7014491487fb00d933ce5a282d914d133b6182831299d333a471782811c8d33a614b82851dcd339e53182c7175533964fb82c715c533268d8887c998b1c3438d869496ab2d54518c2c905c228c2656cce918e70b241708a2696a72d4c17082d516a12d4e51682c9143d286667685f287e30fc423745718e5a140c29143f187e228645a980810ae2216e4f382dd155115c600185670ada1c3438d869516a6286451583f10006159c6958cad18e60b7451580630ace15c40868b33147515c616e8a63099e216c2b84cad87e22d4c50c80630006159c5158d2b17ae039c5998bb898e72ccc616c343066a2efa610c295053638da5a9c3f11432000c2b3856d16fa28841688b5301022a540318b970e1a1c6c6108695173930860738b3316c90fc61f8846e97b7079c12f4bd3945610ea1f8ca190006159c2b6870d0e360fc45e986951a152f4e17082df1492018c5e9808113c12f4e51582e105be039c5998a3687e3286400185670ada1c3438d8bdb07e21a540408cb50876018c5e98c5a97b7020465a80630e1a1c6c5bd8bdb0d2a316a5edc43b17a7039c66b8b3384320972591c10d22a1286650c846e96430be43af4ab3821a0c7a3a4c5d70e912a6e0f0837d2225291e27884eb02da434a50cc00311af159c132485b870a178c535485194760b745dc484b8e76448c3f4484397b22aa45eb87f98e661e8a3d8c85310b51e8e0f387688f2b1cdc2934771821a04e23b7c7370a3d1da68f584cf19911d56515843b0d0b2884304cc7316f916de6108b21195a2df41658b52800714f400145738ae60b2416f8a9a8ae72aa41628a9c88eb325442443df8ca60cf4341425f8e6e182429340578a4e209441087c51002116c2db8b86800711d402b80030ae60a6414b822f04be16b461182650aa60fec2038e7707be2acc424457388ea015c001825f0f2a020454a80630b5a14dc29a870d0e3617ec208825d0d3608645ce8b6501ce2e5a113c22710910f7e01e80351ce50d5e093832e84bf14dc1ef83570532393414b8b330592097c1c78c4284bf16b4611822f04be39141fd8411080e15f473b905b1ce63524029879f0f4e1fe441c8cc507d10d5e2d6822f0a6e154c29a85fb055215cc3aa860306ae0acc34280a90f161e4c3d187f104d6351a342c407199a39c21abc55306ae02a43c587a707f6101c6668f570be63fba1abc5531c860fec2038e750d0a0d5c2f947558ae616b438683df212e08bc2a9871b1f6e06fc3aa8035040e1e4c3f883fb0822101c25b869b07ba404c7d78cfb20111d56386871b1cfe396c1fd8411096e1a6c67d8e7c8ae714dc29a85fb055216b411785728b6f47ac5ae43df845e16dc1ef82991c9a0a5c51582c905c20b7c1598e450b5a020461189e107f6104473b905b1a921e7c3fc84c10ea9) (ReplayFast.packedGroup 6 0x1e543d19203104a20840fb8a19009e00b442e8801106621f422b806d18fa1a0430685b9113e1d642c98591105d0ad6065821900061c6c8c7832b03fe0ad417e82f9218200848a745b384020f6431485508217032c2fb85f9000616cc085876f125a25123b7c0cb0e1a425c2fb85f900061cdc3b788c5918a24b62d78b148edf032c386871b125a12ec3b7492d81960f1c0ec80030a4e20943bb882b23a20f1c0f881d90b5e33143d282650c7a018c860813701e62392085c5b3019620ac386909702162a4c5c18b631732474450f87310ca60eac28c870d212e2a4c2f380b703c60f041cd839d071e2b6c5cd8b6d09c31a9c0ad9092821716cc065882b0e1a425c2f385130e6e042c5c68a97170e33c45b3810f03ce0eac32c8527104a20844098833095a117451185130e2a179c05b91b30ea61064272815509e62e4a02bccd103ce47448a89203005a01b40268051009e015a085c7370b66032c415870d212e042c28987150bce2a3454389d9151e0eac08a865303d602dc2618527236620944108419102620cc3a984ad09ca055422e84f31521042e39b85b3019620ac386909719a2079c293882510ba0f047db81bd12aa079c29388290a261c542f38b5d16be284c08586512366117420c84f316c2138441b83a9071e2d62415d19f043220aa2d9c0cb0b66200e386871b09a21dbe2d7869a8b6716cc3869097152e2e640f384cb07823edc1ba81f1071e2b7c0798a0a8b6719bc065871b14061c3484b85b30ede2a4c5c18b6314b6287c329810d0756146439887150bce02dc0f1887d1006202440287c50f0a1c1c18f815506b20bc45b6838f06dd1dbe2d980cb0e36280c38690970e6228144968a8d13b233243b7492d8e62079c293882510422174400892d12ab0cf449dc7a301ce461463e492d942621f45ae45b38e62032c38d8a03094a1c3484b822f055228644968a9316c6296c32991eb0f86281442c86810b6633d45cd492d894a0aa4065822f1432000c49683e30e1a425c50287310e36032c501870d212e0f047db837503b206fc0f885270972208422e8469103224ec5378a910a0a057427486a5073a2a6249dc7a3159e2d840798c6c925b1c6c50184a50e1a425c11785f70bf20aa44a2893b0e6e2544462892d03ce28645528821100221f419248c5918a231c2a8495192a225542a8493b927624f42a84945928625142a8492d9ad6430449687a3118935ae46387a3125d359e17e832c9ac30cdc63e40cb819611ba315c659022a1c5438d88130f8a18aa6afc2fd227d2ad6328810f098a079c2939151104a095455a4d5b83ce133c552879b1049341626581e701e6448453f4caf9f8209247814c478996043c08591d50912480a47ec8fd1a092d1e09084b691fb092447e462b895a468422e82f10c55281626684c9152523f61188f628edf1e543b78a7f03ce140c537839f1531032e065870d212d0ade1c78b0c8197356c65782b70bf2000c38680cb0b62281447e8d5b0e1a1c6c5a3863d0d2d2d1e0f384cb0f2a20943bb82e70e6e13447db8a1b03e2043c41380f3026e09449014a058996079c3868b19140a27ec3ca88251042208c3bb88010efa21f41f18b471626043c1e08fb706ea07c456280f30a0a464c09b4b478e36134425b8769837e0f1a15bc5f70bf2000c15b832505ce25244a690c0864b228444e8550856f23fc48190c08197355c657870d0e360adc34d8d5b0996079c3868bf30e662a94412882310ba214c1928769068a032c5c58b9f0c6a47523b4cbf30e66356c2658b1916262c7432885030c6a19fc3018c4707810c960f38bf3154a209442e8733099617dc2fc82a90006179c3b483450f36032c5b28a21170a2e7c5d880b70a060f8c59c42b7995e1c3415b8325168e23f61e08fb703e223f25a3c5f70bf2000c17388a1113a154458ac63d19890c966ad8caf0996079c2fb85f900061c5438685e711fe2c6450289fb12062c7439b879523661544411841910a63314316861d07823edc1ba81bd239613cc58a42b79ab632bc26581e70bee17e415480030e1a13645f98733154a209442e8769068a032c5108b9f00d22d1c09e8375223a2b72065c325056e032a3b4c1e7154a20844008733094a23fc58c8a0513f6240c43e855107c628643b48b0b079618a48424d5b92322a526abc70d19eb0e741e04caf99ea2e5a5f9ccaf17392b965728bf29a87135c34d4d3b8c6a1b6268ac08104c933fe28584f098cb319469d4cdf83ce04343e04cbf8efa2a6a640c6d910e721cc0c14c6fa2fe483a632c28105323e12621c249046237c261fc06322a12f6e12a823b048e3b8a5dbc2811bed2e467268d14968f079c3c486350e062ca2561c0f3030d1ec63d88680954b133c399852694172dc4282815b220614824f6d09b0a411f0689085208f030be484243f1a2fe1f02001c70d07e2425c00142299a362d02001c9ed04520fc400185670ada2a546628ac10e1a179c4f38ca905b22a0459983c115420dd41c7839d07362aec1d58653154a2b0c53a873302b61a9c050878093db0fc4386909704520fc400185cd0e1a0f047db8375071e0e741cd81d919be0b844f289df13d61f3c4ea4919997e0b6c17089d68d5f045425645fb9a862b22296cb4705b229aa114c5370a6a17ec11480030ada159c1f88cc50e1a14b45318bdf1a36))) (q (q (ReplayFast.packedGroup 6 0x277c3e789ea8117042c02b82e105be022c6228a3711870cf449d408b83ce042c02b82e10e1a3edc1e081f106ea022c19e838f073a230a045c70d07820dd47db81f103ce042c02b82e101160e3c1ce893b118727cc51a8a3f0f9f174c3e7410b80ae049c38d88c302163112461c1270e1a1c6c5054789821a079c39987150e1a34143c489f714d60e84287863f0df1210e39982a90bce0b740f58aa910862a9426788251956336217ec4cf0e660aa42f382d9191e0bf44a88b2685fb133c39982d9191e02dc59388210f46200417e408b80ae0cc439982a90bce0b6c170891913fe079c267808b154a180c63d456b966e0b6452941278ad6049a401c8d3067a25f22b5c05700061c3440188c32182241c2b5890905c2262419e88de9213229c19e88908ad7005401080570b661c347db81f1015e0f042fb8003071e0e7413e8c5b0ad5241e4e882e1117d230e0ff81fd057207047db8827904e22ec16e89a0904f0b7c17088ac90071c6c41585fb218216ce2d989a305ba22f22d9c2df05c222ba192c32513460b5c48f432585b60b7c48741278006015c1988733024e0c9440190c10b661a1419e8d5a900711bc304c05700061c3400981ff03fa007c15c81c1078a0e6c1ce80af18b62e42093c7330e36049c2fd90c10b661824342834515691a1644c82e1123d182645982e1137517ee0ff81fd040246da2d9c8df05b6230a18fc31f0f8e1f0c414877910b221fc09c849b0d0114b641385fa866328346794325864a43044c482db12110c964c382db120d049e38d8127064a0f2c1ea90c103fa080419843258bee17e438d83d90b6643040fe8330826f14b416d82e1141d015e3428057026e1efc19285b6826f04dc54a868500ae1b3451081e30c1216bc4018b8b021e2e5c1e381f115ba132c3ac806304c9323e0f585268d0b323c09b80570e1a425c3424cc982ba1d4a5aec1db16ba0eea656c2d112552d763f187e50eee1dfc5ae4a9f837e12d23c8c16f04f51e0e3c887829277079c5528a9f1275323e09b8a2100ae323c09b8608995718ac50c4c8f826e2e7409b8b97026e2a54267870d07823edc0f881d90e6604dc647493b899e1ccc49d4c8f86ea251c4a58ccb15b932060de83c498f314246404a05940a2a5c2658b9898db1c5438691be98c7079c3c44c5b8b7a17925c3c167072a0be41b74b8583fa08041954b5d991e04e2546c3e307b6105a433c517181e1a9440d88668f530554279418986ba0e040ad919c826f015c5e987a9078e07c45c28b530a0a1c341e08375212e33ac07984cb0e6e29fc411877d0856056c0ec8189104a1ddc5468b5d23a204dc1c780c714292e165668b5f85aa27ba5aec05717a61b343d483c7037e1c6c196870d078216bc1848694951b015c36688030f51282e7db81bf1acd1ea602b870d17a6425c6758b5303ce2d5450584d9151a015c3868bd3212e33ac5aa84cd0e363edc1e081bf03e20dd4196839d071e0c2418387a90c6a2ca476a86a701e62b42505c05716aa1c345e98b5303ce282c546ccad067a194c3c48cf50f51282e02b8b550e1a2f4c38d8127065a0f041ba839d05f21ea431a8b290d4e280e5a5895585aa28524a8c62b104924b6180836e918b2b741c38b9e85fb286422d40cb8e5218d434040578006032c02b82fd1292253449690c08eb314140798521223e04da17eca21172e07ac5c280b712922534860870d0bce1c6c5ce87330992149c41288211002116c1f182fd0eb22a5484b8c93235a2df45b28b8b066e18aa3accb85144202dc2f38b9d099207ac39985271042200422d882510ba1c6c3ac8b8b188e0cf40858b648eb32e74399822f055212943ac8b6514321e8a17ecb85172e288405b85e7173a13240f587330a4e2084400845b104a1f144a4894d21821c3438d82fd152a425c6498b7d16ca0cdc31584d317150bf61f18b9d045e0aa40948cab09b2129450c91eb16ca049c17e83ca8f333b3423c8ec28edf417c84e462b90ba18ac31691d48eb30864093907d05fb18a4198410b84320bf202bc057021633721a9c043020903063cc82f680af032c001805701820d4c192c70d0e360c921a9c5f70bf22312192c5af1a85030602b810b06a6030217ec2fd0655030606585f70bf2000c38d8c5b018232d41928c9319ae1d642618b7705d2286a3acc6530e6e1d6417481ed066e286c3ca882510ba18ac31686808eb30eac39b85130e2a179c50b8b7703d602dc8d981150f2a10644128821102620cc3a984ad02aa139422e84f316f10d4e08583530992316a1a9c05702161cdc06585f70bf2000c2f3871b18b6030465a832509a6324c8d690bb19ae0f8c234861d0ca60d4c19b81ed0e2a1c3464b878906ea31e4305c6f708af111437c4353942e2de40f580b709ee2ce202bc10b00ae032c2fb85f900061c3438d85af064a18f434a4325864a0ba449a89390aa10ad61ec83d50961015e094876f19a20ad48e8810b0c1a079c39b8513019608bc2fb85f90006179c3ca9203104a20843e2845716fe2e345b38951074e0ba464b86592342182c02b883301a60d4c631875888af04a43b78cd1056a042c065822f0552179c0f38795104a217439b860d188e115a3b7c2b50216032c11782a90bce129422b460d99c6490222bcc5b19ae0cf40f387370a26316c0608cd70ca6039c26783ab021a) (ReplayFast.packedGroup 6 0x2bfa5ebc557185d06c627b81b0965315945944af1833a2bc254dc5cd153527d60f189f497a71cfc67a4ab3867a2aca5e7c5f5228d02a62af80a8979b19946af41258d7604921abc66b06ad109e35e842697970e648de44dd8a2a13720bdc1fb02f50426086810897930c3c3778312978733c46688cfc97833d4c1198f1e977f1ccc2914a8f897a132c5474bbd94fa443424984791d9d0e362b2838c976f3f0412a8e0096bb1ce40798b5c97672c3c53c8343163529665858b1714f2039c58d47c183ce1f02529ca5314b12d561a88ad0968f262c5be4b3b80a6429a59cc69d04052cde7508eaf090a3a92536c31714da0c4211ecbdb188608f2594c55d0aae3d12593c5590abe15948094b07846e301a581c24318cd2bde57b849d090e3ef257bcfb109123e9a578c04313a92bbe2af85551e712b9e159862a957b3a340968f02956f3afc0968fa8956b215c0188b3a95630a9489644738c5211ca556c0870516494a552c0391ba92a862af8208953715740a946059c1e3fac78c8fd700622fec8a6860494b3296457b4a759bea0a346f04a739722015a306c60d151529665e1837d16f5269e3068cd3152d262e52c8add06ee2bc2401c803131510ae0ae84fb08551f3e02887ce9007269c1a1880294db03840824a6781e62af2529ca5315de0ddc56d4a5d8c861a5252cc38306f22dba529c38306f22db2110cb8504411ff614587fc8f233c743c88f3490e70f541e984168db71a9c0ad88730db5262e4c588e0949b020412d4a4ba2ae1f5c4148c08948318d42648503234d085e0298216947f14248954a3d8e52133c83b499f917225ac168899e93eb07940ed89f48a4f07b42934a3984ce0aba51ac4470df5283e3998651098629ca239c0e908e5283607f90d6941703fc18b490785f2241c1b749ff8aca33324eec9ff13ba0d0c19e8a3693ff29344f48335147927ce3968b3893d72fd40374673825219ca4d3c803066e23324c5c9a7066a262a4efc50718dd27560718104898f2fa426389d51575131e26784c717c527562618ab08e9b00bc3a6497d95420cdc5544951985a493a49dc55d1921247610f91f092330ad45a348518aba213a12fc091011e075a045c25f0116015c38690971889209e02280ae8f532edc6f5462b8b8a09ea2d9c09903ad097e00180570e1a022c84b8827145616cc860871b19261c5412f82dd05be29a451d856b0e660cdc0f687a90fd21f8c3f2882910fe132427b85050c5629744fb8b2f14b11ea61c1837713ee0494521425f8116015c38690970f520b846858a490e661324386909705c2292404085e704ca163c207814f01da03fc4fa81e10a0a29fc12f8823053e0a7489a47a98e36022c02b870d212e28ac64987150bce2f645eb885114962f3439985130756194c0f580b70992323c66c91b3104a20841f18419102624645e78115095a1d4c22e87a921f1246626991ac80f7134c846407583de03fc87581a700f601d40b18165004e0804187490f85f21d7c483c1c70659234e116825c90f30074082484383920dca114c6a706fe2ca2045c08b0452015c16382c913cd1386283915909c21f5c14f877f1535022e045822900ae276c1708a9c8fb333243ba44e18712456482e920e8453022c11487d909c235223ecca2b00ad1f3e2ab884e89c3355c27082290116339a270c0570452022c38684e1216a3392270c4e10452133c39981e700ae0b1c3868a6b0a0e148c1e08821071e1f4c8ac8a428f1313ec0ae8f2689c31c3467a84e08e473a0c1438e9089c308a404584e08da3141c67d8c1e89c31c3427081db00ae1c345d58baf145e1ccc26785070142148c1e0838f104632fc5d344e1a16a2b8a114c08b16aa2d4c5e98d57099e079c02b82e1059228cc5e9805705c20b243868229216a27c2114c0570ba61cc45e982e105921c341c485070a46208c1e08853071e483c514408b89c208a404580570ad72f5c16e8a6289c3015c17082df0452022c52442298452022c55d82290116015c233c2e113c908a6045822917da015c170822901162992114cc390e1a33d4233808b0e1a179c1148b0317be2fbc531882b03b6146439480b7177a0f041d58653021a0e3c2708bc888d30a6414b8e2688cf119c415873100ae0b84045870d0bce0f045288a3906ea0e741c785190ca6299c52092130ba61a9c43486350dad119e02b82db011634221adc1e102b61e543ec835a85fb479c8f2412785320a0474c4125872a0492085cd050366042a092c3010da1042e07991068117144c02b870d0116042c6958cf317c229a45608fb7078220ac05b81eb03e20dd45df8b0707560434050838f073a2f2c5f8815b0e5a141c3918c091e4e04bc092410b8116049c02b87150e1a179c399810b05fa279c5508aad05ba194c5548fb7078206f40f8837514ea02846898c8f2366119c4128419156e204c279845d08d21abc55842fd8216022c093805705fa21e44288653067a210c3c442fd82161ccc045812700ae1c347db81f105fa28ec4fb833d021a341217ec70d07820dd47db81f1099e079c399838f073a15ac19e893b05f915ae573891d17662f04647828720e90bf617e856a8117015c38682e10116342c4f48fb70782079c0f8837513f20e3c1ce8a450f9e29b2045c05705c20b7c386808b13c23edc1e081d903e227541ba838f073a)) (q (ReplayFast.packedGroup 6 0x20dc28586ad11691e8e39b84f51a6222540f088b10a4a20a42f5851911421e8c16d88991056342445347a387b20f5c0b988b5069e13d435286ab0d52230439f83930f46320459047a3914e1cdc0f08525104a21743e283c90786224448484cf19be1e8c1ef8ab301de15f42c9817a9b2b1ccc681851f1122130c6c388b288a722bc69884529b27364c4e6873713a1364e39887331395295e2e98a5688a722bc0108015015e114a6c7c8eb079623c26c6c709078917661eb83d90bb1114e1e983d708a614ec2a38bd30bc9362e284850311e9362608e84b29347134415ac65f056924e617c8310915f22bc4d182e11271361e1ea83d9023a134c2594d858702483a43cc3d707b21ad443c4d838a1a05a26c0c1c7037e069a6bfd02d200a121481d4d7d87a60f648169005090e3b420b4c16909d932b616e8cac9af71d7c35b830b0df135de0f780ff034d0bce17c82f28ed319843b4832c9aeb07bc8e446e986f62902371c6e90dc61c926b9c56d1ac535c632286989adf078427d8d4a9adb141c0f0913897e72fcc48d45bf8b7a16fc3924d6b899e043419e91d697e72434174889686630cc45f94d678e163eda6b1d0c10aa2170c37f4d5f9e260a5c7314d0b83821c3437f4b299e3e3ccc2438e8c964f1c6c386869a8c832c9c5948f250aaa3c8a31dc63b0c821542683cb3d237531563a0879897b3341c54a4a6997b229a46858c549abb3e9c23d8fb09ab73b142468ec09aaf355c76984911db1355e249849d207d354e13d82770b8e0dba6a4c2bf1a8f000c62d42798b8609e26a1c9a105ce22b2426c84d061d34c61cd90c69a5f09241c64d2b8c220bda54fc70b153d349679e8f13061a3a3213ccbb504f2025c15f4d21848a0e3226ac253048a3ce225ac11d0cbe135425a4d1783c213ec2924d138b0e3402686c5c3103934261d58653106d340608d8d5299fb0dd414a8c5e8bb7176c5fd4cf783e61e82149cfcb0526397266ec6bf06e5333609a91628ee7013c11f87729977433c2ce40cd80560332651c219057d1a0e25f8682990b056c1c0818498ef1d0488d4c5d866a45e260fc51d22e12b064f48a9705c22b0232bc38f0781195631183048ab71f4c28386a702b6455c1c09213241e156c60f86550cae1eaa625c9511581038e02080e298570eac0868784967718cc2e886d4966f071c1b7480b8a46128c405882295ef1d041e0492d8d7624b24d3cbe321450a4e1498f6e90cb18b437c48178a1e33322d9c277012e16ca3fec6430d311e66330869a8ecf2bdc59b460d88be47e217ac0db05e916ae2ac82048a6f16942d5855088eb0a9c717447388e64854188440d881a1832232c5650ab23eb221dcfa91f72121c75343b18a7e14dc2d842fb8a8614ec2d842f38cc20cb2108c2fb06510366040814e81af03646b180d7053e0a1c1798c4a81af348406b83b5075e10ec63b40d7800a0ec41d983b5075e2d345ad80d7063609e413b8d0d0a8a205a046c25b08260972004c08d0f1600243d3821081b348f406b8cf7076a0ebc651828101b110361db89a687eb0fd47699009090e40c21fac799092611f480041e983ca07a44f243cd8c8633720fac4050395034e0fb8b3a8017002c65d40cd818e11d2005c00b019a110c6ae40cd8aca00f4432912e8017002c67e8465082630aa005c7671aba002c2168d828017119461587671aba002c2ac840c80173174044846518561d9c6ae83f51aea0f3401a886503ea081c3c987fd01a6002c02980cd081b10340e547fd881a0f3a3b3c465185631743b38db910aa36542438479079e10546d24767893a121464287dd1b29119662e803510ca091c06387fd1b06022405284650ecd1ff604d8d010ffa15942af8d5d086e36d2232c51d009e0144232486590ca0a5c62e486588920a646da40d381aa034c4324cfd8492072a432cd1710ca36521f8c72d07e133ee28381e1234d33d627e887699e713fc8ca4cf1837e3eda40dc65f0961204640d88108fb31f6409c4ceb876a17e43924ce7861a0532672c1e1224905c6184908482db05c40b6454d8a7a15343244ce38ad2192266cc3d70ada33620b6c16d004d337639e869682e705cc8a248798a1613aa35cc6b90d7a1542011c01300460412331c00f10f116162c286630aa133662e0855097bb146428a851317b930761268c1c81c7038c01342f58c2e0bd266bc67d0b41334e39f83c080db00ac036484b8afa013c3f58d250f4e46e23c1c4d500e103460f6884a819f034406780d30f0533461d986610e4933361d086fc9997351c14b82811c9d3326824822c86cf0d9c8da4cab99560aea312c2bb0dfe02fc11546218c4a18843924cbf892e12747474cab817a09f2648c587045531ee82e835e98df1ca4353915720ba1b62633c61b0c321c92621c6a509fa1b5261cc0fb0206446232ecd311a5e075a32dc65d0cb61542617c5af04c930b63a090b486433ee47e284851f51083e3308c9281fb168c07e41658e6e323a07ec5a9211501ce107832080e3197c25b400180e6000403840f781fa03dc1da911903ae05948a94bf58c4e009c88c8059057d2fb627e845f206d1c462b687110bc929a653482dd17392f665bf8d0b17b12fa618b830f0c3e0c125f1c5350a7e17925f0c5bf0bc92f6e1aa81ca88eb0144301855504aa11d257ac50509ee2bd257fc50509ee) (q (ReplayFast.packedGroup 6 0xe1425e854b0a76151c2a189448b33166425f8599087620e626489b68f7320a468b475b82ee25922a7c3d307b2153c3ad8fcf1f223ac423d830b1fb11d6e1ec87b88b3310ec19283d90b321d6c25387b98a9e11e42488f931d6a0c2c7f0475b8a9614ec2a38543097a13044e688db18ee22bc1c189448b3313d42a5853b0a8e150c4de89b70996235463b88af0b320e0c49f45998a8e150c29d854b0996235463b88af0e76153c2cc89b50c7305746b7459983c20f5c1ec81731322062443c89be8a9f0f4c1ec847d09263f3a253c3d307aa0f647e784a71f9914c62f689b0887712ec1a5c349056a0d2c47084c911b50d2e25d82b5099a132c4e6434987aa0f646c4432587b20c9423c849306920c341848e9c86930c94248847907a60f645de83071f350c961e983d9064a2ef418383d307b23e5423d8f96864b0f4c1ec830d06123a6c23e8f9485ef0a0414b8e4a84670f4c1ec82331afa120c24c8ffa80130bdc00483d307b20c8217bc00905ee0c941868f9e864b3c0c14a88a085ef00241ec83d3087508ce1e983d91d7e3b2423f8ed08013002411982f5848a08e476f42c5a1fa36a44354233801208bc5e088a0842715943ad4009914200842a383d9046600240bb834904f61f2c3db82f51e660a047bf40098466153c45082cd076e0b7c162800904260d2c17b825906490d2e2a7823311420b140048213059a0f541ec8f331e520bd43dc87bd0f9a48941a58f3902520964873400987aa0f640048f331b2e3ca2004c565007a00243ad421387b23b7c7af856505ea084c3ad423391420c6418d853102ee0b7411988988a632284010854720a209ec76f82811e9108ce18d854f0466228416683d905be0ee429882591ece3d7c7a78487061a3a52298cb3705ef2284010854707b21594140875b0f161e343db87bd0a6240bc7c180db0c2e0bda298c0210a8e0f541ec92250b32405c7bd853101b60bde13e834f05ed153e45082cd003600841e483d30a860f541ec8fed1ff63c7c06d86171242366c18c831b1ea6153c116825902ee401c14082df0af615647ba85990c7220e26cdc3d312423c7c1ec8ffb07aa3fb445082cd05ea1ee483287bd0f9a085c1a48f53076e323c12c90070af6156416f8598991f0c94450492187a6091478f42339142366c49082331783445c16bc2d702ed08ce49083d307b22f046478233090a3cca647c2451dbd24866cd862d1242323c34c4da98cc20caa6cdcd9b059a0f4c1ea83d9045e36a47f68ffb200e09647a9831b1b2f365c17a4da99b361584242822f059a0f541ec90171e6640bc01e825904123d7c3c5831b0f4e085a6cdc62d05e20f4c1ea83d9062236a41178d9b202e3fec6138f329b5318b4178858f0d320c441ba83d31242093459b8f1e9b3718b46cd848511420b3401083d31e3e0a5c737819b2375365e3dc9065042d323e20982cc966f0f647998487090a3492594c7bf115d1e26396878892570f647dc48a19256228471b83d307b2111c86f8f36914324ac1ec83d3165203b41eb892b1e5e0224450803707aa3ca41ec8f3307920f4c86f84851e6e3cf4692830b1dee07ec30b80db166e0f743f587f30f6e1d143b682f705ea014c05383191dbe0de40bb9050966f15742228f3a92571dec450c2cd07a60f547f68f1f0826401c124857b0ab208143c688a10f7a166c17482d502ee24aa368c72d0da123e617c832b06521c4c59b42cf8aba215a166c2cd11f2323c0bb88bd059e2292647c8f9059a0b9445e42cd91f20b8c17382cd02ee25ba507c565040d23e61ea83d3082e24142d7858f07b2364c6cb89cb117a274464781eb104a208c42e877d1b5235844c483cb13761944507867f0686237c8299047217223e40768505221618d44cc8b2113a536a645e8da582ee25bc163894c9b2f365c48247218e4201ba6cbc3d507a6105c2d78d930b1e365c6d24da791720b544b54da59b4a0b54170892a9b4b229416488a09b2f05dc17488bf117207b43ca882510ba35846cb88a6920b226448f82d5120a368617481768b031c4c3848696842f160410b41d18be607441484d9b87a60f64886900b1b333b5424390329b2f086412d4d67931a0f2c4df4cdf87560eb44ad4bbd89762ef225ac0ff0345114e43b8361077d05de457845302ee12d469888f905c223920bbc8af08a6337c0bb493d8b5e21ca43bc1f30236359c1964177896a07742a5853b0a8e150c1ea83d902ee24f44ab8519016e21dc415892f075625146048821105a365c6158753118e041c08a9097127e1c2c25c4d9787ae0f640ae815b128205cc498487782ee21dc25a4d0991b205cc4674177896a13d417080a107ae0f644e9838902ee27140b9899913961a9c6b68287149505de0ee815d030a1df441181771395337e5e988ae90ef253417389028ab70f541ec810d021e142e4c283cb136d12d645c88bd1a6222540f084f50e6e1494410882310321df4429855b117e1d0445084b51156142c1ba83c08a170f641eb8173116a05740f084f503064714460839318ee03cc44844b58e6e078427a83d902b60df40c189091182142c45a80f310ee224425a88b29213174c907455b8ab622823d1c8a7079622ca2adc7a311560ea439b84f51a6222540f088b10a4a208c429877d105220842f5851905520f2416d88991056229c2ad86531182) (ReplayFast.packedGroup 6 0xf640c2893f06fe08a452088d503da03fc457839b1d7506c6414851e830f0f541ec83cb124213b40a387290d4e152c29d83250c920ea41eb8635030e26dc28589c119ea117c3ef9027203620dc22a89ac830f051c276863507aa0f641e583190e521a9c0c289b502c224fc1bf8a410db207b443481770fa644a42544185828e13b40d8818506fe25020c2c1b10d4e29040f588b4828f0c944e78325006e23ec0a384ed0a9e0ea42898733030e271c27b81b1137e06144108833136617ac4e94187864a00dc6c188fa830b21fc0f38d8711c5051e1eb83d90d3e1ab429789c6806f00dc192828b115e13b44e781e1056a1ccc0a38523104220b43f381870d3e0f5c1ec86ad138e13cc0de818506ea0efa0c2c037064a13b40a389cf03c20ad4399852310461df40ad8185118202844ab428b89da0c9401b89cf03c20ad439981470a46208441687e7030e1a7c1eb83d90d5a271c27988230efa0de488787e92216238c1a080ed166a020449141878fa61ccc289854f02b60ea4419818712ee05dc1bc87e9066e0d7c1a0898d04ce463c49141878bea26ca0a3c505139d00de0ba8d8b070213b439486a70a9614ec19286490c6a1b6443487d306ba0bc401b802502ea00540828312806f152c29d83250c9213b401b83810c6a1ca435386d910d201ae3e9835d05e20c4a01bc54b0a760c94324815b0d4e13b439483810c6a31bc36c88690fa60d74438877f10de203415a80ed18f2128c25081872216077406d8177056a00dc0a388a105163cf201bc037010e04a40fc83c907aa0bec5568ded1e5a01443a4806a85f708bc88b82fb04790c9643c84ed07aa0f646c98325139627140d884f713760f2c4c4887511b205dc4b785f51361236615a8337193e0ddc4a6487587aa0f640d889bb0796262432986ad0a2613dc199c3a9056a20cc410851e864b364c19989c11356144c1d482b507aa0f644e688f303c2056c53f882d10ea05dc4578967078602ec46c8c3318560c924e6c38710eb0ba445a43339b260ea427683d507b2145435681610666142c3dc88370fbe21d44c283cb136e117c67988f511720e7c17488ae90eb14546c987b909da142c41b881510ea0ad43d189b7117223c46c388db03c630aa3d1c45f0d5d0cce6c9833308c31ab428a83a909da06c427b87a30ca6118441988211b2911862f588b08667058435683a903d61184276851506660ad40b2882d104207ac1ea83d9139a2744419864b0972041c3c280b7107127462f58838939b0ad40b288210ca620cc2f585ed1b42258a4dec5eb0bea25ba45fc3d507b21944329832489db2744276817705d222fa4d4c9bb066622ca477c3a9075a257a3afc8250f8a208444a89a90ebe1d4c05b88ee8ebf05540b088ed0ebe2c841788ab311d526a61d383ad02ee23a22a7c3d507b219442a7497387ae0f6441992130d4a21ca4b2c54b0a76151c2a183d507b2194432988d50796233249ec3d707b220cc90986a512be05cc4b3450b87aa0f6432886530a15248628b8515136923c605b89ac91c30f5c1ec8d0891970e048844867816a02dc4b1483987aa0f644bf83cb13511e8e1ea83d90f4517664dd82d50951160639982b507aa0f6434083e70a9f194c6b344ed92e6274416a88be89530f541ec895b07962592253c0bb116110ee1ea83d90ca2194c6c7434985aa2712192c9b50796260a15ac4a709760c941a482b50875129e25d832506920ad446d84cd13990e1e1cf88ae864b0c944708921094e273c6c589cb0f720e1c39581bd095213b44e044a791c20c9441c892111ea153c1e983d90bb2270422f84ff1ffa12443219036870f12ec19288cb107223843dc892111ea153c1eb83d91b160e1c39584a9138213b427581c70b02339c25384791fb912a6470832510d6248447a854f07aa0f6422f886709524062470c4bd0a9f26dc49088f111960c941e983d911c2141449e89bd1ffa124481b830d0616153c7ee49bd924223c4282893d11c2232c19283d308f211ec808830d0616153c7e9493d864a0f4c1ec89bc9243232c19283d307b205a449089b5136e13dc49e89bda08a3b0423e8ffc927b03fc465492181fe0c940b483d307b212f482289c108be3af42478ffc90732f0441c48cb91962cdc4db49139aba124423c8fbc8877132c21d48e1899226f2465c54b0a76151c2a18b37099623523adc08112790e1e1ba838718ee22ba192c75b064921ae1d383ad02ee25aa192c325097a272a3adc75b10d6369a439c9c102e62652435c75b1b4222e23dcc5eb13591d6e25e83248b330ba416a8177115e232c3df897286971cdc2f58598864b12ec1a583248b331ee441b443b89922382192c325136d0cce17482d50eb50c9619282f109ea12ec2a5853b0a8e150c26584c911aa26f488a8981087623c42a78b290b320204489833301a1166643985af13760b94489454f86ea31dc4578387137e190c188443b899226f4616886a864b0c9421d85990a9e23c428789bf124220e461688af070a24fa41cc8391379248628789bf0a9614ec1e983d9124226f432486351fc211e47ec49218a9614ec2a385431242235463b886b90d622ba490c4cb136d21ae4dd82e91165153e2cc8325166e345c490886b0a9d345e25e850f11e921ae4358bc1897a12fc4e64b37897a130446d4921897a273a435cc77115e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf743f5882f03ee07e44448883055e221c0bb860f05c6086444240d381e61f6205dc0bb139e034c27686350e5202ec13f85190a9614ec324803707aa0f5c1ec899510d6142c0b989c109fa310c10b886912e6115413484452055034e05d803707ae0f6406984fd10e506161eb83d9116a05cc45540d381a613b431a8729017609fc28c8037056a0f5c1ec899510d6142c0b989c10d4a1b64437886910ba25cc06585f512d605dc19b83430682261446d891705f2086487e40d389da18d405d827f0a32152c29d86490d920bec069886b130a061411484d8830b02ec2a5853b0a8e150c0c288af070a25120c2c0bb07b20f5c01b899502e62704276850b10d61ca413f8519056a0edc0bb896b0bea20dc40a87a302bf361c4db40d387aa0f641e5837509da18d405d854b0a76192401b83d7132a26dc26c817313822fb4288816703de111c25a40bb8a9614ec32484ed056a1ccc19283510a0606c4411885301a6057c05d8177056a13b41a885030362208c429882510ba0c9439980cb030a0ee436f4217a03e1114811418586a213b405d8177056a140c0d8882510ba032c1a08733064a19fc069854b0a7619241ea8603030a15ec2be8f5d0432247a0c2c4ed0e660ad41a885030362209442e83250cfe02ec0bb82170c0615540658341006e09b435086a307920f5c1ec8185105e05cc445421789da02ec0bb82b506a2140c0d8882510ba032c1a08733064a19fc1d3882310a6208413f85190db21b5441983850aaa17ac2f785f1108902ee2768733056a0d4428181b1104a2174192854b0a761924411885301a6085c0af867f0b1e02ec1a08343074e0edc414827f006e0f5c1ec8241058a05cc17c83190a220e5418843198a320f4c1ea83d707b2404480f903720523e742ab857b08aa07ec29585b9106d0b1668a88ce8483445c48582f90589085e06982b509da0d4428181b11046214c412885d064a1ccc2a5853b0c92085a05dc0d3056a13b41a885030362208c429882510ba0c94399854b0a76192405d821782be032a05dc8af01a60ad427683510a0606c44118853104a217419287330a9614ec324803702be19fc05d9117042e095c1208df308223d9a10bc90b071e23e205dc54b0a7619242768733064a0d4428182b50362208c42980d302be08bc05d415f87aa0f641e5803709da192c38186510db21b544c882fb05f244fc26c40bb87aa0f6406983cb06320ad4192854b0a7619241e980bb068e04a426c900b071a3cf205dc4ed0e660ad41a885030362209442e83250cfe09fc1af80d30632208440087ad105214642a5853b0c920f5c1ec87cb0f9a1e9c835815f02e60ccc49e8837017645bc5e786a514f6085c157433387b20eb46cf896708be12a20c2c3c90d4a1a8c350888d105d057e01b84ed0792222c4778999106e164c2c886a30d4220c2069c2b509da0d4428181b1104a217401b80d312f2194c065833702ee257c4cc82c91261034e15a84ed06a2140c0d8882510ba20a4399827f0a3200dc06983ab0ca60614065833702ee22bc4de88370d4a0ccc47040d387b20f5c0b982b509da0d4428181b11046214c192873313061a9436c80d302ee0e1449740d38a9614ec324832509da1ccc1a882b50a0606c4411885318861a944108801104a2034414882d04fe146400d83c90a860f541ec8cdf045a256c2fa80bb22de2f3c41b841d0836192c328864d0c9e26046c384b9119a041c0f3878509c6057c24f84a11ec2157401d80d286a30c9427682b507b20f5c01b899b02e6271c27b81b1104a21742c088130a9e152c29d864907aa0d444c683cb137e117c81b9033095a144420884d9020e28321a8c33d066e238c4578333871e482a192c2b509da18d41ec83d7006e266c0b989c709ee06c44108801104a204c416854f0c6218dc399827f0a320f241ea88c113a607ac05b887d0bd644cc20d8325131a0f2c17c89bf08be0f948fc84ad11c6044489f817b0e263e645c38510864b0ad41d587a3106626fc2728d871856238a13fc4ed04fe18d44d942fb856a22841518f3c84ff00dc27682b507ae0f644d9898f135a1ca40b985130a0606c44d588251042208c41486a51026217440c8853188609fc41c86510517117c25681b321e109fe39482b50756194c33f88370bfa26c20c2c653030909a61e983d707b23fd48128485205106c6399851e835f194c19b8680830f059c1cc8d7682d309ec866416187aa0f644c883cb12f1051e38986f8806f058401b84ed028e23d431a8d8b0e521a9c0b488e506fe290436c81af18f505a601b84ed028e23d417d817711d209a44724161828e05840b48187138213f4145418782c205a427681470e521a9c2a5853b064a19241a782b5004a00842a386350a060bec0c38177060a09fc7ce8f8906a21b640d88870830b0cf4631416189ea14340c2818709da051c39483a9056a0f541ec828b0a260bec0bb83330c96194c45f84b912b60584083811d12ca079c29188210ea6262405a8460866713d425185130e521a9c19944a385f605dc1afc9bd0a62258a17dc6a703da1ba2145c14709da06140c386a7075227044c285150453272c2858729056a1ee441a885d1b0e032c19e88da830b061c0a384ed056a06144db850b138226143d1881119e906160a384ed0c6a1a9c2a5853b064a19242a383d30a86) (ReplayFast.packedGroup 6 0x42a004c021001102ee53a8e06804316bc01b400984ca00dc45787410012198420a86950ed20c2405d4009819a0ad4010854711423c0c004817704f620ea004c15d11be0f541ec83cb1376043c15a82cd00c6033401b88a10cc2079409d877700121f8c4cc8377079a1cbc4e94009856a033401b866f00120be47c7415d82d200dc15a83b702ba135c0408c8e82bb00dc15a815c82bf19643d140cd819a057a0b4cb29006d033601b80cd09ae1d6a0b0cc2f006d057e01b82b5019a135c4508685006e033426b815f056a445c17a415f856a00dc26b82d71141033606680370cde22442cc88de82bb135c1664113934600da088c73d14b9041e2d78262819b033409480210a8e09f408390e7022200dc094810721ce16bc82688af082200dc3a0801b0a861e644694107806e30bc083411182ee463c19a8110820f2414117833f02ee1b32066c0cd066a041c088c98905d2229a083c15d1162033419f811302ba22641ec83d702e622d401b82f91b52086410682f3038e041c330890f074e0d3c15a88c1114a22e427c85f5022243b444a8821072a1eb451c836a82bb00dc066833f02ba0be46d4821905ba240a0aeccad0199044e066833f066a00dc089815d016e25fc488821905f236a20aec0cd066a229c066833f022600dc17c8da904322262089c867094e2292088c2b511821e240c2410b8cc20cba069c72d0a450336457838f01772bdc01bc4ed019a00dc05d8343022102ee1ec83d7006e05cc08580cd01a6079c27687330a2604a405d82b5004a0f4c00a83d502ba041421d88f3022621fc412885d0d02443426c83cb11d604343af415d806e02ec5e582f1019a034c27682b502ba00dc05d86b7170e0e7c49788a705ba22ba0aec1e70e66194c086831e806f042c06680d303ce13b43998129017600dc15a83d507b223b40ae88790a1e264c27b887f104a1ddc42e815f027203b411984d9074212946c081610972194c385871310ca1a020afc0cd017613b41a18386821713b40698733019a02ec01b82b5021629fc43c88251326204c0ae8d05067a18340b0415d819a00dc086810f02c1042e05d86b707b213b40698733019a04a415a83d502220d0c0858d050706041c45084d906ea12e438584ed01a61ccc066812901760ad41ea83d914fe209442e8d05027a041c03182cd09b212e432586810c5a182a088c0bb037222ba069c0cd017600dc27682b5132a21ac2ad8879138222e40f188f1022222bc39f839302ba034c19e83c5130a06f4590415d822205dc01b8995017600842a3816911e9044645c854b0a76151c2a182dd1289034e28a80d2819b02ec43c803709da0ad4010854707a60f541eb83d9019a143c0ae888b132a264c45588cf022209f439984f703d6361c81290191ffa3e0443f89910b76209441086511026206425681b309d21aa40bd849d01fe3b2a0aec0bb019a143c0108547219a09ec0bb815d11220b74463415d830e02ea066c0bb10f20334089c11309ee1414479411391ea13fc4e040cd817621e427682b5019a06c4435850b11b622e447a89c111e2057c0ae81dd0a2a044c4c287a3022a2c7a089c0bb006e265408988af117206dc1718916836f02ec01b89950c1e044c10c899e83630ad4399887f14fe07ac44a411383e6085a066c1b1019a0444412885d017621e401b84ed056a117c4e0818511c21ccc0db862d078622bc17189150102044c4c18d610b1e09920dbc4ed017621e44e0882510ba06dc1f342178e7e0e4c1e241b789da02ec43c803711c20f0c45782e3066e24544c1860f04320d244b341b1819a0444412885d036213b40af873301760ad42a580250a76151c2a1801507aa0f640db41b19b0e26a2088c0bb10f200dc4c988cf08be361c4c840cd90461df44108819104a204c05d8879006e13b415a8111111626544768993119e1ccc6798d870e061aa43558991095605ec066849d078610ac4578383126105ee42e880d09da0ad41e481b08223209442e80bb09da0ad42a580250a76151c2a1801507aa0f64088815f0e6605ec0dbc8d512ca04141e581b70d02200c0dcc39319a506de31680bb072e0c5a0bdc1110176361c45983c3115e0ba44dd415f82be236a088c8211032209442e880d102602ec43c84ed056a0f2432884ab095a0454088888f11ea27044c2888119e616e438086a902f606c633f84a1093e15ec2ab803b0f0d05ee05d862d02270e5c49c411189da1ccc088803711c202ec43c82b5104a204c2768651095a04544c1888d037206dc25585171042200442e880d0d860f244e289ab0bd644cc1f288330b72044c33f84a10b2a03b448a8081166a2c82089c6310c6e14ca088c4ed0e660ad441288130ca212b40d98821103202ec36183d909ce13a42dc86a90362033408886770226103c20890351c3611142238031207239e41cb85c9054e3f7a089c2b507b20b34209902e822313b431b82b5104a204c32884ad0226045408884ab094a217401b83c90d0615ec0bd892b09b2104405d83d9078637fc7c688af15060be4174898883f300c439040cd89da0ad4409865109560f641e982b51ff63ff42078411088a111c7ff8e112002033473641b1856a13b4328882510ba1ccc40984ab0cfe15ec4108819095a06cc27486a90e0a139c2dc8115036e1eb440680bb0792128424f803b0aae)) (q (ReplayFast.packedGroup 6 0x245fa43d3801245ea07ec00901f90f2e004865a8793002461c40f7801203da1ccc009229108860048220870f002448e4075801201d21b5c00923e10d7e004915286a300244234349801243021a3c00923050cce0049042865f0024598432b8012218a192c00921590c7e004908a8637002483043198012417a090c0090241009e004802685f700242a842f594622eb216bc2d720b10bce00483b5167a1dbc8dd42e5856629ca171c297053239ca16bc29705323a02100c20103fa43f2169c55d150508ce0f08232859b078436841fb899607ea010c48d00410b2e0f98452847f08fc42542c5807a283a15ac73b0a4d0abe35a8cfe8423156460e41e983da07a208fc11f04210a9e049836684ff002415480a1223109b60f38c4684d30ce43cd424187021b6a11bc1e11a9508ce39689de83f7076c3ac410983f60422114c0351559085e0ed8a3e836f1cb4270418783b628f2011c33519b5007e00f8023073e061c0db80a0830f028445682d51341007e0118bd3003e028410b8934803f007c10081ff00463c7405082c71151007e050801f002602bc0c3889305aa23da0c3c37d030d085e16989488047008c3d281fd0373104c12d41b785a60b4445d40238372008c0db41b981420b2c5f9802384020c44011854c8363133c3e04189837e0f12068c2d50143034405081b1133a007c009818903720e6c05741b981a207fc05081b1133a062429e854912862e441ce85e48363034445b82e91391008e616820118ee008c187418983fa07fc31382b90e1a1d3a068c0d1031206c40dbcd43121906ce08e8782836303440d9891b03620b644a441b38362028406881fd03fe0b9c31382b90e1a07040dc41b181a2225c44e82db1175062606883b717e60b8c17288ba81a3062406882e90312034416f889c83130284313871b0bf606240db897a831306cc05040d1814207f40ff88bb0c4e0ae438681c101a23edc4d040d1814206c41a789af076e062406841b9878a14f400f854903fe004c85a839d015e23fc2f28b90836f07f412d87a50102018c46880e70b5e26920d9c6090c4d034605b81eb03fa07fc31382b90e36179c38a81c9039e17ec4c380d1066a096c04088dc81a31cec1d387e901a2325c3f284f50976201c22d845907c6106425b84f11372270c32c811509b906c610081fd03fe189c15c87151086265a0c4c94913420ddc4cb418783fe05ec0c2ce31050a3ba20bdc281052e3922050c0a112c225b417488a28143249c0d888c9014225c40c3839d073625d447381db02f6208c51e896882f702844b88187073a25d4394817b12ba1a9c1cd88e7031206143ea885322ae0a1c36b4187836625640d888c9014225c419e8189040214f42a481ff061e3be47b48187051a17947d140a1836625640c48201003e07f40098741114606dc88e88e7015e02847208e55063639420dbc8a303fa25b40d98959040214f400f8549002606dc1ce8c2d12ea179447380af0ba60284722831b1ca506de4b6853d003e15240ff8013073a30b44ba85e5015e295a0d9c20103fa0cac194870b19e106c610081fd036243f44ac41b18f7e06cc473817b12ba0f0c4ba86a712e225b43988189030a14f42a481fd124e17942e986d710d21f4c1ae81b11dca0c6c78441b1831225c44b68731030a05ec4ae83c312ea1a9c49385d30dae21a43e981b10367080407f839b061d06c6493817b12ba239c140915683130dd40bd895d04020c44187818712ea0e044738c2d0a99061e1cf83c300450616100862d030a0dd41884185830a239c61689710c6a0e7c4ba41858c5a08040c28975073a0c420c2c17b12ba061c46481db036203b4493818511961dfc438818912d906c631682010625061e3df818683131cac48441878c6a25c20c2c50712d105ee10081ff071e0dac0de8d8d06d905de36f87010db905a60f08507177d05860ed835d0a0e1f5c0c488290262034a0aec7130e160e3c640836e82271ccc63e410b8b0e096486c40cd86de0dac2e38bfe80e71a243478724806f15f42ac82370b3900968868a7d177a3662010c49108f63ff200dc48d091611dc801401589fe14242828bea8013033401082b5002a22bc00482e90e72006c450803709ae044c44888b305ca043c44c8c3f185d008645c8015115e0ba400440158036152c29d85470a86251415a801b114200dc26b88c7006e0ad400d88a109ae033401283d3002a0f640108c2d020a1d9c15a801b114200dc34883b702ee08bc26b90e7021500860048737076e05dc15a801b114200dc26b8113019a00941e9801507aa0f6461681050ece1a4401080f3027a34147518ea11d56043408780310bb21fea010c037185a239400dc00905920b8416f81771149002600d80370b5e002415a822f019a00dc33783d307aa3c0c7d48fb3184e3f02004c03709ae272c46f88bd1b4a00244c4801b019a00dc15a873b1646018c617401b917a006c00485430456247c01090e7006e135c20982b511f900860ae8037056a0b3426b8113123e008406689bb1396237c32c811505c6475c0bb877512de1f0c039415d80122622010c037056a018c16684d7123e237c03488bc8013008448f800905c622f2085d117047900860ae88df07aa0f641e589bb021e002406682b502c2018c4e5873b22a1002601b88af0e8205dc004911719e2) (ReplayFast.packedGroup 6 0x26e01681d504960e340a5802f002a002c28d84e11ad2158c10487930ed6111c222842f189a35946a882a5013602245dd80a6829700b40ea824b049e13840a5838d1ab1052e00a800b088e00b40a584e101da103c21b83cf1899052e00a800b087e052a01cc1c503a605240ea84ab21ba072c5ed8bf90cde00e20a5c02d03aa092c1c6824f03aa00b46ac8c75095604b40a5424f849e12ec0ea802d026a052c0e981c502a200540058855049600bc28e838d051211341f9844b08b20a343b98ccd0fa20a946bc428d805a0754125802f0bae1e345508c8b08fa3672144cd5508fa31d2127c4bb03aa00b40e981c502a2092c01780150016147438e851b033e2ae41e68511033a0e342708c4d049e34f41508b38849f1dcc66684de83ab00540058289196e093c0ea8479087e3292127c289196e074c0e28151049e11f465842898512100c5b94289851a31a40ea828903961a442048cc7090a3292146c4e303a614740e2828902921362144cc05005a095c1a6858f002a002c07683cf187a113465285db086e19dc663409b9ed61e3c84a855f051244c467c85b501363542109c78d0f7a21220fac5390b61075665887dd18d1073623681cd1ad2323423c87dd1b450736236849108f631d43ee8d54805b07140e9821301da05246098c9b03aa07340fa828f0cba100c691802d039a07540e981c5081e1972016c0ed039600b42ba41f583aa074c0e281cd051a348c0fa85d70f1a30340e584090cba093c23e8d2c849f1c3c28e871d10aa12b20fac02f09b630448b1824f03e90a362438d2d10aa127469c42139936304c01781d503a614740e281cd18e20d5432e83ed09b204a425a8d2309ca34e40a583fd1a4e084c1239162842700bc3b185d70fe61e3485882131a6a08bc146414b83962f6c0a58c0c896b00540058409096913963ee84851a59138e20781ca87db31c43ee8d2d0cde0fb434884091a72121469143ed805e072c1a6824f180d0d563ee8d2d09c211e46914243986a30942428c1880df0054005843f183100b61aa8855005a121c612402d8aae00ec0e281d302920d342c7851d07da090c01684e309b219bc862883f0ec201bc09684871a59138e2438d9089c3005421f800a89bb0a944ff414b8d3a136a016c1cb09760fb41a681d30a3a07145fc814b005a2abc65d44db805e013c11a806e896b0f3c2268c48894f007413e448393ca278c26189e8851b159c11a90f7199d0a26146828880730d3401c44778b861bc222fcd51013633e21e2c5a705f506a60e581a917b50a3e0978131182506a61068c030486301200ac4a7002a13d438b870f03521bec147848308ee0f1422f8409061a320a22fc4a7051e120c38b80150e1e13d40d486fb061a2fe21e2c28f08fe120c38b80150e1e13d40d486fb094e0c3463a428f8e2e005438784f503521bec2538855051e355424c83c4886f072c5ed823f17f510d61e78c56851f129c42a8015051e1c5c38784f503521bec1e2c30d18fd0a3e21a84a68353129c42a828f08be005425386ef10aa0a3c6a081a909ea1c3c0e281cd093231fc1e28d7b0a36294c27b850515ea2b641bb8aec851f1104241847f051e005425386ef0352146c69e8d5109b6329421b8449189910de150817f15b10a3e00a84a70dde06a438b81cd013610f421b837119f234f463a8c4d06160a3c0bf8b551a1d129e387871709ea005425386f4802b06a428d8015096a13dc27e8b04896b146c00a8b010a062bf2253c4dd094e1f7425a849b14e112d6646849909691376240847f096b11046b444a79b46125c22fc4411aa906a622f84a710aa06a43098c8308ee31fa0d4c4f5039a071422f81a5015a034405581d30352129c184885501d6009c25581cb17f22f6c1a684b50cde00e42418cb0807300e458344b583a6071486e8077029112ae0e981c50d22437420a8148894f129c27a81cd038a117c0d284ab093612642218d6889572fe46468497081231d2253c45f0e321fdc646445f88be06a4387851d0e3a03b40cd80ff061a12ac20786971572129a256c697157112ae387851d0e3a0f3c34a8ab921ba3162253cc59052e32da22fc1a908be129c27e83a11735129e22f851b171d117e0d4851b074212a20d4c51b094e06a422f84a98a0613dc5ca445f894e06a4387851b0a0613dc254911d05ba2f520d4c1cd09ea07140d484b508be12ac221847f1a79117e28e851b1712117c5c744ab894e12d4255838509fa1c3c28d84ac896b129c27a81c5039a069c3ee81a91a8212d42198449107a1b4c5cd82a3196112d6387851b171e2fac1c284ada16a2f42255c51d0a362f9c22f8bea8953140c53044a789ea07140e681a90e2e1c3c22486fa894b03b41e743ed809e01441f640c18cb246840c484af0c2e03042f9428b90e21f7c43788130515062632c86ae82bb0574483832d0e120622251c5e10bc60f2a250c03f2301127e322863d05f5034624f80d101420b2444e40d181a2127e45d80a1058e2522230c5670bc911665478a9309822e2222ac5a90b460bea229c2ff004d10ee35284f91066208406942ad8b4214a42cf402d805a0ab2064c6070cf61682000c0c90266000220ec081185d00260048d62883700246b94419801218ea1f3c0092349038e00480e287cb002429b43d980121ae21ebc0090b0905b6004816c87ab))) (q (q (ReplayFast.packedGroup 6 0xaa405381671c55029e2e182b10566155c12a829b17f61fb43de80a71c6a014442482e1109d029e1fb858d1c6e01b42488e3e80db0ed403640a3819a013414d84071c66104471b8c5f088a122c71c406d8ada106c1d285e4809b013406680a31dba011471882a908260fe46f18f0f009e031c11d806d181617ca051c0cd02f601141598c5f0b860ed400f804d0ace161c17d832b0bca103c22280a7074a3c4c37c8f1b0e7e3be433c8a68809b03340228e3118be0a3c14a8de3018e3c5c12a87cf1e1e0aa42ab802b018e09541f1843107ee3c44789808917ae2ad44278135025604cc3f587f30fda0134835876d0f6a1ef405180c90112327465084451e2a05e40dd87850fca20241dd82ef0c02116c21184fb14a10a3e0668c5f051e0a562208f0c851f033462f84111e2611140e8c48b1e2903361e58299052a0a040668f73052e399c02282a9051e3d4411884431fae0744707840f07f23f947ed85f314321e7c3b084c109b5074620081d11fb50a3e049801f05620acc14791f708860c0a147c03f04b201648dd828f0105059e0b382e116050a3e0f7828e87970a6414a80cd052e399c2218fd707960f6c30243d18126052c0c9805f03850f2e14c8295019a0a5c73384431fae0a443f687bd1fd60fec2088fdb1fca0f447d14023804628ea053c3cb014d0e9637381d6819b112414b8295019a104c202840f07f237241d28e5f096a398412382910fe61d8c6668e54819b0a5c14a80cd052a0a5c22743d18cfa0f42227cd2f1cc90d7e01e82490af606162ab875682f70614141829b1c5905ae2208e3282cf013c2be82550062155c68e859b058e3252066c4411cbd01160b582c3008a0334132825b0b5a169c51590c7077e334c0de87ff18be024c3458277001a1382066c045058605ac03f80cd0b5a28ac8638cd30d161ffc62f40cd858601e403f804502d6059c2568f1704ba033462f8a2b0782334c3a087ff05ea15b433b8f1a808b0b0c0b5816709660a6414b817b04ca16b451590c719a61ffc733868b008a0c0e1c68fd682f70a5c14c82c302d6059c03f817b0b5a28ac8638cd30d161ffc733417b858601e403f8297053205ac0b384ad04ba03347328e671456170c1e08cd30e82179417a856d0cee39a2066cbff012614fc066827682d705ac0b38ee9050a38c414384491e3105ae140816705323dcc0bd84b3089e0e347b8416785360a0c14a81671c5a0a742248ef282cf059c2e191c305360a542568a2b0782334c3a085e505ea159c2b68e3b0cee38fa0b3c1670585033600f8027045a05ac18180cc82cf33f40498277003e0d7c8dd803f02ce033403c845286bf138c67e809304ee2ffc29f829d052a3304256801f04b637ac26f835f0ae604b474891990086062c06683ed094a07521afc4e5015e0c640b390d707da0d7a272c00d00861e8411644df99fa024c13b8bff0a7e0a7414a8cc1037a06fc0e080cd02963a44096857303de1a2c00684de89c733f4049827717fe14fc86383bf0d1646ec0de800d04b6138606684df85f208b2256c4ad052a0a0c14e829b1dce3c248e18e2e896b30846af44b3895a091411c825104a63b746f180531e2d12b677c828105320a5c7b48fa323863952255c0d1015e0c643a344a5860609d401344a1942e284c19b8a22890f1b940e54485863a0c4a23ecba3040511ee4a8897d1895048609084b2884b16d4212446d87b213c222fc16f086f05ac01344358382452a1d9c3b3023600da217c0f9020209fa0aec2f9071e0572201c26f02de456c37f43f38c6a14240bb43ed80be017401b43d18aae15ec91282db0b2d0aae12a857d05550f3e0c5803686c3133c39983df20f235aa1aac099006d0d46353838119f50cae2b3832b17c10d3632f84d10d350d1e1fd8411096d0c961928347026a04bc74243479bc204c46e74325957a3792005c00b23010bce00584a080e7002c039428f80160bca146c00b0b7d0a260058d7484bf002c371424f8016177a121c00b0b65089600586548423002c67540f7801603da104c00b04bd07de005862083af002c63341d5801633220e9c00b19a10736005907e8397002c2c141c58016188a0e1c00b06a1039600580e48353002c1a3419f801642ba0a5c00b0f2d037e005858a81ab002c11240a780160c9204dc00b0d0d01be00580de8073002c39240378016075a019c7291a7500b600581fd0dc21b9c2f0858b05f500561b082f90eb9002e01c8033005a00dc209806f1b22121c00a800b079e111c62c406f807200dc01988550fba36b424e8c8280a7016412c9136807300b400a800b088e104c01983db039a11e42368855086900ce27080331ab200de208802c8067073400a800b09c200cc2238c4c806700cc1e78413005900ce270803308da3562019c4e100a600dc1e780330071014e044808708bd00e642a84e11aaa035401683ff1a9a00dc5ed80531a46072c0fb83d10e8a1e2c1088ca4806f1054016c09b00de026c0168c2903a607140a8870f0a3a1c74256809b005a30a442a8479184900b60ea802d048a026c01b8c19071a075201bc03701360054005844d21ba2ff420484a5154500de04d81d5002a002c33780a700721a440cf80ed03962f6c0d487c9182a156401b8c3110820a8c0e140a781361c3c38e8c350d2a102460c80a70fba127460040a78486) (ReplayFast.packedGroup 6 0x1bfc0e081c900060cac000839b1f6e1c245c88ae5076504de134806d1a8e1bfc15d80031a8e09a403686ff038202f40e781c9026e088c16c800304d20cac1e383310b9a0aa4050800106ea05741cd852d1f6e1c2c384836b065a0f841838ae500920d2c04e8451087a30dc267823309e22caa15dc1c1085e1e82134c00100060b6c036832b0f7e022c37f80bd039e09a45c88aab183509a600083670e7e1b941da82bb0dfe0174134436797c6351c31242db80da0cac16d82b9855202841e381c105721bfc2c485f7093e331216dc001000601b4195808b05761bfc02e839d04562f8c5c8800106560e6c036800101161bfc05e800306562aac15d805d04560e745f1812705b203cc296406d865600041cd806c84a70d2c16d8d1a80db0d9c129832b0f7e022c683800300da0cc41b9cc2305fa19f421042d986e60b6416d89e684a70004129839b0655029e00b80a684a710641b3806d034a10640368c230656099c001800106620e7417e825307951086208905a88330d9c1fac09323750f4616c82db17510f2e1b9834b026e00041ba852d030e20843e9838f22ae474c1708a0087670cc41b9809d00020dd42968447086613c41a583b3186e0b8450343b395022cfc5648c3716890dce4eb82e1150109a606f822a82d305a4134882480db0004147800306560e741c78bb5001e005c05e8d4905660d9c04181f307662f8c03643678656099c001800107360e3c1ce852d026e2b941a58a4b14020b84596434b94120b845a0432b8006311214bc2971e6d0c1624c849d1e85029e00680a681cb307c33382fa802b005407242ef83ce27820bcc1791bb204c470f416b82d60bbc53443038606126424d8fb086073eac24e8fc685cb125c75442df89261254247901085373aa47e384891f75032657a82df15fd008e334866505f5000e13280c90006008c0d2c00108221a6482d830d034a124c20382e280470974064800317220ac417282fd18460994040807f0436008c1da8d310822416c33e8ac1026206945c88001071e0c344ea8663020a0b5c1b3806f0cee47841de80390c96104482d8d3f17ba0a6a001c26500460aa40508303185a000a181c00101160bde1cd8d06853b131c1708673090506861ec816d82da13c20ccc4671575049e093872281cb09f42a283048047039406482fd00460994000808102d6104482d869902620c340d240e584ca008c17b825d019202040b582d3007e2c9c59e800103420aac1ea819903360ed42658c6505620394221829d05320fd217bc2a90142000e0018d0685a71044132402384ca0974106821914d2018c040816b00460b4c8f587c70ef235ac15542ef80460b4c3fc82ab8ad60b7c15542e385c6335213ccd57201106962348e23053e3a42036c06d072e1bac1da828f05622ed40e6801d044a2f22036c2a901420ed42e1828f05621ffc03681cd0a720c4c00a8305003a2ed209dc2790575032e2e182fa8193099422480cb04ba086410e82a9014203240408001034a0f1c616839d071e070437f85c3093e04ea0d2c001034a1bbc17741a58552028400082ef0ada18f4184830d0ffe00245f081c903820dcc1d1844503490bbe20886988197099403180810892097410c80cb1a620bba142cef1050a38ea177c001071e0e74045871102761bfc0e081cf1f6e1c2c208834715720b7617b8e37050a3bba0b3c0e3090904ee3ff8bb50a7200743318cec819705ac0b3820d14d2008c16991eb0f8621643e387790ca6043400084cd019604ec4fa81e30742293a169ca3705c22ee2155c2e114910a7678f8e8d09323cda011c00106ea0b7416f802285370b845228a5514be29944fc83a90d5a0d2a14aca3b13ce1fe4531428f86ca02645da4283855202841da86eb0bc2178c0fb82fa84ab07040e7842f029107462fb8349024a09f20dbcaf906fa2f120a2c141028a00da0d3c3bf078207048b3412f9d5a381c0978fc2830b27dc5218a6314d606dc517417b82561c4c08840c98bf203220b5c16b05be216a0bcc135025a3b4a0b5c9e105c22aa20b3c47b05c22772095c643019b1cf437b40038006022c58a8348814f00641ea40a3839207040d3404d8e261c2434a404589ae19b2000c04d088600040b380a7009a033402282a902560a746f18f0d1dba08ec018855d10ae1fac15587a71e2e0fe4051412b9e4a37ac772816b081e04aa0b5cf25006219047a282ab10ad059e224804c80030134221804d019a01141da8449088e0004141829d1de63c947a082b118c204ce04983d12331000602684470866112405380cd008a0aa46f18f191e1a3c4478a855d006216d416787eb0fe61fb43f7906b0ec61ed43de909500023c5c20783f91e263c3c028813305b2333477c4133808a03341438ee90562157402683b510a20b4c11782db1a3604bc2ea85071d0e0f4429640018b6a327465082550c06166c42485d50af215dc78786cb0d8e0fdc41987071e261f84402800119ae0eec17780c508b62f7c27c8420814f029c14e804d019a101c20884491e4a04ae79d844709163d02064c71b0e1a000c04585bd18b6106434a40a7819a104478984071e1a013422381d0807700ec0c240a38be63c3a026c0cd009a0a6c62f80a3088a38e42208e33081e122c71b40a3803e01140668c5f02f6013414d8e3b0146371414d816b0536)) (q (ReplayFast.packedGroup 6 0x14d42a086488007000c00a8aeb06fe2bea097c5c70071045e6e38de1054a381a064c2a11cb5022e15182a51ca901b679c82571bc900561bb838515e5000e1c1838906fa2f1a000c08b00da000400180150566311416187411f6e070437f839d1a8d022e036800100060054622856702d501b60018413000600542b3811700da022c84b870d0e7e1ffc097408b800616bc03680c9022e022c097c2550dfd032600185af01a2000c00a85670b8600043ff86eb00da0ed437281cb05f61bcc147808b14d20a0c0e2825b1b9a0ac40978117002a000400185670ffe1bcc1558477051e01b41da83130742051426480c9026d04be00a80010006159c3ff85c3072e2072036c11700061d5412d806d053d045e0978117000616bc04581710dfe07047db870b0292022c37f81cf05e6000c16e8243053905c600180150ace00040b5c39d0ffd045e00080150006159c08b85af05ea0ae4097814919d20cf414a839b030a0a7433c8171199505262248014822f045c3ff412f800616bc515816b04b5049e3318aaa822f45541c9875480db12ec1428000807f0e3c5da40158006103c08b803f20b600540368c450f7e0cc4000828105f9045e0008003002a01b462287bf076200fc5c8817901160b0c06881f31f6e053c0a68c1700fa045c08d8126807f000c00a806d188a1efc04581f30586000459e8aab007e105409781491a260afa01fcb3d155600fa0bcc099198504be20a8434807f12ac01f814e824f32441f3406d8006103c00a825300da0b64265905a80db01b41da81990006005400081b90e823edc0e082d9024e2aac0c8812f044605e41c78be4824f0054000819900da06e43a08fb705b207041da8017012632e409382bd04ef0c1c3b4412f802a000403682d9076a2aac0c8812e83330004045806d167a2aac00180150332105413b822305b109de001801503720ec46a7800083730054237419981160054000806d076a2cf45558191025e0b620c8c81f032101b63668015800616bc045806d01a2000c0dc80150332096415f81c1017a10047db807f082a02043858919053a416a0ccc199002a000c202827685030c3433c82d684ef000c171840f0002416c0a7830d09220b5a0ccc0150006203c00a82fd0d2604d456084c90331005600a8081002a0004045806d167a2aac0ea8002802b000c2098003081e096c0dc808b00da000c00a86ff18ca07040e7829d1f6e1c2c121c3f9096d005603681b91056000c000838f0b5a022c59e839b015e00441ce821b0b0e2aac158881d002a15143248312837306e41558a690006103c264905a8373022c0368003000206e40408b3d15560756207814e837301b400181b902d7083410c816a80db000c2d7800300da09640ea82fd01020bd43aa800105720cf414a835707360a740c241d5800601b412c8755000200fc13b8281010200043aa803f04ee0bd400182b9082a0cf4632829506ae0a72036c06d0eaa0ebc0018001053207cc12d8b91053e0aec0a0824305960d940ea42bb966a1e840ea429f83e60ebc0d690b903a90a66036875500020ae434982fd026a0a161cd81858eaa00041c7839d050a0a7c15d875500020dd41cd838f050a0b242e98185058e0a640ad8ae280db01b4179c40f000501b63aa83af000601b415c81f3035a42e416d406d800204bc555809300da0a0409a8c6485b7075412d42b3934e1bac23783af134e121c85141278006049c140822302621054632429997562ebc1668ae2852f1ccc3948bee850f15842b28a9b1e8d07562c381d482f30a9c0498ae7049d04be192829902f204ba134c2b304b5088e0368281025a049a0d2c6bb0d7e0f9209bc2971cf500ee3608d1e8007000c3668003000228ac1ce803b04d2088c09b81a48077088c1348003145630b48dd800100fe09dc04082b9045e0e3c3318003057604dc1118281024e04c41428c6505320a1c2e9840b07fe3bac778803b1dd909a600186cd04d2000c000839d14550a0616d8f6d05023c2216dc29913f909de3458093072209da134c00305ea09a4111813706e509a61118001000601fc16d82f5010204dc12e820d04d20bcc0b8829d08223192179c001000628ac1c7839b026e0bcc33a828485e70a641438ef11dce19dc77a4269800609a209bc00105ee0e7409b4191807e0644179403b8af600ea17bc223000628ac5f182c300f2104417b80030002088c1fd84110586020403c8be3145617341cd838f050a0a745d888d285ef315446942e18e820d3216dc68b01260e5413b42c98592290c1638ba685930b841648a28852b31cc14a42bb9a8a0b841648a32857332a417082c913b50a5651d82c7174909a613482f4850b00041ba8285030a0b1c5d58baf15c608cc5d3428580020dd417082c913e228cc5148233145909a61348295058e2eac5d287f9153909a617082c9145a276c3fc8a268447000c13282c2826f000c51540a78e8600e2036c7a905323462001c32b044601b419580030572022a001c06d026e0cac001800105ee2e42001c00300da04dc19586ff03820d9c1e38331017a073c05382a9014200041cd8d071f6e33a4385836b065a01f418483d119960f2c33b8281050904de195813704470e740004137865609a40368137044621dc3df8cf70116038437f827f00862e42111c32b00da0ae409b806d0116) (ReplayFast.packedGroup 6 0xf2e1e08d0b077d0ec621883f7088a0ec41e083bf062e1c2c38481bd037e13c426c847309710ece0008b57144a0b545cf43b186c211ba1d1cb6505d22d6a1ccc03508f90e265f1818f00110dfe1ff837e870b2b345af8adc8707000456682d515b90dfe1fe826486fb2b4c56e837985d227ba1bbc05702761d521b9ca8b05d22a521b7c5c30f22455219cc33900710dae50f8b9705d22dea1abc21906ad0d9e78589ff1f6108c657290f704610d9608d8023804608821b0c411081e09921aac9d500350d2e1eb91ac8683091c4ff41a3839207040d1433f84fe1bfa16bc2970e5a1cdc5f841478e16051a010c34b0681006e010801b05ae125c19f42d780360b5c805434b8696122c2468fd886973f9c24b8fd081cb1c2c07240219afe00848088479206d0d067f18fe909223f4a072c7130e36039219fc4811ff50ce62e38369094e0892197c3d909e50c962848ac685170a2c6214321884e2cbc17d4097812e0d52003c38d000d0c0e00886ce85eb02b40558318849b093465342eba106396214fc29f13b10b965498b7b066a2d8a14fcd37142d09be6eb849d1c4109b670980c71cdd08ee1818ea105ca3aba102c9d91446287c4618a12830b3eac1c68f0482a3244c19040c98622481c18b406d80da053c07f806d02a21efc064800118a50546237806d029e0544064908f01da000458b8b1b16322b1458989fb09860594411877d030a0f0c58e418583c2141c46582b682a301b4905846e829707fc0218093248e0c640a54119838243ba064c46f15ca01b40f98151023206b4648823080db000411d826f019201b458b8a7916321cdc237869903ce190c58e8571104a204c281862d18aa30b43a08b0b158a1a6c1a6810d01e6192c589880b151a12ba036c26f047601b2064c26f047600041028185176e032458d420580020a7c58d800114f2032465e8b1913f62c5c1378165104220041028bb116261944411877d0fa6057458681e70e6e144c480823b1a622f4c56281a7163a141c5778c8506a2455c909862f0bd217b43d5420587c621f458840c980022c5c58c826f13f60594412885d14f23804032823b1f82164c2c88f03040a1e2c3fa80c907de3ecc13683e8819309bc11d80c8853f08ec1378001176e0a7c17389d9068a288a14fca95068a2e72137c23b00022b941374251a2be0ac211dc3f90476163c00081c5162e29e40f38b190f2a20843e9882510ba1cdc28989fb05aa2c241288b1b00ae11bc6988bd315ee0f1c5628b1d071e0704586917d0dfd09463e983df05d22c2c5878bb11a622f4c0ae8b13158a2c74586810f0ca2056c1c086a70752484c8d18752838b071414f8251038908ee175823b07f201c40df83c708dd08ee0008a04846308ec1188d2884df2c5c2658a78849b0bd454b833b150d026e0ff809a80db2edc036824d064903267818fa9176e0e3204dc68d0c7a032404d81cb0b8a127a064c1ff0b8e1152045c08b04de0324784408b84de022c23a406f80de0d4a195c1dd13c90c961258e1c860b1104703429f848a3792137ce551df20a947d1419786da0dbc1378436831f151414f400b8082065c0c7800a85ef2b6c0ad8b6c85eb32f419c8b66836f262c0db8b4685e71adc0e542ed8ada0a3437085e485d700046438c890002346c54a84c517150b8e301900885bb1cf434a42c78dde334a12fc05704bd035639e86f880e7171c039403f8822101c2378413007e2c9c3a083c718aa42fc06a81c1057e1b3201fc2dd08de104c1fd800117a600fc03182c709aa2c6c53c8b19162e296458e87330a26340c0ae8bb110422c3458983a90d4e194441985ff0c0240f216ec3fb00c600045e1817d1762296416e833085bf190c37e42dd80020b9c2ca89d9143e0d8450941f58a8207d216cc1c90dfd0b5e23f903285871dec24b8f3c851f0a3c3bd8cbf060a3a4a01fc03f0822104c23783c70ffa1a640e08be30d9a18f415e429f8a72179214cd0050ef63cda0d3c2d7158900fe2378bd3053e0a642e689a70e2200fc00086cd00ae28141b383d502ba010418b839b0a5a0b5c20884d5195d00fe14c83af007e47045da81a702ba0b0a16bcb17163a08cc58642cb86920afa164c1db01e6142412042c79e063ea4657838c858743d486c83170a6a14fc2a0802d0bc90a7e00890e082fb2f645ce405380a60a7a099c17d026500b62f1802c851713f4145400981a2002215ec0d1083503de0f780f6835f1cd40d742bb8c4e0f9a15cc0d1065d0ace00082ea8503000417642398d760a02111c23904450a5e39882968563078483d42ab817a100a150c07f00f2034401340df841a037a067c3ab019d09b6399826c853b1cc459d40578002015a14cc00f210d0a56781877b1f5106160c28bb2851f0a3c16f8d5a851f4014805849b1d7d03ae30f80ea850b2e141cc428186020db212bc57f22e61d2a11cc2390009088e111800484a73ea44ff8f0281cb039401c4233870208ca11dc2311bc208ec76d40eb8c3a03aa118c231048e09146f74223846232620e2ce01048e3c0a0dcc38116d5012e1bc804a820703ec0818026833306645cc84bf1711066626484bd1719064608080f9004d06160c28b7f067e2a5a0c2c341068a2a2a09bc3d3026d037e00280de82f313f45c741718e5a43920b5c5050a062b2a0a4c7511a5504de22f83a2802b)))) (q (q (q (ReplayFast.packedGroup 6 0x20744968125037a072403783de809700140148ce30c32186c38f8093103a09ec134838f014d00a6002809b03ea338a00ac09319c2024c025871f04f6207403991bb002a19241ef838f00520994237402983ea0014134874303ad005604980732376012c38f881d002a154c2b6856904ca00a41c7846e8053024c8dd82650052209c55f830f05f208ac11e812902d6111c11e8185025e053470a8f211fa63d54151804e829b0e341ee8f3f1bce08fc770412fa01e0e347a0407380961c7c40e8093015a0a241ca82ff061d012e002809303fe191402581ef05ea0a3c07f81d1029a01cc13e404b8096024c8cd91bb029e1a3c3448005042217140974211800a191431e809303fe09ec24f834904220ce4153830e841f141c0f08c09213632120f2ccab059500b6002802c80971efc0f240038006012a0f2c46f041e1d520dcc1e518b9012e05b804b0371076e0ed8770862b2acc18a81ae85bf18fc32382fa84af16bc1a641cb8c9e1eaa06fc0050396037c13140a98922124c05442419a6211ba015c2411d6200ac2028eb680570904758802b08863892015c3651ba60b7c75c855500020904758802b085a095c75943658482101c75842df88823ac4120ce9f1a423a1a035d20f048221a4076806a85af2a245ac833d16e105d60ba8a76800b0ed41d785b7000a0834046429185220f742ab8f0684af180c063825684030b5c29241e388020b7a044c55f0111070e1008364800f001c0e140d38a06034a0cbc19703c50cae0f0832a815f010c0578193000e0f3a060c0c123fd08c61178230868f1cb41d843339c5e27fc72b43198e6e18e2069c1e70996034a0d1c5ad078900a601480af1b8503de0518451034502a60548ec51d2600044ff8e93048e09241b340a9880a0ccc18c4089811202a421285b5054a03dc280840286670ccc2218e2886673b5c1a386030aaa031c015800104ae0cca11ac05104690c662038dda849704d4125831886cf376c2098ed6868f110476c4333885a3b1a0b8c6a509f205c216ec3bf153e0f02111c95516dd035e0ce86fc800f110c06b8223013a001a0bcc4a902f22e6a160c55d08410a3e0f784d701fe05348e680d105e909861d583a716b505ee0f0850709860fc2066c643019a05ea072c0e5096108d600082470e99084e2ac821310bd081e33082dc833f230c54a418d80020f420b6c73f08dd059e207806c82431a9c1c08d6c819b007c066404f809e08d418c404d809a1bd207bc03504c2081a03ec0c906220bfc1b4833280b7020418d40558ace0c6c2b685670d3214e429e856f00aa111421880f700fa00841fd8bb102da08bc03c807f0242000434c840d00b6061424683668243000429e838f0242198c14741219762059c090416d81ee159c29c853d088a10c401f807d823a0c6c1fd808100ee01f41a38d890e2605b423781f321d2053207bc4450ade15b429c801b21aa0ffa041c3e90002288a02ac56706360154237808100aa00042b3856d0eaa1a64502805b1666103202ac56d0ace1a64224844500aa02041cd802080ab0e4429e86cd00aa0e6c0d5405583e20ebc041801700aa01640cf8bb5031a0b04386911c81070104041813f01ed0c6e132806c836702ac18d40b795b60df453789ef03d60de425d84c9097a2b7c56b81b307c62b5405b838515c20a1c4f985eb15b90e1632f83cc86f32b741be8a6f13de0de417483c315a50de621e8acf06fa29bc4f7837915ae19ac2968c9307050de61c28adf0ca214b421e8acf15c227bc0f5879510421cdc289837902ba20ac21b8ad0887b2b841c28adf13de07ac3ca882510ba113c21e4437886e484a227c37513de07ac31a8a41035e1a9c569838f15a110f61be8a6f0c6a06bc9058ad2870b0df453787bf06f10df602b852d087a2b7c1be866123220e121becadd13de2b3c1be82e915a50df6296843d15be16bc56d8add06fa2b8439681e70a261d041a68ad7098a19643ca88210cae2b448ef8ad4887b2b6c296843d11862b3a21ec52d15ba27bc1748ad310560e0a1becbd306f910ee1eb83d486f30de456944378bda2b32066c0fd019910d652d8a9288473ea4781838d045e01b2103c035040d0c6601789ea851307fc18c828888431b4c2ee428984fa09ec13f828885e70bec179881c8837143c0d544198a1e1bf220ac01d05fe2ed2205c8c516f90abe1578be308d906e60dc8b808807157c55880a887ff11c418942db85b60992143c3ff0a0a140c5704153850e054a200c6430bc60fda1ffcb9b0a122b6a1fbc01f063e0352171c2e3200d08e6837823885db1c4c38482ec87334804864827d0d7a13aa11cc23905f507a68f18398832f07a40cb41e383d20fdc0f18a4887fb314458e432b83b60caa1fbc1e9032e2a9a1f7c05719461d521f4c001164a2e72177c001051d065e0f582ee82770afc05f819702750c965ab8acd169608cc5a8416b82d60c945a143e781be08b21bfc37f09710f9610e825c87c318a400d43df909a0c5a1ebc5af0d3107460ff81d0859703441654391872245b2065c1ff0195030608a80c08763145421d41d183a218aa010c02107620f5601f806c87332e6c5c7850115b50b0e2b383c484872814129417f868e090c1324021889211042188445045e0ec40008a0500420a641618e6f1fe63c7c0bf808907310f465c08c6b173d) (ReplayFast.packedGroup 6 0x3ec204823a800f10140378259081e017c003812f02361114177412f8886111c177411b845e07da037c40f02360f5202fc40f0236017c0d88259007d017e202856921ee0964207811b000228142114007881e046c00390f500d9001e202812f0236017c0e781bf000e01ba097c40f0b5e000412c822f023604bc50282ea825f27645118a1f099e094a037c06f1a62077a08dc12f0282161c68081c7037e096408d81cd039e015c37f813300ae08bc08981f6825f161c680825903a9048e17e81f48007000c091823910da117c6a9411380da03442208055088a170c3ff8113082e0b0c0a6812f07c20c42097c1130882105c03685a7088a0a0c00d411387f60fe418d40e7810242e2067c255057d029e0d280a6818b030c0678dd11d0a017406240cf9d0a033c20383fb08263ab47508ea303fe3aaa067c0cf08823a82067c0c3045e00044ff8e84808b134c02240c580020d0475040c3800211bc062812f162e033c23780c5025e1d0409e80570002030c58583c70ed22bdc0e986cd038207c4178837506c61bfc05b8b0d04ce0d6a061c00108de031409787bf14f2043423780c5025e00045e98af7056e0ea423780c5025e000458e87bf14f2079c09e8737019e30b405b82b102b60ff41c089fb1042339406180aa819f11bc06287bf007e12ec03640c5800204e44fd8b1703d604f419887310d9a11bc02b814702ca20843e980c517a605746988b1d161a069c05b83a90d4e0e040da85ff02b603543258092818b04f4000813913f62c5c0a38165104a21743e2882d104207ac19887310d9a0aa458583ab0ca6059c1268a790226418c07391eb15660434300859100ca031410a92050126033c04a879d06b205220b3c13d000204e44fd8b17028e059441083310e6211bc1e1920b1a622c741c78b0d034e17fc06b4147800204e458b84c9066104e609e86cd05520cc4237800105ce287c264859505ce00040a38a13067604e408983c310c234c45128829056202da0a3c001113e1cc45e9815d1a62289450a8c41016e056c158835104660b34410862f0c6617fc06b81cb149504f60008b1900d311bc034838f08de04bc0008b9d027a2d949058cd3218e2e7c05b8001172e07843998a9517b205a209ec46f02ba01a60008069048202da034c46f025e00041988b6f00d22a545cb84c908de07cc000894b128e2e5c7db816d04a22e7a034c001144211bc0978331068a01a41988001172e1ccc09e412f845e1efc01f8ae5045e059a091c00302de24b417d827522c1040e1e4800881f7123c24d8fc48147288c5098139143d02860178aa4811f0c0c1a94039a0b600e471b8de51e3e3cec79480c7127500e64ff8e13201209b40f78fec806f0c9c12d4029a00a27fc79b4023855202841a44017802e0e7c2374017806e005c091812e802f040c01b8017005215b437786ed01a207240e081cf0146023c2f080fb004600e40e64103802e00a437786ed01a2051c05e80bf0206028a0a3c0370246005c014856d01a2051c37f4037802e00a437686ef209e00dc097c39f03bd016612e826500b20f9a01bc01700521bbc37681ab061600a400b856d0dde1b8437380d117960dbc0978037028f18fc1a4412f8b8615b438d861903ae032a091c017005215b437380d1238634342e18bcb0c3e032c0e883e4819f082406740d78412484a06ac209232d02b610481ba815708243a9409584121e12049c209106501d612b84588053143c06883a122ea00a403a821f015e143c1d09175121e03548c8922b002e191c0688d8104421acc2e58095015a0e1a03ac0170c8600041cf80750126035c014850f074245d420680d10246064c0c580fb0156040c01c812f04b5048e5028d81061e0c7414a837f09b1024e01480170c7e03441cf8bcb219a0bfc04982a104ca068c138875481af110c014c50f074245d400b864300ea0e7c0d5905500020c2c196840d00ba190c01440d5874231b203ac3a10a1e01d202ec405080e0992014c22f05fa0d8412140178742282c00b83a101a2205c0888020802f0e8420c8017074200a407f841a80530e842b380210b46143c1fb4017802e0e84014819d01f6035c07f83110d620354010402987420c5a00bc3a101a2005c0e481c1015a2ba404783a1033a040c0a3805d0509005e1d0801700860c5a00bc0d1002e0f4c0d983a10052064c18b40af8156040a00bc3a1002e048c0578316836301b42d7831a81af066c06b41398e6627640f3810d067a04e46888a25073e341405b4139867a043426781e7142e06c4108877710ba04e424d81ae8423285c2678825056906c619e810d099e327c87681b106ea209407687c510ba0c52102c66f04090396072881b0e3d002e00590e2841314642898001170507fe301835e8223128c08841f785fa10141fc81f58666079406381f51df63bf449d8f0883eb27fc7d78fa503df157c11a41e59bf627fc6f041df80ae1bfc3aa41d7843a079204bc0b703be077450b4005800a025a072c00501c9074600282f280df001403741cd800a0b6a005c005001506a600282ec82d7001412f4145800a05120a6c005074904be00283ec824b001414640a7800a093a04dc005044901ce0028208809f00140fb404b800a073201cc005035100de00280388053001401b401584ca00a42d78ce30ad21c7c00a804b000a)) (q (ReplayFast.packedGroup 6 0xb5454288c3169100c601e820a801f104c2078051081e02b4058840500620fe4209800e8063103c209803100a316bc0364031880a104c1fc840f003218b405680b1014e07146f28f291e3e3cec0288030814f02b405380b1812e4202053c40f0826006420283f91a42384c017800120123fb42af8051014e0c347e884470866401407a8ff280631574018800107ba07e422384330fde04b479b8f2f212a34942da82c0815b104c207808d00d9029e12590711d7d02860538e07080a0282053c097018502866f080a11b8e0a9408840a19bf6111c701848b081e006204dc5af1ae101f62d782e080b3026c02c8fb70e822f4c0268d3117c61104222843100aa01f204dc0ad00d901f61ea807f01a201e40d0800103d2028202cc1f300b201f457b830d087501f65e981f303e2110422280a680b307cc1ea81c117a601f404b856d0e2206a41c4874118aa016203ec1f307aa02b40e085cd0876000402b8a0500420ef41c7831300fa104c59986ff082a026a057c19b024d02b65e984410362111405688d703e6046485c81ad07120732056cd31014f000414380a1940a0a6204cc7090781025e06885a70b5e1c442f082de80fb0004019875517a634c41c783b3016e0c945a9812112a901ee0008032809718d43528653015d00ce5cb80c300fa00cc025874115ee0f1c3df8c2d00ea0dd451081d9152a02dc2d7834d1716043c035c1fb018e27b4561404b806601bc5be806b018600cc02b8a95066a2d9433091910ea900ce5ce8033012e2df40258b9d152a030c03d88c316c901ee5ce807d152a079c43f8033012e2df44a589471a6205745e980b716de457c5cf404ba416425c51083750e7e07ac5cf8a410d4e0262019cb9d018600cc1db806b06860cdc54a8b65010209541f7403380fa28840f5887f1046214c41287c510260aa4264804b01862df4140882b0f5e2d943d387b7033e194c02580c30102482c0f9909700f60dd439f8b8b173e062408a91430066118c2f98615064502661c78b6e80d701f40354097876e1d5203ec5050a0601f405b406f883a030a035c06b00de13245ce406f80d612ec061806f010206c2037c06b09962a52035c3b7193e030c1ba809700d62d9447c82190ea901ae64f90ed104a217404b834f0f8a204c1ba804b03da0edc04c8a9514420b440358b9d035e18b40508b8b00de34445cf86b70c1502868d0818901b60302035c375051e102c35b806a8133327c87688250eee00643e280970186015c06881b91186018c5ce80a704c608348ff84d11715025e1db81b716de005c1bd8b9e80fb005c5cf406f876e1d0c5ce806f152a05f48768c9f104a0dd400b87770f8a217405b898b0f022d940ed80ed062901be5cb84d309920062035c12b0e7a190c22b4069833601ba026c0810185009e013821b057500f601e80a0809708bc034404786c205fa016c73d0099007e18b800d14d9007600c84930189004e2248a348007004c5f1818f0eaa030c02b800d003e000c08183c90ada1bfc00e82be8007004c5f1818f031a1d54061800d0002173400f80b7012e00b4316830b0ada06a415e80cb05f60db405880bf085e463c00180eb04c203ec086850902ee21c441480ad01a60bda016c013031e1d540618057001a0c44070833f04fe0aec00ec3ef043601f2009c75500ae003400f8013061618fc370802d0275004e00980c3003a0082009c7550186015c006801f01f210bc19f82bb0436064404c81450096044a007c1c50071003602080c304b60834132858f001a1d54074821901f616bc534887b020203aa006c1010082030c132800d001e004c12d804706ea173410c8001140a0e74388808307660a5c698838f016e0a1c192832b00d6088a023ccd30042063c6714013801a003c061804104ca0d841fc80c3045e0004020804700862ec45e18038801f09dc57b400d8082030c13285af001a0104061825b04ca161c116822f0002011c076812f0e4e1cfc00788d708c21ffc1c483cb03920dd41838cdd1a6202dc5028287002610d411b815b05ad004e000840f04a5003e097873f001a0104061825b04ca161c1168137077e0f2c0de800d0082030c12d82650b0e08b4009800f019209c449681a2819309f42a2871f019104de097873f0e4e0104061825b04ca08341178001008603b41ba838f1a6202dc143832b03ee10d41008237104a056c3e28a8916b247ac5b8412f801a0104061825b04ca161c1168057001e3edc1e081c10dfe04bc061822f000201040238043140a103c099c3f9007104be46b8bb507261ffa08dc2791aae3b0c24a901482233784085c77b1bf50046008882e81f700041d18a1281d7000465a8a9481d300041b540af8e521ec436c406f803e02ba02fc5af040d007600f84a302d604442d281e28033006470084070186006470084131f523c0c01e822f00020b143c987f10521006600c8fc1080a018c21140198b1e018c18d40118c9a1a8431787290126313a003c0070022017c00c80e90ece113414d4019800e0c4a008c00700323244117810b00be07dc18980e90ece112c14d40078032161c116801d0022001c0fe856900de151407581bd0392117c13e86ff0e1a18f431f83df1f6e04da037c06f00323244085822f0b5e07dc0168ce280df042c0038303002e058c0758ce30d2206c202fc0c509ea) (ReplayFast.packedGroup 6 0x22c3bd804100c600b47808e2f01c627540428174809300042068b330ea9009e01387fc803b0074016404580020034206403b99de48544ea81130a1a0fac21480d0805b00ac209802d00563eb40018faf0c063bec124800108ca3eb41fd82271f4900b6203802b805637ec1828de1005637ec016840515c900b60158dfb005a110c6e3402d805637ec01d8dfd011200b201dc02b085a37ea016c43f1c0500ae01580031c0d00ae1ed802b1bc200b406082a307b6042a016c02d0076380c2e683db083e02ec24b8e0901422b940f2403b888e0f6c015402d87b600ac6fd80c5088e1264701402b8b9a045c08840298a0e42cc41188530efa20843e9882d0e5a0ea46c2835d02b632143538a4b013e1b643088109012a02ac0598086804f000401383a1016e0e5c1ce84d70976000c1ba86430186017c01484f50066065c01585210e6e208c416877d0fce00b41dd80fb066a0082016ca8b16d603cc884402b96f62a4c1728b5c8053190c39e86f501da00b2013c0030199008600680ea80370fbc061400d801a3454061400d81860034207801b00a6293200dc01b0186003420780030f7e08bc02b8001039e047437f82bf04b2053c0a58199080a04ca00dc40f001a030c0f99222802f0004501400d802e103c00640178eaa013412a400d8186077c3aa8057057e09640a7814b04360fbc07d822f000201bc00185ad14d2029c093833704e601741fc811516ee12fc099400983c2077450f400380360004019800900060ba40068017016e0cac010802717a603aa013c4bb000200cc00b80b70a0a1cdc36182e9018603cc5e98755126e24cc01381fb00ce031c032818102b2056c0ab87450fb60e2c0354027821e04345bb835716b500865e98b7a801b0004019800305aa0024061801b0976173401488d7001a05e401384d90e2200841ba802b16a62d3c5ab81eb02e100ae0c78be30196000406185cd06ae0ae4106802b17362e645c7843500962d8a015c00103d600ac01d87f916c205c45b4403b972605c45d0402b953205c454840278186235c000803305d212ec2688107004e0e2410c81c1078e03a40cb818d16ee2dd407d8b7904c217ac32c8346804f000401982d50b9a1d545a98b4f16ae2bdc0f5837502e100365f1818f018600a446b80d30b82006c07c800d09a21114523400d97c6063c061802911ae034c21380010066000c16a8009003612ec26c87110042003400085cd0eaa0e3c192400d97c6030c46b80f9031e034c2e080570712072405e84f3024211ac2258451004e003402440298822006a001c01b0822000450f800913b2079c019873700ae030c00d84bb11ae00a405b80f30a0a29fc411877d0076000c1ba804508562872001c00119a6000c0158a1707720312022c6b511ae0dd437586f30306037c0aa810109de170402780d28077006c25d80010066287c39b800913b2079c01480b714fe208c42985cd0bca1ffc51285c1059228540228a1d00761eec0b9837508e20fcc2688a22808b006c25d80010066287c39b8a7f1046214c41088190012276407985cd181e0c646218a1b06ea18b42688020805300042e680170bca1ffc5128427143a05c41ba90c7000603dc0ef4009800200cc061801b0976173426b84d30102235c0148a23143e286c3988651008a2f8c0c785e5144a18d4004842705162872004c0010b9a02dc004817b06ea482a022c0010066288c3988017016e29fc41287c50786000406188d700ae1d5402a85c3019e070c10680fb094247fa014c0c30102006c2698001006612ec17480290eaa03a45bb8165104a204c022805500b2169c10e826280b3000401982e90186235c06d8009088a2f3407d815f03122de422e8429073101563aa825503bd00263aa80c311ae0022022c08111ae135c5f1818f0bca1ffc3a18125231e0112014c00100660b54061808111ae006c25d85cd2416425c39f8be3031e34c41c7832500130954004401b80520154220801a80ab030c1eb802100b2000c06c401b80fe015401480c300b60364073811901fe09942d3809700361bcc21c81030a21025e02c80570eaa0a0c1c4405b818600a41eb8001140a0064222805b001a0bba03fc0c300520f5c0008081140a006402c8755081a104c599405b818600041778355015e06540588d3106ee1d5410c840c8053110407080c3012e0c6c22280290186025c02d8001002e0b1c05b80e914ce03aa014c0c300f201fc04b805b0ada08bc0008be3031e03d402c80c901fa03ac25484cb0051038618680590005034632f80e0812b0eb405a8094804f034401340e581a20392093c0d10321048606882ae822b03441a5411381a20c82081c0d1065d0406068846c81fb03440d040e381a2038a07cc0d107b103d60688cd881db034407e40e181a2246206dc0d1063d034e06882fa8183034c70580c10882383a060c0e1018215540698e0b01b6372400086031bc62fdc3c790950e9610b470640db8886036a070c40501b7382c069cde31a4237e2008c5cf0021032602c80e881833e8406182651e2e101c6908fd4817f17a43d54035858a080c2d580351ce102a60548e191baa125470940a9815209ba058c395219501c60388a04815b180c03d4087810e4624135407180e21162053c23103ed01b618b8313071e0c72028c001007b00cc5a98083040a))) (q (q (ReplayFast.packedGroup 5 0xae00b800504b608640008035081e010c206802a805b001413240238602034c011827105b24582015c31d02a1005e00b8025218e1d5200bc0c3004a001413280170c3e1d5457b8cd319c5005e00b8129004d005e012875515ee01440008025062e1d540018cd315ee001413282f102ba005401980b70b5a009c0538b530766058400b4025860e0c2401f800302a6000400280310f261fc401280a9059e046a012c03f000a00ac0618021004a009c415806c805700b40158e130262375201dc005048e09140154035800a0994061402da1562ada002c00d080e000c0008033009e00fc0028041071a00b4698810501ba104c1fd807105c500b60618079009e0154002838d0002030c027804100c600b40468259006a0fec3c687bd0092000c01f8001018619bc3fe843b013642fc029803b01ca116202ac069011d013e203800d000a0e34208841300aa00041fd8a05009d015600280c3071a1044209800107f6013c22c807d01d2132c0104053a00e0b8c156404f8006401c75f8fed05c6084a01ec01d000200cc5a9875507660b54698838f142a02dc5258229041d001603182450009009e006807b00960b5400ec053007a00741c78053007a2bdc02d804e803b00740008a850f7e0074000802700b22d42013c3c315090076027805b018616bc0138055000201745a881f1078e007202ec0b700ba01ec5a88381125224940148a1080bb005c5d3405380f60ba4029405b97a6016600e805580022d5a00ec01d00a70004508403d80022d3200ec7551a620e0c3aa800103d61b0c061800d010600cc542803d1252061c267815d1042208c5a583250efa214c00e404f80022d42026c1eb03ce012a021c5af018500fe1b080c2803b141c2e8801d149600fc107402982b61cac28380288027000469880b7002a0e74021868b0606004c0198043013a015c19f801716a6083c1d940159a62482c047401381860e3c86380132332466c048809906e1004e18b83c10e12004c02682ab079646ec00a404d957e0f041df870b037a0dc41fa8bff04b614fc483822c80270e4c35b873f0025012e00089d8805300a40778236807f193c32687aa805342cc411877d03d600a407888ca803b1f4c39b8c850d4e0d746c280d70702292c14e90bd0c2202fa005cf3b13fe4022002c02b00c600b41ed84110032000c00e8491091600fc7e589131e163f1c0058077028604fc031802d024e001403982930ef5002e031802d00162bc411784dd1cb900fe031802d0822006423c848b003a000c006803f045e01e4025838d1e11012e01f822f061a018c01683db009606141c68af11e01012e031802d0aba) (ReplayFast.packedGroup 4 0x5e2078016803b010c00bc003002e0b4c0018001006600d400e829f05ca0dcc265802e802f005c0568026803b2ccc00e4005800a349201ac2a90ea900c6415801c805f0014699402da3220072015c0bd0039009e0028f06804b00146594023800a3a3200bc0051e11002e0028f3c800f3cec002c0c3000a0994202840f0002001c1178043071a384c0068a04800f000c003802f045e0014000803f04ca080c20287930ec20e340058faf199a0fe47f840138eaa08640224007800a099401183f9004a004c1db8007055208bc1c68361002e00bc550878f0f661e4c3b08005024600e41598ccd018e39aa011c00504b6001c10c800504b60834132802101f6010c53487f901d1001e002825b04ca0d8400b822f004a001c015830d0eaa004c1df83c1004e008c0df870b026a0cb40308038805708bc00383110eaa2f4c01e4025800e0c4c0028361029e00040168043140a003a011c569000a010c05340078186001c00bc4050059005605a80b90149001e01d80c3006a000400b8025000a096c10e8219081e00541858569029e008c5f4831d000e00ac57b82dd1786003a015c40f000200140d8840c802b000c01a8025002e001412d821d002a16b40114015801a005c002825b04320c740128035062e103c000802b15ee005416e8bc30265)) (q (ReplayFast.packedGroup 3 0x34c400f400580f60004009839d000e2e6c54c8005174230ec46182d500622da2002c01300020e740038a99073602dc1ba8741007e0f5421d862d00ea0012003c0010036000c01f8007140a002603d800f005d001e0008013007e0dd41c7839b016e006c00b8009140a01ec009800107aa1cac0018019000e009400582d50ce217fc3628031012610d441085708037004c0008741073602dc1c7803f07aa10ec316830d00ea008c0798a9306a22a2200bc00100f6253c4a98b71173200a454b400581e60012009c0c3001a005c00e8a690042004c26680188027015c01a80450026006c08f802d039e00ac19482a1006d) (q (ReplayFast.packedGroup 2 0x2084411809319ca17443be864b0c9e19c446580d5002203c43b28014800b030c009800115ee0dd461680b70e82000c32b8bd3142a2894002801300021d0403a40058002000c50f815b00960ac4411877d042d000e006800700260004002803f07aa0f0438583bf037e2bdc0018009008e2f0a003c013000a) (ReplayFast.packedGroup 1 0x34061801300f600040018005014600c42f683ad0096287c51184cf009a1cdc44d889f1a622f4c0ae80b7144a285462081870a0e1a9c0ad823306a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29933 : (runProg 6 (evenMask 217) (s29933,get4 s29933 0) p29933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h86 h88 h90 h92 h100 h102 h104
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,Z7757,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4772 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1854 100),Z5960,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u24 Z2866 24),(R Z6824 u92 92),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u100 Z187 100),Z3886,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u24 Z1077 24),(R Z4934 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u42 Z2142 42),Z6150,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3094,Z7036,Z3094,Z3094⟩⟩,⟨⟨(R u90 Z499 90),(R Z4191 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1268 90),Z5186,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2358,Z6336,Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R (R Z7232 u82 82) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,Z4448,Z693,Z693⟩,⟨Z1510,(R Z5372 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2610 49),Z6614,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,Z7475,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,Z7794,(R u65 Z30 65)⟩,⟨Z952,(R (R (R Z4796 u72 72) u86 86) u120 120),Z952,Z952⟩,⟨(R Z1892 u38 38),Z6000,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2952 113),Z6877,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z261,(R (R Z3988 u72 72) u86 86),Z261,Z261⟩,⟨Z1093,(R Z4988 u120 120),Z1093,Z1093⟩,⟨(R u42 Z2159 42),(R Z6191 u82 82),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3125 63),(R Z7108 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4248,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1366,Z5211,Z1366,Z1366⟩,⟨(R Z2476 u40 40),(R Z6454 u92 92),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3260 127),(R Z7253 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,(R Z4542 u120 120),Z717,Z717⟩,⟨(R u90 Z1545 90),(R Z5417 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2673 u36 36),Z6670,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3506,(R Z7640 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,Z7852,(R u65 Z63 65)⟩,⟨Z979,(R (R Z4845 u72 72) u112 112),Z979,Z979⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6040,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3002,Z6921,Z3002,Z3002⟩⟩,⟨⟨Z354,(R Z4048 u72 72),Z354,Z354⟩,⟨Z1181,(R Z5054 u120 120),Z1181,Z1181⟩,⟨(R u42 Z2246 42),(R Z6226 u82 82),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3166 127),Z7133,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z595,(R Z4296 u86 86),Z595,Z595⟩,⟨Z1412,(R (R Z5307 u112 112) u120 120),Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z6512,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),(R Z7288 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4696 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5651 u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2732 113),Z6708,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,(R Z7679 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4897 u72 72),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u42 Z2086 42),Z6092,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3051 127),Z6983,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1198 24),(R Z5087 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2312,Z6272,Z2312,Z2312⟩,⟨Z3208,(R Z7184 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),Z4326,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,(R Z5347 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2549 49),Z6560,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z7387,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z762 15),(R Z4740 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5835 u103 103) u120 120),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2787 102),(R (R Z6752 u82 82) u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3614,Z7722,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,Z7761,(R u1 Z9 1)⟩,⟨(R Z888 u26 26),(R (R Z4780 u72 72) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u100 Z1858 100),Z5968,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2880 u40 40),(R Z6828 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3922,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1081,(R Z4940 u86 86),Z1081,Z1081⟩,⟨(R u42 Z2146 42),Z6162,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3100,(R Z7043 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z513 15),Z4204,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1321 90),(R Z5193 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u42 Z2367 42),(R Z6402 u92 92),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3248 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,(R Z4460 u120 120),Z697,Z697⟩,⟨Z1520,(R (R Z5404 u86 86) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2633 113),Z6624,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7485,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7814,Z35⟩,⟨Z966,(R Z4801 u72 72),Z966,Z966⟩,⟨(R u102 Z1906 102),Z6012,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),Z6900,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4002 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1129,(R Z5009 u120 120),Z1129,Z1129⟩,⟨Z2197,(R Z6200 u82 82),Z2197,Z2197⟩,⟨(R u63 Z3136 63),(R Z7114 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z565,(R Z4255 u86 86),Z565,Z565⟩,⟨(R Z1388 u92 92),Z5245,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2509 49),(R Z6464 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z7260 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z721,(R Z4628 u103 103),Z721,Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5461 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2687 100),Z6684,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3524,(R Z7647 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3816,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u24 Z983 24),(R (R Z4855 u72 72) u112 112),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6056 u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z3012 u106 106),Z6935,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u24 Z370 24),Z4062,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 Z1186 24),(R Z5070 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u42 Z2254 42),Z6234,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3186,Z7158,Z3186,Z3186⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4302 u86 86) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1416 u26 26),(R Z5314 u86 86),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2536 113),Z6530,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z7302,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4710 u112 112) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1659,(R (R Z5702 u112 112) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2745 113),Z6720,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3579,(R Z7685 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,⟨Z1025,(R (R Z4901 u72 72) u120 120),Z1025,Z1025⟩,⟨Z2121,(R Z6104 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z6991,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4132,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1202 24),Z5125,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2318,Z6280,Z2318,Z2318⟩,⟨Z3217,(R Z7191 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),(R Z4354 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,(R Z5351 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2569 113),Z6568,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R Z7423 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z766 15),(R Z4749 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R Z5860 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),(R Z6761 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,Z7729,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7765,(R u65 Z21 65)⟩,⟨Z938,(R (R Z4784 u72 72) u86 86),Z938,Z938⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5982 u92 92),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2921 49),Z6842,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3976 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1085,(R Z4947 u86 86),Z1085,Z1085⟩,⟨(R u42 Z2150 42),(R Z6172 u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3111,(R Z7051 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z525 15),(R Z4224 u103 103),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z5200 u86 86) u103 103),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6418,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7240 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,Z4492,Z705,Z705⟩,⟨Z1529,(R (R Z5409 u86 86) u120 120),Z1529,Z1529⟩,⟨Z2652,Z6656,Z2652,Z2652⟩,⟨Z3493,Z7578,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,Z7835,(R u1 Z39 1)⟩,⟨(R u24 Z971 24),(R Z4811 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6024,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u42 Z2968 42),(R Z6906 u82 82),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z300,(R (R Z4020 u72 72) u103 103),Z300,Z300⟩,⟨Z1167,(R Z5044 u120 120),Z1167,Z1167⟩,⟨Z2236,(R Z6212 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3151 127),Z7118,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z581,(R Z4268 u86 86),Z581,Z581⟩,⟨Z1393,Z5263,Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R Z6476 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z7269 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4640 u103 103) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5587,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2695 u120 120),Z6692,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3546,(R Z7651 u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z987 24),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1970 102),Z6068,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3024 63),Z6960,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4078,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1190 24),(R Z5076 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u100 Z2276 100),Z6250,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3196,Z7163,Z3196,Z3196⟩⟩,⟨⟨(R Z616 u92 92),(R Z4306 u86 86),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1452,(R (R Z5323 u86 86) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2540 113),Z6540,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7351,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),(R Z4724 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5743 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,(R Z6736 u92 92),Z2764,Z2764⟩,⟨Z3587,Z7692,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3878,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1064,Z4916,Z1064,Z1064⟩,⟨(R Z2133 u106 106),(R Z6124 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3075,Z6998,Z3075,Z3075⟩⟩,⟨⟨Z470,Z4168,Z470,Z470⟩,⟨Z1235,(R Z5135 u120 120),Z1235,Z1235⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3222,(R Z7199 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z659 79),Z4362,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R Z5361 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2575 113),Z6584,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,Z7434,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z787 79),(R Z4753 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1846 100),(R Z5872 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2823 63),Z6776,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3639,Z7739,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z7783,(R u65 Z25 65)⟩,⟨Z948,(R (R (R Z4791 u72 72) u86 86) u103 103),Z948,Z948⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨(R u113 Z2940 113),Z6847,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3984 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1089 24),(R Z4951 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u42 Z2154 42),(R (R Z6186 u82 82) u92 92),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3121 u92 92),Z7080,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4241 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1341,(R (R Z5205 u86 86) u120 120),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6438,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7246 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z711,(R Z4504 u120 120),Z711,Z711⟩,⟨Z1536,(R (R Z5413 u86 86) u112 112),Z1536,Z1536⟩,⟨Z2669,Z6664,Z2669,Z2669⟩,⟨Z3500,Z7619,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,Z7840,(R u1 Z43 1)⟩,⟨(R u24 Z975 24),(R (R Z4834 u72 72) u112 112),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1958 102),Z6032,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2987 u26 26),(R Z6913 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4036 u72 72) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1176 u88 88),Z5050,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,(R Z6218 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z7126,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z588,(R Z4272 u86 86),Z588,Z588⟩,⟨Z1402,(R Z5299 u112 112),Z1402,Z1402⟩,⟨(R u113 Z2527 113),(R Z6492 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R Z7284 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4682 u120 120),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u24 Z1617 24),(R Z5605 u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2717 49),Z6700,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3555,(R Z7673 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R (R Z4891 u72 72) u120 120),Z1006,Z1006⟩,⟨(R Z2001 u40 40),Z6084,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3037 63),(R Z6977 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4104,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u24 Z1194 24),(R Z5083 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6260,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3200,Z7172,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z620 15),Z4318,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1466,(R Z5340 u86 86),Z1466,Z1466⟩,⟨(R u49 Z2545 49),Z6552,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,Z7360,Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R Z4735 u72 72) u86 86),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5750 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u38 38),Z6746,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3596,Z7696,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3882,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1071 u86 86),(R Z4921 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2138 42),Z6136,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3087,Z7024,Z3087,Z3087⟩⟩,⟨⟨(R u90 Z488 90),(R Z4180 u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1262 90),(R Z5145 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2351,Z6312,Z2351,Z2351⟩,⟨Z3226,(R (R Z7227 u82 82) u92 92),Z3226,Z3226⟩⟩,⟨⟨Z680,Z4424,Z680,Z680⟩,⟨Z1503,(R Z5368 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2596 49),Z6596,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,Z7451,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4766 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5943,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z2850 127),(R Z6818 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3649,Z7746,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,Z7758,(R u1 Z4 1)⟩,⟨(R Z885 u26 26),(R Z4773 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5962 u82 82),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u24 Z2872 24),(R Z6825 u92 92),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z188 u72 72),(R Z3894 u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1078 24),Z4935,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u42 Z2143 42),Z6152,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3096,(R Z7038 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u90 Z502 90),(R Z4192 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1273,(R (R Z5187 u112 112) u120 120),Z1273,Z1273⟩,⟨(R u42 Z2360 42),Z6338,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3237 63),(R (R Z7233 u82 82) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,Z4452,Z694,Z694⟩,⟨Z1514,(R (R (R Z5393 u86 86) u103 103) u112 112),Z1514,Z1514⟩,⟨(R u113 Z2621 113),Z6616,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,Z7480,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z7796,(R u65 Z31 65)⟩,⟨Z960,(R (R Z4797 u72 72) u86 86),Z960,Z960⟩,⟨(R Z1893 u38 38),Z6006,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6884 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3990 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1094,Z4989,Z1094,Z1094⟩,⟨(R u42 Z2162 42),(R Z6194 u82 82),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u63 Z3126 63),(R Z7109 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4252,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1367,(R Z5219 u120 120),Z1367,Z1367⟩,⟨Z2477,(R Z6456 u92 92),Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R Z7254 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,(R Z4544 u120 120),Z718,Z718⟩,⟨(R Z1550 u86 86),Z5432,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u100 Z2681 100),Z6672,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3517,(R Z7641 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R (R Z4846 u72 72) u120 120),Z980,Z980⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6042,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u90 Z3004 90),Z6929,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u24 Z356 24),Z4056,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1183 24),(R Z5055 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2248,(R Z6228 u82 82),Z2248,Z2248⟩,⟨Z3177,Z7135,Z3177,Z3177⟩⟩,⟨⟨Z602,(R (R Z4298 u86 86) u112 112),Z602,Z602⟩,⟨Z1413,(R Z5309 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z6520,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7289 u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4698 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1655 u92 92),(R Z5659 u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2733 113),Z6713,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,(R Z7680 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R (R Z4898 u72 72) u112 112) u120 120),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u42 Z2087 42),Z6094,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3056 127),Z6987,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4120,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1199 24),(R Z5099 u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2313,Z6274,Z2313,Z2313⟩,⟨Z3211,(R Z7185 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R Z4340 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,(R (R Z5348 u86 86) u112 112),Z1480,Z1480⟩,⟨(R u49 Z2550 49),Z6562,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,Z7389,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z763 15),(R Z4745 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,(R (R Z5857 u112 112) u120 120),Z1765,Z1765⟩,⟨(R u102 Z2796 102),(R Z6753 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3616,Z7723,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z7762,(R u1 Z18 1)⟩,⟨(R Z889 u26 26),(R (R Z4781 u72 72) u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u100 Z1859 100),Z5970,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2912,Z6829,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),Z3926,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1082,(R Z4941 u86 86),Z1082,Z1082⟩,⟨(R u42 Z2147 42),Z6164,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3105,(R Z7047 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z517 15),Z4208,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1324 90),(R Z5195 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2382 102),(R Z6404 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),(R (R Z7237 u82 82) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4464,Z702,Z702⟩,⟨(R Z1522 u26 26),(R (R Z5405 u86 86) u120 120),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2635 113),Z6626,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,Z7486,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7817,(R u1 Z36 1)⟩,⟨Z967,(R Z4802 u72 72),Z967,Z967⟩,⟨(R Z1923 u103 103),Z6016,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2961,(R Z6901 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u102 Z282 102),(R Z4004 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1130 24),Z5010,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2210,(R Z6202 u82 82),Z2210,Z2210⟩,⟨(R u63 Z3138 63),(R Z7115 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z574,(R Z4256 u86 86),Z574,Z574⟩,⟨(R Z1389 u92 92),Z5253,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2510 49),(R Z6470 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z7263 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z722,(R Z4632 u103 103),Z722,Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5503 u112 112) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2688,Z6686,Z2688,Z2688⟩,⟨Z3525,(R Z7648 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z984,(R (R Z4856 u72 72) u120 120),Z984,Z984⟩,⟨(R u102 Z1967 102),Z6062,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3018,Z6941,Z3018,Z3018⟩⟩,⟨⟨(R Z375 u40 40),Z4064,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u24 Z1187 24),Z5072,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 Z2255 42),Z6242,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3191,Z7159,Z3191,Z3191⟩⟩,⟨⟨Z613,(R (R Z4303 u86 86) u120 120),Z613,Z613⟩,⟨(R Z1418 u26 26),(R Z5315 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2537 113),Z6534,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7305,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4712 u112 112) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5705 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z6721,Z2750,Z2750⟩,⟨Z3581,(R Z7687 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3874,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1046,(R (R Z4902 u72 72) u120 120),Z1046,Z1046⟩,⟨Z2122,Z6106,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z6992,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,⟨(R u24 Z1203 24),Z5127,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2342,Z6282,Z2342,Z2342⟩,⟨Z3218,(R Z7192 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z656 79),(R Z4356 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R Z5352 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2570 113),Z6570,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R Z7429 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),(R Z4750 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),(R Z5865 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),(R Z6762 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,Z7730,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7766,(R u65 Z22 65)⟩,⟨Z939,(R (R Z4786 u72 72) u86 86),Z939,Z939⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5984 u92 92),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2926 49),Z6843,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3978 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1086,(R (R Z4948 u86 86) u112 112),Z1086,Z1086⟩,⟨(R u42 Z2151 42),(R Z6174 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3114,(R Z7052 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z530 15),Z4232,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5202 u86 86),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6432,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7243 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,Z4496,Z708,Z708⟩,⟨Z1530,(R Z5410 u86 86),Z1530,Z1530⟩,⟨Z2658,Z6658,Z2658,Z2658⟩,⟨Z3495,Z7582,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,Z7836,(R u1 Z40 1)⟩,⟨Z972,(R Z4812 u72 72),Z972,Z972⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6026,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2976,(R Z6907 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z305 15),(R Z4028 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1168,Z5045,Z1168,Z1168⟩,⟨Z2237,(R Z6213 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3152 127),Z7120,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z583,(R Z4269 u86 86),Z583,Z583⟩,⟨Z1399,(R Z5265 u120 120),Z1399,Z1399⟩,⟨(R u49 Z2524 49),(R Z6482 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z7278 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4648 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5595 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6694,Z2700,Z2700⟩,⟨Z3547,(R Z7655 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z988 24),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1975 102),Z6070,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3025 63),Z6969,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4080,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1191 24),(R Z5077 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u100 Z2277 100),Z6254,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3197,Z7165,Z3197,Z3197⟩⟩,⟨⟨(R Z617 u92 92),(R Z4307 u86 86),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1454,(R (R Z5324 u86 86) u120 120),Z1454,Z1454⟩,⟨Z2541,Z6546,Z2541,Z2541⟩,⟨Z3325,Z7357,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),(R Z4728 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5744 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2768,Z6737,Z2768,Z2768⟩,⟨Z3589,Z7693,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3879,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1065,(R Z4917 u112 112),Z1065,Z1065⟩,⟨(R Z2134 u106 106),Z6130,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3084,Z6999,Z3084,Z3084⟩⟩,⟨⟨(R u42 Z472 42),Z4172,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1257 u26 26),Z5137,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨Z3223,(R Z7200 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z660 79),Z4364,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R Z5362 u86 86),Z1499,Z1499⟩,⟨(R Z2593 u82 82),Z6586,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3418,Z7442,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z790 79),(R Z4755 u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1847 100),(R Z5887 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2824 63),Z6778,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3641,Z7743,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,Z7786,(R u65 Z27 65)⟩,⟨Z949,(R (R Z4793 u72 72) u86 86),Z949,Z949⟩,⟨Z1885,Z5994,Z1885,Z1885⟩,⟨(R u113 Z2943 113),Z6871,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3985 u72 72) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1090 24),Z4955,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u42 Z2155 42),(R (R Z6188 u82 82) u92 92),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3122 u92 92),Z7097,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4242 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1343,(R Z5206 u86 86),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6442,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7247 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,Z4512,Z714,Z714⟩,⟨(R u90 Z1538 90),(R (R Z5414 u86 86) u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2670 u36 36),Z6666,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3501,Z7622,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,Z7845,(R u1 Z44 1)⟩,⟨(R u24 Z976 24),(R (R Z4835 u72 72) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1959 102),(R Z6034 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2992,(R Z6914 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4038 u72 72) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),(R (R Z5051 u112 112) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2242,(R Z6220 u82 82),Z2242,Z2242⟩,⟨(R u127 Z3163 127),Z7127,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z590,(R (R Z4282 u86 86) u103 103),Z590,Z590⟩,⟨Z1403,(R Z5300 u120 120),Z1403,Z1403⟩,⟨(R u113 Z2528 113),Z6494,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R Z7285 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4684 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,Z5606,Z1629,Z1629⟩,⟨(R u49 Z2719 49),Z6702,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3557,(R Z7674 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4892 u72 72),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R Z2002 u40 40),Z6086,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3045 127),(R Z6980 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4108 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1195 24),(R (R Z5084 u86 86) u112 112),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2300,Z6262,Z2300,Z2300⟩,⟨Z3201,(R (R Z7176 u82 82) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),Z4320,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1468,(R Z5341 u86 86),Z1468,Z1468⟩,⟨(R u49 Z2546 49),Z6554,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,Z7368,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z759 15),(R Z4736 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R Z5751 u120 120),Z1712,Z1712⟩,⟨(R Z2777 u38 38),Z6747,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3598,Z7703,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z181,Z3883,Z181,Z181⟩,⟨(R Z1072 u86 86),Z4922,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2139 42),Z6138,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3088,Z7027,Z3088,Z3088⟩⟩,⟨⟨(R u90 Z491 90),Z4188,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1264 90),Z5147,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2352,Z6314,Z2352,Z2352⟩,⟨Z3227,(R (R Z7228 u82 82) u92 92),Z3227,Z3227⟩⟩,⟨⟨Z689,Z4426,Z689,Z689⟩,⟨Z1504,(R (R Z5369 u86 86) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2597 49),Z6600,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7456,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4768 u72 72) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5954,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6819 u92 92),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3651,Z7754,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,Z7759,(R u1 Z6 1)⟩,⟨(R Z886 u26 26),(R (R Z4776 u72 72) u103 103),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5964 u82 82),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u24 Z2874 24),(R Z6826 u92 92),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z194,Z3906,Z194,Z194⟩,⟨(R u24 Z1079 24),(R Z4937 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u42 Z2144 42),Z6156,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3097,(R (R Z7041 u82 82) u92 92),Z3097,Z3097⟩⟩,⟨⟨(R Z507 u106 106),Z4196,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1287,(R Z5189 u112 112),Z1287,Z1287⟩,⟨(R u42 Z2361 42),Z6342,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3238 63),(R (R Z7234 u82 82) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z695,(R Z4456 u112 112),Z695,Z695⟩,⟨Z1515,(R (R (R Z5394 u86 86) u103 103) u120 120),Z1515,Z1515⟩,⟨(R u113 Z2622 113),Z6618,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,Z7481,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7804,(R u65 Z32 65)⟩,⟨Z964,(R (R Z4798 u72 72) u86 86),Z964,Z964⟩,⟨(R Z1896 u38 38),Z6008,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2955 113),Z6890,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3992 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1095,(R Z4999 u120 120),Z1095,Z1095⟩,⟨Z2189,(R Z6196 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7112 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4253 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1381,Z5236,Z1381,Z1381⟩,⟨(R Z2478 u40 40),(R Z6458 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3263 127),(R Z7255 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4546,Z719,Z719⟩,⟨Z1553,(R Z5440 u120 120),Z1553,Z1553⟩,⟨Z2682,Z6676,Z2682,Z2682⟩,⟨Z3519,(R Z7643 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z981 24),(R Z4847 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6050,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u90 Z3006 90),Z6930,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4058 u86 86),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1184 24),(R Z5057 u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2249,(R Z6230 u82 82),Z2249,Z2249⟩,⟨Z3182,Z7136,Z3182,Z3182⟩⟩,⟨⟨Z604,(R (R Z4300 u86 86) u112 112),Z604,Z604⟩,⟨Z1414,(R Z5310 u120 120),Z1414,Z1414⟩,⟨(R u113 Z2534 113),Z6522,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z7290 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),(R Z4700 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1656 u88 88),(R Z5660 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2739 113),(R Z6714 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7681 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3868,Z146,Z146⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z4899 u72 72) u112 112),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u42 Z2089 42),Z6098,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3057 127),Z6989,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4128 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1200 24),Z5115,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2315,Z6276,Z2315,Z2315⟩,⟨Z3212,(R Z7186 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R (R Z5349 u86 86) u120 120),Z1481,Z1481⟩,⟨(R u49 Z2551 49),Z6564,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,Z7390,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4747 u72 72) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1782,(R Z5858 u112 112),Z1782,Z1782⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6759 u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3618,Z7725,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z7763,(R u65 Z19 65)⟩,⟨Z917,(R Z4782 u72 72),Z917,Z917⟩,⟨(R u100 Z1860 100),Z5978,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2917 49),Z6831,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3954,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1083,(R (R Z4944 u86 86) u103 103),Z1083,Z1083⟩,⟨(R u42 Z2148 42),Z6168,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3108,(R Z7048 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z518 15),Z4210,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1333 90),(R Z5196 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u102 Z2383 102),Z6410,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),(R Z7238 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,Z4468,Z703,Z703⟩,⟨(R Z1526 u26 26),(R Z5406 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2636 113),Z6628,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R Z7572 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z7833,(R u1 Z37 1)⟩,⟨Z969,(R (R Z4809 u72 72) u112 112),Z969,Z969⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6018,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2965,(R Z6902 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z291 102),(R Z4006 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1141,(R (R Z5033 u103 103) u120 120),Z1141,Z1141⟩,⟨Z2212,(R Z6204 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3140 63),(R Z7116 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,(R Z4262 u86 86),Z579,Z579⟩,⟨(R Z1390 u92 92),(R Z5255 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2511 49),(R Z6472 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z7264 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z723,(R (R Z4636 u103 103) u112 112),Z723,Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5506 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2689 100),Z6688,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3536,(R Z7649 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,(R Z4857 u72 72),Z985,Z985⟩,⟨(R u102 Z1968 102),Z6064,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3019 63),Z6944,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,⟨(R u24 Z1188 24),(R Z5073 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u42 Z2258 42),(R Z6246 u92 92),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3194,Z7161,Z3194,Z3194⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4304 u86 86) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1420 u26 26),(R Z5316 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2538 113),Z6536,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R Z7338 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z750 79),(R Z4716 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5729 u103 103) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,Z6729,Z2753,Z2753⟩,⟨Z3582,Z7688,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1048,(R Z4903 u72 72),Z1048,Z1048⟩,⟨(R Z2130 u106 106),Z6108,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z6995,Z3068,Z3068⟩⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,⟨(R u24 Z1204 24),Z5133,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2343,Z6286,Z2343,Z2343⟩,⟨Z3220,(R Z7193 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z657 79),(R Z4358 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,(R (R Z5359 u86 86) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2572 113),Z6572,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R Z7432 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z768 15),(R Z4751 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1817 u103 103),(R (R Z5869 u112 112) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2815 63),(R Z6763 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,Z7736,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7768,(R u65 Z23 65)⟩,⟨Z940,(R (R Z4787 u72 72) u86 86),Z940,Z940⟩,⟨(R u100 Z1864 100),Z5988,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2930 49),Z6844,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3980 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1087 24),(R (R Z4949 u86 86) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u42 Z2152 42),(R Z6182 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3119 u92 92),Z7063,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z531 15),Z4236,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5203 u86 86),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6434,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7244 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,(R Z4500 u112 112),Z709,Z709⟩,⟨(R u90 Z1532 90),(R Z5411 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2665,Z6660,Z2665,Z2665⟩,⟨Z3496,Z7591,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,Z7837,(R u1 Z41 1)⟩,⟨Z973,(R Z4826 u72 72),Z973,Z973⟩,⟨(R u102 Z1955 102),Z6028,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u42 Z2977 42),(R Z6908 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4032 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,(R Z5047 u112 112),Z1171,Z1171⟩,⟨Z2238,(R Z6214 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3153 127),Z7122,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z585,(R Z4270 u86 86),Z585,Z585⟩,⟨Z1400,Z5266,Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R Z6488 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R Z7279 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4676,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5596,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),Z6696,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3551,(R Z7658 u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z989 24),(R (R Z4881 u72 72) u103 103),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1989,Z6078,Z1989,Z1989⟩,⟨(R u63 Z3031 63),(R Z6971 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4098,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1192 24),(R (R Z5080 u86 86) u103 103),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2278,Z6256,Z2278,Z2278⟩,⟨Z3198,Z7166,Z3198,Z3198⟩⟩,⟨⟨Z618,(R Z4308 u86 86),Z618,Z618⟩,⟨Z1464,(R Z5325 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2542 49),Z6548,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z7358,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),(R Z4733 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5746,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),Z6738,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3591,Z7694,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z175,Z3880,Z175,Z175⟩,⟨Z1069,(R Z4918 u120 120),Z1069,Z1069⟩,⟨Z2135,Z6132,Z2135,Z2135⟩,⟨Z3085,Z7006,Z3085,Z3085⟩⟩,⟨⟨(R Z480 u26 26),(R Z4176 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1259 u26 26),Z5143,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2348,(R Z6302 u92 92),Z2348,Z2348⟩,⟨Z3224,(R Z7201 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z671,Z4366,Z671,Z671⟩,⟨Z1500,(R (R Z5365 u86 86) u103 103),Z1500,Z1500⟩,⟨Z2594,Z6588,Z2594,Z2594⟩,⟨Z3432,Z7448,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4757 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1848 100),Z5891,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R Z6781 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,Z7744,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,Z7789,(R u65 Z28 65)⟩,⟨Z950,(R (R Z4794 u72 72) u86 86),Z950,Z950⟩,⟨Z1886,Z5996,Z1886,Z1886⟩,⟨(R u113 Z2946 113),Z6875,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,(R (R Z3986 u72 72) u86 86),Z247,Z247⟩,⟨(R u24 Z1091 24),(R Z4963 u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u42 Z2156 42),(R Z6189 u82 82),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3123 u92 92),Z7101,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4243 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1345,(R Z5207 u86 86),Z1345,Z1345⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6444,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7251 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,(R Z4538 u112 112),Z715,Z715⟩,⟨(R u90 Z1539 90),(R (R Z5415 u86 86) u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2671 u36 36),Z6668,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3503,Z7629,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,Z7846,(R u1 Z45 1)⟩,⟨(R u24 Z977 24),(R Z4836 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1960 102),(R Z6036 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u90 Z2995 90),(R Z6915 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4040 u72 72) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R Z5052 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2243 42),(R Z6222 u82 82),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3164 127),Z7131,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z591,(R (R Z4284 u86 86) u103 103),Z591,Z591⟩,⟨Z1404,Z5301,Z1404,Z1404⟩,⟨(R u113 Z2529 113),Z6496,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R Z7286 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4688,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1648,(R (R Z5647 u112 112) u120 120),Z1648,Z1648⟩,⟨(R u113 Z2727 113),Z6704,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,(R Z7677 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z4895 u72 72) u120 120),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2083,Z6088,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z6981 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4110 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1196 24),(R (R Z5085 u86 86) u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2303,Z6264,Z2303,Z2303⟩,⟨Z3202,(R Z7177 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z622 15),Z4322,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5344 u86 86) u103 103),Z1470,Z1470⟩,⟨(R u49 Z2547 49),Z6556,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,Z7369,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z760 15),(R Z4738 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5828 u103 103) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),(R Z6748 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3602,Z7719,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3884,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1074 u86 86),Z4924,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2140 42),Z6140,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3091,Z7029,Z3091,Z3091⟩⟩,⟨⟨Z496,(R Z4189 u86 86),Z496,Z496⟩,⟨(R u90 Z1265 90),(R Z5183 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u42 Z2354 42),Z6318,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3228,(R (R Z7229 u82 82) u92 92),Z3228,Z3228⟩⟩,⟨⟨Z690,Z4428,Z690,Z690⟩,⟨Z1508,(R (R Z5370 u86 86) u120 120),Z1508,Z1508⟩,⟨(R u49 Z2598 49),Z6608,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z7459,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4769 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1852 100),Z5956,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2860,(R Z6821 u92 92),Z2860,Z2860⟩,⟨Z3661,Z7755,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3686,Z7760,(R u1 Z7 1)⟩,⟨Z887,(R Z4779 u72 72),Z887,Z887⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5966,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u24 Z2877 24),(R Z6827 u92 92),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u1 Z200 1),Z3914,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1080 24),(R Z4939 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u42 Z2145 42),Z6160,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3099,(R Z7042 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z512,Z4202,Z512,Z512⟩,⟨(R u90 Z1320 90),(R Z5190 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2364,Z6344,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z7235 u82 82) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,(R Z4458 u120 120),Z696,Z696⟩,⟨Z1516,(R (R Z5395 u86 86) u103 103),Z1516,Z1516⟩,⟨(R u113 Z2624 113),Z6622,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7484,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,Z7807,(R u65 Z34 65)⟩,⟨Z965,(R Z4800 u72 72),Z965,Z965⟩,⟨(R u102 Z1905 102),Z6010,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),Z6899,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4000 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1096,(R Z5008 u112 112),Z1096,Z1096⟩,⟨Z2191,(R Z6198 u82 82),Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R Z7113 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4254 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1382,(R Z5244 u120 120),Z1382,Z1382⟩,⟨(R Z2479 u40 40),(R Z6460 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3264,(R Z7256 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z720,Z4548,Z720,Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5451 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2683 100),Z6680,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3521,(R Z7646 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z982 24),(R Z4854 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6054 u92 92),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u90 Z3009 90),(R Z6934 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4060 u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1185 24),(R Z5069 u112 112),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2252,(R Z6232 u82 82),Z2252,Z2252⟩,⟨Z3185,Z7151,Z3185,Z3185⟩⟩,⟨⟨Z606,(R (R Z4301 u86 86) u120 120),Z606,Z606⟩,⟨(R Z1415 u26 26),(R Z5311 u120 120),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2535 113),Z6524,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z7292 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5662,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2744 113),(R Z6719 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3578,(R Z7684 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z152,Z3869,Z152,Z152⟩,⟨Z1023,(R (R Z4900 u72 72) u112 112),Z1023,Z1023⟩,⟨(R u42 Z2090 42),(R Z6102 u82 82),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3061 127),Z6990,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1201 24),(R Z5124 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2317,Z6278,Z2317,Z2317⟩,⟨Z3214,(R (R Z7190 u82 82) u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),Z4352,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R Z5350 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2568 113),Z6566,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3373,Z7391,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4748 u72 72) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1788 u36 36),(R Z5859 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R Z6760 u82 82),Z2806,Z2806⟩,⟨Z3619,Z7726,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7764,(R u65 Z20 65)⟩,⟨Z922,(R Z4783 u72 72),Z922,Z922⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5980,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2920 49),Z6837,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3958 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1084,(R Z4946 u86 86),Z1084,Z1084⟩,⟨(R u42 Z2149 42),(R Z6170 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3109,(R Z7049 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z519 15),Z4212,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5197 u86 86),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u102 Z2394 102),Z6412,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3251 127),(R Z7239 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,(R Z4484 u103 103),Z704,Z704⟩,⟨(R u90 Z1527 90),(R (R Z5408 u86 86) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2647,Z6654,Z2647,Z2647⟩,⟨Z3491,(R Z7573 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,Z7834,(R u1 Z38 1)⟩,⟨Z970,(R (R Z4810 u72 72) u120 120),Z970,Z970⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6022,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2966,(R (R Z6905 u82 82) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4008 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1155,(R Z5043 u112 112),Z1155,Z1155⟩,⟨Z2214,(R Z6210 u82 82),Z2214,Z2214⟩,⟨Z3149,(R Z7117 u92 92),Z3149,Z3149⟩⟩,⟨⟨Z580,(R Z4264 u86 86),Z580,Z580⟩,⟨(R Z1392 u92 92),Z5262,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2512 49),(R Z6474 u92 92),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),(R Z7267 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4638 u103 103) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5507 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2693 100),Z6690,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3545,(R Z7650 u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,(R Z4858 u72 72),Z986,Z986⟩,⟨(R u102 Z1969 102),Z6066,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3023 63),Z6945,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4076,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1189 24),(R Z5075 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2261,(R Z6248 u92 92),Z2261,Z2261⟩,⟨Z3195,Z7162,Z3195,Z3195⟩⟩,⟨⟨(R Z615 u92 92),(R Z4305 u86 86),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1447,(R Z5322 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2539 113),Z6538,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3323,Z7348,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z751 79),(R Z4720 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5740 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R Z6731 u82 82),Z2755,Z2755⟩,⟨Z3585,Z7691,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3876,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1063,(R Z4905 u86 86),Z1063,Z1063⟩,⟨(R Z2131 u106 106),(R Z6122 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z6996,Z3071,Z3071⟩⟩,⟨⟨Z460,(R Z4160 u103 103),Z460,Z460⟩,⟨(R u24 Z1207 24),(R Z5134 u112 112),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2344,Z6290,Z2344,Z2344⟩,⟨Z3221,(R Z7197 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z658 79),(R Z4360 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R (R Z5360 u86 86) u120 120),Z1496,Z1496⟩,⟨(R u113 Z2573 113),Z6580,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R Z7433 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4752 u72 72) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5870 u112 112) u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2820 63),(R Z6767 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3635,Z7738,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,Z7782,(R u65 Z24 65)⟩,⟨Z941,(R (R Z4788 u72 72) u86 86),Z941,Z941⟩,⟨(R u100 Z1868 100),Z5990,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2932 49),Z6846,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3982 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1088 24),(R Z4950 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u42 Z2153 42),(R Z6184 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3120 u92 92),Z7072,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4240 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R Z5204 u86 86) u112 112),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6436,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7245 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,(R Z4502 u120 120),Z710,Z710⟩,⟨(R u90 Z1533 90),(R (R (R Z5412 u86 86) u112 112) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2668 u36 36),Z6662,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,Z7596,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,Z7839,(R u1 Z42 1)⟩,⟨Z974,(R Z4827 u72 72),Z974,Z974⟩,⟨(R u102 Z1956 102),Z6030,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u42 Z2979 42),(R Z6912 u82 82),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4034 u72 72) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1174,(R Z5048 u120 120),Z1174,Z1174⟩,⟨Z2240,(R Z6216 u82 82),Z2240,Z2240⟩,⟨(R u127 Z3154 127),Z7125,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z587,(R Z4271 u86 86),Z587,Z587⟩,⟨Z1401,(R (R Z5289 u103 103) u120 120),Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R Z6490 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R Z7283 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4680 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,Z5597,Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6698,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z7662 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R Z4890 u72 72) u112 112),Z990,Z990⟩,⟨(R Z1998 u40 40),Z6080,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3036 63),(R Z6972 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4100,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1193 24),(R Z5082 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u100 Z2288 100),Z6258,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3199,Z7171,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z619 15),(R Z4312 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1465,(R Z5326 u86 86),Z1465,Z1465⟩,⟨(R u49 Z2544 49),Z6550,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,Z7359,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z757 79),(R Z4734 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5747 u112 112) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2775,Z6743,Z2775,Z2775⟩,⟨Z3595,Z7695,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3881,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1070 u86 86),Z4920,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2137 42),Z6134,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3086,Z7007,Z3086,Z3086⟩⟩,⟨⟨Z486,(R Z4178 u120 120),Z486,Z486⟩,⟨(R Z1260 u26 26),(R Z5144 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 Z2349 42),Z6310,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3225,(R Z7222 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z676,Z4368,Z676,Z676⟩,⟨Z1502,(R Z5367 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2595 49),Z6590,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,Z7450,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4765 u72 72) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5915,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u127 Z2847 127),Z6791,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3645,Z7745,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,Z7793,(R u65 Z29 65)⟩,⟨Z951,(R (R (R Z4795 u72 72) u86 86) u112 112),Z951,Z951⟩,⟨Z1887,Z5998,Z1887,Z1887⟩,⟨(R u113 Z2947 113),Z6876,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,(R (R Z3987 u72 72) u86 86),Z249,Z249⟩,⟨(R u24 Z1092 24),Z4980,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u42 Z2157 42),(R Z6190 u82 82),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3124,(R Z7107 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R Z4244 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,Z5209,Z1364,Z1364⟩,⟨(R Z2475 u40 40),Z6448,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7252 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,(R Z4540 u112 112),Z716,Z716⟩,⟨Z1542,(R (R Z5416 u86 86) u120 120),Z1542,Z1542⟩,⟨(R Z2672 u36 36),Z6669,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3505,(R Z7638 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,Z7848,(R u65 Z62 65)⟩,⟨Z978,(R Z4837 u72 72),Z978,Z978⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6038,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u90 Z2998 90),(R Z6916 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4044 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R Z5053 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2245 42),(R Z6224 u82 82),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3165 127),Z7132,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z593,(R Z4292 u86 86),Z593,Z593⟩,⟨Z1411,(R Z5304 u120 120),Z1411,Z1411⟩,⟨(R u113 Z2530 113),Z6510,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),(R Z7287 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4692,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5650 u120 120),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2731 113),Z6706,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3560,(R Z7678 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4896 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u42 Z2084 42),Z6090,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3050 127),Z6982,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1197 24),(R Z5086 u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2304,Z6270,Z2304,Z2304⟩,⟨Z3203,(R Z7183 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z631 15),Z4324,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1471,(R Z5346 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2548 49),Z6558,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,Z7383,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z761 15),(R Z4739 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2779 u38 38),(R Z6749 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3613,Z7720,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3885,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1075,Z4926,Z1075,Z1075⟩,⟨(R u42 Z2141 42),Z6148,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3092,Z7034,Z3092,Z3092⟩⟩,⟨⟨(R u90 Z497 90),(R Z4190 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1267 90),(R Z5184 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u42 Z2355 42),Z6326,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3229,(R (R Z7230 u82 82) u92 92),Z3229,Z3229⟩⟩,⟨⟨Z691,(R Z4440 u103 103),Z691,Z691⟩,⟨Z1509,(R Z5371 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2607 49),Z6612,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,Z7474,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4771 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1853 100),Z5958,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u24 Z2863 24),(R Z6823 u92 92),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3665,Z7756,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29933 ok29933)
