import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s24772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 12953329817) (lf 1004393985495842824) (lf 12953329817) (lf 12953329817)) (node (lf 7852499027) (lf 1099005865245966440) (lf 7852499027) (lf 7852499027)) (lf 13724936103172250681444)) (node (node (lf 5033271307) (lf 131951596797976) (lf 5033271307) (lf 5033271307)) (node (lf 105564794618000) (lf 860285395295158292) (lf 105564794618000) (lf 105564794618000)) (node (lf 9224371956933029609626) (lf 7748461250260765179916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16846315739)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949035) (lf 1004413778987139114) (lf 67623924949035) (lf 67623924949035)) (node (lf 893029) (lf 8707809049979369701414) (lf 893029) (lf 893029)) (lf 17249018081)) (node (node (lf 6107144219) (lf 9150449853951027707962) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442438) (lf 909835982755938374) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980484331) (lf 8707908139066776682552) (lf 16980484331) (lf 16980484331)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 100067236438150) (lf 990896930509520904) (lf 100067236438150) (lf 100067236438150)) (node (lf 48934106587207) (lf 7969822176946659196936) (lf 48934106587207) (lf 48934106587207)) (lf 16577880279)) (node (node (lf 9887652990688889487364) (lf 94568469331996) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515699) (lf 972882532805312532) (lf 1515699) (lf 1515699)) (node (lf 123709890977949) (lf 8707836057283482812428) (lf 123709890977949) (lf 123709890977949)) (lf 16980599029)) (node (node (lf 1237015) (lf 136353267253326) (lf 1237015) (lf 1237015)) (node (lf 16980123835) (lf 1004418177570586674) (lf 16980123835) (lf 16980123835)) (node (lf 7986798631) (lf 8707746001783609655338) (lf 7986798631) (lf 7986798631)) (lf 3293449)) (node (node (lf 86322065875085) (lf 8855446067257749012544) (lf 86322065875085) (lf 86322065875085)) (node (lf 14832722117) (lf 1004418179181199434) (lf 14832722117) (lf 14832722117)) (node (lf 16175194343) (lf 8707908145663846449220) (lf 16175194343) (lf 16175194343)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 8264961079325340647440) (lf 4764803079) (lf 4764803079)) (node (lf 3020251149) (lf 1004393985764278284) (lf 3020251149) (lf 3020251149)) (node (lf 8120901719) (lf 6567707499954620760076) (lf 8120901719) (lf 8120901719)) (lf 113643749955258445950812216)) (node (node (lf 11745222791) (lf 8043744272225569259548) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 1004400584578973734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 7969822183543728963604) (lf 1827023) (lf 1827023)) (lf 1007711)) (node (node (lf 7896026202252887867526) (lf 102266124582956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532543) (lf 1004418177973239864) (lf 532543) (lf 532543)) (node (lf 1621361843598311524) (lf 7969822200036403380274) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3473693)) (node (node (lf 188431) (lf 136355548954736) (lf 188431) (lf 188431)) (node (lf 43435743043599) (lf 990907379560972370) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 8560280160873489334360) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3408215))) (node (node (node (lf 13745036271621) (lf 105563317338136) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 1004421473555382284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1117015867454570648) (lf 6789167508031340363788) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136904835801273)) (node (node (lf 1187981) (lf 136350985551916) (lf 1187981) (lf 1187981)) (node (lf 1405189058732695606) (lf 990883183862710310) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942187) (lf 8117540251321749930004) (lf 942187) (lf 942187)) (lf 1958079)) (node (node (lf 101715631349909) (lf 8265105209906579554348) (lf 101715631349909) (lf 101715631349909)) (node (lf 2105537) (lf 1004418178778546244) (lf 2105537) (lf 2105537)) (node (lf 15906726091) (lf 8707755016679445807160) (lf 15906726091) (lf 15906726091)) (lf 3326247)) (node (node (lf 8191210140627507527822) (lf 9298167939321234718810) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6107619411) (lf 1062968266563772504) (lf 6107619411) (lf 6107619411)) (lf 7986896979) (lf 3195235)))) (node (node (node (node (lf 1161938600137375748) (lf 3277173) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8265006124671490523280) (lf 882810539452432392) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7852417045) (lf 1099008066416705644) (lf 7852417045) (lf 7852417045)) (lf 16980582645)) (node (node (lf 10403029131) (lf 8043744270026546003992) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660560) (lf 882810540257738772) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725987057755) (lf 8707691942095406694412) (lf 68725987057755) (lf 68725987057755)) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824107) (lf 990896932791222314) (lf 12550824107) (lf 12550824107)) (node (lf 15906709733) (lf 9003074048749571244070) (lf 15906709733) (lf 15906709733)) (lf 3162371)) (node (node (lf 12550643867) (lf 119859653066816) (lf 12550643867) (lf 12550643867)) (node (lf 1486246156383641610) (lf 990900782491205702) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 139104396091565) (lf 9002920942854914785348) (lf 139104396091565) (lf 139104396091565)) (lf 3408193))) (node (node (node (lf 172037) (lf 3539327) (lf 172037) (lf 172037)) (node (lf 1035927981531652230) (lf 1044909887320743944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311441748119) (lf 7969876220142187741192) (lf 119311441748119) (lf 119311441748119)) (lf 16577650871)) (node (node (lf 10537279629) (lf 7084369465202851627036) (lf 10537279629) (lf 10537279629)) (node (lf 2007219) (lf 990873288258060308) (lf 2007219) (lf 2007219)) (node (lf 16980386013) (lf 8707908114877520871436) (lf 16980386013) (lf 16980386013)) (lf 17249050869)) (node (node (lf 3691175955) (lf 136354475212896) (lf 3691175955) (lf 3691175955)) (node (lf 12550774941) (lf 1044940128856637490) (lf 12550774941) (lf 12550774941)) (node (lf 15638257863) (lf 7969903260431649685546) (lf 15638257863) (lf 15638257863)) (lf 3293453)) (node (node (lf 88521223348365) (lf 123159127523406) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832722061) (lf 990902975072010314) (lf 14832722061) (lf 14832722061)) (node (lf 16040911055) (lf 9003074066341757288518) (lf 16040911055) (lf 16040911055)) (lf 3195211))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (node (lf 1417387) (lf 882810539720867852) (lf 1417387) (lf 1417387)) (node (lf 66526426882073) (lf 8559955859918876213260) (lf 66526426882073) (lf 66526426882073)) (lf 136905775456473)) (node (node (lf 1187857) (lf 8855446047466539712540) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 882796792805621798) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095537184) (lf 9002839851673342902292) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 2105591)) (node (node (lf 31337759285257) (lf 8265006130714777223212) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 990896933730746424) (lf 1581247) (lf 1581247)) (node (lf 1117024664621465828) (lf 9003001997752602951730) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473695)) (node (node (lf 1319055) (lf 9298122896727891165262) (lf 1319055) (lf 1319055)) (node (lf 16040714439) (lf 1044957723190165586) (lf 16040714439) (lf 16040714439)) (node (lf 1974511) (lf 9003056064037875679324) (lf 1974511) (lf 1974511)) (lf 3293529))) (node (node (node (lf 1188963496369373188) (lf 131951596797976) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745419407) (lf 1044940126306500620) (lf 11745419407) (lf 11745419407)) (node (lf 51133398212635) (lf 7748398199865981878284) (lf 51133398212635) (lf 51133398212635)) (lf 9187586568371679461560)) (node (node (lf 1204243) (lf 113261375242286) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 1062972118746890278) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 8707908119275567382548) (lf 1990885) (lf 1990885)) (lf 8658067553)) (node (node (lf 119309428007061) (lf 9298140892434703007788) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630279) (lf 990899682979577924) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 8707773031077955321912) (lf 15772246187) (lf 15772246187)) (lf 3440943)) (node (node (lf 6509830173) (lf 105014501302310) (lf 6509830173) (lf 6509830173)) (node (lf 12470512453668972421138) (lf 1044956072647655516) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16577896691) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 19596607492) (lf 1004411577682149384) (lf 19596607492) (lf 19596607492)) (node (lf 7852466245) (lf 7231754255613330292744) (lf 7852466245) (lf 7852466245)) (lf 8121147447)) (node (node (lf 11476885643) (lf 9150593950447406153752) (lf 11476885643) (lf 11476885643)) (node (lf 1378133375436873746) (lf 891794096455729172) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 68725718605853) (lf 8707745985290935238668) (lf 68725718605853) (lf 68725718605853)) (lf 70926889558125)) (node (node (lf 86321931657363) (lf 1687630) (lf 86321931657363) (lf 86321931657363)) (node (lf 16845856939) (lf 1062972119015325738) (lf 16845856939) (lf 16845856939)) (node (lf 15906676933) (lf 7453313361573549899818) (lf 15906676933) (lf 15906676933)) (lf 3227907)) (node (node (lf 14698373275) (lf 138551351017536) (lf 14698373275) (lf 14698373275)) (node (lf 15772377291) (lf 1044943972181205062) (lf 15772377291) (lf 15772377291)) (node (lf 9298240007368016167084) (lf 8707809066472044118084) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 1179664) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783114616842) (lf 1062972116733624328) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 135804116066455) (lf 8117513223126915891208) (lf 135804116066455) (lf 135804116066455)) (lf 66528440295513)) (node (node (lf 3154255887) (lf 113260167282716) (lf 3154255887) (lf 3154255887)) (node (lf 16443187349) (lf 1044957719029415956) (lf 16443187349) (lf 16443187349)) (node (lf 1826911) (lf 6789167512429386874900) (lf 1826911) (lf 1826911)) (lf 16980549869)) (node (node (lf 10268893319) (lf 6862972516317008347180) (lf 10268893319) (lf 10268893319)) (node (lf 12953428125) (lf 1099000916571226162) (lf 12953428125) (lf 12953428125)) (node (lf 16577781959) (lf 8117540263416377835562) (lf 16577781959) (lf 16577781959)) (lf 3490065)) (node (node (lf 121506572181645) (lf 123159664394326) (lf 121506572181645) (lf 121506572181645)) (node (lf 1941725) (lf 1062960575552520266) (lf 1941725) (lf 1941725)) (node (lf 1974385) (lf 9003074068540780544074) (lf 1974385) (lf 1974385)) (lf 3342667))) (node (node (node (lf 11208351879) (lf 8265105194513416765456) (lf 11208351879) (lf 11208351879)) (node (lf 15906218155) (lf 891789698409218060) (lf 15906218155) (lf 15906218155)) (node (lf 66526963769369) (lf 6789149493632830849036) (lf 66526963769369) (lf 66526963769369)) (lf 141303956283609)) (node (node (lf 79724190736521) (lf 102266124582956) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 909832139229970470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821465) (lf 8117450179329202356244) (lf 17248821465) (lf 17248821465)) (lf 2056439)) (node (node (lf 48932092846089) (lf 117659287601196) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 891820491177246788) (lf 1581121) (lf 1581121)) (node (lf 136355549880548) (lf 7453367412465659838520) (lf 136355549880548) (lf 136355549880548)) (lf 3195173)) (node (node (lf 1269903) (lf 8855419057754612645974) (lf 1269903) (lf 1269903)) (node (lf 1843407) (lf 1098993770618060882) (lf 1843407) (lf 1843407)) (lf 1974509) (lf 3375457))) (node (node (node (lf 684626317392527492) (lf 7895981166252251250712) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468561) (lf 1062926485121916940) (lf 11745468561) (lf 11745468561)) (node (lf 121510733439131) (lf 9002776796880513089548) (lf 121510733439131) (lf 121510733439131)) (lf 8389615731)) (node (node (lf 3422773267) (lf 113261912113206) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297241) (lf 860285396771553322) (lf 136901614297241) (lf 136901614297241)) (node (lf 133056612319460) (lf 8707664934791293583398) (lf 133056612319460) (lf 133056612319460)) (lf 8658034753)) (node (node (lf 6789122479188201341064) (lf 9150449847353957941294) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1468229559387742214) (lf 1044942872669577284) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 62129722712109) (lf 9002956965054864048184) (lf 62129722712109) (lf 62129722712109)) (lf 3195187)) (node (node (lf 4362346513) (lf 860264503768612872) (lf 4362346513) (lf 4362346513)) (node (lf 133055269986450) (lf 1062970465587028060) (lf 133055269986450) (lf 133055269986450)) (lf 16577880275) (lf 3342697)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 56628540137479) (lf 945830694914506760) (lf 56628540137479) (lf 56628540137479)) (node (lf 6241689621) (lf 7453250292487068925960) (lf 6241689621) (lf 6241689621)) (lf 16712130803)) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 1004413777510744084) (lf 12550856883) (lf 12550856883)) (node (lf 8389369885) (lf 8560235083095773691916) (lf 8389369885) (lf 8389369885)) (lf 14020102025499227619420)) (node (node (lf 10537345173) (lf 1966192) (lf 10537345173) (lf 10537345173)) (node (lf 138001260044443) (lf 882803389875388466) (lf 138001260044443) (lf 138001260044443)) (node (lf 7986815079) (lf 9002839863767970807850) (lf 7986815079) (lf 7986815079)) (lf 3293443)) (node (node (lf 51129237020685) (lf 8265105220901695832128) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663173) (lf 1098987168514957382) (lf 1663173) (lf 1663173)) (node (lf 7449960495) (lf 8707836088069808390212) (lf 7449960495) (lf 7449960495)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 7084324422609508073488) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 860268902083624972) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9076798002144061472918) (lf 8707854069482969071624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 66528306077753)) (node (node (lf 9731956875) (lf 136349911810076) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 1098983322371915796) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 9002812830075578630164) (lf 778319) (lf 778319)) (lf 1056879)) (node (node (lf 14429642899) (lf 100067101294636) (lf 14429642899) (lf 14429642899)) (node (lf 2072733) (lf 1004410481391730744) (lf 2072733) (lf 2072733)) (node (lf 1908841) (lf 9003001993354556440618) (lf 1908841) (lf 1908841)) (lf 3424537)) (node (node (lf 778273) (lf 138553095848026) (lf 778273) (lf 778273)) (node (lf 14832672909) (lf 1098989367538212938) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242088) (lf 8560280157574954451026) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 9150593946049359642640) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 945860934504169484) (lf 1433647) (lf 1433647)) (node (lf 136904298930329) (lf 7969741114352389636108) (lf 136904298930329) (lf 136904298930329)) (lf 136905641107641)) (node (node (lf 88520417976457) (lf 117659287601196) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023607) (lf 1004418176765280294) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 9002920916466635718676) (lf 876645) (lf 876645)) (lf 2023663)) (node (node (lf 101715094462601) (lf 136350985551916) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441222253865320480) (lf 909834883244310596) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8255266891) (lf 8560172056890246201400) (lf 8255266891) (lf 8255266891)) (lf 3326245)) (node (node (lf 1564823) (lf 9150593984532266614870) (lf 1564823) (lf 1564823)) (node (lf 1843345) (lf 1004423677678944344) (lf 1843345) (lf 1843345)) (lf 1990771) (lf 3490145))) (node (node (node (lf 83572548509830) (lf 8265006119719660945432) (lf 83572548509830) (lf 83572548509830)) (node (lf 16174669969) (lf 860278798225293332) (lf 16174669969) (lf 16174669969)) (node (lf 138003407790235) (lf 7969795157547918180364) (lf 138003407790235) (lf 138003407790235)) (lf 16980599027)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184537) (lf 1004411579963850794) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047258181) (lf 8117396146029278461990) (lf 7047258181) (lf 7047258181)) (lf 17249050873)) (node (node (lf 7969822190145161576584) (lf 9150422830154240180278) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 126458200178887) (lf 1062972120760156228) (lf 126458200178887) (lf 126458200178887)) (node (lf 110016824881924623630630956) (lf 9002983986652628320312) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3522871)) (node (node (lf 10805813393) (lf 666607518017028104) (lf 10805813393) (lf 10805813393)) (node (lf 5973368901) (lf 1099000919389798492) (lf 5973368901) (lf 5973368901)) (lf 16309182643) (lf 3342701))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 15100813465) (lf 860280996443275272) (lf 15100813465) (lf 15100813465)) (node (lf 6241804309) (lf 1099005867393450088) (lf 6241804309) (lf 6241804309)) (lf 139104933028083)) (node (node (lf 5033385995) (lf 136349643374616) (lf 5033385995) (lf 5033385995)) (node (lf 131954281660588) (lf 1004400583371014164) (lf 131954281660588) (lf 131954281660588)) (node (lf 9224371956382669815962) (lf 7969822179145682452492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16846315707)) (node (node (lf 12013756563) (lf 1572928) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949019) (lf 1004418177033715754) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852564549) (lf 8117540261217354580006) (lf 7852564549) (lf 7852564549)) (lf 17249018049)) (node (node (lf 6107389979) (lf 123157785346106) (lf 6107389979) (lf 6107389979)) (node (lf 58829174300683) (lf 1004413780866187334) (lf 58829174300683) (lf 58829174300683)) (node (lf 15906726061) (lf 9003074058645175894072) (lf 15906726061) (lf 15906726061)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 126456052433063) (lf 990866691188293640) (lf 126456052433063) (lf 126456052433063)) (node (lf 103367511432038939215151126) (lf 8117396129536604045320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577880247)) (node (node (lf 9887652997285959254020) (lf 8264916049926136627228) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416606357) (lf 972858889748545556) (lf 12416606357) (lf 12416606357)) (node (lf 16980353243) (lf 9002983962463372509196) (lf 16980353243) (lf 16980353243)) (lf 16980599021)) (node (node (lf 1677910035) (lf 123159664394326) (lf 1677910035) (lf 1677910035)) (node (lf 1532077) (lf 972882534818578482) (lf 1532077) (lf 1532077)) (node (lf 6912794663) (lf 7453376411968333201450) (lf 6912794663) (lf 6912794663)) (lf 3326217)) (node (node (lf 10537361557) (lf 9298167925027583557696) (lf 10537361557) (lf 10537361557)) (node (lf 15906463941) (lf 972888583004946506) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 9003056050843736145988) (lf 16175194319) (lf 16175194319)) (lf 3227975))) (node (node (node (lf 2617368583) (lf 105562780467216) (lf 2617368583) (lf 2617368583)) (node (lf 7315234859) (lf 860280996711710732) (lf 7315234859) (lf 7315234859)) (node (lf 5973401625) (lf 6789068428839538032652) (lf 5973401625) (lf 5973401625)) (lf 136905775554793)) (node (node (lf 13892706439) (lf 8265105201110486532124) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 860288695038050342) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 8117396136133673811988) (lf 1843297) (lf 1843297)) (lf 909407)) (node (node (lf 1253401) (lf 105564659515436) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 972882535221231672) (lf 516155) (lf 516155)) (node (lf 1621361844068098150) (lf 9002893911361545863218) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3490077)) (node (node (lf 86441664369572614215221262) (lf 138555109113976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 990907373118521426) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 9003002018643323879512) (lf 132507192107241) (lf 132507192107241)) (lf 3424599))) (node (node (node (lf 9739988966106397196292) (lf 1245208) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 990896930777956364) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007576) (lf 7231889365801174908940) (lf 136354476007576) (lf 136354476007576)) (lf 9445854497302812360920)) (node (node (lf 10805715081) (lf 138550008840236) (lf 10805715081) (lf 10805715081)) (node (lf 1405189058262908952) (lf 1004423674323501094) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1594336947366314084) (lf 8707836061681529323540) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 9445859000902036996286)) (node (node (lf 119307817394325) (lf 9150548925446248644652) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613893) (lf 972885284470063172) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 7969903268128231079992) (lf 15906726059) (lf 15906726059)) (lf 3162411)) (node (node (lf 2214830105) (lf 9298240000213807661152) (lf 2214830105) (lf 2214830105)) (node (lf 7718264915) (lf 1062972122102333528) (lf 7718264915) (lf 7718264915)) (lf 7986896947) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3342709) (lf 1106053) (lf 1106053)) (node (lf 19596148740) (lf 882780300131205128) (lf 19596148740) (lf 19596148740)) (node (lf 6241853509) (lf 5460866824533992112136) (lf 6241853509) (lf 6241853509)) (lf 16712114405)) (node (node (lf 11476770955) (lf 8265105198911463276568) (lf 11476770955) (lf 11476770955)) (node (lf 131954281644176) (lf 882786897200971796) (lf 131954281644176) (lf 131954281644176)) (node (lf 53332555816989) (lf 9002839847275296391180) (lf 53332555816989) (lf 53332555816989)) (lf 9298289549712696230074)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (node (lf 12550824091) (lf 1004423674591936554) (lf 12550824091) (lf 12550824091)) (node (lf 16443580645) (lf 7453286339975785627690) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 14698127515) (lf 123158187999296) (lf 14698127515) (lf 14698127515)) (node (lf 1486246157188947978) (lf 990900776048754758) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175177901) (lf 7969939303522319876164) (lf 16175177901) (lf 16175177901)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 8264843985735028801552) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1044957718224109576) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 8117450172732132589576) (lf 119311441649815) (lf 119311441649815)) (lf 9150697582724241866934)) (node (node (lf 11611021453) (lf 9150404801462079504412) (lf 11611021453) (lf 11611021453)) (node (lf 16443138197) (lf 1004423673115541524) (lf 16443138197) (lf 16443138197)) (node (lf 15101304989) (lf 9003056020057410568204) (lf 15101304989) (lf 15101304989)) (lf 17249050861)) (node (node (lf 5838659603) (lf 138553498501216) (lf 5838659603) (lf 5838659603)) (node (lf 1581229) (lf 1062954527366152242) (lf 1581229) (lf 1581229)) (node (lf 15638257831) (lf 8560199070791429079082) (lf 15638257831) (lf 15638257831)) (lf 3326221)) (node (node (lf 10805813397) (lf 136353267253326) (lf 10805813397) (lf 10805813397)) (node (lf 1810629) (lf 1004423676739420234) (lf 1810629) (lf 1810629)) (node (lf 16040911023) (lf 8117540281008563880010) (lf 16040911023) (lf 16040911023)) (lf 3244363))) (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (node (lf 11611234445) (lf 882782499154460684) (lf 11611234445) (lf 11611234445)) (node (lf 8120967257) (lf 8707529812508821061644) (lf 8120967257) (lf 8120967257)) (lf 136905775456441)) (node (node (lf 9346855575561) (lf 9298167905236374257692) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 1004410480183771174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 7453367392674450538516) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105583)) (node (node (lf 48929945329673) (lf 8855301941074556616748) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564859) (lf 1044957721445335096) (lf 1564859) (lf 1564859)) (node (lf 131957033582820) (lf 8707908135768241799218) (lf 131957033582820) (lf 131957033582820)) (lf 3490079)) (node (node (lf 1564833) (lf 8265123242996786741326) (lf 1564833) (lf 1564833)) (node (lf 13893165199) (lf 1062964973599031378) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 9003074078436385194076) (lf 16175177961) (lf 16175177961)) (lf 3391835))) (node (node (node (lf 1188963496839159814) (lf 136349643374616) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 16040452263) (lf 1044912086343999500) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961242) (lf 7969759128750899150860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445854497302006923448)) (node (node (lf 3422724115) (lf 102266795671606) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 1098983323579875366) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 9003074038853966594068) (lf 1925351) (lf 1925351)) (lf 8658067521)) (node (node (lf 119307817394313) (lf 8855446056262632734764) (lf 119307817394313) (lf 119307817394313)) (node (lf 1468229559387799623) (lf 990899676537126980) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9224444023324234301610) (lf 9002920936257845018680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457327)) (node (node (lf 2214797329) (lf 107764958093380) (lf 2214797329) (lf 2214797329)) (node (lf 120410953375891) (lf 1044956066809110620) (lf 120410953375891) (lf 120410953375891)) (lf 16846332147) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 160535408902148) (lf 909832137216704520) (lf 160535408902148) (lf 160535408902148)) (node (lf 5973254165) (lf 7969624018563054534664) (lf 5973254165) (lf 5973254165)) (lf 7986896983)) (node (node (lf 13624369291) (lf 94568469331996) (lf 13624369291) (lf 13624369291)) (node (lf 1378164162030911539) (lf 1004411578487455764) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 8389402717) (lf 8707754992490189996044) (lf 8389402717) (lf 8389402717)) (lf 68727329366109)) (node (node (lf 10268876947) (lf 1753174) (lf 10268876947) (lf 10268876947)) (node (lf 16845856923) (lf 1098983323848310826) (lf 16845856923) (lf 16845856923)) (node (lf 16443547845) (lf 7969822195638356869162) (lf 16443547845) (lf 16443547845)) (lf 3252619)) (node (node (lf 8043618171440365453450) (lf 7896134310629814681664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698504331) (lf 1044957722384859206) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 9002956971651933814852) (lf 1957999) (lf 1957999)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 136349106503696) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380184383498) (lf 1098983321566609416) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 9076798002144061571270) (lf 9002956938666584981512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 70926621122665)) (node (node (lf 5301739535) (lf 119857237147676) (lf 5301739535) (lf 5301739535)) (node (lf 2007189) (lf 1062954525352886292) (lf 2007189) (lf 2007189)) (node (lf 794719) (lf 7453250299084138692628) (lf 794719) (lf 794719)) (lf 16980549853)) (node (node (lf 12282175639) (lf 7084333445201925619756) (lf 12282175639) (lf 12282175639)) (node (lf 16980123805) (lf 882806686598291512) (lf 16980123805) (lf 16980123805)) (node (lf 16577781927) (lf 8707836073776157229098) (lf 16577781927) (lf 16577781927)) (lf 3522833)) (node (node (lf 14832345237) (lf 136353804124246) (lf 14832345237) (lf 14832345237)) (node (lf 1810573) (lf 1062960569982378058) (lf 1810573) (lf 1810573)) (node (lf 62129856946281) (lf 8117540285406610391122) (lf 62129856946281) (lf 62129856946281)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 9150548910053085855760) (lf 13355835527) (lf 13355835527)) (node (lf 1417357) (lf 1004411577950584844) (lf 1417357) (lf 1417357)) (node (lf 12691900407449987498008) (lf 7231871351402665394188) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 141303956283577)) (node (node (lf 9731956877) (lf 105564659515436) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 909818390569893926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272225) (lf 8707745989688981749780) (lf 15101272225) (lf 15101272225)) (lf 2056431)) (node (node (lf 84628054252200188107210772) (lf 119858310889516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1441187619047669792) (lf 891820484734795844) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925227) (lf 7748515317645549535288) (lf 1925227) (lf 1925227)) (lf 3227941)) (node (node (lf 1564827) (lf 9150566962934502342742) (lf 1564827) (lf 1564827)) (node (lf 1974479) (lf 1099000918718709842) (lf 1974479) (lf 1974479)) (lf 17248952553) (lf 3408225))) (node (node (node (lf 684626317392527492) (lf 8264916047727113371672) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16174669997) (lf 1098983321835044876) (lf 16174669997) (lf 16174669997)) (node (lf 138003407855819) (lf 7231925394598193938444) (lf 138003407855819) (lf 138003407855819)) (lf 8389615707)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (node (lf 12953526425) (lf 882810541734133802) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 7231952430489609371686) (lf 1876069) (lf 1876069)) (lf 8657969249)) (node (node (lf 7969714099905612644488) (lf 123156980039726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12027736550504854511622) (lf 1044957722250641476) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 68727060930661) (lf 8117540271112959230008) (lf 68727060930661) (lf 68727060930661)) (lf 3277107)) (node (node (lf 6509830161) (lf 630578720997998600) (lf 6509830161) (lf 6509830161)) (node (lf 133055538421906) (lf 1062972122370768988) (lf 133055538421906) (lf 133055538421906)) (lf 16577880243) (lf 3178861)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 1324114369164197927) (lf 1004418174752014344) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7852498965) (lf 8707628889501600137224) (lf 7852498965) (lf 7852498965)) (lf 16712130791)) (node (node (lf 24740957921293) (lf 136349911810076) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 945860935041040404) (lf 12282388627) (lf 12282388627)) (node (lf 12839492374438441861148) (lf 9002956940865608237068) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 14020102025499227553884)) (node (node (lf 10268876933) (lf 2031736) (lf 10268876933) (lf 10268876933)) (node (lf 1581243) (lf 1004410480989077554) (lf 1581243) (lf 1581243)) (node (lf 7047274567) (lf 7453367404769078444074) (lf 7047274567) (lf 7047274567)) (lf 3318163)) (node (node (lf 10478164982626875818004) (lf 8855401031261475225664) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1810635) (lf 1099000917913403462) (lf 1810635) (lf 1810635)) (node (lf 7449927727) (lf 9002983993249698086980) (lf 7449927727) (lf 7449927727)) (lf 3293509))) (node (node (node (lf 882786900221427845) (lf 94567664025616) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053944578930204810) (lf 666609717040283660) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 9076798001593970114710) (lf 9003001974662858768392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528305946681)) (node (node (lf 11745239183) (lf 138548935098396) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508531) (lf 1099000914557960212) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843423) (lf 7231952420594004721684) (lf 1843423) (lf 1843423)) (lf 1056863)) (node (node (lf 12282159239) (lf 8264961094718503436332) (lf 12282159239) (lf 12282159239)) (node (lf 16979959965) (lf 1004411580903374904) (lf 16979959965) (lf 16979959965)) (node (lf 13282196226605860044900) (lf 8707908131370195288106) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490073)) (node (node (lf 221207) (lf 131956428636256) (lf 221207) (lf 221207)) (node (lf 15906414733) (lf 1099000918181838922) (lf 15906414733) (lf 15906414733)) (node (lf 1657386792662171752) (lf 9003002015344788996178) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 7084252369413516525592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 945832893937762316) (lf 25841409253391) (lf 25841409253391)) (node (lf 136354476007638) (lf 8560036924712169029644) (lf 136354476007638) (lf 136354476007638)) (lf 141303956185305)) (node (node (lf 9731940489) (lf 119858310889516) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136281) (lf 972882534013272102) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 7969939277134040809492) (lf 942181) (lf 942181)) (lf 2023647)) (node (node (lf 119307280507017) (lf 138550008840236) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581241) (lf 1004413780731969604) (lf 1581241) (lf 1581241)) (node (lf 7181262891) (lf 8707746009480191049784) (lf 7181262891) (lf 7181262891)) (lf 3162407)) (node (node (lf 1826967) (lf 9298167937122211463254) (lf 1826967) (lf 1826967)) (node (lf 1974417) (lf 1044953873624399960) (lf 1974417) (lf 1974417)) (lf 7986913395) (lf 3514795))) (node (node (node (lf 83572548509828) (lf 113259898847256) (lf 83572548509828) (lf 83572548509828)) (node (lf 12953428113) (lf 1004393986301149204) (lf 12953428113) (lf 12953428113)) (node (lf 9224371956933029675210) (lf 8560090967907697573900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980599019)) (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 909820588183773226) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 860261) (lf 7969876236634862157862) (lf 860261) (lf 860261)) (lf 17249050865)) (node (node (lf 7969822190145161560200) (lf 9150449851752004452406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117661570228358) (lf 1098986074036666436) (lf 117661570228358) (lf 117661570228358)) (node (lf 13429734148749317144620) (lf 8560280143281303289912) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277113)) (node (node (lf 12953329821) (lf 1004384089891045384) (lf 12953329821) (lf 12953329821)) (node (lf 7852466259) (lf 1062977068226936936) (lf 7852466259) (lf 7852466259)) (lf 2007157) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3506545) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 860285394489851912) (lf 15100813457) (lf 15100813457)) (node (lf 7852417093) (lf 1099008064269221996) (lf 7852417093) (lf 7852417093)) (lf 16712114419)) (node (node (lf 5033517067) (lf 138548666662936) (lf 5033517067) (lf 5033517067)) (node (lf 131953073684624) (lf 860288693830090772) (lf 131953073684624) (lf 131953073684624)) (node (lf 1810525) (lf 8117396131735627300876) (lf 1810525) (lf 1810525)) (lf 16846250203)) (node (node (lf 14161240211) (lf 113262583201856) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 972882534281707562) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 958565) (lf 8707836071577133973542) (lf 958565) (lf 958565)) (lf 17248821441)) (node (node (lf 10537361555) (lf 8265105217603160948794) (lf 10537361555) (lf 10537361555)) (node (lf 1486246157188972619) (lf 1004418178912763974) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104396091621) (lf 8117459212916736180292) (lf 139104396091621) (lf 139104396091621)) (lf 3350935))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 126455515504774) (lf 1004423672310235144) (lf 126455515504774) (lf 126455515504774)) (node (lf 119311441748167) (lf 8707691939896383438856) (lf 119311441748167) (lf 119311441748167)) (lf 16577781975)) (node (node (lf 9731940491) (lf 9297933718055750565916) (lf 9731940491) (lf 9731940491)) (node (lf 16443187379) (lf 1004421474092253204) (lf 16443187379) (lf 16443187379)) (node (lf 14832853149) (lf 8707854071681992327180) (lf 14832853149) (lf 14832853149)) (lf 16980599005)) (node (node (lf 3691192343) (lf 123159932829786) (lf 3691192343) (lf 3691192343)) (node (lf 1532061) (lf 990896933328093234) (lf 1532061) (lf 1532061)) (node (lf 16040927463) (lf 8707755008982864412714) (lf 16040927463) (lf 16040927463)) (lf 3178765)) (node (node (lf 10537361549) (lf 117661569302606) (lf 10537361549) (lf 10537361549)) (node (lf 13624713357) (lf 972888576562495562) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 9003074065242245660740) (lf 16175194287) (lf 16175194287)) (lf 3342663))) (node (node (node (lf 2617434119) (lf 8265006115321614434320) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964941) (lf 860285394758287372) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769431) (lf 7231790286609372577804) (lf 66526963769431) (lf 66526963769431)) (lf 136905775554777)) (node (node (lf 13892968591) (lf 8265123215508996046876) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 1004403883113906214) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695256) (lf 8560117993903508357140) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 115457138689183988937637950)) (node (node (lf 13745439023113) (lf 7600923344060025405484) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 1004421476508172344) (lf 516151) (lf 516151)) (node (lf 1621361844068098148) (lf 9002920932959310135346) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3522845)) (node (node (lf 1319067) (lf 8043744299713359953998) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339913230) (lf 1004423677276291154) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 8707908156658962727000) (lf 16175194345) (lf 16175194345)) (lf 3473751))) (node (node (node (lf 9739988966106397196292) (lf 113259898847256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452175) (lf 990868890211549196) (lf 11745452175) (lf 11745452175)) (node (lf 1794139) (lf 7305676342096147333132) (lf 1794139) (lf 1794139)) (lf 9445854497302812360888)) (node (node (lf 1187977) (lf 105564793733166) (lf 1187977) (lf 1187977)) (node (lf 1405189058732695576) (lf 1044940128051331110) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1892581) (lf 9002983966861419020308) (lf 1892581) (lf 1892581)) (lf 8658067577)) (node (node (lf 101715094446217) (lf 8265123224305089069100) (lf 101715094446217) (lf 101715094446217)) (node (lf 178127595151364) (lf 972885278027612228) (lf 178127595151364) (lf 178127595151364)) (node (lf 16040943787) (lf 8117477220718175928376) (lf 16040943787) (lf 16040943787)) (lf 3359023)) (node (node (lf 2214830097) (lf 9298276037806919712880) (lf 2214830097) (lf 2214830097)) (node (lf 63227757748243) (lf 1098997069152944216) (lf 63227757748243) (lf 63227757748243)) (lf 8255332403) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 19596607532) (lf 1004410478170505224) (lf 19596607532) (lf 19596607532)) (node (lf 7852499033) (lf 6272523563778688778248) (lf 7852499033) (lf 7852499033)) (lf 1135043461982863588)) (node (node (lf 13624254603) (lf 9150548914451132366872) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1004410478975811604) (lf 1466419) (lf 1466419)) (node (lf 8389369947) (lf 7969876222341210996748) (lf 8389369947) (lf 8389369947)) (lf 2072701)) (node (node (lf 1946361877) (lf 136352327729216) (lf 1946361877) (lf 1946361877)) (node (lf 16845856947) (lf 1044940128319766570) (lf 16845856947) (lf 16845856947)) (node (lf 15638241477) (lf 9002812842170206535722) (lf 15638241477) (lf 15638241477)) (lf 3195139)) (node (node (lf 14698111123) (lf 131954281152576) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694858) (lf 1004423676470984774) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16980484325) (lf 8117513256112264724548) (lf 16980484325) (lf 16980484325)) (lf 3473729))) (node (node (node (lf 565253) (lf 8855139796094808195088) (lf 565253) (lf 565253)) (node (lf 32438747504683) (lf 1062954524547579912) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804116164807) (lf 9002893888271801679880) (lf 135804116164807) (lf 135804116164807)) (lf 2039929)) (node (node (lf 10537246853) (lf 105563585773596) (lf 10537246853) (lf 10537246853)) (node (lf 1515669) (lf 1044940126843371540) (lf 1515669) (lf 1515669)) (node (lf 16980353181) (lf 9003074034455920082956) (lf 16980353181) (lf 16980353181)) (lf 17249050845)) (node (node (lf 5838921751) (lf 136355548954736) (lf 5838921751) (lf 5838921751)) (node (lf 1581213) (lf 1062972119552196658) (lf 1581213) (lf 1581213)) (node (lf 16040911047) (lf 8707773023381373927466) (lf 16040911047) (lf 16040911047)) (lf 3375377)) (node (node (lf 10805813389) (lf 138552290541646) (lf 10805813389) (lf 10805813389)) (node (lf 1941701) (lf 1044946177043005514) (lf 1941701) (lf 1941701)) (node (lf 16040714415) (lf 8707836091368343273546) (lf 16040714415) (lf 16040714415)) (lf 3260747))) (node (node (node (lf 11208302727) (lf 7896134284241535614992) (lf 11208302727) (lf 11208302727)) (node (lf 15906218155) (lf 1004410478438940684) (lf 15906218155) (lf 15906218155)) (node (lf 6510288921) (lf 9002677717688710758412) (lf 6510288921) (lf 6510288921)) (lf 136905775325369)) (node (node (lf 1224996691971784716) (lf 95669054717996) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 891817740720455718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450662432) (lf 7748515297854340235284) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2105567)) (node (node (lf 48932092846101) (lf 9150449846254446313516) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564855) (lf 1062972119954849848) (lf 1564855) (lf 1564855)) (node (lf 136355080093924) (lf 9003074055346641010738) (lf 136355080093924) (lf 136355080093924)) (lf 3522847)) (node (node (lf 1826977) (lf 9298167932724164952142) (lf 1826977) (lf 1826977)) (node (lf 16040714383) (lf 1062964968028889170) (lf 16040714383) (lf 16040714383)) (node (lf 16175177961) (lf 9003074085033454960744) (lf 16175177961) (lf 16175177961)) (lf 3277149))) (node (node (node (lf 1188963496839159812) (lf 138548666662936) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 8781505959233624260750) (lf 1044957718492545036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439179) (lf 8117333081340843999244) (lf 121510733439179) (lf 121510733439179)) (lf 9445854496202495295672)) (node (node (lf 5570207763) (lf 105565330604086) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719513) (lf 1098969576328912934) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990887) (lf 7453250308979743342630) (lf 1990887) (lf 1990887)) (lf 8658034801)) (node (node (lf 119309428072601) (lf 9150593961442522431532) (lf 119309428072601) (lf 119309428072601)) (node (lf 1468220762757849094) (lf 1004423676336767044) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1941613) (lf 7969939296925250109496) (lf 1941613) (lf 1941613)) (lf 3506479)) (node (node (lf 4362346521) (lf 118760074371160) (lf 4362346521) (lf 4362346521)) (node (lf 133055538446547) (lf 1044957723861254236) (lf 133055538446547) (lf 133055538446547)) (lf 16443662547) (lf 3260777)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 909801897895477256) (lf 1368103) (lf 1368103)) (node (lf 7852466197) (lf 8707493781512778776584) (lf 7852466197) (lf 7852466197)) (lf 7986798647)) (node (node (lf 13624500363) (lf 105563585773596) (lf 13624500363) (lf 13624500363)) (node (lf 1378164161762451474) (lf 909832138022010900) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 6510321693) (lf 8117477196528920117260) (lf 6510321693) (lf 6510321693)) (lf 114852675792889672658419804)) (node (node (lf 10537312403) (lf 1785946) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 1098971775352168490) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099008067021611204) (lf 8117396148228301717546) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3260675)) (node (node (lf 1286173) (lf 8265069192104676802624) (lf 1286173) (lf 1286173)) (node (lf 129207314800843) (lf 1062958370959122502) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 8117540277710028996676) (lf 7584211023) (lf 7584211023)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 138548129792016) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654346) (lf 1098953083654496264) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8191327264458147414166) (lf 8117540244724680163336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 70926621122617)) (node (node (lf 3154239495) (lf 123155772080156) (lf 3154239495) (lf 3154239495)) (node (lf 134152768077972) (lf 1062930883168428052) (lf 134152768077972) (lf 134152768077972)) (node (lf 778331) (lf 7969759133148945661972) (lf 778331) (lf 778331)) (lf 16980484317)) (node (node (lf 14429659287) (lf 6863008545114027376684) (lf 14429659287) (lf 14429659287)) (node (lf 1417373) (lf 882810542673657912) (lf 1417373) (lf 1417373)) (node (lf 15503777959) (lf 9002983978956046925866) (lf 15503777959) (lf 15503777959)) (lf 3277077)) (node (node (lf 14832345229) (lf 123159932829786) (lf 14832345229) (lf 14832345229)) (node (lf 1941645) (lf 1062972121162809418) (lf 1941645) (lf 1941645)) (node (lf 70926084186217) (lf 8707836095766389784658) (lf 70926084186217) (lf 70926084186217)) (lf 3408207))) (node (node (node (lf 11208417415) (lf 8265123208911926280208) (lf 11208417415) (lf 11208417415)) (node (lf 1941677) (lf 909832137485139980) (lf 1941677) (lf 1941677)) (node (lf 123709622509721) (lf 7305658327697637818380) (lf 123709622509721) (lf 123709622509721)) (lf 136905641238745)) (node (node (lf 9731956873) (lf 1409068) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 1004413778718703654) (lf 1515577) (lf 1515577)) (node (lf 9445746397716005191840) (lf 9002893894868871446548) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 2056415)) (node (node (lf 84122774184073) (lf 123156845821996) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441222253865320504) (lf 1004411581708681284) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315742795) (lf 7969876246530466807864) (lf 7315742795) (lf 7315742795)) (lf 3260709)) (node (node (lf 1826971) (lf 9298140915524447191126) (lf 1826971) (lf 1826971)) (node (lf 1695889) (lf 990910678095855704) (lf 1695889) (lf 1695889)) (lf 1974505) (lf 3440993))) (node (node (node (lf 79174032212100) (lf 95667712540696) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953444497) (lf 1098955282677751820) (lf 12953444497) (lf 12953444497)) (node (lf 120410684874907) (lf 7305712370893166362636) (lf 120410684874907) (lf 120410684874907)) (lf 8389615675)) (node (node (lf 5570453523) (lf 123157516910646) (lf 5570453523) (lf 5570453523)) (node (lf 16711688377) (lf 882798991828877354) (lf 16711688377) (lf 16711688377)) (node (lf 7315726437) (lf 7305739406784581795878) (lf 7315726437) (lf 7315726437)) (lf 8657969217)) (node (node (lf 7969822190145161576596) (lf 7896134300734210031662) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127008023109831) (lf 1062957277017636932) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 8560262128882793775160) (lf 68727060930605) (lf 68727060930605)) (lf 3309875)) (node (node (lf 6510092321) (lf 1004379691844468744) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970954113170) (lf 1098999268176199772) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16846315731) (lf 3244397)))) (node (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 1324114368627269638) (lf 972852292678778888) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7852302357) (lf 7231952413996934955016) (lf 7852302357) (lf 7852302357)) (lf 16712130775)) (node (node (lf 80999653353768227677749252) (lf 6715389547731715719196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308953267) (lf 945837291984273428) (lf 16308953267) (lf 16308953267)) (node (lf 15101305051) (lf 8117540246923703418892) (lf 15101305051) (lf 15101305051)) (lf 14020102025498824900700)) (node (node (lf 10537312389) (lf 2064508) (lf 10537312389) (lf 10537312389)) (node (lf 12953542829) (lf 1004411580500721714) (lf 12953542829) (lf 12953542829)) (node (lf 7047274535) (lf 7969876238833885413418) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 10478164982626875817996) (lf 8265123235300205346880) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1941707) (lf 945866985240674378) (lf 1941707) (lf 1941707)) (node (lf 7449731119) (lf 8560280149878373056580) (lf 7449731119) (lf 7449731119)) (lf 3342661))) (node (node (node (lf 1105927) (lf 8264916043329066860560) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422538) (lf 1004384090159480844) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1777753) (lf 6124985642184786214924) (lf 1777753) (lf 1777753)) (lf 70926621024313)) (node (node (lf 11745222795) (lf 7896134290838605381660) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 860280998456541222) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 7453313349478921994260) (lf 1827035) (lf 1827035)) (lf 1007735)) (node (node (lf 14429642887) (lf 9150404810258172526636) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671697289372) (lf 1004413779926663224) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 13282196226605860044900) (lf 9003074050948594499626) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375389)) (node (node (lf 221199) (lf 136354475212896) (lf 221199) (lf 221199)) (node (lf 1062970471896088716) (lf 972892981051457618) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657395039200723052) (lf 9003056058540317540434) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3162451))) (node (node (node (lf 1122313) (lf 8264843990133075312664) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 972882532268441612) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159866687640) (lf 8707610877302113878028) (lf 123159866687640) (lf 123159866687640)) (lf 141303956185273)) (node (node (lf 9731940489) (lf 123156845821996) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023577) (lf 1004421475300212774) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 8117513229723985657876) (lf 876647) (lf 876647)) (lf 2023615)) (node (node (lf 119309428007063) (lf 8265069181109560524844) (lf 119309428007063) (lf 119309428007063)) (node (lf 17248559289) (lf 945863686705791044) (lf 17248559289) (lf 17248559289)) (node (lf 16040960235) (lf 9002893914660080746552) (lf 16040960235) (lf 16040960235)) (lf 3211559)) (node (node (lf 1564815) (lf 8855446081551400173658) (lf 1564815) (lf 1564815)) (node (lf 131956429406352) (lf 1044957723592818776) (lf 131956429406352) (lf 131956429406352)) (lf 7852679251) (lf 3539297))) (node (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (node (lf 16174817453) (lf 860280997248581652) (lf 16174817453) (lf 16174817453)) (node (lf 8191345281055680184474) (lf 9002812825677532119052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599003)) (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 909832139498405930) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 8707745999584586399782) (lf 7852630117) (lf 7852630117)) (lf 17249050849)) (node (node (lf 1269787) (lf 9298023804341949300790) (lf 1269787) (lf 1269787)) (node (lf 126457663250566) (lf 1098986069003329604) (lf 126457663250566) (lf 126457663250566)) (node (lf 13429788191944845590572) (lf 8707854095871248138296) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359035)) (node (node (lf 15100813469) (lf 860278797419986952) (lf 15100813469) (lf 15100813469)) (node (lf 5973368853) (lf 1062977062656868447) (lf 5973368853) (lf 5973368853)) (lf 68727597867123) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 15101075617) (lf 1004403881100640264) (lf 15101075617) (lf 15101075617)) (node (lf 5570600981) (lf 1099008059235991647) (lf 5570600981) (lf 5570600981)) (lf 139104933028069)) (node (node (lf 9597722763) (lf 8265069170114444247064) (lf 9597722763) (lf 9597722763)) (node (lf 1080969475363537040) (lf 1004403881905946644) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 6510321755) (lf 8560117989505461846028) (lf 6510321755) (lf 6510321755)) (lf 16846250171)) (node (node (lf 14161436819) (lf 117660629778496) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751532957843482) (lf 1004421475568648234) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 827461) (lf 8707908129171172032550) (lf 827461) (lf 827461)) (lf 9482761497348356702400)) (node (node (lf 10537361547) (lf 117660629778496) (lf 10537361547) (lf 10537361547)) (node (lf 1486237360290619402) (lf 1004421477447696454) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16980517101) (lf 7969903274725300846660) (lf 16980517101) (lf 16980517101)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 126456052375686) (lf 1044940126038065160) (lf 126456052375686) (lf 126456052375686)) (node (lf 135804250415315) (lf 7748515291257270468616) (lf 135804250415315) (lf 135804250415315)) (lf 16577781943)) (node (node (lf 10537246859) (lf 95667980976156) (lf 10537246859) (lf 10537246859)) (node (lf 1466517) (lf 990896931314827284) (lf 1466517) (lf 1466517)) (node (lf 139103053766813) (lf 9003001976861882023948) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719085)) (node (node (lf 5838675991) (lf 131956428636256) (lf 5838675991) (lf 5838675991)) (node (lf 2072763) (lf 1004423675128807474) (lf 2072763) (lf 2072763)) (node (lf 16577798375) (lf 7748542331546732412970) (lf 16577798375) (lf 16577798375)) (lf 3244301)) (node (node (lf 14832345243) (lf 119860592590926) (lf 14832345243) (lf 14832345243)) (node (lf 15906611403) (lf 990902981514461258) (lf 15906611403) (lf 15906611403)) (node (lf 16040943823) (lf 8117540278809540624454) (lf 16040943823) (lf 16040943823)) (lf 3162443))) (node (node (node (lf 4765048839) (lf 119856431841296) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 860288693293219852) (lf 7315234829) (lf 7315234829)) (node (lf 53332287348761) (lf 7969660049559096819724) (lf 53332287348761) (lf 53332287348761)) (lf 136905775554745)) (node (node (lf 7600842263877932630150) (lf 9298140883638609985564) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 882810541465698342) (lf 135802102669479) (lf 135802102669479)) (node (lf 12986944728738600517664) (lf 8707691946493453205524) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 2105595)) (node (node (lf 31338296188949) (lf 8043645201829859950636) (lf 31338296188949) (lf 31338296188949)) (node (lf 516143) (lf 990893079265796152) (lf 516143) (lf 516143)) (node (lf 1117024664621465828) (lf 8707836078174203740210) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408159)) (node (node (lf 1319063) (lf 8265105228598277226574) (lf 1319063) (lf 1319063)) (node (lf 13893198023) (lf 1044950575089516626) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 9003074076237361938520) (lf 16175194345) (lf 16175194345)) (lf 3539287))) (node (node (node (lf 1188959098322862084) (lf 123155503644696) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040452267) (lf 1004423672578670604) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278219) (lf 7453250294686092181516) (lf 51133398278219) (lf 51133398278219)) (lf 9445854497302812229816)) (node (node (lf 1319057) (lf 1425454) (lf 1319057) (lf 1319057)) (node (lf 12953526455) (lf 1062954526560845862) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 9003001981259928535060) (lf 1925349) (lf 1925349)) (lf 8658067569)) (node (node (lf 119307280490633) (lf 9150566939844758159404) (lf 119307280490633) (lf 119307280490633)) (node (lf 15302434948) (lf 1004421477313478724) (lf 15302434948) (lf 15302434948)) (node (lf 16846250155) (lf 8560199078488010473528) (lf 16846250155) (lf 16846250155)) (lf 3408175)) (node (node (lf 4362346525) (lf 122605479125012) (lf 4362346525) (lf 4362346525)) (node (lf 63228026183699) (lf 1099000919121363032) (lf 63228026183699) (lf 63228026183699)) (lf 7718199347) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 160535408902148) (lf 891787499385962504) (lf 160535408902148) (lf 160535408902148)) (node (lf 6241853461) (lf 6789032397843495747592) (lf 6241853461) (lf 6241853461)) (lf 8121147479)) (node (node (lf 11476787339) (lf 8265123213309972791320) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 891817739512496148) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241869853) (lf 8560172032700990390284) (lf 6241869853) (lf 6241869853)) (lf 68727732084845)) (node (node (lf 10182728842672787832836) (lf 138551351017536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550758555) (lf 1062954526829281322) (lf 12550758555) (lf 12550758555)) (node (lf 16443613413) (lf 7231952432688632627242) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 14698111115) (lf 136352327729216) (lf 14698111115) (lf 14698111115)) (node (lf 14698537163) (lf 1044943978019749958) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 8560235113882099269700) (lf 16980484269) (lf 16980484269)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 94567664025616) (lf 9463472261) (lf 9463472261)) (node (lf 32438747488267) (lf 1062924286098661384) (lf 32438747488267) (lf 32438747488267)) (node (lf 118211661586583) (lf 8707773004689676255240) (lf 118211661586583) (lf 118211661586583)) (lf 66528440393833)) (node (node (lf 6346382602072256233604) (lf 8265006121918684200988) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2007225) (lf 1044916484390510612) (lf 2007225) (lf 2007225)) (node (lf 1135030266232520860) (lf 8707610881700160389140) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104664527069)) (node (node (lf 10268893331) (lf 138555109113976) (lf 10268893331) (lf 10268893331)) (node (lf 2072769) (lf 1098983324385181746) (lf 2072769) (lf 2072769)) (node (lf 16040911015) (lf 9002920928561263624234) (lf 16040911015) (lf 16040911015)) (lf 3457297)) (node (node (lf 10537312397) (lf 119861129461846) (lf 10537312397) (lf 10537312397)) (node (lf 1613965) (lf 1044957722653294666) (lf 1613965) (lf 1613965)) (node (lf 8855513644349823500462) (lf 9002983996548232970314) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293515))) (node (node (node (lf 13355786375) (lf 8265069165716397735952) (lf 13355786375) (lf 13355786375)) (node (lf 11611234445) (lf 891817738975625228) (lf 11611234445) (lf 11611234445)) (node (lf 8120901657) (lf 6272640659568023879692) (lf 8120901657) (lf 8120901657)) (lf 141303956283625)) (node (node (lf 1224996691971784712) (lf 100067101294636) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 1004411579695415334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305049) (lf 7969876226739257507860) (lf 15101305049) (lf 15101305049)) (lf 2105535)) (node (node (lf 48930482233353) (lf 113261241024556) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564847) (lf 1099000916973879352) (lf 1564847) (lf 1564847)) (node (lf 136355549880550) (lf 7305793459875714990136) (lf 136355549880550) (lf 136355549880550)) (lf 3178789)) (node (node (lf 1269911) (lf 8265123247394833252438) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 1062972121699680338) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17248952557) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 94568200896536) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953444525) (lf 1062954524816015372) (lf 12953444525) (lf 12953444525)) (node (lf 138003542139091) (lf 8560054939110678544396) (lf 138003542139091) (lf 138003542139091)) (lf 2056315)) (node (node (lf 3422740499) (lf 1490998) (lf 3422740499) (lf 3422740499)) (node (lf 136902151184567) (lf 1099000915765919782) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990891) (lf 8707628905994274553894) (lf 1990891) (lf 1990891)) (lf 8658034785)) (node (node (lf 119309428007049) (lf 9298167914032467279916) (lf 119309428007049) (lf 119309428007049)) (node (lf 1468229558850871302) (lf 1044942878508122180) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 68727060930667) (lf 8707809059874974351416) (lf 68727060930667) (lf 68727060930667)) (lf 3162419)) (node (node (lf 6509830169) (lf 120959097626716) (lf 6509830169) (lf 6509830169)) (node (lf 119861130453138) (lf 1062970471157170268) (lf 119861130453138) (lf 119861130453138)) (lf 16443662515) (lf 3309929)))) (node (node (node (node (lf 80273610948740) (lf 3375485) (lf 80273610948740) (lf 80273610948740)) (node (lf 30239724199943) (lf 945860934235734024) (lf 30239724199943) (lf 30239724199943)) (node (lf 7852499013) (lf 8707529810309797806088) (lf 7852499013) (lf 7852499013)) (lf 7986667575)) (node (node (lf 7453250302387237781643) (lf 1277980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1378164162030886930) (lf 909808494965243924) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 68725987057693) (lf 7969939272735994298380) (lf 68725987057693) (lf 68725987057693)) (lf 14020102025499227619436)) (node (node (lf 86321931657349) (lf 1835104) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109995) (lf 882810542271004722) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 8707691958588081111082) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 18143888187405) (lf 8043744292016778559552) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053962173398212746) (lf 1062972120894373958) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584210991) (lf 8560262135479863541828) (lf 7584210991) (lf 7584210991)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 6715389541134645952528) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064430763) (lf 1099000913752653832) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9076798002144061571222) (lf 8707836055084459556872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 66528306077785)) (node (node (lf 5301985295) (lf 131951865233436) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 1062972117538930708) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 8707628896098669903892) (lf 778327) (lf 778327)) (lf 9445872513900345131228)) (node (node (lf 12282159251) (lf 7084369473998944649260) (lf 12282159251) (lf 12282159251)) (node (lf 2072749) (lf 882806688410271800) (lf 2072749) (lf 2072749)) (node (lf 9076870068535266164902) (lf 8707854088174666743850) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293461)) (node (node (lf 8117288054694580748428) (lf 136354072559706) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906611397) (lf 1098989372571549770) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132323242088) (lf 9002984000946279481426) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3440975))) (node (node (node (lf 13355901063) (lf 8855446040869469945872) (lf 13355901063) (lf 13355901063)) (node (lf 15906218125) (lf 909804096918732812) (lf 15906218125) (lf 15906218125)) (node (lf 136903762043033) (lf 7748380185467472363532) (lf 136903762043033) (lf 136903762043033)) (lf 136905641238713)) (node (node (lf 1187983) (lf 113261241024556) (lf 1187983) (lf 1187983)) (node (lf 35737953558553) (lf 945860936248999974) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 7969903248337021779988) (lf 843877) (lf 843877)) (lf 2056383)) (node (node (lf 119307280507029) (lf 131952938975276) (lf 119307280507029) (lf 119307280507029)) (node (lf 11806492703664705568800) (lf 909834889686761540) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 8117450199120411656248) (lf 7315742763) (lf 7315742763)) (lf 3309861)) (node (node (lf 1237135) (lf 8855446079352376918102) (lf 1237135) (lf 1237135)) (node (lf 1974497) (lf 990910671653404760) (lf 1974497) (lf 1974497)) (lf 2105585) (lf 3473761))) (node (node (node (lf 83572078723204) (lf 105563317338136) (lf 83572078723204) (lf 83572078723204)) (node (lf 16174817455) (lf 1099000914021089292) (lf 16174817455) (lf 16174817455)) (node (lf 138003407855771) (lf 7748434228663000907788) (lf 138003407855771) (lf 138003407855771)) (lf 8255135803)) (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1004410480452206634) (lf 16711622809) (lf 16711622809)) (node (lf 7852597349) (lf 7969822193439333613606) (lf 7852597349) (lf 7852597349)) (lf 8657838145)) (node (node (lf 7969822186296669536392) (lf 8265105211006091182126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 118211393151111) (lf 1062957271447494724) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 8707836081472738623544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424567)) (node (node (lf 10805813401) (lf 860268901815189512) (lf 10805813401) (lf 10805813401)) (node (lf 6241853523) (lf 1098999263142862940) (lf 6241853523) (lf 6241853523)) (lf 16846315699) (lf 3309933)))) (node (node (node (node (lf 73733) (lf 3539325) (lf 73733) (lf 73733)) (node (lf 1324114369164140550) (lf 1004421473286946824) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1761367) (lf 7453313342881852227592) (lf 1761367) (lf 1761367)) (lf 16712130743)) (node (node (lf 9887580933094851559428) (lf 7084324429206577840156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322962) (lf 1004418175557320724) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103322218715) (lf 8560262104693537964044) (lf 139103322218715) (lf 139103322218715)) (lf 139105067245805)) (node (node (lf 702645114753925252) (lf 123159127523406) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953542813) (lf 909832140035276850) (lf 12953542813) (lf 12953542813)) (node (lf 7449927719) (lf 8560172049193664806954) (lf 7449927719) (lf 7449927719)) (lf 3211529)) (node (node (lf 10478164980977407000588) (lf 9298140903429819285568) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663117) (lf 945866978798223434) (lf 1663117) (lf 1663117)) (node (lf 16175194347) (lf 9003002007648207601732) (lf 16175194347) (lf 16175194347)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 9150359758868735950864) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 860278797688422412) (lf 1417261) (lf 1417261)) (node (lf 6510288983) (lf 6272559594774731063308) (lf 6510288983) (lf 6510288983)) (lf 66527500640313)) (node (node (lf 13892706443) (lf 8265069172313467502620) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 860285396503117862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 7748461254658811691028) (lf 1827031) (lf 1827031)) (lf 1007727)) (node (node (lf 14429905047) (lf 7084387488397454164012) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 945860937456959544) (lf 1564735) (lf 1564735)) (node (lf 1621357445551800420) (lf 7231952437086679138354) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391773)) (node (node (lf 778267) (lf 138553498501216) (lf 778267) (lf 778267)) (node (lf 1695823) (lf 1004421478253002834) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 9003074072938827055186) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3227987))) (node (node (node (lf 13745036271623) (lf 100065759117336) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 972854491702034444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117015867454570648) (lf 9002758782482003574796) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 141303956054201)) (node (node (lf 10805715085) (lf 131952938975276) (lf 10805715085) (lf 10805715085)) (node (lf 1405158271937331224) (lf 990896932522786854) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942183) (lf 9002956945263654748180) (lf 942183) (lf 942183)) (lf 1958111)) (node (node (lf 88520954912905) (lf 8043744281021662281772) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581217) (lf 945863680263340100) (lf 1581217) (lf 1581217)) (node (lf 16846266603) (lf 7969885253729721565240) (lf 16846266603) (lf 16846266603)) (lf 3309863)) (node (node (lf 1826959) (lf 9150593986731289870426) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 1062968272133914712) (lf 1728595) (lf 1728595)) (lf 7852679219) (lf 3162467))) (node (node (node (lf 2885787659) (lf 123155503644696) (lf 2885787659) (lf 2885787659)) (node (lf 16174653585) (lf 1004396185324437524) (lf 16174653585) (lf 16174653585)) (node (lf 9224371956933029675162) (lf 7231952416195958210572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 12013723795) (lf 1523770) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 909820589593149482) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 8707755006783841157158) (lf 7315693637) (lf 7315693637)) (lf 17249018097)) (node (node (lf 3959660571) (lf 8265069186607118663734) (lf 3959660571) (lf 3959660571)) (node (lf 126458200121478) (lf 1099000917779185732) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104396091627) (lf 9003002001051137835064) (lf 139104396091627) (lf 139104396091627)) (lf 3391803)) (node (node (lf 10805780625) (lf 747672311309844488) (lf 10805780625) (lf 10805780625)) (node (lf 6241804357) (lf 1062977070374420584) (lf 6241804357) (lf 6241804357)) (lf 8389599349) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p24772 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a62726c135086d392e0e281cf02e530ee04282328f371f3c3cd4c31838a073c0bc47378f9e1cda615cc31187610146154e4989d613b43454e4789ce13a43454dd98a6a3762722c44b0991390e2cb83470162097a720c5bd0fff206440d87fe9c7f165c2ba85bc9c7b1bac1ab4e3789661bcc2654e338a02155c03f8e39046238be6f8874e9c5319e437c86e29c4f130425f83809c4b192c32e86e29c470214118476f90261dba0bdc5050a0236920bbc177038e05ea710c10707e90afe1a282be9c330e943cb4dcf8682373a6bcc02106c9357e25f8ddf002e06140f04d4190461d9240ac7d30e7f206c39f47f5840219ee09a81788cf319ec33c84f08a93142c32b85488fbf12cc0fa8dcf09961f663c787638fb61f623adc03501ee005a38fc13304020bb40bc468786961a1c2cf86e28e3713ec108470b80ce17f63a883a5902a1c7a07cc0dd00e9034607c80d11aea1d5c38d879b0a1a388a07cc0d11aea143471440d189e60344610801f01f219b46aa40f98a2235dc1d285111aee034461080f919ee00fc28e801f09ce08fc1218e191a26389c11c874f04b2107e385875b04390e960688c2101f233dc01f851d0a723894334801f0ec6358c6bc84f309d2083c3a7870b0eb61f7c10f841f056e177c1d28d41053e0c9c19188e10bfa238a389c041028601a207cc0d11842007c2798d5f0a2235dc07c820f0ea61c4c3fa87631ac638946bc8e371bf503e6273823f0486386407c8d129c2f1d5c6b6c71b0f360d926afc0d11842355400f84f30cdb38cc1b246698cda1b2433447638ec60e646aa47a78f3e1d4a3b1ce2506c614e41ce8514885f1a4c2be40d19c4a35e427484e516860344008801500fa38bc26f84e10bba177c6b68d410f4e35542888d771c32385c6b18095011a344c64180251c421d3c385875b0ec608cc71f82fd19ee0a7c15b821f008e357c1bf842f085a0b4270bc0d10f4e385c6aa47a79c4a35e43d384171ae51e9e3d3839b1ac5382e6fa87948f4f03447128d791c5e17746b684e100fa005427984e91c161e5438587a7071611941f94e2f9c7a35dc2798e251af203442888d551c161e6c38d87571c5e0842705c365004e320c0448e0a9c7b15b40688e250a72145470b80d109e6358c0468c831c7a33dc71f87630e161d3c71c4e3f81a2358c04a8d130aae386403e801109ca08c412c82249c7b03440468c83004a025468985571c3213cc28e8e3b841e38d63a78cc18e161f7c271441f8aaa138a1d2c5dd0bbe35b40838d4081a303446608e251af2107c6aa841b1c6903461d28e251af2107c6aa8033002e03a42888d7709e6139c07d8d410bbe03443a7870b0ede0a5c17e8e3b1a2608f471e826319ed38f67128d79074a107c6aa8033002e03ec6a085df09e614446bb80d10e9e1c2c07e8d6d080235cc3ef851d09c615541d08d629c7738946bc83a5083e3554019801701f635042ef80e909e614446bb80d10e9e1c2c3b78295056e1f7c272855709c614741138cf681a32d0c5a28e391906083411f80d09c73009470f4e378d2638d61d58d729c6315542bd441f9c4a35e420f80311c61107e1d28e251af2107c00b4e338f361c6c3ab82109c631074660441f883a330420280fd1ad9034606c81af01ee034405743a5874a00946418253074a009420f8c829c5f14440168d549c5b02bc0d081a903c10e961d28e269c570c3c0f0479f901a1fd220fc04b0092002c5a18b45083d03660d680d9015d107e06d80af035a06940f043a5802600f40278d5f083e35542888d770e9e1c2c3ef87630eb6013467b851b1c4a35e427984e9043e0adc7158d130aae090c27185df1a820a7c17e823300fe021464183a51ac5107e3a7870b0f3e146c7128d7909d20dc420f840507e235b2715c4e7009e357c28d804d19ee1d3c385875b007a087412c82490471389671285131c5335540168e2789e60842712c7570e361e6c2898e239aaa00b427983649c4313cc1094e1f848e084a70ec629027e0b3a70dc0e500e9386612182471a26022c6414e178a2235dc2aa85131af213cc274807d002a0ebc6418247075635cc3498dfb0fe61c2c3d3838b08ca119c1f98d6c9c2b06640514e138022003403a4e118f4e204c3a74e0f801a0d9a706c0270482141c1074e0b883a330400a800d16862d141b28417004e00846b98c83184206c4043811f1c13057c0aa81e09c0f14141094e058c5204fc21b47358eaa1fec39a4e038f4e204c3924e018c86193c371407b811602ba03cc07b001601e26ffc6490cb61b8a6fec055044d37ee2aa857c81f3098c11c40f781f203dc0f04df39be61d6a6fcc4c10b5a0f3a3b0c13305d205c238ec71d0ec11ff641187fc9bef204c3d34df58e161e7a6f9c8130fd137c640987629bdf155c11847eb826a07823b9c5570aaa346a387c70f0fd5172e2e5854a8e2f1c5c3b947a18e1e1e823b8c7ab101a1efa3aec75d102a1dc26f6c57d1bd71e9c40987f29bd31b9c2df4de7902a1d726f2c5d50a951ebe38d87ae9bc7204c3ad4de18fae1cbe401872e9bbf04e409e80169bbb04ec09b80169bb704c409780169bb301641134dd78efa208c40b435986820d626eac44d0896223621f888c9ba707dc099817893bf014402a81e093a7274c2258441139d274e4ef843f13a5374600f8029004a302a6e7c1f506ad) (q (ReplayFast.packedGroup 6 0x11ae0c0846a8fc31c3c3f04f378a823cd638787969e6700c44e980169e6338cc2644f2f8a620dfa796c73f03393cae09981749e531f2c3e94f2786b20674792c7430f1d3c8e05980cc9e4316c414447158e2e1c5278fc185030e005a78ec5ed1cc50b260f082c904d91d2639787488f6b1f2c3da4f1b8c421b8a2f9c5f30dc53c662a08f178e1e1d4278ac78f0ec61332789c7090e9e084a788c1e50c2a3c3e24b86e906893c360bf8675060d3c2e2b182369e13144c1b347eb897e1faa783c6eb1e0b0d6434d8f0390121e22780c1170222005a77fc22d060d3bf63c287e49df7115433d4ef983ea381a75aceb50b793b9637a8ee49def1d643ce4ef59bc21332779cd410e593bc60eb81709ddf080c26a4eed816e0f12410c49710413b060f384971c0d20860f4809b1c6e3b043eb81bd0e5e033230ac67502fe0d0c24b86e903d212cc3e887d30efa1cfc4048307060a066c0ce869b0d32208403f85570bbe03ac2bd87f31be21dbc6608231052a18542cd87e29dd704cc1674ebf8b2a3afa774c3591d8a0332773c5971dcb3b2c3a3ceb70b791d1639f87468cef1d1440f4183830619dc1834c6b98d6091c6994ee38392075c0b94ee182660b4276fc52b1dbb01341124e3d9c7a0d1276dc6eb06b13b660c584809daf14d41bf4ed58a023b4e1238ed19c723b3e3d3857c9d8307a47604ec78dce3b1c71b4ecd871e1ae60c8868909011706086819a8b77170435c85ba9d97079c7644ec78fa61f5c40488011d8d3b2637a83589d8f1a6c35f85bc9d8b1cc43c74ec38dee0d62760ce37102a0672703c6f71c0d3afe05983c29d7b142c2a64ebb900216fa75cc17f03393ade3c888069d6b3ab4266473b8e761e3a759c9d300e93ac60c0867307c211aa757c3451d5b1d8c40247b38f661cb274ac0e500f13a262958e688e831cbc3a047ff8ffe1a6a73ec7c3084539160eb81789c7f132471ec69b1c6720243e94e2d801e0fc2711c0a9036d381e1ac878f0ec60d124e9c04900960782435c1c30fc91cce06685bd0e66201a414c01100e1209e05980ce904b1ba4411c49709911e0e3c187dc90431a6427e869a903700d471648199d12274a409cea11cf920463778e44901b1b9c71f442f89fa10ba3efc3410fbd0d1e25a8e9484c30d1c130480391da21aa3edc3411c791f3e1238e328f77156c71147938052381a06cc02f01b1132e01780f884bf0d1c12f43458966132a160c34505810d5e1a0835686ab0d041aa435386820d4a1e1c4b907851c663c987188f231e4c3c847838f261e0a3bcc7930ef11cce3c9873283871f6c0e147438fb61d0a3c2c7db0f751cc63ed87308e771f6c39d47598f0a1d62395c7850e551c8e3c2872280131f3c00447c98f9e1f22394c7cf0e51200640188008f73200c3dc476b90061daa3e1c8110f85202640d88188f97206c3e5477f90361dfa3f1c8230fc51ece41187b28efb208c3be47fb8ff620223e6c7fb0f991dee3fd877a8f5720343d54727901a1c9a384c8130e111ef640987bc8d8b209436247e790521b123f2c8270d891f8e41086c489c71f8c27147e18fc2138a3a6c7e709c51d2e3f284e283871d2c0e147498e92070a38cc74d0385002638c80088e2b1c5400447118e220022386c70d00111c263848008860b0d0c182430786860c1a235c4b508d5108e25b8422878b12e41e244c989661322262c4b30989131e25984c69c9b12fc7264e3783e638da755c6f71b9d30ee2ad8c3a9c4317e47104e398a0238e2754c50d06cd09b61a7826c879f13041e7447b897a11ea166c34d05990b461a682d085a70d34169443b897e10ea21cc4bf087110de25f843685970d3416542cf869a0b3a219c4bf086510d625f843489ab12ec26a4483897a120a23fc4bd08fd11f625e847c890312f42404ea385e23a8a702c4bf1c0938761a68e1c8e73204439c47478e8e070a3bbc8110eed3a9e1328ea5811e08e21c0c5330a561992060c0590a6a0e0205ec0c1017a005a751c34d0c3e04cc1674ea19d420fec20a841119993a867508409080a333a750ccdb083a362a74fc90310c60b5c4774e9d892a39d274dc17f03353a662048d8c9d2f07a43ee819b0e8b1e4c3a24e7583ea39d274ac1830cee0f842354e9383fe05c2266c4b309993a46225844112453a3e01983669d1b12fc25d845a9d1714ac2a64e89889e112c220888a9d0f16842cf84f09d0b0d3409982ca901f1f54408880e9d0712cc0f48495099123b6476886105b2217a476c2dd05b623b2740c04d1cff00c40384e7d99aa366c1fe8d929cf7339c6cf84071b7539de36486d10d6d23e62fc8e7690d723e44354e7995762f4c2038b7e9cef041c1f84e7589661bdc26487d906b139ce01a824b00f539c60e281cf02e123e648682d711f127660e681db02e1274e6ea89d307c22762737c0fd07e539b67328e689cd712fc25d845e9cd301341134e67897a12fc1f64e658a6614bc371496783ee05c24b1c96307c2259a731c0fd07e1398628d80410a82397e03487ef8fde1c863e787209cbb07fc0bc4e5b8062059c03b47fd8a520df23b2c52b04451c762df87fd0ec909860588260857b14842f182bd09c6087c38e87e69cb315a404a823a9caf13e42a04e5580fe08ca223c449088e26f2729ce5302a2052c6214e53990605246234e518da21b1c3354e4f8dce) (ReplayFast.packedGroup 6 0x1c6a568c50504212b1e2fe820e8e1b1e843864a798a0a300251fc34d069e14d402c822892e30d341a78764927f13ac00882288577140410987a71bf5067e15d8ac7033e2b7c49f8a3f004a25c43a787570ea637dc394879f075a0e645738ad10a023e241238dfb01023d2c0514971927e28fc15d8ac71c720eb4573493f85760ebc56342bb833e2b7c15d8a79082e24fa0cfc971090a0aec0cf83ab07620ecc1cd8ac715ce28fc5688507005a3e2471c80810e9e1d5c3a98df70e521e7c1c580a30afa06040f38edb15d73c940cd4ae582a201a256dc50b1bc92af604089fd8eae1ca4051493f85662baa44fc0e500e5202e28d836a8577202c575841d158e106c15d480b901600a44fe889f15be1064563893f0eae1cdc0878199075e28fa44fc89f09e6144c5638abd0eae1e6c56bc02906c92b36027837e913f227c55e87510e1e0eac5638507080e2b5c2f686b31f421834572862d1f022b3421283f100260dfc28b8540958702142ad838a913f2b6c209889e93fb0abc4fe4abf8102028a4fecac3029227f47bc8ac708322b7c1548abf029a2b6c0a489fd033e0b7416b810d0286202c1a68971157a1acc3a787511ef61dbc3878ae51c6a179c56b8ed10c163a3c5638f81159a10947b6c4cf08b93b4649e8335115538d60cf82af05522b0c55f82d705292af64b880290426141c2808e35158d25c61a58349047e3b4455e824304822b9c51f86b5036a0cf249fc02904223db42808ae71da22af4120893e833f25c47cf8aeb055e3df40cf8adf08323de45634f9f833e2b7c20d89709f2706d41a583490b371acc2cd419f833e227a15dc3ab15bd067e0cf8ae509f60aec4b880291f1f385c109497194f20ab44b849818eaa1fec30049718566067c5728ac30d9e1b741a48aeb0cca18e448642bb833e2b941a586cf0dba0d3c1a48ed1157a0aec53c82ad05662b0c57586650c722604116897085773b4455e8241147e08fc1a783491f26202c0148ed1157a067c57284fb069e0d24108874f0ede3df415782a115d62afc15d8297045a23927bec9fd021607640e58349158605c47c7419f869e0d240cf823f1da22af41218f9f15cd3b4611f8f911f1a3df249fc3bb147d067e49f819e9c6b0edc573493f8a022b9c28383ad158d067e0cf893f15d63b4471a802904261d4c3cf86b115ce3e242be4ed18d1a38d649f8aeb033e00a410987550ef61d5c39b880b1f462b6c7688e35021d3e8e0cf893f15d63e84563850b0052084c3aa877b0eae1ca41a5834f0caa18341b384ef001a00dc11e8a3f1c6a3e2c55e4fa18a16104c2038adb15ae19547cec5ed0c193dee2858ed115b6195430685ed15ae101c44f4ed18296104c7bd89fc9c6b142c0cf810d055e2b0c4f48adb07fa2b5c2f6860d0c5a0b924f4c50b0caa1834276854c927f067c49f841b15bd24fe0cf841d113f0eac56342bb8bbe0aec55f480b81da03ac56b8abf0e7b0d2c1a68635820e17e414f459b84a60cf215dc34b069a17642ee829f020e2b5a0cfc19f0576094c51f42bb94f2067c11f8f9d15ce3e241598aeb0a0a0a9c55f8e391da21d4c349879f0af60aec1248abc857738e43ab87290e9e37c4012823f0f9e395403f8f8b05fe165c05081e504c2066c3a1876c833f29e47ce8ae705662bac28282bb033e28fc1238ed0833f29e401a819e85770acc575834b06921a34349833d03662b7a0cfca791f3a2b9c7c482a7157e0acc57585df0a0a0ab456189e90dae0d2c367833f069a0d3c1a48099035e3e4419e8abd0d1a1adc1218485126624fc49b889f06020bfc15d819f0e7a166c300880b0eb23aa4109802d158d166e28286350fc608342cd8e349f3b0d3c1a48f9d047e3e7e2e682829f3b0d2412a88d29f3700e47544ed19da23e262ab8f8915793e667c380a09f2f09347c64f95869e0d247b94f9381b60a027c8c34b069e3e127c7c14910c13e361a5834f1e153e2e03f80a29f130d2c1a785530aaa08f404a8ad09f0f1c9c3a94f85811608d27c1c51b00820dc27c0c51b1cad3dfe2128e629efb2b9c1238a3e9ef73dd45634f798a263a3a7bbc0c91e413dd62868e8e9ee717541444f718bda39ba7b7c34d069e01341104f5788923d5a774c3430cea1f8a2fbc1f11dd117ce2fb85f28d3719d434d4f6d8052082a7b5c203026a135436484389ed304d40b94f6780d217f4108419183221a2423f47e78dd21f9a7b2c7010ccd3d763808f5c9d8b3b141ab4f6382fe19d41824f618c4e0b4a7afc6e909120d127aec1fd09a93d6637b8f589eb707cc7914f5983e613327abc1270c1e108a7aac5950b791d6e045875a9ea730940a58cc69ea30b6c092861105813d3e7a78d810c7637327a7c6370c7e360a223c87f088e26c27a6c44b11050406082810103c101de01980769e9712441c54f3785e605c2787c34b031207821c8c18b07221202183c3070eff1dfc3c44ec39e6e0d922a8c1f51d85153e2a784e50aa1378605981e5019b3c3c6f080cc8e931d240664f49805e02ba7a3c03f043d3d162b3823a9e8707a478747818f02066a7a0c13705953cfe40285bc9e7b04fc21c4e33826a10e23f3c4c91c661a623bcc2bf0ef21f9a71ec6e91c791d9e1168e430ece0c1a79dc393031e12023d9c7b3019d1d06067874103351e063a187808ecf1dfc3b34ec78aea3b1a79cc035015d))) (q (ReplayFast.packedGroup 6 0x1cf410887570e42018c38e840701b6285a38ec73d0e3925c6153873d01c2296451c8a4708120a94539493f869a0d240b7866105f509fe153873d14922d74544827f08120324014808316f60a9459a82110eae1c8403180db1411018e01f814900c509fe1a783491f4d067e1a783490b9a067a12bc27f0a9503ce15380f3005a1cf41a5834d04ae2a6c51c8405157217bc14f800f00260a9438d8a850ea21c3c47680f913ed23b6041851d03b2072c1a6834900ba05c44768e5684af03cc20e873d04ae1c762038a5888d3003c009889e87cb092c7c8425781061cf42038fc917a2003c00982a5167e03e450b803f1f6903ce079871b005204ae1538a8881e729241a783490ea21c3c0958a0901e616c406d828881e7020c28e828d0a7a03cc7d7419f84ae0a1a095c0830a3a01743a8870f149204ac29e85b101c202aa095c1d903960d341a480f316f60aac152817111da2cd2079c63905422cd2055c34f06920a22041c0ab09f624fc00f871d01e61c6c3ab879b1af229247eb808281e71c7449f8469015613ec07983e51f1204ac58b8af11f3e3832095c0f307ca0e747c4871d127e007c02e80ab09f6067c51f873d0e361d3c3ab8df50f3635e45a88fd11f8e2dd45ae8af30a360dc4004855702550f9638e893f003e02ac27d8b571ef635e2079c71d127e007c23480ab09f6020407983e516562c5c7cf8e1e87cb1c7449f801f00ba02ac27d819f147e1cf438d874f0eae37d43cd8d7916a23f445ba8b5d0a360dc4384855502570f9466040f381021c7449f801f00ba11a405584fb033e28fc19f856d0e361d3c3ab87511bea1c843cd870f1af22c5c5a889eb1fa21cf428d837106de3edc38480670a7e15045ae812b0b2a0f040f580f30dda070c79f471d927e007c23480ab09f60eb41d78399075625c45958a45163e2c9412385550102083c3a787570ea637dc394879f0e3925c61d58399075e0eb449f801f0156067c51f834b069a0d3c39e871b0e9e1d5c6fb8729171203ec14f80e9002a004c11484eb047a29bc587824712e2020400480a300822b9a4b8c3ad075e0e641d5873d127e007c055819f0e361d3c6fb834b069a2e2414f8015069e004c11484eb047a29bc587824701f61d5c3948afd174e25c454a4b89927e007c055819f0e361d4c3cf874f1bee1cf41d58399075e0eb41a5834d069e13b42ec84ef0bde08a4008823d14de2c3c1238b8915fa2e9c5db8bb18aae10ba587cbcb17622fbc58780810ab628125c4c2470ea61e7c3ab87290e9e37dc49f801f015613ec0cf8a3f0aaa02041c5857d1982028c248851b171129be5378a5914aa298c5218555010a2816233838a92e306647c5493f833e11a45028fb1033d1f1e3d3857a8e3b0e2c0518719892237ea234c19f08d20d341a78fce88d3067c23487190f8e1c740cf823f127e09047d047c788d21c640cf823f127e1d2405584fb1fb235e23a4ca4904822bca38cc46912e202ac27d819f147e0cfc3a4805d041e1d3c3ab87511bea1c843cd870f1af227ac5a88a491fa2146c7db8fc706e2019c2a081eb024e1c2406580f101ea1c643e38f568e9325c405584fb042625c405584fb0eae1e6c1b28fa3033d11a64b8819f1fb6385c7d180838156067c51f8b510a3627ac04c84fb067e0104107874f0eae37d46fb872106e20dbc7db806703d6049c05983b5073e0ecc5ba8b5716d21d242aa846901060e2a70bcfdb12e202ac27d8213015613ec70b4fdb92e23f5c05584fb06ca3f663ce875912e21c6c0554fd7833e08fc49f8b6f95e6090c1da8b7492e3067c7b7801f004a00b450483af13e11c767b789f08157067c7b789710e3a02ac1da8bfa815725c40cf80ab047e090c7ed40ab92e2289c38e8fd71fb22dbc6bc87990f3e3f541a783490af616c414480ab05053f661d7871c9faf25c47e1850107762fea38ec9710e3a2fec7ec897114d23f5c4b8819f047e09047edc93f16193f664b883ad1f853f5e4b8871d17f6289c00f821312e21d5c3cd8d79075a2dba38ec97114d2289c00f8501048e3f5438e8bad010238e43a787570ea637dc394879b0f3e0e2c051857d09222fa41d5836516dd1c764b88fd514d2091c2808a27003e3e245868e3900fe1d3c3ab87531be21ca43cf8231014215ec2be85970dce1c741304fd58aae15545868f8917593f4e28d853e9fa328240208b509f9f088c27282211f9b002c1b34fcb8bda0fc27e2c5551f893f261a5834d0e7a0a7c2f78bd09f8f01fc0408af31f122d5a16dc0210f3a1e5c391870f00d20b6c72b4fc58b6215ea49fc34b069a0d3c11b893f04693f0e27d850716dd3f061a7834904aa174414147c584aa06cc19e47b98f721f127dfc70f0a793ef639e8bc081f70d2c1a680fb053d3eee06e8fb98062059c03946af8a1e1abc3064f81805a3e041084fb7808201a27dac02902923d9a502cf6f14093ece1068f179e2e14f27c0c7510e1e3e027d8c34b069a0d3c1108013053e13b41114faf96f60aa458b4fad8f3a3eae3ac8e389f530d3c1a480e11f4f094c1404fa580fe02827d1cf6f14113e867b78a029f3f1d5c3cd8d789f130d2c1a78f7d8ad2025411e4f7b8f3a1d6438d4f4b803e1c6a3f0c7e10a813c6678b853e9da3155c660497192e2067a71ac34d0692200a6f2c55b07112b9e5278a8f03322e2256fc4fb1e32) (q (ReplayFast.packedGroup 6 0x26be39487571c71266e25e84c1132f02542b4839693271a3425748c1802202ba40cc81917ba223e25d84bf08b9206640c880708ce0f8425d84bd087e223a40cc43d0d9a1b6c4608663156220644c3ca9b1791206625d84bf097a117c40c8bdc9183300c20a8bdc91173c0c34b4889897e12f471045bf855e1ada233c5bf097612fc25e898717da222444589cf11822a6c5e4846707fe2ebc1cc8b7291832ac44ec841b0832300c7bc8b7291172fb425f84bd090e1254460888b075e2dcc42681af1561222e25f8bed090e12f424a88c1039a07540db8a9b022e2f241ff840116e63c246014889897612fc25e8889090e222a4c3c3ab16e621345588a9b179210146018975897612f4461c1b30d6612ba45ec1e90fef2d441a245bf965e16fc3fb83ab16e622f44268ab0917b05a454d88bd17b91fde2d88bed11860ed41d7839f17fe2dcc5d784ff005a15544ba84930aee35b43fb4975897612fc25e89cf08ce106420b8bc915623dc460148c397da12ec25f84bd14da25d44e7848f091a230c4ed833b0b0e25841238bfe92eb2fb424384bf097a26ba45ec3f91791213620e84071806201e55c8bc88b7f265c25f85bf05aa201c1ad899a900f12fc25e89d10976275c37b84870fbd16fe16a84bf09820d6c5b486f3100e264c0fa8dcf0f1e1e343b18801117a213413889750b7d22f625e84c1097e271471b8f5f0916272419d88bc900f0b542ca86f30b7e201c3c88eab06b612fc4c34b69897612fc4d84b638dea16540f88b5796560d5a4bac4bf0982165c2ca897496a33ab42df4997897e23644cb8bff048e29b4070899986b60a2a4cbc2d5097612fc25e856d07622fb41ad899713ae121c4e84997897612fc2dd88070f22265c4cc8b3f8dea0d524cbc4bf097a3aac2438996965f12fc43e4b2b9d761e32584c0c907b9227e0188165113d2a6e25f84bd15352ae62f68e66953703f41f74a8f8d6a06cc2574a85805a294e27c866c9483294c0608a409503013c1bd469d8dd21a72408c6eb0ce63c12407c0591dad190625984930bfe2044407864094fb1bfc3354a559e6a14fa527c10107e11de6023821c8b33087410f85990c221de2502c0811409291e12387929487090460d4a3386123962504c23909d6089249fc14308bd24f602f809c82db0204050415d82da05740f0493788c6187422e438981020e221b7c51b00820dba1c4c555071124d6161822691db146c2a0489d828611723aec0810aaa37b41c4459b804a007c60844db9bce1d421d4c507005a08420cfc0f306960d241d48b1714922a2401480eb0b362d8c44e825304fe2dec26d874f042214047e18b750d62067c054833c89b7020c1a783491bc61dbc14a84df0bce087c5ae803d007e011c5048b5101b6109414383d306f509fe28285df04220a543b7874e843709fc3a7821109b6135c14a875d043509fe6f1876f04fd227652480f3162e020c15c8b3511da22741f28af308362da40da825308362da41a5834f06920cf435a8b7504862332476c0f3162e020c15c8b3514920f9457980eb0052085c1578b7b0a0a177c108874f0ede0a5c11787088b37166c524489d855e2dea2cdca8906960d2420a8b7b081e166c5b443a981e6020c01685070752291451c80eb113a290c4768a47057208443a78de30ede0a5426f85d90bce087c52c803d008e293c49a841314b924d61a5834f084a0dfc1f884eb002a08f2476c41d055e29ca44ec0eb0a0e00b420384190826107452c8a6314ba29cc2f6889d055e291a44ec083057208443a78de30ede37dc14a829109c2137c10d821f045e00f40238a4f084a0dec1f683bf08ca11b41c68a5487530d2c1a483a91502106420e8b250b362cba1d4c507005a29f447683a90832105c1ff840b155a2ae454d8aa10a1617b432a860d0d1a1ac455982430aae3b3c10843a994fa23b4041834b069a0d245428407082610741d48bf517d22f045ea850b0bda19543068337055e0ce43588b4917de0ae41218935126e227449e82ff03ce1bc479343a9883a104c0758a7d0a0e00b404182110e9e3e4c6008be5056a24fc519803f0e1202141d48bb6950b2a9c7c98ab908222a842028a9b0a0e00b40418211167e1d3c26e85170a4637dc547842506f20dfc1df801307de11942368a95010a0e32476c0830a3a23b45958aa7036a2c245428b3f055e2ae259fc507005a177c108874f1982156c1d48a949613020c28e8507005a0ae4108874f1bc61dbc10f8007052a177c5844b2b81061474283802d069a105c55c82af150a0ae4108874f1bc61dbc10d821f000e0a44129822d127123b6283802d01d6106420e82110e9e1d5c3a88de30e6e1c3c5848195036a043c5fa8143055e020c28e8b4911da0ae4510821f005e00f4589c0db00e52c260418507005a08443a9879f06960d341a48253067a1a3458482af0d661ac45a48bef0572090c2ab8579126a24dc44e85b505fe2c3e0f38f2696130d241a5833d0d1a2fd435a8c0515cf090c2ab857c94fb0f941a5834914fa106420e8b091626166e0da859a94df1d641094a3f8a0e00b41094a1785720b8a4b8c6f106ad1c76277860c84ff086c26f829481e703cc283850505522dea079c27f054e03cc38e89711f2a1cf42038bc693ef155c2bd49719f2a2ab238ec2a70e3a038451c471d810625c4064827f005a) (ReplayFast.packedGroup 6 0x1dbc52084091462294c1f74a118a362804600810b0a3a258c5588b869403146c28e8a11083a101c5008bec94a7004c1134a41856e0b0c58e80eb0529284628d851d12c62e1c44685390e962a6c3fc8a31080a2fb249acacf009a24d2500cab91461258e28d851d12c62fb455c8a0114620fe460049638a36147429c83fb082a258c5184a018a36147429c8ab914620ff41fb806517960ee444f488d8a36147429c8a01170e2234032889f142228c41fb83f917960ee46004a118a7222344b1ca9b0e95224658e80c1158122360ed81cd1402042c0ba851b0a3a2e1c4b1814d0db614e4366866b0c7e12ec44884bf111928065088a01021627644474a31897e130456c80c1170928065188a010a720aac3a54a318a7228c4536874a94631b3436d85390cca284425d84bf0216276422f4a119402222428d8b51170a2ec45088dec93b71b3436d8f7913b5284628d851d080e10246008f7917d92806500888f03b61b6c167851b0a3a145c4ec8b511cd22b3a500c1db0db60b3c28e851b09ae145c447814302ce264c00f82110eae1c844f38acf00d200f411349e7897e13041bc4993897e130450880c11401258e25f84c116760304562489f897e130452047f98cb2306a3d7c03f1ecd01de02680768f33059406d8e808f2f00b41b2474b80ca28f42338a85075e2a322bdca9f1c422a0a1e0c4f51da10a8e79a836480cb019423382a30af613ec4cd83c1004a083c3ab879b06ca0e645bc47419f5a0d922bdc06505461d042ab899b0782009423384fb097613043a5857b0b6238e43ab872916123e923a5c02509f61fe43ac8e1e8e8b0d6c144474180ca266c53f899b07360e645858af707fe2a6c5814633804a13ec70f45998b620f721e0c24704822c42151c39d00c904a60f2874080cb1ebc032812907820a8c2cc85550102009423384f50ab238e2210c4211675156625d84bd0eae1d4c39485588b330094151897515362e845dd85dd08ce2b5427a82ad0b3209241078b011da21d3a2cccbbb08ce1b3425f86db097a2cf4332863912c515663cf80a30afa12c60ca8992843b147401f821c85470a8c5da43e789f6083a1f1c0311c350a8e0408a9b179e119c1f182a3165a009446180f50e9e1c2401e83e7113e28c21f3c4bf0982010401f8b9701822ba21f1c2b3169a2a6c5e784670d9a12ec36d84bd1812199427b85dd0c72230c3aa87fb0c021a341fd84af17c6046473543c182521ebc12380250756119c5298b78825301943d784bb097a2a3a05bc563047501963d78a99016e0eac546802708ce13e41b287951bee0ec455b8389078202042aa838b0f321e7c3ce87231bea37b44f38485097612c425e83e3032a0604257868d1bf615dc04d85b1025203944fd804100ca0dc40f181270e8a066a1f1c3b1156e2a34013846709f20d943ce872b048e028a094c4bb09820f7205bca990f5e119c54980b702522a341f183b7156d0f8e26084bf018229ec5a889fb007e006c5d78a9f010237b427a855507c61d3c70f43e38e120f9c66041298f5e2a6405b84671bda13e401383650f360ec455b85550e96176473383e3153d02de54983ab151a119c05b8b5113f502de01384f9098212fc54980c114f602046f689e7096200fc05b836515761e543cb8ab91bc637dc384870f153e087c1c5812901ea150429f82db0ab21bb42cc40b789ee00fc00d808106ca1e543cb8de31bee1c3c10f821d07160e1c2a0853f0c2202dc2cb85590c662cbe77e83c48f5f2cbc5e88aab15321ebc6f34ded897e130428e851b14f603045494de795762aac20b8a8c8f5f2aec3d78466917322e424589bc8f5f13dc4038a9f0bba379c549851b0f5d379e25f84c106f2145c3d7c7af075a155455b4dcf801e0d9a5e8cb2f17a229b454d8dcf07ee10345e94dcf97ce10045df4c1b82d239aa56ac4bf0982147428d8ad501822e0a608c1671d29300e05981f31dea033a3d7ca050f5e1d2a600c4bf0982147428d8acb01822d525ffca9b16c12e1e25f84c115ba03045c34bed897e130457780c117352f465978bd097bb03941ee4bd197f22a6c5e28a6d07f62f62536c6cd0db629b44474bcb897e130428e851b17932b8c0608b8c965f0acc5974bc19bee1e541b24bb1897612fc0b3845c972705bc7354b738ac616425a5c26304512cbe5558ab9153e0ffc1fb8a8d154a2ac62898e8f1726223a515cfab0f61230e27d884d804a084a233cb2f109a2dcc289846716d22ac2233cb2f109a2dcc289846711862f740a58e8f1455230e4268b73165e119c0a184bb097e3de422f8a2b0cb205245a5484d965e2ae45e484bb097a21341ff8ab111862fb25d7c4bf097a0fbc733801309da389a597cc0308ce050c25d84bf175e2ac420a8b2e975f300c2338143097612fc54d8bc907f62cbe22e8bdc903309147c5446788ce2dcc40c8bed165e20645f6846716e62a6c20c8ab0930f013c713481988ce2dcc25d84bd103212bc42681b3156120662338b730d66300c20e8405130e2ac2233c3ab100e2f242338c0308022fb2403c4bf097a0fbc733800f09d20d9a233c8070a2620642338bdd1d1e2e245c9c9d90cb23a325c4c51316d1119e289881908ce076c0e6843d08422e4c5a8817316d300e41b34b51897e13045404b2f87fe2f22536c16913b7199474649d1848a2ec24e4c4ef07e9)))) (q (q (ReplayFast.packedGroup 6 0x16be27385ae9d4b022404381e09c571b8436f8ecf1d4a38aa5d7c56504712cb65968bae9deb02440f04eab9bb63aac00b4e7d89061f541ef8e7c9dcf0f7c0c84edb889a26f276cc015023d3b5e31c8dc29da30b747684dd79bae1a6a768c44f03753b3e2b2823690df11344374ebb8f0a1e3a758c5250a953aae0898170853b0ba414e41bb821a07b424c87db0f161e3c39c8743037504ee16782cd027608920cdc49903353a5e2ae8590837706ec0a948179dd219d440b86989d1714942a34a318b5228c214ec29d1dd53a066ef84388cef062c0db44338946120209cc439027210ca0cdc6990cee066a253c4a71db139e618482369ce71bbc2664e6d85323872734c13f05a5399e0f186e5092e114434ecf310d3904b609684229caf3a5c1a242ef85de199271bc31b1c5f0a7c15a4b3d83de2cf209cc13907e5389e240847b031a0fc2262c6f30989388628d8ade967b1bcc59e84cc9c3f040c0f04e198d1e1f8a70bc52306e5384600f8b0100821c2a706c13f05a1107e20f874e9c0f007c0128c149bdf00b47c747798a461de26f6c399075612026f3c0251f4a373e7c3820e9adb19842a74c1b9c220e2a604c309056906ee0dd819a91ef21a448582d711ed2ec60448bb0980321a4226892697db128c35b4bd180b208925e5ce1900d910ae02b842b06fd2ed62268f4c9183002c4604bb1834a02ba5d7c16f02b210e25c6c1f5171920a6006882897430c3c11d4b8d8dee2e1e78a8eaa970b18e46e34b83802a02ba5a6c02116991ff602787fc969b019c70c8d78967b1f5c2dbc8010b6d2cee3cd8ad8965b013c1be4a5594aa0d92590c0110471293e55c8a4e898f121c26346418dca190258ec4ff1f3d2c6e37a8ee696273dbc736489181b62242588c02904212236287888c9613080479b4b0383e6381a56ac48f1d611e5e2838796848b091456a4b01803e0f9a2cdc02d0b352be622a8f6a872312941c84ae983ce3b6a571c2031df52b6627c8d7895ab01fc6f7493d810224f43844acf8c523cf2565c50b0caa3a2a562c5250a4e1b8a320c44b0c8111fe0c5847e9583015c1bd4a8f839e071c0db4a85894a0fca541c52d06f929fe37086d9097e04f421c8a6d80a60782442c9bf089a2212529c1ed02a52906226849519c128c62d384f08fbf1bdc3ef4a118aea1b9c2de4a01816616541e24207840e1c1426a45ef8bde18324f3c08b0475276e36586d30d6d276637c866293270bdc0ba47f987fa105420987f916fd131e21f83471e52131a4c3c5df0529258e25d84c101c20f7249fc0ed01d62c82448c2531e911fe655c8b608eeb06bc73947178492098c1848edd09d608da389c2410f751966287856311190e0e29c838305661d2a271c02f009a2c4a07cc02f009a03e21fac7931c5e1eea1c1c383157200a427d83f5018212ec25f84e30e262d84506840307fa08445b68b670eae22443908659127e3eda389cab9005213ec25d84bf0826101c5df8a1b0ff2084432c875708be1c8438944e387062ae427d80c1097612fc2718413080e2efc7c0862d08b5138e1c18ab9005213ec1fa8b6107fa2d9c10884e30c5a3a32271c7510e1e13ec03b84bb098214f42d88bdc870700a427d83f5018201dc25f84bd09821dd45658b7f08122d8471083ef1cce2c6c0748015002613b42ec84ef072e2d6c1c18a0d1cd20adc11282950e2e138c131855b15ed1dd601484fb07ea042c25f84bd083a39e45778e2107de399c59880e9002613b42ec8775052a0adc113438389f60104108874f1bea1c24660838306dd1dd66b687748ff32d040858a1b13b21fe2448c89109ea0ec45bc4891941a007408589d916721fe673581490c5a39821fac3f509d2399c28983ab11210fd61d5810b07ea1fe4558889191222fe42048bc49123106c2018bd28ff312fc25e8dcf07dd0fd61fa8ab90ff22fe420a8bd88ff3106c2078be687eb0fd42acc40f08062efa1facbc507fa2f621d0c3ad17e508c655c810b081e100c5588bbe818308c429c8065113e1d2c25f84c1153628c41d080c107ea2d541ff83b317190fd629c8065075e227a1d0c5390e962a6c51883a117da0fec5368b86874314e43a58a9b1462019444f80351e122b2c1ff83b315c508c61188993003e13ec25f84c107ea28c4204840708062fb41d080c11596144c7e6837a87432d545c683b907420edc44f8b83172e091c70f80810aaa15621fac3f5097e12f47108ab907de399c3fc8bed002613b420d827f083a389c5c682b716aa2b3c1dc8229076e227c12c8263172e1f3c57c43f581da03ac4488a310bf21fe2118c0e516a22b3c026823109da12fc25e853900ea003c018803307ea1d2c5aa8407146124d678c8210912312fc25e80e901da0fd4518488d8d6209542c84799835e3ce2118c2310ff2261c29c8a8516aa1e64153874a8f3308c43fc8889146222341fe8b870a72276a118c987159e01340ed86db051a08c416782268463261c5678e691dba1e6427d8259159e01341318af90462132c44f42318052090403f82130e9e37c43b7823109c229023cccacf0a7201943a58799113d22364c389348ff312fc260889080ef146c28e85170a7222344b18b87140230044f38acf00ee264c508874b0ff229b203bc16f00ed284628d851d14222fb428b89e7159e223426b84df097e12f400e82110e9e) (q (ReplayFast.packedGroup 6 0x12022f5cdf506d50e5634084f1072a120223fc5eb0bda11fa816c529159915862878560a0570be4144418d831a005a814c2f702ed409e37c82f70ccd1a06340868509e13b660068ed8800712e425a8002a04b105c5eb45618ac213c2811c0271782405a6f5c4b9096a02142ad838c8aef155480c8deb0aed408637f861d0cc5407e009811ea03b12d425984a5095626d2001c7a31bea1eac3ca838700060d9280bc4b9096a405a149c5df0525406e00983f0a03312e425a85550709202e25c84b71015405e0408386a02b03f400b501380820db2808c7591601403e2f382949c6711c41f983ef0c431884719406f80de3972806c55507150b6e28e803f0f2a0b6c6f18f46a017165424a88bc80db115c0365009869a187c371500780b2401a4efc61d0cc908a64ef8228a00f14d41be4f458c4a10e2786c3111e89153627584e70a991e060bf87811e1917d62fa85f10dc52d1629582268bd317ac2f486e2833b079404d819c96872d145a181e09c0b080c37e8e1d08aa381426a849f1f3d2e1e37a81f5170d401630d861909e13b160f88ec4a00704cc101861f1d460bc40ba82ab1ec9400617b854e9fff0bc47704ec59d8a033a39dc73b1e093ff637c86b680db187421c406b80da00040354ffb86f237547fcc5310dc53fde72581b69feb1c0422c84d49b7b0ffc20b8dbc8223045c088834f017a07840c38f009fdf0f641968fee9fe739641364ff183e23ab27f7c3d7066a0a2a029c05306f53fb60f883589fcf04cc0b84fd7901e09b27e7c02904221cd639a810e8e3b143c38e85909f9b16547564fc98b2a1d1a7d1c4e509d616427c7c23b04d93d7e02780749ddb157c2c843838706119a3a3c6f50e8e0d5275ac5290a9522f637988bc80c7007403141b183623f3a757c59d1dd90a76311829c894f19f42534e0d8c5238325e8c53517a10e463428390927b006c49e42c9869e0b226dac5ad0b460a0a69dc13f08b9170e2e18fc89a671494286854a90e310fc226887098c7091c1218c6298d734ec65446df81220c5408181928cdb204c750841307f2337a300c5111d1d14be026852e820f039408345bf8a0e00b433643f584820fd2083c5c9020d16f66358d32820f0cdc08345ab8de63abc2de45719206246c16c88ee898b240c48d82dd10c5041e1ec85bf065e3f3436986cb0c0218246da86b7087a12147d185bf065e0a0c2d686cb0da63f3430086090d6e12146da843d1f423d7c2d5854b0a1a13a419383390c5a02ec7f380e10d1a032426280e70946041c36f8570950739d448b44c58b7e0cbc3008db5087a1b2c3698fcd0c121adc2428fa11ebe14e419c8593098a3f5c44c460191aa16fc1978fe71f9a03843008a831f1e0464481891b122e225c2258e9c8c030cbc2c9891b122e112c75a4571848e15c430045bf865e3f341ec85bf090a0b547f5c9030fbe245a541c4631db631aa36fca8300221b7a7f4c4fb00821c2a7f3c2670505345e64482411a2d30361238c0c9fcb234c3ef88dc9a6734cc1208ca09f9b0ce4197856d0b263f32756cead1d913f8e75683529fc3242447a82d912513f6e0fa8fda9fbf18242314fdd91a62e3446e4fdb83d222b2756ceb71d5937960428de49fb30ff42078dba99bb105420683fb19b930ce20b83ff18653f5e77289089d27376c7494cbf997633242028cbe9def3bdc3cb4f4d89f614042838da08a5f14bc11246e18a3a2b7a36fc6e10dbe004c02b8f4c9fa33f4420e84071ae13f466ae84091aa53f3e01a8f029f9b240c48c8ee5112d3f262928fc38a12152a7d8c46308b604d421d4faf889a21da7d6c9b1088621fa7d3c903122e3a7444b47f78de61fda748ce9112353e8e46e8e7511a53e864938e7512153e264818b8d122d3ad648d89031232245c37881f51d693e1e48b8495112d3e0648d844b122d30361218c0c9a77090469d4a43948630526cbc03f0e1531ae1218c6a89eb13d427f8d969b2300fc6c84db58d961b647ab4d918a021c2e00f870b042131a66ed8178979735e40108bca8ff71fec6cc8da507f636423fdc7fb07f210446df47fb9b8e10146da41079cde041c7c346018b363e247c08f930eaa1d4c3fd879f0afa090c6388c690bba18027c4cf8918293e7e2fc81069f2714041084f8f83fe3dba7c4cc93195a3244020850516993e1e35982b49f0313fc0bd4f3f8486343a42dcf3f10b516fe36986cb0b7d2cae37a8b2b1d953dee0bf8b0e9edf05c40bb813508b53dae1238d809df707b416e8f0490b7216c77d49b382020fba441c883089e110c4d94f6799ba10146684edb976a3b6c43f4def8a0e37ba756c6f50b7913162628ead0b7529063798eb4821b0434520455183ea1bdc26687d90aa13d7e36586d90c1219927abc6090ccd16e637a85b91d6e3b226f3c2411bcd3d360c981e09e7f216c0f681e710b91e0e7a187831e193cf60e781d7012e376a411c047043d170624c85c088a31b9422888229baf375c7864f3788aa05d279ac3b3040d3cc60fa84cc8d2b202434a4107820e0fca793c11912cd3c5608582b49c5f0c8c7174e17808e385a039c02f00e52b1e56380689db7113c76d4f058dea0d5a781c0fd023d216e0fa81e903de216a441c87d0882220a77ecacf088d37562968378840b081426a45af89ca16ba223cdd5088d3bee43c81e3115d270637886f51381) (ReplayFast.packedGroup 6 0x187421b446b89f2147452a44499c161e5a1f2c1f31ce50f0e3078449024e165405983c30f72108a1ddc1331bf90e9e3148e68874711b47cf430184023f9a149c1511f6d097601f8ae484330f1c560420d878e401a0eec5f507e5067e2ea854e80fb3b9c21140458c3e3ffa021c04516461cf40218bd5177a0aa42008be48087010c1d58008808b020c0ec81dd0396074c02282ad16860ae40cf8bdf041a01f4123824314ba0f94582420d8106072c0e981d903ba01141568b4305720acc5f285050086002401c823f066a08343a78de30ede261c00380f5043e2ef428e8f0317b63dd40bc419f8106072c0e981d903ba01141568b430572067c12a807c833f3e5c5828043001209041dd8a5c80fb0d344674045808a297403e8bdf1f2e2c14120807f0086002412e8aa10052020c0cf82af17ca1e4c282874f0432156c1d18ba280fb09740228a5d154200a4041834b069e38e412385010e9e0c045828237046a154c03e82928603011452e8e390e9e1404123825d154200a4041807f0aae0a4e0cf82af04322f9212ec255066a0cdc11f804514ba2a84014834f06922f7c71c85010eae1d4c394879f05262c1403f89f71eee0282022c253154201140cf82af17ca010c004841b07722f520cfc08303b207740e581d3069a2d0c15c88ce808b0f9458280430012090c1dd8bde80870d8c34880430566067a021c69100862f5420c82b31541010e0228bdf1f2e2c141208507005a084c3ab87290e9e37dc6f8807f0d221484591808305662a840758709008e010c1d3855b18761eec6f2840707163e2c180825d078a1ed423543a7874e2e8a348cbe5008a2f7c1a58349082e2f5435a841d0f8a2a82290c73d177a0aa42028be4808b148404c8363008a067a290ca5d0a3f009c27f874085270d2c1a482490679011602282b317c9011627f808313da0d2c19f834f080a2ef439e8b230bbe00b40228b051efa0f945d18a5d0aaa020471c82471da61d3c3ab868f0d2237dc66087290712148c290851f014202cc5974045805a10745508405177a1cf459185df09fe020c4f6833f0aae090c109874f0eae1d4c3b78cc10e521e7c28f88cd130e0a4c078830111d629747c580450af923ae1a68253119d233604181d903ba072c0e982b9055a2d0a10cc76f0bbe03ac66087090432261a454c4bf1e3521ae2f9829e8fcb09a411247b386160a7a3a6c03120291d2605987b314010c1e765817f060d15e6111822109d62c8226fc235011e3bd217fc6090cd10b867e88cbe857b03d4807428f8db214bc16842338a0e13ec6ac421787f2104464d414789d6139c2a34137959e2f44706412b869a04dc70f80f38c3e0b3a077cc631a4209046484045804a082c3a78df1048a096c2ab85010ea61e7c3b78de30eb2379c4fb81e50dce03bc10f804510d61d32077c4df0a420a543f280ef038500261a4834d067e020c4f580f3047e09241298255066a0cdc5798a4916ea3f1c0128e390f9e1d3c3ab876f028e2dec095809d166a0ab454480eb130e085c004409d8aae38e43a78df104661d4c3cf87550ef61d5c394876f0f9e096c12e8501004a0272095c14716f60d2c1a68b170c6a0a9c5ae8409151102762ab82ff0602177c15c8295000e03bc15e812b013a079c0f182de813b02740f888a8828f03cc1248af304aa2dd42ab825314923f1c11f8e390e9e37c411987530f3e1d543bd876f01061f3c12d825d0a02009419b89eb067e0d341a482a905660abc58b8a89166a0bfc18080eb05720a542f18709008a04ac0cb81471f9d04ae0e1878f0fca04ac4be8ec90af104ae37586e505c103ce079874914923e445b740f3869a233c0798b1711d6020c14782b9166a0ab41578a89033e2dec0148fc70f261d3c041834f119903ce095834d119e0d341a5863516ba020c07980251f8e03b41a7820b0e9e23363848217119923ae041834b069a0d3c4758b0b1512067c0148fc70e9224c410b820b0e9e1c2407580ed162e18d45ae4b0b91d60d2c46880830e9203cc58b82b9055a2cd23a4c099048e1d247c68b7491d70d341a588ea90d7178c4354aab8a021f1c71c4a678a3a14fa512c6551d791f9e1748ee08e4f182481347118caa116a0c7c4bf0982063a1d0c3a1207a0ebc5b643a18e222db41d0839917550e863888b6d0e4e14041d0472794ce1c445b68025206e083c3ab87530e521e7c04084bb0982028406483ad07ba3f145f947118e22289453384bb0db613043938bf915722f1420383f900ca2f643fe86551f611c9e20e8405206a2aaa388ca67004a40dc25f84bd0e4e1c445fc85050fce2eac4cd8b0b00fe083c3a7839916da1c2420280e907de2f123f3c71117f2141453380810e4e009481b84bb0982083c3a787570e121ca43f380650142032481c47118e221c9e25f84c1007e01045e4471194ce1c9c5d5899b161601fc388472794ce0204388d03d16da1c443f3903e8e23009481b84bb0982002438887570e4e2c0405080c92072119a81fc51316d22aaa81ecdef206f40dc2df8b6ca077039414250398baa0f7281bc3af14ce091c1d0503595362f12593c5090b9a16423f3c0ed01d62c9c4448bc48d3b1ba434e441f883e083a3e5c49703d21f9a235c48f08d51f063e587c0a0670aa470e418f8a520de20c6c18f031940c609a902f83ee05ca2b0c6810ac2))) (q (ReplayFast.packedGroup 6 0x19844e441df9c721d4c3cf850115ce3b5457b855513362d6a0b4c231074205a41d58a0c82d3077c2cc89f5018207544fd806502d2117a2ccc23107660e820efc41d080e28dc55c8a1a818321f450f801f0182119c4b48b670a0e16640648d9715ba14ac2ea81df0a962984284874117c5166606084670976130481c40c18976130403b80c11e9613ec385875101921c3c2cc853e918f179c14b488f86b60bea2bdc4bf097a15ea1fdc7f907f62dfc55d83f915362f4a1fdc7f908220fec5ff8a8c90fb075425d84bf1d220bdc210cfad087e113443e43f78b2a22f20efc5d512c507560e681db136e042c0b88a0703be12fc0ea888f1686231c1fb8ab9133e21f45a0818f084126de50381df03b612ec25f81cd03aa2a1c4db8b4313aa116a3d7c01f0f5d267e2338383133e3d2a4eaca8715362d0431689d50caa3e6c5a784051671275600f89c988ce01dc56f49b784620e840ed86cd097612fc0e686db087a05e422389750ccd231e0ef81db0d9a12ec25f81cd03aa1b6c33388c68bbb17741e0499f8bfa251a4b4c23107560e824a3c01f007e01a249fc0150475232e11889750741231e2238b42917327241cb489d917226da403c16500f11c46197828688bf12ec25f845e8dab2d6c4cd8af6891b0a2c144824904d90fde0a5814d140d08c624684bb097e08c420183f70daa201c388851316d22a92403c48d0daa08c41fb840300ca2ac41d78a608dab08c41ff8403091a15661598a8c8463123455c823116c210641598a9e891f119c1c182db85b62b62118c48d1572144c1188b69153d08c6118848d8d9a1b54242848d100e1ada246c559097612f4247889d090e1234465489d897a12ec24788c709262312403c947113a2a6c49f841b100d24fe55d8419127d251e20083ff127f0eb45bf489d97a6105c1d68b608e6702cc2ca85750e6515664a38969157222742ac8aa507ee2a7a44ec94712d20aa40ca84bb097e257c233874b127e13ec44e8fce92d312140ea81cd128e06dc403841b08320ebc5bf48079576100420b8a9f100e2a3249fc4bf097a03a41f7893e928f251c11f86cd097612fc36d810b035e0ce41568119056625a44cf888f0cce111c123824117c62c1c2b18b26933f12ec25f845d0d9a12ec25f86db14c2199c22349698d9a12ec25f86db00ca19942238e6b14c1257e32a8e8c928f12ec4a3895f091a0cd419c896e88bf198422f495f928e12ec25e833512c9251e25e8493090e257c2a2894712d20cc44cf494786760ccc4a3495f897e12f44ea833b12bd3af6543874b0cc22a92060c03f00820302741c44b1d053a862558f5c9ce70abc8194e69995a090469e4e23897a041c30486f90cfa1adc3718bed8b0216348024283865a0a0a302c60b0c0a13c2439c24f035a01ea12fc25f0d7e3bfa066c09b01991cfe33e8bec833b1cfc0ce4871894a062c711444390e221cc221896094db015c53645f7813617da2b4c0950ad208e2711c1f91c45241e73a89069caf030c00b4e3d85d23caa71dc52b0a52016c00b4e2b8db21b2c3324545887e15422a1c52b0a9514b62a284d70a850d1e2968ff8825b0d1c0964e1f8c3a264c22b82b30ccd313e1218247189d37f61ed828298bb33bc1208c5c9bf30abc8104b8583a62e125efc40d17bd36361338d8c8f671bdc798443382061eca180c67d08650bb617683009bcb13ec588406f826201ba558cb89156117060f48e5683c7078c2e04d8d8aca38aa59ec5951679293e2f68a4e9ae310547ec445183c61142690c3d907ae0a22036c13500d9346612a83bc99cb02cc7624c9b8166326a3e0c1f11e090d1e3e0834699a316540fa8eac997f207c3c88ae899371bc47624c97884a203a648c1f50b2a2d5a631c263050530ee32286510dc53036705836497f326fc45a84911369297652e8ee09647169414748138c3614da336cea1102619b45914bf3806601d25f2c4970fbd2f7e20883fb1b192f6e206840b07ee364a247c48f093212544f0484583d2079c0f2884496af1bd45ab4a538876117239dc1ed0e76294a5ecc0e505152f566bb82431a252d7622c8b5c8c2f1164801412d8c2e04b25aec4a916b92f261e783dc9487303452144c98c3e0b421f0c6e9099104b61f0812c95e71ba45794bc5845a1e0a34ac6950fa51ed63da841107f235c25dec1cf02e929261958284830306045244aeb95d63fb25d5cd190482322a5d1c255164d1dfe3bf8f62961f026c587427984f201d25c2c1d50dc52dee1238c8296eb174414542cd8c3e0b321f4c4b7096a0fa25b7c02501023c4a5b6c5010aaa38ea3e3c5010f8e083a5aec7011ddd2cd636886c70ccd2cbe37c8f569047148c4114b2399ca101c6db466d887a19b256ac49703d21ba421f8ad51e521322520c59514812c8609a8434962f1f5c3978f5a9617080c7fa4b059b6636542028dc295e73d643ec8fec95cb03146fc4aa183ee3c3a33bc1f70ced2a1654281b6932704d422b89929513182c3344a5d8a6218a45664a4983d2122c72b49f7892e07a471e49ed8df2117433549eb8a621874566455f8aba157c371469d89261a724bec5ff0d3924c6305851491d717b41f948cd8db21b2c33547c5970a37123dcc1f7022205d23dacd5307f6357235accd5081a3342348c69119c610446754691882610746e34217842e325c2028ca28a43) (q (ReplayFast.packedGroup 6 0x91c6ad44678dfe198c36e8466972f244c21f891688cf1bfc331902108cd2e4e4df85511321119e3688466970b401c1bc8ac11ec12dfe1d39007159d2dee21e8b799206154448b4b6789820ad25b0cd17048e090c6304b5b96f635da169c1350c5504fe09f862905320b4a5aacfd31be6208a5a8c4bd0f312a1e76c879894db2a1c5364b4f81222e82114ce711fce08a25a1ce590905005600a8234968315ac2784b3d839607640b84b398a122b7a598c03502ed1b9637786e513c52cae50f8ce6845314ac1144b1382363aaa365c6d90d96199a583c67d06791a0e07b868295ef218c48b810d112d27ee4fd84de95df0a9c356833c95cf1ac42878adf8abe1642188c56706212b76045831f04692b6628e851b19e9188e2c685810c450c461888236958b12ec1f84abb993e2ae631c8ca2956f15d459e42ef8e060bba1c0c70307012ac6032837e8dab1b5411046ad83f206da352c6a50d592a9671383ec8e4f0724393876095430ba477548fb85ae23ea54fc43d1df92a6e1498226858f0b1c0744a99883217d2549c5f5083a39ea341c68309e122a6454862509e12a3620e8ca293a7118c4ef845c8ca713ac329414d93a6305c0a68c368f8b3d3c3e24a879ca6302c0a68c1294f712ec53bc10107e11ab635680e894db394c6074a61990618dc6434a55836a01ea526ca4d0832106c6ae4a4d9aae10746bf4a3d882e330a51bc41d0836365250fc413082a103c6cf4627868e0df2311c6270c4613c250dc23b141b13bc14f4a078c0a0ad24fec6911b31194e277862a8c8f191c32980e893f70c3c060464d8d461aac07444318c9a197c074405780ae10c24fac09b115919e60ab8163018114de29b867893ab022405749d382a2052467147238e4601aa4e4cd831afa106c66349b78da21b1c33241dba00a076a4d9c7f1133f1d647a5499b89f229524c3c15b02d603024bacf1f018125a627d85011951258e0fc8189036d20fe2ca8b2a906f20e441b82d9107d257e0e981cb036d1a06340847a919727f4105489f89920b44293854691131b5c240487d8a0a2c42435c5010a0a33aa40dc0251b9e00940b648078aaa306a04ec07f01391fe63fc8c93048234923fcc243048e31922e3c5c71d6111de23b8b8486330c6411d47cb8d0212020c7c081031d0e4e0c68393012d1ee617c87030ccd1e9e4ac8951088a25523adc497091222ca218c4311e5d1d2e0e48ef08e830d3409980c0817302fc05c83dc8e4f044c08d80bc8e2b142475a46fd8dfa12a426a4709840604d479b46e3817a09b236dc2630ad11b5602a805101811b360d080c08d0f187422b86668beb17d43438cdf082e3332343c3ff080233522facf6719cd17ce04880c085df187c17745e98cea1f2a0a3c50f0d6209542e68ba31dda3a5c0e6814680cb0194536434780ca0d1a2ecc0651875157e032855e83bb01940ee459980ca2a822bdc0650f7115660328dfe82bb01940ae44df80ca137a260c06510d504ae032812a897f01944d9411180ca044225ec0651d4912ee03285f4891f01942f4446780ca3fea114c0650451117e0328eb28887019480443fb80ca38221dbc06515890e8603285f2872f01943ad410180ca04021c1c0651e650b2603282c8859f01944e9429580ca206a149c0651cc908c60328b1283c3019471241db80ca38a20e6c0651c0103de032868681db019407b40e980ca1b8a060c06503c101de0fb8a8f02e901961188077018212ec25f845b039a076c032810b02ea0a4a032c59914c2067c03240c180ee08c406080ed01d22a940efc0e5100d03b65c980c081d303b403b823101822e4c074841d17cd03a60768ab9080e2efa03bc29305ee0a4c07680c10d9a1b6c03b866702ce03a420380ed080a2aea074c0c105261b6c36680770cce059c33284c1097e2a0411880ed03b612f40ef888907de0fb416780e9002a17642778e89072e0a5455d8ebd152615ec53d8a990b320ae40238a3d130e009c1c14295898212fc0608a8101da00ac20e8b9b169e2cc45778bbb0b320ae40238a77052a0e0e040871483bf03b45e9841d153d01de149862d01da030436686db03be119c335807709f2059c3a5802b1d85077e32a81de85273a54060425d8baa4002118c0ed06c608c41d083fb07f21fe455c8975153d077e11883a103b612ec0e686db097a1c9c17b84af023205d2076c9690b3229340768b7f04620e8425d84c10a0a077c1ee839b076216c45ad8b791c72091c3d38e3083bf039406041d5863608da0c7ce39004a3e620b4c4ed09d2152a076c96901da166452640ed92d215644b480ed0ff22d9a076c96902d2257c032802301d905a6040807f0da903b655c896916c203b40608b5116aa257c1c1804708ce1c243a78de4818303044b485bf141903062df80c1003e08c41d084bb097a25a45bf850504221d5c39483b307620e6c5268b7916b6091c0ef80810962028a060c16912d203042df8b66818308c41d083b30182063c4b4810b12be123c0328a4c831f08c41d083ab0b7e05a40608b67151a257c0a4899e82d3232c21e80c102a2267c16a81db039a05e411883a11572007c25d84bf0db612f42238b2f095e16fc0b483b9031e0edc19a844303aa0974149889f048e2e5a0eac01f074a1d447c98ab707fa2f3a0b4cb6107fa2a32060c0c103aa05a4746801f0c5a) (ReplayFast.packedGroup 6 0x23541ee83cf1cb20c8460947b99bba401415987b891af17540a381350fea3974145488b839607640bc486d8da218645a04295806a022c7c88ddb052921a61b0831101d1217e0e48e44904b04640bb475f83663aa41de469d9cb20ef230ac5291561149e2e685c30a4d16e6365850b1d6115962d68ae5018a3fca296c8dd1126238c4688615104911de37c8e1114c1051e0a388d488a3237446b88de844711dc0604147828e0eb4228822310ca14b433486091cf62d6c2de8a6d05520acc1668ba310be21a443685751a0a0ae46a3452d828e21942968a6d075e16f2296c1470a1a14e4228822310ca010c73d8b5b0b7a159459a8ddd0a962d3c59783b70e060a2c1d583d50b7214b4166829915dd14b647b8c1b11162adc478414790ca14b40a384510cd218242fd856d10c6245c48e81ef0d39051e432822308a214b402181468a5b21942968a6d1cf616f2296c8650a5a2194741875f0b7e30a23afc5bf1b3233ec2808243007e364468e8fb50192022c3cc8cce88a33a641d688650ebe39ec5368af7098a21941118e7b0ebe29b42288af79906090468942d19c1a0de4560853105a11d7e432822315ee1d7c262886504462bdc228875f984235d467b8d55007e13e43af8259050a2cee0648b4c8ebf087459d875e85b7371461b8d9905b6341274cc8651cf62d6c26288651cf62d6c1118451865e0cb42284e8d848e2aea73dc0e11cf5114648c8863122e246c48e8451112d39ee111828b065a0cbc609c9191062245c6328ec71239136e6e28c371a0a3d2c26d821c95ef088c2a7452d8b7e36641238c8c88d716b474c422388d6175453e861f0c3618b44328af7044609dc74f852c95ef11ac2ea8af710ca29f430f862d0a5a304c1968e9e95ef1754432846b14fa187c316852d00863a7c19683b301a62bda296c5b10a5911ae2358a6d1cf6174443284c517a939ee13b831b065a0cbc5e2c91711ce23fc48e8bc5112d11ae432846b1d1a1536196854d18270f6c2d88831112e026c64f8c591cf6304a2a6c2770b9a15340ea85bc9d330314136446b88d62194746c4c51f1111ae1d7832d0b6221942ea83b3065e11aa6f0c8971062245c48e8de1122111ae632846a9d0716fc6aa4e7b89f63d2c707c51d1e31340e424809b116929b61318281063608dc6818234936729b412389b2950f2304110457984c615e23b2c00b203d0e865438703074115963278765039a0edc2b286048ecb14347078f0c827704ec3b24147828e1b2c2934a878e060d7c22180ff053d037e0c9806481a700d4543811f01a6037c0764e6b865e29861458a610501399e18d82349ccb15d44df4e538d621c72530c0d704d926ce0a68f528b6f0acc334453b94c2322a228c57503de1bbc24b84511cce14ec3eb86390d7e16da296cd75184226cc2964baf84ce2eba46bc8932016235a71fc61d14f938ce1a4834f050138a630f8a7c827b04dc1108bd1044604f47a24e1f8e06387a712c50d1d692196431844d122d149e6ee85090b22152c293864c8b7321b4434886710ca21842ba81f50b2a16e270fc6ff051537f62ea828a850337f41404a1f943e1ad269ac4ef1a69276e70f837e931326444c58489131126e62438493137124d627d851d126914de4ed85369b9b14146e64c45988a084a70fce49068d2a6635083b6952712041f941a58dba1b3c3314103835a069406040ff81fe040a2faca930bea106c54c469f8dba1b3c33246958a1e157c34f859088ef11dc34a4e1188862a6a704c3ef0cd931160168c449c03159c18c4dff8d7e3c1a597d005165d37ce0e483ce9117222c48747838f0623f22f4c91d11fe245c2f488969bbb13ac273854a988b00940148c449b9f009420f4da78d720cf26cac6d10d8e198a6c9c3ff1b6d23c643288f105ae241269ac4e90b21188e31181070c99349619582fa94ab0bdc70f411183ee044251bc415146d093e1278a548dcb1bb4372482583d220922c2c6ef1d0515fe2c2857f09e10a4e10a829295d707945754aab848e2aaa68bc1051c652cae0fb8ff6943f102c59546b59a2e287c35a4cb5996a107469a4d179b2a366c20d8cce96571044595443388660ad254cc4031532364a681c4eb00220892081c103018123ee37f8664911723ec43641bb983624ac4338909037622623edc6eb11161f6a340c4bb0d0130d66e08da71c2230d25a0ce8716812a4e73d8a931d3217d202dcddf084a016a34ac10103b90d1637486950689043621e887b021a22c249cc95912860b6449c4cf588c6010a454c8a901d10c9e15a8327053d21be437895499bf25542258958823b2e344b64115822a047400b4ccd8de20d52654c11b0226005a4a8c9430aa225522a2c94312aa15144a8459f8b3e16843028e2a992718a422d4c6f842a088c149c083052503de27584ef0c5603da235cd031b8211ac6ca412d91fe23bc48a812d1225319648e8917092e225a444c1d311113186287860c891f143c247453b8dd238fa151c4f9054614ea61dcf170e35306e433890905ae23d2605c0ed023d2a8614c8aa097ff1bc47bd4bf9887a19ec748448f891e18325f3c02d133522ee687824118fd1d6e5fc875b092a22ea5f1ce910b7911ae016846a97a7090c1238c6e979f3de43324bbf9bba376c17d4b31966231a25ddc56701d12e8e536824702992e861238c849737))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce2170c37f156200440c9413d87ae04f214ac3f105c1051e4fa8842827b051c09e8b78828f09f40a3831b065e0a5419685d50dfe04f44e985e98bf617a22dbc61b10d913d62ab87c689b72a3462344a9949a32ec51e8cc889173e445dd89e6889f113c6434295891609f414a88031c1a11842e88136852b17442ea848b027a16c423182948917118c0a3444f981e31fc0108c510a3a321c4cd8c7e887f24ac5c6890e88473cfc6ad413d8ba210f409bc1370baa01bc139827d084610fc09e8571098a04cc6e9817904063e9a21fc06f0baa08fc09e8c211aee355401084f5163a083a09ec5d5026e01bc1398423027a0854041843f1862217c74882030e821b5221fc5d5026e01bc1398423027a220a211c6ff119a39442218c6e85a309cc5e841d59cbe14fa09bc06f04fa04dc1eb85d50dfe19ac30e8b9716f104de037827d0baa16c409b81d5084630c442f82030e8215c20eac06f052a136c0ea413780de09f4168843f026e20947d3444184fa15c209bc06f04fa09cc09b443f85a2108e037827d09890b4603785d50b623e0414ac23f1aea30846bb8cf70a3a13d429f90110fe1085e48b8903112e245424587de840b12ec1f641cd839a21442208858826f15c409b8e90839b112c21f885282a337bc6aa41219ace18dc6b5406f91aa0484211806e8243048410b817702a216da090c21700de1c040a8866902421a7414a828b039a081214ac69d0242085c03781510cd2081c0e6c2b30d66218c14a8ba3136635da0a8c21700de054458583ab042e05440378b5d02a205dc03785d505662b8c0b48e63052a1fea0a8c06f042e1c040a883ab040e08146fe415180de05442ea83de82a301bc2ea81691bba085c2dc8f35040e38cc75084a9093a07347b2861d07da0b443368ed9063608ec52185bd02a2218a168c7b516b5073628581cd0a960c6c724421780de108c037812105a22b8c10b844f0b79085e03782d10406217c10b8c310e8215c4329421780de081c1d5806f07b20484168806f10be080c0bb869d040e06cc3828e3301da2b8c1428267158a225c48d88311226026c15982170882323234ec3d700dd194e168806f02422d6c26dcae3089f246c220891285a301bc168842385b617441efc3d905150e5e418809b112d0b6e1d8820685a3048416881d50b790b46090819f03aa01bc5ad83d907ae0a2c142835f040e098c37e83ab05b60a5648c857512390756431844f123506067b58c86824301bc79a80e107ae0a2a052d00705a101be0a3817700de16dc0a381211cba04d474880a516f104860528121051502960a381770232051c03781770b6e0cbc0a38201014a15b45fc891b122e319444b891d03d225f2090c5d1014b051c412814702ee01bc2db81d5028e02941458e5d026604d409088dd11c2237c46988cf11b20b642228b86824302940a381d50516397409a812101c22f8a090c0a5050209640a381d50516397409a813302ee01bc14a8c631d22136a052c8d50242051c3fa8be3028e08040c080a51661060609081470fea2f8c0ea82850242051c3fa885f02ee3ce40468181062316b47eb8ae4830307541ee4121828e08040bc81210fea1c7c0bb810b18620e5c46e88e11126233c46c86ef03d2184422283df04ea15a41888181099a39f446d43df888a18443778893021620bc1f281810faa236c3e1842307be194c190867d1685194e44981e90456042c47184970f020c6c4684397828e0a543fa871f03aa01bc44581770d3a09d41cb83211d9e08dc3298868872f051c0bb806f03aa1fd414a869d07aa051c0bb81d50fea0acc1cb8929113624b4490892f03d216542ba84970b550e5e0a3829500de3a441cb469d865e0acc748839707ef24a444d892d10662084497439796b63a343e2429590be05dc14a808b03fe2cc20eac1d500de0e5c34e8a7d0c3a0fda34ec39711aa07547c085bc872f01bc0a381770b6e0e5a02bc057079d15361598176872f0e5c140826304b20754037814702ee0a9c74288d51f02136e5ad8fe109b60acc2a88e8d12190e5e0a3820104ee2fe438f88d5111630c436a854d03ab0f4c0a3817710be0f6c14a806f03aa06bc53e861b07b63ce40468a8910d907560a38177035e051c0bb885f07b60a5404c88c10b920754140826d200e0e5c293ce9116f10e5e09a8acf1e8a089a0eac20117f2245c48d883112222c5c1f2406f80de051c445852680df01bc0a381d51cba04d41cb83f791aa2e5c2de439781c2075603785d5033e051c42f828b050a080438f817902622d142dc826c822f14a41e7406f828e222c42f81770d3a01bc0ff839703aa045c78080950ebd07560a38c3111161a740ff88d70c2a17540cf85b910be01bc0bb88f70f7214340ea814711161a740ff88d70baa05a442f806f02ee0e5c72e812f0a7220fc47883bd090a0fda3dcc1471862222c34e81ff11ae18542ea819f0b7201bc0bb885f0f7223de1e7809516251ee62ea81690d3a051c0bb8e5d025e235c4788b690f7123c672c839b132e0fc40c847b98a7217540ea87b9107f249c44c8909107e247a3dcc5d5028e05dc34e885f03fe01bc4458397077a121429c83f683ab1a742ea8ddd04ea07521fbc91112320fdc44b469d91ae17540cf814702ee222c42f8c3105160a54142820104ce18543dc850d11e20c7c0d9869c91e3) (q (ReplayFast.packedGroup 6 0x229202dc0e100b504be283817a812325bc24c88a280b70f6c02d809108b2153a048c05b0322035c1ed812f02ae0b94324865b01220d2411d40919c660a046ee867904ce024418c80e885cb0f6c2a7412f80b6064445c81ff1ede1954324865b07b62cf41ea812f04ea21a410cc5af1d6104be0ff8b3d1fce0a0413382e50569016e1ec805b1c66064406b812f043219e40488baf1c02176210cc05b03fe04bc45c8fe702e20f540c885790c8a115c7198ac1043209d4434831b1d9d0866719828104ce176440985670c0904be02d8e330322035c09781570cf2086411dc1ff04ea27ea10cc1ff1c6603b4048830f0326214c19e412f9172064421e81ff1fce05c40978b7904ea23dc15a405b9c66064406b88b903fe3dbc22d80ed0cf2086413a826301220c3c19e81931626128c02d823a843338cc0ab89fa83230f641ed8191043219542a7421983220f6c10c8e531c6619443228ae68433064410c8143171223547a680c914862f2c0774219832222e40ff817101ae11dc10c847700763a4c0a181ff1ede18b46e88f4d0d1205c409a813107260c9c2414219826a00ec10c447783fe05c409a812f1f9639c40a180c907560e641ea847d15820c9c23b848391c6237444988d915aa236a23bc483123a245c44b8ad512290c9e0ff86091edd06460c8830d887a0cbc5bc41919c66035c0c8867902fa042c48e8917112e31942e0429f9c1a011422d4191917207fc0b881311fce0f6c0c8829f1bba2d142e18e6b164d0a7e45c81ff02e204d40c88f6f026204bc1ed8e2b136e11dc1d88d35075a0fc42fa4191917207fc0b88135025e0f6c21e869502d20fc47198e711ede3f9c15a8327053e0c340c88559095e34cc2fa469583fe3dbc31681711fce050c0648921077637641c0869512a124861ed81ff02e23dbc715812f1fce38cc530870306362d9a23bce33065e11da344c8f5148639843fc41918d120642342c68511691a5647a8a430ff213ec34a88ec922724e47ee46858aa222b2241c8f514861fe43428f82832306441cd848291730f6445c4315812203fc18a8a1a91730bcc21dc2d5087a3e22163c26b058d0c5e18b843a8433086479e46958fde01aa29ac0590a6a0f541be4105901e09b42358dd48127041404944758da21b1c34a4093812611d445c490d9af633140cc8c86920b18fc76b48f78612283473c472386b60a02342c7230f4908ee0c88e5904761a1423d48f597a631aa478c2111f263732474c5b31c3104260eb8109017d23861218c7091bf38cc56f48d785e60a2a465c087018d226e12a888b8ba22662436c4031aa5186625984b70972271a1fcc3f90c3108a676f82288e671b9c3994859887a287a0c7c247031d1b9626186e480b7002c02d4229967a08a2429c4a31c45158628785608f8b0b543e2483f804a232a419cbaf01d10b9617280e8862f1b2418b45e98bd230aa090c1211ac520966bf8d730c6e35ea04bc187012d1a0627688890d011fee0268bf287eb370c64e8ce11a620fd46d547f599c2370c2048db2835706ac0d1c1a3059d088e214842704451f5666584151b111ee600780311c110d761ae87068dd31afc2d546e58dca1ba437989e4817f02fc72b47818b2e1654474473b8a3a107a36ac4bb1cc50fe66de86d4827b04f41fc46d59b1e10046d146199b9236742028db88bd330cc6138401185907560ea8288827b2f6c2f48417027917a65ed8d931b35113e2278f0487f32c145ef8d9f07f236ea2cfc90503de29022c4c8f510ce249c48481250e75161e1ce8bc88a5b0ddc1ee444f9d6e16ea1d0c2f71d290c5e36886d90dba22a214ac2e91d2907562358dd915c904f62008d8a826f0f4c1bc4021804209540108337027a09f40ea8137087a116414a40218ba200840ea813d00de11645bd42e58ace0c5c49f84c0804304f40a181d50c5a00841a882e50ef61d542ea806f087a0f6c19685b108b20cbc18d852d040209dc1a4859f089e26dc1d0815716a2137c1d480ee87430c6c1a4874b07420ad2227c13d03aa01bc21e832d08b20cbc18d85e8852b0cd43c040218ba2075409e813708b210f47c481d5027a09f4037820104ee0d2422785c900420c7c14a815709be161a010c13d04fa1754227814307b616c41cb8020852b01bc22b8201069205c4097829510d2161e5b088d4852b18643228294889f094c22781af027a113c3828966889f04f40ea806f08b238cc2c387b9089d161e5bd806e889f0f6c38f85d5027a07540378459087a38cc37f80450b3e0cbc18d85e916cd07560ea813d02321f520eac825089e1fec1eb8587026e1b542b84021990e31fc6078c5109f2008401f851d03a9113e41287fb0fea17542278589026e10f41eb8f88904b0cbc3fdc5d10ff5037e4ed80110026037a3fdc3d70ff609f409b843d0f01200e31d863f19551fee1eb83d307b61fea066c1f30199051e0a38ef91a051fee1cb8de0889f0f6c2d8844f072f0e5c46a47f584a604f41ed87d5006a3ce44ea808700de38cc33c47d5827a05dc21e87d507ae2de23f8c903123a245c57988308fab04f410083d71edd1ee601a83db04fa275479c8137010e19e23daca991449170637485c085b325244b682d912751e064818c6515051d7e6ed89668be7023c2f9471f801e2e0a382c0ad014e376a36ace0d08b51a760ab8653897a) (ReplayFast.packedGroup 6 0x49e1ea80e280fb39d437a8ec912562264433878b1022375c78381270f86249448086bd00f907e61ec80a90eb60ec405480bb04ea09341ce8da6817702ec12687228177158c12682391e1602a432c805b1db23022054c5630ada14441288b4f07620d3c0fc80bb018202a421e805b04ea0f541ec8d3b0d5a042c02d80e30aa21622288c251064a3c2a21ac32d0a210df621b84350a620df22a3ca8906cd14fe1268ea68a6b14d437786f1131514d64de86f7131d138e6b887f489c33944466856a89630ad460486348923095403743a5874a0e6466c83ab19ce0eb467583af189a21ac1e1c0811c72201c2aa8247114a124476a43a984a61c8a1d2c5bf19a90416020870d1f05014e407846b00a6041208bce8b022e151a0eec01700ca377c53f81dc87173f545fd43038a123e8c14b854685d709b4124828a857f016c81542bd870631a214bc65b0c922ce20c6c1cf03a627ea071c05b07b6038c4304149831a0fca092c02504823e92071c90b0b3e2422069c69d01a5025e71c87570e521d3c6fb80250aaa02041c58ed501461194258406b84da1b8c0e481d71145019e0e481d702e9018e27684eb0dfa135424e868a800f039460c800719da0524031800719da03247f4806a80c7018c0928d2a80c7344404b8cb300ce346c0038ced0192038c0318c1881c7013406ac0331c35025e0038ced019204946958097052e306204bc0671a3600e40038ced00b62bf4271804d01c603540768017012e047a14bcfe9029314d4691412580ce346c0038ced07b62362033c067057901ae14b8d2a80cf019c69180410a0e2cea033c0070a6a33b2031cde5029201aa003c0e5042a032460c801f000e34440928d2f00c6346c03383a50ea20ea2033c03f00cd018e17587570e42018c5c48cb2800f001c15f42eb875e319c71c82ea857f085415f8d2e85d70eb4696400798320bac0038d2a85d70f6c161c6570a9d0afe09282bd81ca306214bc3db0a561524697829711b2346a14bc4111ada34a213fc43d00dd0876012888f09c23b52092c0c90a0a365c67640f18a0a007c108406b8bfa01aa033c0c900cd001e7a587510e1e1d3c3b78de3003e13ec16a8aff15f6001c13f8ced0a3a1ebc7a386e1043a14fc09281eb0c221bb42cb80b11c861da43b6876b0eee070c36282bf01e21794181829684ff001c7a587510e1e1d5c390874f0ede37d400f84fb04fe0adc16182e905d6342c15e8d270786348c64b8d2910c6246c0a5863712750f0e4768fd306de3e0c1e18fb684ff08540038f4b0ea21c3c3ab87210e9e37d400f84fb1bb2348c4768fd306de3edc75f87b70eee3d4447740079e961d5c390874f0ede13ec7f48d971a4633b46ec82b70586342c15e80071a4e325c6944007803e019c0358007029609fc49dccb3056234ba3ccc0e51ebd1e5e3cc87570f3624ec3cb8d42927724ec1d78c7c927724fc6a6893b0a021e643a9879f0e9e37dc1cc83ab1a8a35240408dfb114a1244806493f875a350c77b87998f3231f471c8d4d075a24fa3ccc0e1075e350c2838a3f047e0ed46a682431a1a022c3cc8b11197124fe1d48d4292770ebc63e8247075a3532497c03102ce3c0a34ec1630d39181627d80410c091a7602d869c925b3044334489b81ca226a494ce3915561d4426e8fbe915300bc5d88e1301b2117a1fdc02f17621e6404383fb10510e4e4548392924319d44fb49159d2a008246dc1d1030a38ea0ffc33b03fd2366286854291a700bc06e845e898f131c06048b9936e1ada452c025157a2132447c5051302084202bc1d700ad214e088889b10a5077621c84350d921b4424081dc90a704442e884e500de01e41ce888f07ba214c100828515ca2b347af8135114700c40ba488f82220b6c5ba485382222dd2288c31b03250446072811100dd0c661f8813c82230f64429811105aa0c62088c1111126044444783b103f2144428784e91146062c0c283f30279228e15681b691270394037488f81c20442429c0e510670d6c03741118ba20a2c1ad8110834711ac1ee41118ba20a145ba83b5076201bc08880770c5504460fd8349034601c6018807102aa04423f7c3db00f1111622283e48f97016c4374783973631fa3bfcf0d10651cce61f824318951a563bf8ae88d1308fc037458998361622315c07900dd174e32e85d30a9d181600f8ac68be305bc74a4075801e004c03a40c78092031a223c375087104260e88108874f079439942e7912a1e0c48742a187aa0f6416a82a10c0a0b9c2f883a7088d17c616a90070be1181602d888e8be3016c54f8f88888f016c2238f888b87019c3f788ec8b83016c231411d823a25322d7c61d13b1159e64e818f1b550c061808fa30f9514de2fa84cf0cd9131e2148a7689071adc73b8536843f147410f4333885a14c42f8862a864f0cd471941ff86660a0202dc0e501c2016c08c81ff205207fc22c843d00b60cb45bc41ff80b607fc0bb8b2b05aa12141ad8fef1fd507fe02d81ff117239c47b784cf0d59016e072832700b601bc1ec832700b607fc13d867b172e3e9a193c0e506b60c9a23bcaf91a2e2c82193c3d9064d0e4e1a3837e864f0ab402d81ff1ed240a429343199f0e3faa11dc00d0325016e02d827104f634845bd41918102403202dc0e500b505ee46988dd11b2234446d81f5098d024604884950926))) (q (ReplayFast.packedGroup 6 0x2430a40ff801203fa21ac00908e9040e00481028863002470843b7801219321c5c0090d490e0e0048678870300244c3434f8012189a1a6c00915350d2e00486468693002421841db8012076a032c00900c90d1e0048346868700242ec433f8012157a193c0090ab10576004815c863b002426f430780121302177c009097d0b5e00484bc859f002425d42c98012117a14dc0090fd509ee00483b682030024080427580120e0a135c009059d078600481e084af00246af40ed801203b2074c00901d1030600480c0847b09ac297421d801229ea108c009098d082e1c78ae483df013c26541158012068408a81a900c907660f7832d03b107be0f7883103b2246c48c891d122e1b94259889718ca20847a187d10fa6202410588ff068619d434d86990c5e23a2105c31d11a907be48b805b10c607bc76d81d912322474372827b11aa13343eb880104ea16220ecc903122e3be4249891c83a7125c0f48f43102a3ae201fc419007d011609980451d460bc402d86170536074c381820114aa0aa415382ef07022c2411484470e2e384c13582c904ee110c21a847906220f720e9cea30552187c178805b0516175447d41cb8da21a0a08fc00900620e0c0af811e834b13ec39d4173801207dc4ba410f826615ea07dc2030ec102ae16b87da813b00242128a4e8107104420983a480870174037403f882e0e9201bc2810bca0a12004c6bd1c66020c004825312bd00260418257006e00240ec86cf03961b7401f8043179e19ac34f817101563f7c632404380861b3c36b8009021e00fa021c083006e00240ec81cb1ef205c40558edb19e900fe0418037001207640e58b49007e010c04e8f790cfd010e01b82570c121a7a01fc083154e38cc11f8257006e002436786dd00862f3c34f8a21055200fa021ce33047e002404e85130bde3de40218a20813b020c553803717ea0ad42048fbc8107095c01b800901061b5c1a586cf067e0d341a48fa917122da41d6869f09e613a435b80fb064e05cc5a48be914c627bc5fa8b2517de18e410e809d05721a3c494897912f60c1c4554173864e00245c486cf0dae043e1d686b718ca02ae1a783491a4100de1578036808700241d78b89007e1a2c0d28255156500fe00483af00862c043ab872909f6007c1a5834f007e2c9452281991f1622945788f7d163d00fe004803f0732002428983af14c60d9c00786d703a61204475840314b100fe07584fb0012144c1b3800f010600fc36b81d316de1a2c5d3848111d6100c5ce4043803e00245c4825706960d3c5568b2914d203ac105874f0eae1cdc39486bd17d206647c5810f127a2c347be8bac806f00dc7e08c051f5229cc021800907860eac5fa404380120e645db4037847a00dc12b80430156289c00f8fc117f60e2c1088173041d084612b834b069e08fc123824314d23e145864173847a1d4c3cf8257001215f434983ab17d102ae12b8083069e0d2474a81df0502016c556823f0f3202ac2048793171e162c5e3874f0a460e2c39e8cc10bbe2ca2021c23d01060d3c1a4851d02e63a54140805b02de08fc05580430b6218dc7d941739f5205cc4f8802515a21d4c3cf800906960d3c1d683ab145a28841e189d114263df450141a58d3a28e20b9c01f010600fc11e834f06920844385875101921c3c7908a66806f00dc0b980090072069211ec25709f629e20d2c5b104ae020c2e88bfb1566301427d8e0f10f900de0b985b1001200e401b8019001a0d2c1a783ab073206942a985550aae08f457e41a5834a298c539841b1471069612387c682e705cc1ec80aa82e705cc16a843d06923e220b9c009007200cc12b81d90396010c0b981a51db5095e0ec86cf03961b747ca83db00b61af436282571ada010c26a843684af095c3628f9500b6076436e83d90b82010c21bc4370841170632a85c084af3e541ec8667001214347ca82571c65199e33386c51f2a016c0ec86dd0a52294a2e0c5c11f29199e3628f9500b6076436786dd008610dc33388828d8b1af47ca83db001214341b38399001e22240b483f28d7b0eac004469d954e0f0c54a468b8732002233fc1711c6900267198009047e37ba329c0eb021d14ae2f68f7e827714ac09d4625884a3f2a311c1991871138e2718d710836100c6db45fd83ce25c22e1c6b5146e216420c8dc2808301042e145e587b21792093cecf024d179618d832f065a09d413d8bc511a9114618d827b065e0cb41ea827507b614e41ec8bc508a1167e50885750dce1ffa2c4c80d11cd1526276829d044d14fe009800f1c35049e1248126878714041e1418d83a20632298c27b106514467d4869c88ef13e47e94311818a0c42226c45508ed02a624980a8888f01443f240578db2015a1f0c625088d09462b1853e80fb0f6c03e41f9806a02bc0ddc1a91f521b3204ec247013904fe35487b4824f0d2443441119f52194a05dc0a5159d02a60f7844d07c101f6072807d049a20cc140807d049a158c4198f8d00b6099c03780a916e61934311900505f502a6126811100fb016c1ec846300fa02ec13a8267069e02a421e822b0ada1be41ec8bed01d219bc33f83d501c6154444c8927060e240203ec3b10152016c05d827507b2098c21e822b0ada07e47d0807d04a2049c73a86f5125622646eb8901027e06ea128c907124501f602d885b00fa) (q (ReplayFast.packedGroup 6 0xfa2015c02b1476025e159807a8057042c03d802b14ca025c0788a6b0a1627a432a868d0d6229c420c8a4b1ef20e641ef8a5708c614042bb805b0b620f7408b90010e9503c60158a6501e2294409b8419149504de03d84b91ef227cc1d6839906de29c452b87a30f564062078c0970056299403d84030832296c52585ed084a38b4784409794be00ac2078a64805700ac1d58a4a805701ec015841314be025c53586b313d1025e27c83b1073629c452b8bc1203101ee04b80f1036601ec1d58a6480f7025c0d981371476106c03d41378366025c09b8a5b01e201ec1d5840114c904de0788097026e06cc538807b096a12cc16789f307560e645328a57081a1a4c80c8a5f0f5a24bc3e6819509350b3e04b81b301e23e6c535813714e20e6452b9019133e1ec20d9c3af01e3025c09b807b059e06cc5258b77080a1d3c07844059bee0e7c1b9d01916b106ce16781b3026e01ec20b84050c122fc45e180f10e9e37d46fb823720322e2c0498ba8859f0dcc50581b316d6025c52582cf00f6103420d840116ca2a2c2088b5e86e70b3c0d9807b06e6105c20285070c12288c5e184119f7224bc0ddc04b009206ea1b9c07b0366025c20b8a64859f06cc04b82cf012e01ec20b80e114c90b3e0708a4a83b7023404582ce8367025c09b807b07660e6c5388a4b14ae40643d88759083a28ec04b807b080a104452d8a5f012e01ec0d9892f01e227ca04bc37300f612e4213809703b618242368b6a83b7025c1b9807b03b60eac169839b16b1076e27e84110736408c5d2409780f60dcc27e84b908de025c2e581db07360fbc5ac41db812e172c03d837309fa101420e84cf0736076c8118a96899f133c2d185df095a12e425a84b307360f542518b9f10aa231404d875c8bbf133c2ef4471897212dc70b41db812e172c07e84cf0b4612d425981db023602fc1c184711369076e26785a31eda10940ed45a3897212d425989cd0946272a0edc4cf07362b940ed83cf0b46177c19b81070e21177e25989be83b7133c23184b3079a076c37c89be8b9711bc213807b06e613f45b58507080a2f0c30b802720460d945d48795012637d411b8b8a812f11bc213807b06e613f404c8137012e2dac2838027080a172c5e141ab81ca06aa2e5cb6b077a024c5c5850907b206ac5118c0d046d06ae4978167105206ac3a64509896a12cc2778503871e26d2277c4b9096626a204bc4b90966133c4d4837308de0e6c1ea83d3203a133c2598097116a255426ec5750136215a04bc4cf047e37bc11f809716b1134e1c08e9488df109c1b983ab097211b671c874f1bee0e241cc8ba8884f01ec1b984fd09721a4c20b8401083611b42138b5f07320fbc5cf446d881a105c34984fd09722d941cc83ef1749109e1b9807b0d26121427e8099097211b423784d30732109a269c4b907322da42748f7f07de2e02237c13716a6024c1de446d8d2612e425b8e391daa1d3c26e85ea88bf09245364427952e0fbe123875c86e704dc03d84b9096a12dc1f78b77084e2f841d58bf10802106c5e68ab516d20e647cd84e917662ff47bf8081070e2e543d4851b0f420dcc7c1803d1cb628ba213c13707de2ddc09b807b081a0eac5f843ef826e01ec1f7841117c1024e21283c706f6186404984d300c90fbe09b807b0a06408c2028bb3179a0fbc20b8bf087df12d425984cf08da26d2127c523049d0b3e57a8deb16b1076e167845f1cde109c23780e8826f0eb430a85f300f609541ce85ef076a292c2ef8a8b07622dac80b87a90f4204dc2008b5e826f04dc5a981db0a12202c5b841db826e2d4c25c84b710160dac5b885170b9504de07e8f7f084a04dc27684ef09d20de41f783c90d02076c268845a8c2b17bc03d85032046185230bcc11144518561da807b082e0ec453245f3875a01ec1d885f30c13104481245f396ca10345b545ef875a0e7403d8b59082e0ec45d441379efe109427681371a69177e03d83ad083a106c1d88b6a8a47382c4054507882e1074554407b80f6301c1d68b7d076a0e7453a8bb90a0e408a127c4ff06c901ee03d8a750a46147c5be407b80f61d3c6fb9019049d08de25c84b7202501ee11b801f0a02083c070850100f600d458883a48a47148c1d78a7485a712e45158388846f28d411b8a7505a62df4291c3ab07322fdc1e18bb885a73bdc11b8e3914e908de11b824f873e2ee211bc02f01ba12e425a84b70aaa0e143d487a11ebe132c5cc803d009a0dcc2918aec80f708fc1218b1500f60ebc0d7824f16fa00fc5fb4127846e049c18e84eb09de04cc16945d980b6179474f400780fe020400345c18c7230ea2d5c7c11d7628022c4c0290e6a084a2bdc13503ee05cc451867a8abf10f42a845598aea16aa2a9c27100dd0b0e2ea82c289c71a8407444c18982138c66e83a48a5f091c39944df8e3623c2266cce3048e311a1efc3d7066e0cbc1ef44c7982e188c60a44c189c61fd41d2840119b511d625e8f0c852f1ac423a400980120a5a0eec00903b912fe0048c0a857b002415e430380120c0a1fdc00907f506ae00481aa81a7002406944bd801217ca1c9c009072512ee00488d2891f0024454447980121dfa18ac00906290b1e00482c688eb002424742238012088a22fc0090da90816004820481bf002406f413f801204fa170c00905c1111e0048ac4886f) (ReplayFast.packedGroup 6 0x17b47318f7101fa04545ac8df716ee077400b87f30a0237ec1bb819a811303c403d4087804e01ec043808d01120a6c1558f1d057a0ee40ed8b5f06ea2c6215ec4b9096a12dc259847d138a0f444e742b180f60ac40dfcb8900f6009c01a8f0301e32d7c1558b1901e206fc3df42b1835e009a11bc001004e06c61d78b52812f025c11b4115804e00d403d82cf0bda398c07e80170562045433d82bd009e113208ac035059e06c478184d5022a1b2474042cf840607f4781424f8766009a11bc0270766093a015c04f00e5000e1da8be0800300ac09b8027076600045b28b6b03721ea43d083df081e2a2a000c027073e0ecc0158001000608dc5d240038f461eac25c84b5000613641c2423788162ea2000c027073e12e425a84b7046e11c41b6836b000a000426b83650f2a37dc1c38a1501f22b4a0dfc7ab0373009c1da839f06e62dda015c02b026e009c03d83b5073e2ddc5ac90190f521e84238880b15922b2c5b8402b8892009c25c84b706da00f4265802a826f0ebc01340ab81e2009c03d80ab05560ebc58c40ab804e024e1d78a8a805711c411b89ff026e2b2c03d402781560e6c1678027083206fc5eb84071786024c5c5802b17d6202c3d287591bc900ae1678027083206fc5eb84071786024c5c5807b005627a435881b906023eac3d2430180f611c45658ae0804f06fc04b82cf15522a8c1ff8a9d01262a440138301155d024e04980aa804f0b3c27c802b004e148c1b2430180f6025c0df8aa3027f04fc4f441bf812e093c16740ab812e0b3c05581bf049f104c2058aa8837f02ac04b82cf037e2ea420c8a96837f02ac180802b202e37dc3ca8097059e06fc1278aaf09f2408a127c07b13d21ac412741bf81560b3c1b1807b083206fc5f589e90d620ef204ec42515020f2c04e4301812e0b3c5eb8419154506fe16784f915ad02ae055849d082202ae1b780ab07d206fc251848500f617ec36186c109721aec25989a9137e0f4c4dd86990b3e207c4aa879115d20cac4c5424f812e0b3c0158a97156a13fc81141bf859e0d8c0df84b907a612cc05588bf00560f6c427809b12ba162c28483bc837f02ac167836300f6093c11f84ef1d9a0e3c1ea83bd0a1e10d41808f3b08f6074405b85ed14620f3c19881bf085a1c7446f8703067906fe36081bf096e12cc4c2885113ae0c443b389768663143c3538581068e13c2127c24f097212cc1ea89a8849f0b3c1b1807b096e12cc12783dd071e0ef4287833112c210d423d85ed0d6231842c8861d0e060cfa198c3dd059e0d8c1c78d18849f0b3c1b186c3097212cc127895d12d6252441e838f077a15b47f8424f849e0e3c1ee424f81560b3c1b1807b0bf61b0435d84b3077a15b42c7824f0662278c4d08cbf0d2d0cc63618ee500f617ec36186c10d7612cc4d18e410d2d093e36184b3105623247f888ae815701ec05583d3049e0cc41c8888c866301ec12786b10ada02ac1e983d50bf61b0c36084b50d7612cc4ee885513c23fc434b899d103a0cc44008a1112c9093e80e80ab059e0d8c25a84b30a060ef20fdc5d701d102ae25984b9096a272c04b80ab07360e7430c82cf00f606e40fd8aa907fe102c54e8aa307d618945488339049e27a455741fb896612e425a89cb0c320b3c03d84190826101c5e18bd707d6189419c8b8b13d2093c5f541b9812e0b3c55a841917e102ae25a84b30972272c0c58619012e0b3c1b1807b0bf61b040dc84a7139a12941de8677036e15b444381fb1ce62654055897e833712cc25c807b0bf61b040df81b90d76062c0cd88be86eb1dc4078436f896a12cc4da424f80560b3c013824e862f3a5c1a1871c85a71a841a542cf897212dc25982cf13620f444d242cf86de0b4c545802b059e0c5c5b5819907d10c5e25c84b5062e0f4424e89a6862f0b3c259807b05a60dbc01588b50d6626fc25c89a907362d641d883d307aa405c5bb89bb0f6213742b9875918890b3e80e82d300f612e425a84b3059e0c5c4da89a908fe062c1e383750ac20ef218bc36f08390b3e1b784b9096a0b3c0fe81b703161012167c2d316a60dbc547802b00f612e425a84b3136a26a423f818b0cee06dc0e483170a1e142c1674317872a28c427583e1079e0c5c231847306850b4e1b7807b097212d425b84b30a260b4c1f784850732109c4da89a9136211fc0c58395146206dc1ba8df2884f0b4c20ec1fd036e062c208c4b9096a10161e889a687df0dbc1d582d3032a00ac5548023075a0e645f88ba9048e405c7018abe85a700ac1d6839907560fbc1f4819917e20b4c5d443ef87560e641d684b915522ad454b83e9093214041f743e9897212cc45883d111690dbe015810b080a0dbc03d85fb0d8212e425a81bf03721aec25989a71352128424f88b1033626b21b7c3e9047e01ec1b78b89078e2d6420883b116ed10460128501203229bc3d843e980f62e2425a84b307d22ddc1238953093a2552202c02b00f60dbc5c48405077a12e41e38910880b09541f4c07b171212e425983e912aa0f444a743e980f6090457a85d10cb10dbe03d836f17122d4a1b7c1b307be1e943ac8e3906de2dda1efc4b9096e08dc1b68a0b007a0f8a167c2cf16ed0dbe1b7839d16b10dbe3d187ab202d0b3e5b8880b0f4a1d6431941b3971201ea09bc80b046e28a208bc52915b601ea078c5e701ea)))) (q (q (ReplayFast.packedGroup 6 0x401423c806a8347054405b85d116ea0a1416d81a284331d3c71c415184aa08fc0a8421181c22f543ba83b3036210646b94043808608fc108815182a235da108c05d092105460a8856d01fb0ebc1d5839901f9083e74a806e8417082c1ee420d9c9209ea104ca8f12cd07762978733048232da0edc3db1c49072e32f835c8387092423c41bf848613d20ddcdf307b906ce6278c5c80030eac0d880011ef206cc1d7841b1909000607287fb1eea180402e8f7903660eac1cc89c90362008c1238a470eae1ca40008abf08363592000c1b1148e1d4c3cf874f1bee091c2828023013206640cb890d168e33e46b2851d0aaa063c5b683891c623b542ed88270b6a000439641b98a02091c45241b3875635fc1d78c8b073235ac1d683c31b0506c60d881b3075632ea0d9c1b3198e0ec40d841b38362147c1d98c42836306cc62181b1037237bc65d41b98366310c66183ad198e0f0c1cc8cbc8363091c0d88cc683670ebc2df8cba8363090405b8cb0835f020c65a414b82fe08b412f41479de6209a0a0c1c5177902de03e824d16ea0c6c2e8824d0ac60eb403e8b7502820ec41978d35169e09441af8659016e0034108832d0bea0e0c25f41418ba201f41268b750ac6214c03785910642384c05b4125849211aa057c04d07c5015669c8241194d00ae02d81350cf639340ba804f1c261d3200ec3d90039001e06480070141007601583d5003900ae02a802b01c217941ed80af05aa067c32b87231a6636d4133812f055a04943e58fdc824b039429c80c9148616f40778d790f3a1cac0a0814b0a5e1ccc0928cb68283016c1ed887b10fe22046488876815f224c02ac5e500a30f645bd402b8a4a0f6c7e1401d87b609c410c400380060abc129802b075e0072015c25307b6123a001c25307b6123c1d782530006007600e802080070d6c2ea802b075e0ecc1cf83d704a6172400188130ba21bfc1ed82f70a2a120c02a80510692408421087f080ab174437f83db0a2a120c2db8663087a1fc2028c6d10396122a001c3af073e0f5c12985d50b921bfc2e883db0a2a1c8c13b826904c616dc0748003008a0b1402840038dfe17542e883af04a614541cf83b307ae0f6c2e4872304c616dc33180e904d209dc17b82ad00a20154001871f028210a42fa405182061c7c10480c105ae0c4c5838192803b03e42ea85c90bae0f5c1d9839f00de007405680a7035e1d7c028401d815e00741ed871f1182034c265814708ba06c48198220836310f413b8b78828f10f422b80451ce23f2c110847d04ee1d6c0d940af87b6199433489b700ca06c44e9861f0462002c0088273028e1d7c05741b387b615143428035004d06c633289b70c3e31ba028c0a7015a0f4c1d7845d122a377c08183db00a209a446541a99b0e1eec68e41a185a201ba015c02b07ae068416a82f51f1100ae1e99007075e0f6c01087fd00562a0422b81a883430f4c80383af087a068401087fd0351068621e82af07a606820d4ca7d13d600820d0c5d508cd066e7bc866882c315fc35b415780920f3a039c829005e01cc5d880d904d5051e0ab816305ae14440fc80511e0104de4aa88a112823c444ad411784061d0208ac08b1e91044681d806e80770e0c1c0803a81fb35cc6bb8c830786358a078c50b04f6152a06ec293044902ae1328234812f0a7c71e406994c201a4140407180e20a02000c00111d1024e0008816811b000477440898002070a043c0010fc501ee35484e28097012c73f4069858e0bea01fc8590d6a170c01f8ce080cb26dc218405988c218aa01ac845028e3be44c888431e8603343e981bd1e59009e4df8849116a262c4aa86eb0bee06f4587401d8c06181c74382d30d42174437f860707b6180c743834301d2110c30d9005004e0e7c2b5824b01160ebc4608f490039009e37f8e8701d2186c2e88027073e2d02013c3db049602b45d88873097601ba00ecb4b0041000e05680a7035a095c22e40018002045c00140018002007401340038002009c001801d8b7e06c2001c5bf003a01ec25b8059026e093c59b8b6b00062d7c2128625192e23e45648f4116320ae44794003880604dc5b880031e961d3c3de80aa803b0abc03d400380ca0074000807b00062874507824f14460ffc20c8a190a5627e2001c06500d213e400e8027006a037401680030f621d641078b11047e0fec5514003803a009c1cf8ba52032000a01ac001004e00d40438a911f76059c0dd8764810f00040328035004e10641d98b8a80d300040138b9103de28a2032c001004e01ec02c80651ef22d4c02781b91f761ec454587591bca2dc2032c027075e282a02cc01d004e0ebc5b2403583de009a00ec0350826000401381b1026e009c00e81ef1415007609b801d022e2dc200ecf4b00f604dc01a83fd16be17b40a5801d097212d425b84b30e9e1d5c6fb87210f92251c034845315920014207862d041a2dac5ac86af071a15545bb4035804e025c0498097004e01940d480351db2057c0d981db14161ec400f8759004e0ed47c98b76806b009c0d4807b037e009c01a807b00b6057c101816100b2005c07e8b890111016603d8b89046e016403d8089004217b42968e6280cb025c11b80270562021c04681a100ca3c02046c0970562016c0138035087a021c6ed823700f6044411f824f036602241cf81b9076a) (q (ReplayFast.packedGroup 6 0x137a03ec2ad098d010628683db0a960b9432588d90ba600742f283ab075e0e641ec80e516d202ac4b18871001a08340e1833b14c1006e1d680411b0203941d78c89073235a410e83ab0192309400d8f9b0415010607283ad184a0ebc644801b075635f410e8d8307aa032429c84f7030e01046b0807d080235ba10ec3ad055e018c6c083ad075e32240728c25003603245c481b1075635f40cc83991ad2020404f87290eae1c6a105c0811afa360c0d88199013e1ca43ab887c83c708fc0fc830f1cb103d607a88c68393036c3ba419f8a02084a09fce4903c504ee1ed8918824310d4287831682230f0c09040f185de1302031c19f0baa018a03dcb89055604ea031c06302220cac03182890a16171c1ea83d90c8601ec08880f1043a14e419a885b12321e0463287f718362d5c4844111858604fc08840f18586142c2a182a90599018e327821d058604fc2858e950b8e150c2a580f100de154c294826f0d420bac0e48243041a018c1054243864601ba10ec243043a093e129823082770b0c09f802100de09cc09d4243845a087609f82c30a9907ae0f58f22839707c40f3882c82ab02dc0fc407d884a090a034c255111609541ed83b102aa039c06b82af055a0eb41ec85f5007e01a40e5821c80d305542f2807d00b60f6c35586a300d105561ed85e50b260b542b689190e8e240a034c15500d108de08c8b2a806b080c22a8f68804f31940138fe5006a1f7c45641bb8e0608da08ac0db022902ae29480ab036e1ab40dd424b838609b45248288835f016c49b4077823201da066c497019905960bf81ae82930464817412f805624b2024c24711c1004e38189de8023004406a8012805b03040808148802705940978e9502ce0e9458887570f363694016812f06c900460b285f11d2a0044125804d1a12013c6d4804902ca0e041d780128023092c0268d09009e36a402481651d2a05bc1c080110027360c1d2812f1b4a2c44203874f1b7e378c41182b705721e5c2fc843280230e6412583a5195a093c0cc8485002600446d88081080620fc6df823f04823a3c69e84e709d23c345a78a92849f0eac6e5424b982205961258f75030e092c74a8165074a371c1d5840f1b95093611f8230849716fc6d2422d8baa08b20c3c1870cd2246a121c37906f613b480d41618b421b4c37d82a902c108de802866a822f30c442f8116845b00ac2a7406780ce090c1238c6c830f3d3c3e28042827b0eb409e40ab839e061a047c08f015507162e28d32831b07140c641d183a208b2031c6c700c5061e0c388da84471be445c421d8446087211ac0330f7108c606d848e845b071418a422985320b2a108c5d1042209545ec421191363a542e8805b04aa01d40b381df04221154300822907e214da114c32f1a69084612a805b050a059c0ef860107620f741ce80b708d603142d683cf192e17d20f1c3430c19077e0ef84d10ca2173c353870703c60cac69a41e383be19443538c6083bf17440ef8645067e22320efc5d1052e157444641bd9e3237920cecdff1d5903360668f43037a06743e941af95d23c940f141a983d2125c2ba85590d7e27da041c46304023dba03cc1771eea19a2035c49915d5019e65282411a6d00ae2ea80e500ce1c0432e864f0cb61b240b4807900ea3dd4035815f03be00ac1cd831880d7019c327865b1eea19b4072807900ce175438083dd077e05a403a83f100da1e6475a8715078e00641f9846509e6193c32d870301ca3dd42ea8e1f0512092411f825900d627f43488cd3082a3692035c2130e9e37c46fb806b035e020c3e784da80d71dcc0d483850fa9019e072807905ee08442ea82290c163ac42a1822d00ce123417b80e5065601aa116c2b30453039403c82f7042217546ee8e1300ea2cd436584431d1208a40af827503a208b418d832b1f1e0a12116c1d1091908a6072807905ee08443658b3508863a242ea816900ea019c71b82eb1ee508462ea816901ca01e40b3865508b219840ad83dd042216b414783cd0866134a108c0e500ea01e42ea81690cc2192432a816704222a8418d82259c5e0a2a108c5d5064e039403c86610caa059c03a8211060e0ad2108c457205a1984324816b08b2059c07287e7008a08a42a183370416391a0efc1df0062386c6088bdd0b7205420aac6f917da03a2025c1550095052e6a0877d029503662e683028017004400580d901b62ec413541f9844a07e41598baa83f32d841d688bb03f2084412084171a29089611283ad16c108960d8821103f222ec12084191a2908461d88b6083f32d841d88b61075a07e46428c8b082e31fa0fcc23f0a1e17441d883ad190a10d463f86b11d2e07e4205804283f30d0c7ce83ff1901068e4a583db1071055e754866882a3013c0ab402b826a00ac21c414197fe0b7a07ec05b11ad03462318edb008502f67ed8845115d010e0218c21017a013406a8e82817b05440218c2101a233dc07281a31aee14040358d75028203f46aa80bd147e16c470740fd8086308407281a301f905060218c2101ca068c5ad83af0422355205ec043184203940a8828504b233dc068806b1aea14740d18d770a0218ac03a8e13028200c40aa8e1b017a00f40fc8c8316b6373a0a0c043184203940a8828b0c5608040d1814109762d6c46a406b8baa3a540cf85c71bba01d470982851c3e) (ReplayFast.packedGroup 6 0x246c41889030de20cdc44b890300d6247206ac05d01aa240c262805b017220c44e081f106b21e3c3988827122103561e880c39f022de205bc0b711fd02e62b884c501723fbc08c81f716f638f205cc9030ae20b5405c8e6d11fe387414684c5112e1a5406186f10a6a38144e140c38ae20b5405c8897098a030c06a8ae316f5035670681a1159d030e481857105aa02e473688ff1c3a0a340bf83db10623fb43c3877d060a19bc31484c502662c8c0fd40b987ae149a05bc91d0d2a225a055c1190411029608c867680fb07940f888ac80f313ec61d405180d202da01cc00d05f201e475183ab1616016c1458249014a0f72006c3ab1616016c1ee83ad075e0e64006803900a202e40618ca880a30eac7cd8b0b08ae2e244db8b6909d2389c08c82230eb638ac272843d01da0e0c1e782e106460c3c18d806712a100e65c4803902ad003603e83ab1616016c1cc83dd00f201440068f7901a9003622b80ab101e016c1d58b0b07ba0f2403c839900a205c402b842b056a19442728367001a016c12540ab80f2016c1d58b0b07ba0e6402883cf0b4e16a4503405188ae0eac3a580331d1e3de47ba810909d2014203cc2a700f102961cc81d480f302ac05282f700f1029615280a481570aa41cc805b07562c2c1ee845711f20ebc05580d501c2035c54782f71e4d038623e82f71ce1035e1cc805b07562c2c1ee80ab01ae0be4178815d0dbe075206bc0ab00b60eac58583dd01aa0e6422b80ff02e239c47f380d7086e07141e740d780b62c2c1ee8057026238ac33283cf0e060dfc276822481ab0e6422b816f1d1e3dd471584e5079e05441bf40ab80b60eac58583dd018603140eb82bf01aa05c2052c5131d1e05da03ec1771eea066a028c9b7154901062d8827d026e20ea01fc00705110076374834480373b6c5c6401584aa34d2003c007055e0072003c007002a0cdc08383d901ca01a41db81af00dd001e00a8107000e007415682a100360104325838b007d010600e82ad0542005437c801b020e001c2d7873f040a19b200ec01501ca0cdc00d806e802b014400e83230656010409d86f3047e005400380e501920384138859b11ca243c47e82e7112a165c11784971e8624840e988bd0fa202843be808d0e4a3d8c2f185190781014600a83d9013e01061ec8916803b0f6c020801d07b226ea020c01d002a17941ec804107aa0f6402d885b00a23ab42ca89a880a30f644c5401d8bca0f6c03e80a5002a00740d484971df2263200ec8ad00b60f6442d83db07aa00742ba8050814b00542f283d9121e027e6328ef880fb256c00a88a11e861f743c88ae90bca250a028c07d00a23344458407d99a226b2028c497033901067328954803b3be424b88b6802b0ce419a85e5003a005416a83d900b60f6c48c8041087e15d47ee4041910a15d4437401d87aa005416a83d907b62464071801d12123f2448f401d80b63ebc1ed891903ea027a00ac01d0082179419c833507b20f6c00a404181ca0cd413f401d866a0f6c01b85e501ca154c21e83d501c5006e1978050802b25440558918801f0ad4604801511ed001e2f283d916f6006c1d583af073203941ed807d0bca035c00e8f9b1d520b0c0ed8dd1001a0b9402081690ba60784325800f0272119433e86b903860cf411f80a501ce067c3a787571bee1ca40038c95158631b2052c0d7003a01f416182e503c2192c1ed80e502d2076c00781390cfa17947cd804107560e6435c833d047e0ebc6e8801b019202942b3841b0d260aec66b400f80fa035c16185d31d52003c7cd801d0756111c26040d781ae0abc03e40d7875601f415083ad1b2a3ff400d83af07320f6402d80c901e60cd406b40f380fa0eac15083ad1b2a3ff42f2801b075e0e641ec80c901e602942b38693172503ce1ed801b07b2016c442886f0aea300206bc86501ad039e207840d0749035e6328566815715d45c940a59b5e063c651407d80fa010c1ec805b10c901f62ec83ab07320f541ed80bb00fa029428688d9113e073c0e381d700c62cd424080ab007203c2055cea9014b0394037807d0cd22e2402d861f07b20f5405d89ed1ca20eac1d7839901ae039c0958fcb08f602ac547875b01ca01bc11f83d5017602941d583d900b603242108c34815704ac07980c10616151c19a823a80fb179402d84c4803702ac03e801b05aa0ebc1cc83ad07b2039402d80c908c63b6c6e28dad194213ec344881a815701f400d82d507560ebc1ec805b041619a45c4814f01561ab45478871030a23ac2908420815702ac072801b05aa082c298805b07b2216c03e866917120f541d683ab029e154c0a683db10ea04342ce88811d5a21da055c20b01ca006c16a8553075a01f43348b89029a14c41ec805b10ba02ac43c420b887a053e1ea85e501c70f6402d83db1232038c2a88867123e07b47e640ab87b20f6c4dd8b1b12e501f629c801b05aa016c1ed845111b201f47068e9e80fb0f6c48c85bb100a1d8c1ea83d900b6108407187b3122d006e2f2801b0c5a0f6402d8edb1f11006e00d85e507b624641ea83d900b6218c03e8903013f3f8c2ca891080fb07b40a780e280370f6c48c801b0bca08741d583af075a0f64072805b00fa14e402082ad10b6131c227889480fb0eb407283af019230541cc8c2f0102381c1d580ab00fa027a055c7290eae))) (q (q (ReplayFast.packedGroup 6 0x112c44e40778baa38a2015c35105aa02e42ea861f011d006e03d801b026600ac16a806d80323c9a015c01b026601ec00386f703ea130c1ab8b8d00da1e3c21e87630292017401581cd19ca0f4c03b402b80f6006c0998b8d087a052448e87df09121214036811909862b3c01581ef0cee0f4c4d3401b89860d4404480b90035022630f808905aa1754047c55f14f90226044891c80f7130c1a8804280db000c26187df090a01b44dc87de80db0294632402b826a001c1df83dd0dee10f41a880b900da00ac672805d029209cc013406d800e112c425402b80560d4419b8280805703241df83dd087a0d4448e808f005602e4044402b826a07c4036836900560b541ab8ce517ca1e3c02e878502923abc453402b8c3a000c37f86870cd600ac03d8176811f0efc48e843d06a2022416a80bb1d3d022624987de80f30ce42ea861d13b229f42e482d506961f7c33e8495090e22ca03ac3d700e901de4d589a9088a269203ac3511d22012a038cccd06a607c4425406b83e601f47f7898a80cb042c0a28088809b17441e88586808b036c1fd4043922e027c4814019801e010c00c8335065a0f5c02287ef023207dc026809705b101361eb8043065a0cd4007804512da252437883db00ba0f4c06140458fde0cd41ed800f008601142d8832d034600641eb811903ee013404b8836809b003c021833507ae337c5c64045801e010c19a832d008a24e402183d70fde07dc08c80191c1a116c71e404587ae010c3f78335001e337c0f98019065a017408e8b8d12261bbc1f28a5d064a300c3eb89450e5e159406780b11265010e00187ef064a0cd4196811903ee264c00783d7008601dc252817a8087003c1eb843d12a1006619a832d0ba2013411e828104d21fbc2a4801902b60e040b98599031600cc02186ff008a175419c893100ca04fc1134043865a0cd400c800f087a0f5c7ee832d01a900663f781f7065a0cd414083db009a01c40ba810f0baa0eec2998a7d0086006449c40438fde07dc1ed8335009a0cb403881750baa0eec2998a7d050229b4134857b01f2010c1eb85d116c21e9a025c0b91f11010618d832f065a00461ed8040801f0934063823f0fde1744008800f056601e40ee84cd02b605ac6c68475068605ac0ad84bd0196399c140400f818e012c00880e1049a08fc2e883db00d60e940ee82b5001e302431c85a500ea246c37f830680d7031c025824d0baa1fbc1eb85d102ce19a40c38f811236091c55c404b802209342ea823f0fde0f6c2e888f500d604640b3804b02be0acc0898669097a047c187819301c60cf437d873e80d731241238ce88023038412680190baa031c11f87ef0ba2042c0358247002223d404785d1056a003c0e882650702061a008c0190ba201ac12382410052042c07080c70b6213ec04d80110b82102428e8d01096233ba04dc0c700321754035810b01c21fbc047c2a900f23de404d406b8216038412680190baa1fbc2e885b112d22c443a8870f00d6316c0d9808f00f231640b58f7918a611dc2038c55013a315a047c10b18be12c42048c5680d717442ea824d12d2031c58887510e1e00a4070823f0fde16c405a851d0a7a170431f806b055232b4651804902b605ac0e88309011e0302035cb110ea21c3c2d8851d0a7a18fc08582b51ef201aa05ac5d10baa093408580e1047e1fbc47a80e5056a01e405a40e582160aa40e883090962023c64c838107fa327a05ac5d10baa09344b480c716221d543bd87570e6e1d3c3b7802902161fbc0a182b51ef201ac63d8c8f01d6194c15c8a1708320504148406b96221d4438787550ef61d5c39b874f0ede378c0a185b10a3a14f431e806b18f231cc0b58477080e31d404e8c7680d700a407586530572086c10f829105be02d40a5878700d5026e2e88f4d0052050c1eb83db048e2c443ab87550ea21cdc3bd870f01ca352c04d8d0681cb091c2e885b101ca341467e816b08ee101c67f809d1a01039601485b11269026e32982b901360b7c74e884080f30aa412680190baa031c3f781430ba201e401484131ef23d3458887550ef603b412380e519fa039c6d040ed98a6323c63980e78c7e285a03cc5d10b6201e44b48c3d1882312428e82b90c7e0b8c29e877b0fd901e62e885b1048e0094657807919d103962e885b119e2352c03cc51d0c7e01e2070c7ef0266006426480c7047e08a407080b901c709dc100812681c300643f78a5d056e09342ea85d10b6223d40d987f909f62d5206bce131e91006602684cb07b61fec02685d50ba216c406b862d01c2038c47a80ef0ff2146c70d80190545038e11f83db01c5035e11f83db01ae038e02682631c26282206bc5d50ba23d3402685b111ea386c01881dd01ae3b7428b81bc81af031c065c2770171031e11f823103f217440658783018e00045c4812e8197035c2ea85d10302117c56c85b117cd031e11f87ef07b6384c1e985d7019609dc1008127018e063411c829b0e8203da065c3d307b60174065402787ae0f6c01340e18fde27ac1e98a7d08ae2a0206bc23f07b6384c2e88b611e1a0f4c02785d7069d032e48d89111206326c41840c3929220f4672895c81332efc6ef8ddb00b1022604c80cb036e05f4044406b83ce0d6202dc0b9098a016c14584c50ae2035439382d50186045c07d838302fa042c0998f2700b6) (ReplayFast.packedGroup 6 0x35442aa8d3f001608cc6ac8b33004a020471c874f0eae1d4c6fb87290f3e0e240c880a302da38c42be80b30ce6079406785b50b661d2439680870a36178c6604015800200ac0048d5b001608cc00a825318fe009402881b10332065c1248d0f00ae34fc0758e390e9e1d5c3a98df70e521e7c0348d5102da0e24718806316de011c3a440698736355a02bc001002a094c63f80510362066402b8d531aae0e8c000802b0466002c0048d5b002a094c63f80571aa601440d882491a1e155c0348e5505fa38e43a9879f0eae1ca43a78df71bc618d415b8197004a35440b683891c62018c411874880d337c410c4057800200ac00580091ab600541298c7f00a206c41248d0f0332355c0cb80250736354402b82151c72018e03f874f0eae37c46fb8729048a0e24050859d028e098202bc55704663564679851d109a3b54555874f0b6a16cc6f885dd198239542f0809280ab146c3cc8d4e80a3000401580091ab60054028839b1aa21554242810b0466002c1298c7f0492343c0578cf3109a379c3a78df11caa09140bf825b025101460048d5b04a631fc6ab82491a1e155c76a86930566357200ac001002a094c63f4015800200ac12480250012356c0058d0f135e3e2a004c00b1ab20ed40288d0f04aa31fc00a88a111861d3c6fb8df1001217441d8839d1aae35440cc87130ab628140d882591aa603040d582068017002c1da8154801708fc3c18423005e07240458115076606c400c81ad0016355c03d801704ca0404436400180560004608802b00aa3dd404b866907560ebc1cc891b01d20444073405580560004608802b0c0200045c48f75030d00ae2df8c1d00560eb4612404f84b21f3a015c5bf183a00ac2df8c1d07560e6461183c3183d008e0cc8023103101364138b630c0a16aa024c0bb07322b92016c1f100d5007619a808880270cd407e800d86b63fbc0098485064a0ba425284ad003a0bdc0068fef023240c4748812c803b0abc17481f70026069c061853f02de129411a81f70026069c135815902de06d408c802d150a0074310402d87a60df200ec013034e0bdc0da81f702322a1419984ed07a62cb2009cfef066a0ce400e801304621c140a4401d86b60b547f5811905aa0d6c0fb81b703120bdc29a80a513120d543c3877d0f1e1cc448e82af001200744de8955130626d40c185d50456004c02485bc803b02945c6848903ea10f404e823707a6017441389a680270d6c21d400d887a0352004c00900ae032406c40098012032400a8c648013015c00e823f019203142e880690012004c02b801d047e013c034800d0106036a006c5d10176007411f8009005a0ddc006402d80ae118c0b185d10176044c08d80bf001204d400e823f0192031469a802d076a01a400e805103f20eb41d883f9009a18e402a404d802a03242e880e2803b095402b80c9001201a400e8457018a03744e9401d802a228400e801f83d20794058401d8192005404885d112ae15b44aa895912b617fc00e401584aa17441968088801b17440268036801303242e88015017a0fb407680c900d2013c00480630a1e18340ef81bb0b0601ba004c04f01da032405e85d100d203dc22d845d0c5a1c0c196825506360804257875b0012037c00680f3003e17a207bc3b1027903ce2df8d9d1c423612064c58f01e50266064809881e717441978088817b174412a8089065e09542e88fa31a6a0ec4034804f1f8601bc062845b136e0e7471340999fb6026405e40138026022206cc25501b103be1018f3d02f1015e12a806900de013e12a85d1009e084403480bb073a214c0768e9706be0d840a888df00ae03bc1f18174809f174405d80f30d461aac2c0858d009a16b4027839281e709542e8803681df09541088069041d03b612a80da81d314ec4018aba81cf20944828dc90c763702062c5d1024101de03b891c809b16b4062804c813307c404c408f80360bea003c007011d01ee003807a80e3001c038404d800e0132072c0070395038e00383f681c3001c3a240bd800e02f2039c00700e50166003805881bb001c70f40db800e2dd206bc007072d035600387f0819b001c46040c9800e2112061c0070591030600382868177001c1ee40b5800e20ba058c0071079027e0038830813b001c423409b800e20d204cc0071055012647a86370091025e5c48000811f0dec38483dc8113001c145407b95ba0a1a03cc91b0c7201260248e6880db0ecc1ed806d00060ebc129823100f20084037801b00f609dc05c84a90672034a03dc1ff150d01e62e8806d06b60b5437d83d70e7e0ce410b406d87b601b47098079112101b635083db00f601e403686fb075e008406e8253118101ee03683a880f307fc036c2af04e616941d783d704ee000c1e983db00da0084803826900f2029c0568099020501e6036806f00420f6c460871f00f21b4433e88eb1f6101e637d80e919260d32036c3db0032035a00dc3d70036240c196806d00eb01d403bc0071062225c48b80cd11a901d6197891c80db09f400d890280570ebc607401b80360f5c48b401b8056006c099806d00e900ae0158b8d087a006c03b807a803700ac5c6843d0036130c04482f100f21082044c2e900f700ac5da8b8c80eb00ac5c6843d0fbe006c03b807b0c5201d203dc43d00ee121437d84c31dd60a740b080e90cfa)) (q (ReplayFast.packedGroup 6 0x8fc19a8337002e1e3c39880031bde007c005800705ee0042001c00305ee002a001c24900260ab40008337066a00241ad80030032014c02183d1006a009c6924019866e092400982ad055e247419a800904b2006c1cc83ab003234945678897110612641fa4019875600047718e4b006a080c77786c71bda03c2009c35b12060b5411f843d066a005c3c787311f12003e1e88007802a240c005809f1222050c016804c800b046c0774003806e0cac4818335066e0c8c14680b68003000474a82f307420a54009890312361bc416a805d11de225c04f807d0c2217f43c5878f0eee1cc441389111d8a07041608215001d000601b8003000e3a5400c832b00ba0034000400380522354001832b000e017412a82491d2a0014380845912622c2c335839b09c24012001c003006d001600685bf0009000e1958003066e010a00cc0330a8e05ac00c401f9b4200c4647401786a62cfc00b400d80b60032005c00b065600da005c863002a240c0f6801f001618b404f80251d921e3440083d100462442005c09f0072002c00f81fd1236218c48180151df61e34400878f0f0a1cc43c587390f0e0b740f686f50682008448e84ab065223fc1e8802f1222165475f8a01104e00ac046808100c20194318860f020a048c0a94039912e246c43189031da2009200fc02110c6000c01c892b1206226400f88dd064605944804039920607b400a803b00721f64764403b9206319458140398152026a00ec6750039008e011802a803b00742fd8e4e806f00a446a40318f9e347a015c5951bd100a600f832f003e0cb4014802a80230f44008402f90c624440f5809e805708fc03b402987a208fc06b8897002a244448e83a7013d0096010891c804702cc2ca86f503e20d043c787870f1a1cc43c28801104e0f147aa805f0a3615cc2b787e10a8219c43f480871bea184c1b8400f801e04940064021866e0cbc005401f847e002a00ecf631d360a3478a40038006007200dc003009100660018038802f000c072401580062462008c00303b1003e0018bd8801b000c01f400b80060222004c0e10007175400d800d004a0f5c001805d0032003c005800912720cbc18d80108017006c13e800b004a15c2005c00d0006003c02e8009801a0022001c00b00360034001827311aa00542bc83ab0041005613b800d004a008a001c02b001a00941eb80030ba201bc140846308b60804041831b026a0c74159801516c201e447a401587ae0104140400b801a00941eb80030ba2005400f806f08c6116c00b813500160a0419782010636319418e80670051002e01280cb0015007e017800a802b002c00d80250882003400788d480170034005801b001a00941eb80d1002e00ac037843d003e000c2e8801518ca0cbc025401f804a246c1eb88cf114223747ee8611003e0cbc32088e280570cdc13e802507ae3e04015402f804a09f405c40298b62228447188d111ba3c4405a400d86b60f5c012853500360bec006809905aa246c4818897122e0d5c3c787630b09002e02e800506c6000c2e8800b07790096012827d004a0cb41eb80750049005e00c8016804b0f5c01282d500523e22012c5d507ae0094015830d05fd00ae1eb80d4805317541eb843d004a0bdc6fc8420804b10f41eb8e3f172d008e00180b903f1000e127800280333a5400680188007000c1ad80228007000c012808f0045009e5bf8b84804b008c006835b05aa01b412980268047000c1eb8023065a094c1d78021050209a401183b3014e02b400b80591bbe040a011c25300da00940118026804b02e4011c3d704ee094c066806f01a60ebc010822105da118a00bc00d002e1c140554017801a3c9a00acba11af9002e015839b073e0e6474a8009047e031c0fc8e59006e022413281e3063e0c841b08201018600ec7778076801337bc002c02b000a001e1168253046208b2002c001005600540028d51000e31fc01780091ab6002c1198d59008a1e640d88d4f005203e4679804707ce06943a982590f3e3f1401b4007802a000401580091ab60094003845f1a1e013c22f8d0f0012005c6ad4007800a00ac00080091ab635442aa8015001608cc679884d037202d4555874f03ca16c46f18df7006e0e2412c87790e91001600a800100560e7c0028d0f000e00246ad8d0f18fe009400bc0370b6206fa003c0091ab60e7c0278c7e800b00545198015000200ac0048d5b001608cc6ac8051073e31fc0128007006206c471c87570e52005c68786db0ad233cc12c851d083e00141cd8e151aad005e1cf8c7f0012356c0038031036238e43ab8729002d001e1cf8c7f1a7e00246ad800b0466356402b874f0eae1d4c3cf80550e52378c1cf8c7f00c606c40038d0f002f008c0344007873e31fc01286db0ad202546798259083e1de401e8d4f002e0f1c2348279000d018e3b7839f18fe018c12c85691a1e155c1598d5d085e01a2031c0250f9e343c36d8e59012a33cc17e841f01ea00f43a68d5280af002471c8d5a80a3000400a802b001608cc6a8805118fe015c6878063042600a40354063810a000463f8015005600246ad800b04661d3c3a98df700c61e7c1d988a11aae1c64806406b808a06c2031c0010056005400580191be21eec12c828280af34fc0058233039204540d8819501d616240a1807280a3000401580091ab6) (ReplayFast.packedGroup 2 0x104aa00da000c03704a6000c11f8249066a0cac19183370002002c003800908b22c2c0bb839b0009002648180150dea026463283591df21e3c3c387891202226449587430efa202400e400792060034038891d112e1e3c7608731001e245a001c00304ba002a001c249001209641ad890305aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24772 : (runProg 6 (evenMask 217) (s24772,get4 s24772 0) p24772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h82 h84 h88 h90 h94 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4213 u20 20) u36 36) u84 84) u100 100)
  have u81 := (R (R (R (R Z4214 u20 20) u36 36) u84 84) u100 100)
  have u33 := (R (R (R (R Z4215 u20 20) u36 36) u84 84) u100 100)
  have u97 := (R (R (R (R Z4216 u20 20) u36 36) u84 84) u100 100)
  have u42 := (R (R (R (R (R Z5270 u20 20) u36 36) u84 84) u100 100) u106 106)
  have good : Claims4 f s24772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z790 79),Z5968,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u42 Z2142 42),Z6706,(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R Z2987 u26 26)⟩,⟨⟨(R u1 Z201 1),(R (R Z5018 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z6118,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2345,Z6976,Z2345,Z2345⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5254 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1465,Z6320,Z1465,Z1465⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7386,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z622 15),Z5661,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1817 u97 97),Z6571,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u102 Z2787 102),Z7685,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z6014,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2191,Z6824,Z2191,Z2191⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z270 u38 38),(R (R Z5078 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6150,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2378,Z7029,Z2378,Z2378⟩,(R u94 Z3210 94)⟩,⟨⟨Z512,(R (R Z5290 u20 20) u84 84),Z512,Z512⟩,⟨(R u94 Z1530 94),Z6428,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2609 49),Z7451,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3357⟩,⟨⟨Z702,Z5747,Z702,Z702⟩,⟨(R u102 Z1955 102),Z6608,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2837 127),Z7766,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4834,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z1082 18),Z6040,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u42 Z2245 42),Z6888,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3094⟩,⟨⟨(R u79 Z343 79),Z5178,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,Z6244,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7113,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3239 63)⟩,⟨⟨Z562,(R (R Z5353 u36 36) u100 100),Z562,Z562⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6472,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7573,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3455⟩,⟨⟨(R u15 Z735 15),(R (R Z5786 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1990,Z6658,Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),Z7843,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3718⟩⟩,⟨⟨⟨Z152,(R (R Z4926 u20 20) u84 84),Z152,Z152⟩,⟨(R Z1154 u24 24),Z6084,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2293 u100 100),Z6934,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3117⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5206 u20 20) u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1416 u20 20) u26 26),Z6279,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),Z7163,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3261 127)⟩,⟨⟨Z603,Z5404,Z603,Z603⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6548,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2732 113),Z7658,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3506⟩,⟨⟨(R u79 Z757 79),Z5865,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2084 42),Z6683,(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u49 Z2926 49),Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3847,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z810,Z5990,Z810,Z810⟩,⟨(R u42 Z2146 42),Z6712,(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u90 Z3004 90)⟩,⟨⟨(R u65 Z225 65),Z5042,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6130,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2351,Z6980,Z2351,Z2351⟩,(R u127 Z3166 127)⟩,⟨⟨Z455,(R (R Z5264 u20 20) u84 84),Z455,Z455⟩,⟨(R u94 Z1478 94),Z6334,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2568 113),Z7397,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3317⟩,⟨⟨(R u79 Z647 79),(R (R Z5712 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6586,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2794,Z7747,Z2794,Z2794⟩,Z3615⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3886,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z969 u81 81),Z6019,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2219,Z6843,Z2219,Z2219⟩,(R u127 Z3063 127)⟩,⟨⟨(R u102 Z288 102),Z5116,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6155,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u102 Z2388 102),Z7034,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u94 Z3216 94)⟩,⟨⟨(R u15 Z524 15),(R (R Z5308 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1534 94),Z6438,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2623 113),Z7463,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3378⟩,⟨⟨Z708,(R (R Z5764 u36 36) u100 100),Z708,Z708⟩,⟨(R u102 Z1959 102),Z6615,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2849 127),Z7796,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4864 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u88 Z1104 88) 94),Z6062,(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨Z2252,Z6898,Z2252,Z2252⟩,Z3105⟩,⟨⟨Z353,Z5187,Z353,Z353⟩,⟨Z1381,Z6255,Z1381,Z1381⟩,⟨Z2477,Z7117,Z2477,Z2477⟩,(R u127 Z3249 127)⟩,⟨⟨Z579,Z5369,Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6478,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2695 u84 84),Z7629,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3464⟩,⟨⟨(R u79 Z744 79),Z5827,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2009 104),Z6664,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7850,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3730⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4934 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 Z1161 88),Z6090,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2304,Z6940,Z2304,Z2304⟩,Z3121⟩,⟨⟨Z406,(R (R Z5214 u20 20) u84 84),Z406,Z406⟩,⟨(R u90 Z1423 90),Z6288,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2527 113),Z7170,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z607,Z5411,Z607,Z607⟩,⟨Z1765,Z6554,Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z7665,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3539⟩,⟨⟨(R u15 Z762 15),Z5891,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2109 u33 33),Z6690,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u113 Z2940 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z5996,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R u42 Z2150 42),Z6721,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z237 65),Z5052,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1256 u17 17) u26 26),Z6135,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2358,Z6999,Z2358,Z2358⟩,Z3188⟩,⟨⟨Z486,(R (R (R (R Z5269 u20 20) u36 36) u84 84) u100 100),Z486,Z486⟩,⟨(R u94 Z1482 94),Z6344,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2573 113),Z7426,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3321⟩,⟨⟨(R u79 Z660 79),(R (R Z5716 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1905 102),Z6591,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2801,Z7757,Z2801,Z2801⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4774 u20 20) u36 36) u84 84) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u17 17),Z6024,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2235,Z6870,Z2235,Z2235⟩,Z3079⟩,⟨⟨(R u15 Z308 15),(R (R Z5149 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1330 90),Z6160,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2401,Z7070,Z2401,Z2401⟩,(R u94 Z3221 94)⟩,⟨⟨(R u79 Z543 79),Z5315,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1540 94),Z6448,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2634 113),Z7479,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3397⟩,⟨⟨Z715,(R (R Z5775 u36 36) u100 100),Z715,Z715⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6622,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2859,Z7817,Z2859,Z2859⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4890,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1111 94),Z6067,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2261,Z6920,Z2261,Z2261⟩,Z3109⟩,⟨⟨Z380,(R (R Z5196 u20 20) u84 84),Z380,Z380⟩,⟨Z1392,Z6262,Z1392,Z1392⟩,⟨(R u104 Z2497 104),Z7133,(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R u127 Z3253 127)⟩,⟨⟨Z585,(R (R Z5376 u36 36) u100 100),Z585,Z585⟩,⟨Z1606,Z6534,Z1606,Z1606⟩,⟨(R (R Z2699 u84 84) u100 100),Z7644,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3489⟩,⟨⟨(R u79 Z748 79),Z5854,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6670,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u104 (R u88 Z2901 88) 104),Z3758⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4946,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1211 88),Z6095,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2328,Z6945,Z2328,Z2328⟩,(R u63 Z3125 63)⟩,⟨⟨(R u1 Z423 1),(R (R Z5239 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1430,Z6298,Z1430,Z1430⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7330,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z612,Z5462,Z612,Z612⟩,⟨(R (R Z1789 u33 33) u36 36),Z6559,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2757,Z7677,Z2757,Z2757⟩,Z3555⟩,⟨⟨(R u15 Z766 15),Z5954,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6695,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u113 Z2952 113),Z3800⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z937,Z6007,Z937,Z937⟩,⟨(R u42 Z2154 42),Z6785,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u127 Z3045 127)⟩,⟨⟨Z247,(R (R Z5069 u20 20) u84 84),Z247,Z247⟩,⟨(R u90 Z1262 90),Z6140,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u42 Z2367 42),Z7024,(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R Z3200 u30 30)⟩,⟨⟨(R u90 Z497 90),(R (R (R (R Z5274 u20 20) u36 36) u84 84) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1493,Z6411,Z1493,Z1493⟩,⟨(R u49 Z2596 49),Z7433,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3325⟩,⟨⟨Z689,Z5739,Z689,Z689⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6599,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2821 63),Z7761,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4788,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u81 81),Z6030,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2240,Z6879,Z2240,Z2240⟩,Z3086⟩,⟨⟨(R u79 Z328 79),(R (R Z5155 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,Z6166,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7106,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5342 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6456,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2647,Z7485,Z2647,Z2647⟩,Z3434⟩,⟨⟨(R u15 Z730 15),(R (R Z5782 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1968 102),Z6627,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2881 u24 24),Z7837,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4899,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z6078,Z1129,Z1129⟩,⟨Z2287,Z6927,Z2287,Z2287⟩,Z3113⟩,⟨⟨Z390,(R (R Z5202 u20 20) u84 84),Z390,Z390⟩,⟨Z1401,Z6272,Z1401,Z1401⟩,⟨(R u49 Z2510 49),Z7151,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3257 127)⟩,⟨⟨Z599,(R (R Z5380 u36 36) u100 100),Z599,Z599⟩,⟨(R (R Z1630 u24 24) u30 30),Z6539,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2717 49),Z7649,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3496⟩,⟨⟨(R u79 Z752 79),Z5858,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6676,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,Z2912,Z3762⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z5008,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 Z1218 88),Z6106,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2341,Z6966,Z2341,Z2341⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5245 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1439,Z6316,Z1439,Z1439⟩,⟨(R u49 Z2544 49),Z7339,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z616,Z5596,Z616,Z616⟩,⟨(R (R Z1812 u97 97) u100 100),Z6564,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2775,Z7681,Z2775,Z2775⟩,Z3579⟩,⟨⟨(R u79 Z786 79),Z5959,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2138 42),Z6700,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u113 Z2958 113),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z791 79),Z5970,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 Z2143 42),Z6708,(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z2992⟩,⟨⟨(R u1 Z212 1),(R (R Z5019 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z6120,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2347,Z6977,Z2347,Z2347⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5258 u20 20) u36 36) u84 84) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,Z6328,Z1466,Z1466⟩,⟨(R u49 Z2549 49),Z7388,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5668 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1887,Z6572,Z1887,Z1887⟩,⟨(R u102 Z2789 102),Z7687,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z6015,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2212,Z6825,Z2212,Z2212⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z272 u38 38),Z5084,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1317 90),Z6151,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u102 Z2382 102),Z7030,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u94 Z3212 94)⟩,⟨⟨(R u15 Z513 15),(R (R Z5299 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z6430,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2610 49),Z7453,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3359⟩,⟨⟨(R u94 Z703 94),Z5749,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u102 Z1956 102),Z6610,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),Z7767,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4849 u36 36) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1083 18),Z6042,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u42 Z2246 42),Z6889,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3099⟩,⟨⟨(R u79 Z344 79),Z5179,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,Z6246,Z1369,Z1369⟩,⟨Z2454,Z7114,Z2454,Z2454⟩,(R u63 Z3244 63)⟩,⟨⟨Z565,(R (R Z5363 u36 36) u100 100),Z565,Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6474,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7596,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3456⟩,⟨⟨(R u15 Z741 15),(R (R Z5788 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),Z6659,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,Z7845,Z2886,Z2886⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R Z4927 u20 20) u36 36) u84 84) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1156 88),Z6086,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6936,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3118⟩,⟨⟨(R u88 Z396 88),(R (R Z5207 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6280,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7165,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3263 127)⟩,⟨⟨Z604,Z5406,Z604,Z604⟩,⟨Z1712,Z6550,Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z7662,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3517⟩,⟨⟨(R u15 Z759 15),Z5870,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2089 42),Z6684,(R u42 Z2089 42),(R u42 Z2089 42)⟩,(R u49 Z2927 49),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3849,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26),Z5991,(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26)⟩,⟨(R u42 Z2147 42),Z6713,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u90 Z3006 90)⟩,⟨⟨(R u65 Z226 65),Z5043,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z6131,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2352,Z6981,Z2352,Z2352⟩,Z3175⟩,⟨⟨Z459,(R (R Z5265 u20 20) u84 84),Z459,Z459⟩,⟨(R u94 Z1479 94),Z6336,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2569 113),Z7415,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3318⟩,⟨⟨(R u79 Z648 79),(R (R Z5713 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6587,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u102 Z2795 102),Z7754,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z6020,Z1023,Z1023⟩,⟨Z2224,Z6844,Z2224,Z2224⟩,Z3068⟩,⟨⟨(R u102 Z289 102),Z5125,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1324 90),Z6156,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2389 102),Z7035,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u94 Z3218 94)⟩,⟨⟨(R u15 Z525 15),(R (R Z5309 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z6442,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2624 113),Z7465,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3380⟩,⟨⟨(R u94 Z709 94),(R (R Z5766 u36 36) u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6616,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2850 127),Z7808,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4866 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1105 88),Z6063,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u42 Z2254 42),Z6899,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3106⟩,⟨⟨Z354,Z5189,Z354,Z354⟩,⟨Z1388,Z6256,Z1388,Z1388⟩,⟨(R Z2478 u40 40),Z7129,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3250 127)⟩,⟨⟨Z580,Z5370,Z580,Z580⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6484,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7630,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3465⟩,⟨⟨(R u79 Z745 79),Z5828,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2010 104),Z6666,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2897 104),Z7851,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4935 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 Z1162 88),Z6091,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2318,Z6941,Z2318,Z2318⟩,Z3122⟩,⟨⟨(R u1 Z414 1),(R (R Z5235 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1424 90),Z6290,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2530 113),Z7172,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3268 63)⟩,⟨⟨Z609,Z5412,Z609,Z609⟩,⟨(R (R Z1786 u33 33) u36 36),Z6555,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2750,Z7666,Z2750,Z2750⟩,Z3540⟩,⟨⟨(R u15 Z763 15),Z5915,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2122,Z6691,Z2122,Z2122⟩,(R u113 Z2943 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),Z5998,(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨(R u42 Z2151 42),Z6726,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u63 Z3030 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z5057 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1257 u17 17) u26 26),Z6136,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u42 Z2360 42),Z7007,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3194⟩,⟨⟨(R u90 Z488 90),(R (R (R (R Z5271 u20 20) u36 36) u84 84) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 Z1483 94),Z6346,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2575 113),Z7429,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3322⟩,⟨⟨Z669,Z5726,Z669,Z669⟩,⟨(R u102 Z1906 102),Z6592,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,Z7758,Z2806,Z2806⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4782 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1048 u17 17),Z6026,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2236,Z6873,Z2236,Z2236⟩,Z3082⟩,⟨⟨(R u15 Z309 15),(R (R Z5152 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6162,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7074,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u94 Z3222 94)⟩,⟨⟨(R u79 Z544 79),Z5316,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1542 94),Z6453,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2635 113),Z7481,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3399⟩,⟨⟨(R u94 Z716 94),(R (R Z5777 u36 36) u100 100),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6623,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2860,Z7833,Z2860,Z2860⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4892,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u88 Z1116 88) 94),Z6068,(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨(R Z2267 u36 36),Z6922,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3110⟩,⟨⟨(R u88 Z382 88),(R (R Z5197 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,Z6263,Z1393,Z1393⟩,⟨(R u104 Z2498 104),Z7135,(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R u127 Z3254 127)⟩,⟨⟨Z588,(R (R Z5377 u36 36) u100 100),Z588,Z588⟩,⟨(R (R Z1627 u24 24) u30 30),Z6535,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2700,Z7646,Z2700,Z2700⟩,Z3491⟩,⟨⟨(R u79 Z749 79),Z5855,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6672,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u104 Z2902 104),Z3759⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4948,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1212 88),Z6098,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2338,Z6961,Z2338,Z2338⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z424 1),(R (R Z5241 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1432 90),Z6310,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2541,Z7333,Z2541,Z2541⟩,(R u63 Z3272 63)⟩,⟨⟨Z613,(R (R Z5469 u36 36) u100 100),Z613,Z613⟩,⟨(R Z1791 u33 33),Z6560,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2764,Z7678,Z2764,Z2764⟩,Z3559⟩,⟨⟨(R u15 Z767 15),Z5955,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6696,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u113 Z2953 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z939 u17 17) u20 20),Z6008,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u42 Z2155 42),Z6791,(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u127 Z3049 127)⟩,⟨⟨Z261,(R (R Z5071 u20 20) u84 84),Z261,Z261⟩,⟨(R u90 Z1264 90),Z6146,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2372 u38 38),Z7026,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u90 Z499 90),(R (R (R (R Z5275 u20 20) u36 36) u84 84) u100 100),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6412,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2597 49),Z7445,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3326⟩,⟨⟨(R Z694 u30 30),Z5740,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6600,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2824 63),Z7762,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3639⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4789 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1074 u81 81),Z6031,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2241,Z6880,Z2241,Z2241⟩,Z3087⟩,⟨⟨(R u79 Z334 79),(R (R Z5156 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1345,Z6168,Z1345,Z1345⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7108,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z555 79),Z5348,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1546 94),Z6460,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2668 u36 36),Z7486,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3437⟩,⟨⟨(R u15 Z731 15),(R (R Z5783 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1969 102),Z6628,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7839,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3686⟩⟩,⟨⟨⟨Z139,Z4910,Z139,Z139⟩,⟨Z1141,Z6079,Z1141,Z1141⟩,⟨(R (R Z2289 u100 100) u106 106),Z6929,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3114⟩,⟨⟨(R u88 Z391 88),(R (R Z5203 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1404,Z6274,Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z7158,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3258 127)⟩,⟨⟨Z600,(R (R Z5381 u36 36) u100 100),Z600,Z600⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6540,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2719 49),Z7650,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3498⟩,⟨⟨(R u79 Z753 79),Z5859,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6678,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u49 Z2914 49),Z3763⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5013 u36 36) u100 100),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 Z1222 88),Z6108,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2342,Z6968,Z2342,Z2342⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5246 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1445 u84 84),Z6317,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7357,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z617,Z5606,Z617,Z617⟩,⟨(R (R Z1813 u97 97) u100 100),Z6566,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2776 u38 38),Z7682,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3585⟩,⟨⟨(R u79 Z787 79),Z5960,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u42 Z2139 42),Z6702,(R u42 Z2139 42),(R u42 Z2139 42)⟩,Z2965,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),Z5978,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u42 Z2144 42),Z6710,(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u90 Z2995 90)⟩,⟨⟨(R u1 Z213 1),(R (R Z5020 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z6122,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2348,Z6978,Z2348,Z2348⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5260 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1470 u30 30),Z6330,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7390,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z645 79),Z5694,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6580,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2790,Z7737,Z2790,Z2790⟩,Z3613⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3884,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z966 u81 81) u84 84),Z6016,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2217,Z6827,Z2217,Z2217⟩,(R u127 Z3061 127)⟩,⟨⟨(R u102 Z277 102),Z5087,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1318 90),Z6152,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u102 Z2383 102),Z7032,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u94 Z3213 94)⟩,⟨⟨(R u15 Z518 15),(R (R Z5303 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6434,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2621 113),Z7459,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3372⟩,⟨⟨(R u94 Z705 94),(R (R Z5762 u36 36) u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u102 Z1957 102),Z6611,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),Z7768,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4855,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1086,Z6050,Z1086,Z1086⟩,⟨Z2248,Z6891,Z2248,Z2248⟩,Z3100⟩,⟨⟨(R u79 Z346 79),Z5183,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,Z6248,Z1375,Z1375⟩,⟨(R Z2475 u40 40),Z7115,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3247 63)⟩,⟨⟨Z567,Z5365,Z567,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6476,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7611,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3458⟩,⟨⟨(R u79 Z742 79),Z5823,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),Z6660,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2891 104),Z7846,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3721⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4929 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1158 88),Z6087,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2295,Z6937,Z2295,Z2295⟩,Z3119⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5211 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1420 u20 20) u26 26),Z6282,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),Z7166,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z605,Z5408,Z605,Z605⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6551,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2739 113),Z7663,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3536⟩,⟨⟨(R u15 Z760 15),Z5872,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2099,Z6686,Z2099,Z2099⟩,(R u49 Z2930 49),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26),Z5992,(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26)⟩,⟨(R u42 Z2148 42),Z6716,(R u42 Z2148 42),(R u42 Z2148 42)⟩,(R Z3012 u106 106)⟩,⟨⟨(R u65 Z227 65),Z5045,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,Z6132,Z1235,Z1235⟩,⟨(R u42 Z2354 42),Z6996,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3177⟩,⟨⟨(R u42 Z472 42),(R (R Z5266 u20 20) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u94 Z1480 94),Z6338,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2570 113),Z7422,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3319⟩,⟨⟨(R u79 Z657 79),(R (R Z5714 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1897 u33 33),Z6588,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u102 Z2796 102),Z7755,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3617⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4765,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1025,Z6022,Z1025,Z1025⟩,⟨Z2229,Z6847,Z2229,Z2229⟩,Z3071⟩,⟨⟨(R u102 Z291 102),(R (R Z5138 u36 36) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6158,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u102 Z2394 102),Z7036,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u94 Z3219 94)⟩,⟨⟨(R u15 Z531 15),(R (R Z5310 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6444,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2632 113),Z7466,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3392⟩,⟨⟨(R u94 Z711 94),(R (R Z5767 u36 36) u100 100),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6618,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2852 127),Z7810,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1106 88),Z6064,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u42 Z2255 42),Z6900,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3107⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5193 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1389,Z6258,Z1389,Z1389⟩,⟨(R Z2479 u40 40),Z7131,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3251 127)⟩,⟨⟨Z581,Z5371,Z581,Z581⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6488,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7632,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3467⟩,⟨⟨(R u79 Z746 79),Z5834,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2013 104),Z6667,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2898 88),Z7852,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4936 u20 20) u84 84),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1181,Z6092,Z1181,Z1181⟩,⟨Z2326,Z6942,Z2326,Z2326⟩,Z3123⟩,⟨⟨(R u1 Z415 1),(R (R Z5236 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1426,Z6291,Z1426,Z1426⟩,⟨(R u113 Z2531 113),Z7299,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z610,Z5413,Z610,Z610⟩,⟨(R (R Z1787 u33 33) u36 36),Z6556,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2753,Z7673,Z2753,Z2753⟩,Z3542⟩,⟨⟨(R u15 Z764 15),Z5935,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6692,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u113 Z2946 113),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5999,Z917,Z917⟩,⟨(R u42 Z2152 42),Z6729,(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u63 Z3036 63)⟩,⟨⟨(R u65 Z239 65),(R (R Z5062 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6138,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u42 Z2361 42),Z7012,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3198⟩,⟨⟨(R u90 Z491 90),(R (R (R (R Z5272 u20 20) u36 36) u84 84) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1490,Z6347,Z1490,Z1490⟩,⟨(R Z2593 u82 82),Z7430,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3323⟩,⟨⟨Z671,Z5728,Z671,Z671⟩,⟨Z1911,Z6595,Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z7759,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4783 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u81 81),Z6027,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2237,Z6874,Z2237,Z2237⟩,Z3084⟩,⟨⟨(R u15 Z317 15),(R (R Z5153 u36 36) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6163,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7077,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u94 Z3223 94)⟩,⟨⟨(R u79 Z545 79),Z5340,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z6454,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2636 113),Z7482,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3417⟩,⟨⟨(R u94 Z717 94),(R (R Z5779 u36 36) u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6624,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2870,Z7835,Z2870,Z2870⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4894,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u88 Z1117 88) 94),Z6070,(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨Z2275,Z6923,Z2275,Z2275⟩,Z3111⟩,⟨⟨(R u88 Z385 88),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,Z6264,Z1394,Z1394⟩,⟨Z2503,Z7136,Z2503,Z2503⟩,(R u127 Z3255 127)⟩,⟨⟨Z593,(R (R Z5378 u36 36) u100 100),Z593,Z593⟩,⟨(R (R Z1628 u24 24) u30 30),Z6536,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),Z7647,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3493⟩,⟨⟨(R u79 Z750 79),Z5856,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6674,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u104 (R u88 Z2904 88) 104),Z3760⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4956 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1216 88),Z6099,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2339,Z6962,Z2339,Z2339⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5243 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1433 90),Z6311,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2542 49),Z7334,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z614,Z5482,Z614,Z614⟩,⟨Z1808,Z6562,Z1808,Z1808⟩,⟨Z2768,Z7679,Z2768,Z2768⟩,Z3560⟩,⟨⟨(R u15 Z768 15),Z5956,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2135 u97 97),Z6698,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u113 Z2955 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z6011,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u42 Z2156 42),Z6819,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3050 127)⟩,⟨⟨Z268,Z5075,Z268,Z268⟩,⟨(R u90 Z1265 90),Z6147,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u102 Z2376 102),Z7027,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R Z3203 u30 30)⟩,⟨⟨(R u90 Z502 90),(R (R (R (R Z5276 u20 20) u36 36) u84 84) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u94 Z1528 94),Z6416,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2598 49),Z7448,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3328⟩,⟨⟨(R Z695 u30 30),Z5743,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6606,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2826 63),Z7763,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z4795,Z88,Z88⟩,⟨(R Z1075 u81 81),Z6032,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2242,Z6885,Z2242,Z2242⟩,Z3089⟩,⟨⟨(R u79 Z340 79),Z5166,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z6234,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7110,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z556 79),Z5350,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1550 94),Z6464,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2669 u20 20),Z7488,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3451⟩,⟨⟨(R u15 Z732 15),(R (R Z5784 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1975 102),Z6654,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7841,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3697⟩⟩,⟨⟨⟨Z141,Z4917,Z141,Z141⟩,⟨Z1142,Z6082,Z1142,Z1142⟩,⟨(R (R Z2290 u100 100) u106 106),Z6930,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3115⟩,⟨⟨(R u104 Z392 104),(R (R Z5204 u20 20) u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1413,Z6276,Z1413,Z1413⟩,⟨(R u49 Z2514 49),Z7159,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3259 127)⟩,⟨⟨Z601,Z5393,Z601,Z601⟩,⟨(R u94 Z1645 94),Z6546,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2727 113),Z7651,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3500⟩,⟨⟨(R u79 Z754 79),Z5863,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6680,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u49 Z2920 49),Z3764⟩⟩,⟨⟨⟨Z194,(R (R Z5015 u36 36) u100 100),Z194,Z194⟩,⟨(R u88 Z1223 88),Z6110,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2343,Z6970,Z2343,Z2343⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5247 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z6318,Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z7360,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z618,Z5607,Z618,Z618⟩,⟨(R (R Z1814 u97 97) u100 100),Z6567,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2778 u38 38),Z7683,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3589⟩,⟨⟨(R u79 Z788 79),Z5966,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 Z2140 42),Z6703,(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z2966,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z794 79),Z5984,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 Z2145 42),Z6711,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3002⟩,⟨⟨(R u65 Z221 65),Z5032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1232 88),Z6124,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u42 Z2349 42),Z6979,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5262 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1471 u30 30),Z6332,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7395,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3316⟩,⟨⟨(R u79 Z646 79),(R (R Z5711 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6584,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u102 Z2793 102),Z7743,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z6018,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2218,Z6842,Z2218,Z2218⟩,(R u127 Z3062 127)⟩,⟨⟨(R u102 Z282 102),(R (R Z5092 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6154,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2384,Z7033,Z2384,Z2384⟩,Z3214⟩,⟨⟨(R u15 Z519 15),(R (R Z5307 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6436,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2622 113),Z7462,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3375⟩,⟨⟨(R u94 Z707 94),(R (R Z5763 u36 36) u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u102 Z1958 102),Z6614,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2846 127),Z7787,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4863 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1095 18),Z6054,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2249,Z6896,Z2249,Z2249⟩,Z3101⟩,⟨⟨Z349,Z5186,Z349,Z349⟩,⟨Z1376,Z6254,Z1376,Z1376⟩,⟨(R Z2476 u40 40),Z7116,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3248 127)⟩,⟨⟨Z577,Z5368,Z577,Z577⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6477,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2694 u100 100),Z7625,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3462⟩,⟨⟨(R u79 Z743 79),Z5824,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2004 104),Z6662,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2892 88),Z7848,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4933 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1159 88),Z6088,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2300,Z6938,Z2300,Z2300⟩,Z3120⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R (R Z5212 u20 20) u36 36) u84 84) u100 100),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1421 90),Z6286,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2526 113),Z7169,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z606,Z5410,Z606,Z606⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),Z6552,(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,⟨(R u113 Z2744 113),Z7664,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3538⟩,⟨⟨(R u15 Z761 15),Z5882,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2102,Z6688,Z2102,Z2102⟩,(R u49 Z2932 49),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z5995,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u42 Z2149 42),Z6719,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z232 65),Z5047,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1247,Z6134,Z1247,Z1247⟩,⟨(R u42 Z2355 42),Z6998,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3182⟩,⟨⟨(R Z480 u26 26),(R (R Z5267 u20 20) u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 Z1481 94),Z6342,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2572 113),Z7424,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3320⟩,⟨⟨(R u79 Z659 79),(R (R Z5715 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1899 102),Z6590,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2799 102),Z7756,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4768 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,Z6023,Z1037,Z1037⟩,⟨Z2230,Z6861,Z2230,Z2230⟩,Z3073⟩,⟨⟨Z294,Z5144,Z294,Z294⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6159,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R Z2397 u106 106),Z7066,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3220⟩,⟨⟨(R u79 Z539 79),(R (R Z5312 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6446,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2633 113),Z7467,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3395⟩,⟨⟨(R u94 Z714 94),(R (R Z5774 u36 36) u100 100),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6620,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2855,Z7811,Z2855,Z2855⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1110 94),Z6066,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u42 Z2258 42),Z6917,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3108⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5195 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1390,Z6260,Z1390,Z1390⟩,⟨(R u104 Z2491 104),Z7132,(R u104 Z2491 104),(R u104 Z2491 104)⟩,(R u127 Z3252 127)⟩,⟨⟨Z583,(R (R Z5374 u36 36) u100 100),Z583,Z583⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6492,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7643,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3488⟩,⟨⟨(R u79 Z747 79),Z5853,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,Z6668,Z2029,Z2029⟩,(R u104 Z2899 104),Z3756⟩⟩,⟨⟨⟨Z172,(R (R Z4942 u36 36) u100 100),Z172,Z172⟩,⟨(R u88 Z1210 88),Z6094,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2327,Z6943,Z2327,Z2327⟩,Z3124⟩,⟨⟨(R u1 Z420 1),(R (R (R (R Z5237 u20 20) u36 36) u84 84) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1427,Z6292,Z1427,Z1427⟩,⟨(R u113 Z2534 113),Z7305,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z611,Z5414,Z611,Z611⟩,⟨(R (R Z1788 u33 33) u36 36),Z6558,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2755,Z7676,Z2755,Z2755⟩,Z3553⟩,⟨⟨(R u15 Z765 15),Z5939,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6694,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u113 Z2947 113),Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3873,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z934,Z6006,Z934,Z934⟩,⟨(R u42 Z2153 42),Z6746,(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u63 Z3037 63)⟩,⟨⟨Z244,(R (R (R (R Z5063 u20 20) u36 36) u84 84) u100 100),Z244,Z244⟩,⟨(R (R Z1260 u17 17) u26 26),Z6139,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2364,Z7022,Z2364,Z2364⟩,(R Z3199 u30 30)⟩,⟨⟨Z496,(R (R (R (R Z5273 u20 20) u36 36) u84 84) u100 100),Z496,Z496⟩,⟨Z1491,Z6410,Z1491,Z1491⟩,⟨Z2594,Z7432,Z2594,Z2594⟩,Z3324⟩,⟨⟨Z682,Z5738,Z682,Z682⟩,⟨(R Z1923 u97 97),Z6596,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2815 63),Z7760,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1071 u81 81),Z6028,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2238,Z6876,Z2238,Z2238⟩,Z3085⟩,⟨⟨(R u15 Z320 15),(R (R Z5154 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z6164,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7080,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3224⟩,⟨⟨(R u79 Z550 79),Z5341,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z6455,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨Z2645,Z7484,Z2645,Z2645⟩,Z3418⟩,⟨⟨Z719,(R (R Z5781 u36 36) u100 100),Z719,Z719⟩,⟨(R u102 Z1967 102),Z6626,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2880 u40 40),Z7836,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4898,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1118 88),Z6071,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2278,Z6926,Z2278,Z2278⟩,Z3112⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5200 u20 20) u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1400,Z6270,Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z7147,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3256 127)⟩,⟨⟨Z595,(R (R Z5379 u36 36) u100 100),Z595,Z595⟩,⟨(R Z1629 u30 30),Z6538,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2707 49),Z7648,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3495⟩,⟨⟨(R u79 Z751 79),Z5857,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6675,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u104 (R u88 Z2905 88) 104),Z3761⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5002 u36 36) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1217 88),Z6100,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2340,Z6965,Z2340,Z2340⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5244 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1436 90),Z6312,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2543 49),Z7338,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z615,Z5495,Z615,Z615⟩,⟨Z1809,Z6563,Z1809,Z1809⟩,⟨(R Z2774 u38 38),Z7680,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3575⟩,⟨⟨(R u79 Z785 79),Z5958,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u42 Z2137 42),Z6699,(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u113 Z2956 113),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3879,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z941 u17 17) u20 20),Z6012,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2189,Z6821,Z2189,Z2189⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z269 u38 38),Z5077,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1287 u81 81),Z6148,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2377,Z7028,Z2377,Z2377⟩,Z3208⟩,⟨⟨(R Z507 u106 106),(R (R Z5288 u20 20) u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u94 Z1529 94),Z6418,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2607 49),Z7450,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3352⟩,⟨⟨(R Z696 u30 30),Z5746,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6607,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2834 127),Z7765,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,Z6038,Z1076,Z1076⟩,⟨(R u42 Z2243 42),Z6886,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3091⟩,⟨⟨(R u79 Z341 79),Z5168,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,Z6242,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7112,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z557 79),Z5352,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,Z6470,Z1553,Z1553⟩,⟨(R (R Z2670 u20 20) u36 36),Z7568,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3452⟩,⟨⟨(R u15 Z734 15),(R (R Z5785 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1977,Z6656,Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),Z7842,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3701⟩⟩,⟨⟨⟨Z146,(R (R Z4924 u20 20) u84 84),Z146,Z146⟩,⟨(R Z1153 u24 24),Z6083,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2291 u106 106),Z6931,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3116⟩,⟨⟨(R u88 Z393 88),(R (R Z5205 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6278,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),Z7162,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3260 127)⟩,⟨⟨Z602,Z5403,Z602,Z602⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6547,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2731 113),Z7655,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3505⟩,⟨⟨(R u79 Z755 79),Z5864,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,Z6682,Z2083,Z2083⟩,(R u49 Z2921 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5017 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1224 88),Z6112,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2344,Z6972,Z2344,Z2344⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5248 u20 20) u36 36) u84 84) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,Z6319,Z1464,Z1464⟩,⟨(R u49 Z2547 49),Z7368,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z621 15),Z5628,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6568,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2781,Z7684,Z2781,Z2781⟩,Z3591⟩,⟨⟨(R u79 Z789 79),Z5967,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u42 Z2141 42),Z6704,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u42 Z2977 42),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24772 ok24772)
