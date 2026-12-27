import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s37831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 9002983966861419020308) (lf 57349)) (node (lf 1368227) (lf 1135014320159031342) (lf 1368227) (lf 1368227)) (node (lf 1908933) (lf 9298023790048298139676) (lf 1908933) (lf 1908933)) (node (lf 62129722712109) (lf 1117010363386036310) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10403029131) (lf 3293515) (lf 118760812511306) (lf 10403029131)) (node (lf 16040452263) (lf 963875884313002048) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 963864885774172204) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676557187077582258228) (lf 1826876) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980840616371454885892) (lf 3506553) (lf 8560280143281303289912) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 138549404860512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 864790092018352180) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956054201) (lf 1044943972181205062) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537319477261) (lf 819744752848519196) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311917) (lf 6443139088) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892547) (lf 1116994970223116346) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 9002956938666584981512) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3457327) (lf 97867943788586) (lf 1597575)) (node (lf 3825524745) (lf 98966986162228) (lf 3825524745) (lf 3825524745)) (node (lf 14698504331) (lf 9298140883638609985564) (lf 14698504331) (lf 14698504331)) (node (lf 7584211051) (lf 12818907144) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537246859) (lf 3490135) (lf 134155988795496) (lf 10537246859)) (node (lf 92487031301390908245950482) (lf 1135012670153392192) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 9297969756748374245422) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982748852) (lf 14764728412) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1237127) (lf 3473791) (lf 1044953867785797692) (lf 1237127)) (node (lf 4362543159) (lf 1116978477548142608) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 963869283820683316) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 1099000918718709842) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521223348365) (lf 107212853477404) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 6715389547731715719196) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1135012667535818816) (lf 16443613413) (lf 16443613413)) (node (lf 2105473) (lf 120955675049996) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 127555295051826) (lf 13221666949)) (node (lf 129205167038635) (lf 981884785264377910) (lf 129205167038635) (lf 129205167038635)) (node (lf 1941645) (lf 9297969755648862617644) (lf 1941645) (lf 1941645)) (node (lf 1990771) (lf 1004421473555382284) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 3490145) (lf 8117450191423830261802) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 117653516222499) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151174) (lf 1135002771931119662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 990889780932476978) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416360585) (lf 98966985670672) (lf 9003002007648207601732) (lf 12416360585)) (node (lf 16711688377) (lf 837768490630152208) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 9150449851752004452406) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019261) (lf 630578718649188360) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 778267) (lf 963877534184423468) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 9150368772665060474908) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 117653516222542) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 9932603412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 14093533244) (lf 13355901063)) (node (lf 1351139265865949196) (lf 981891933633462330) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 63228026183699) (lf 864785692092792876) (lf 63228026183699) (lf 63228026183699)) (node (lf 16309182643) (lf 1004418175557320724) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 3441009) (lf 972878680487854136) (lf 12013707411)) (node (lf 11363716799950764785684) (lf 981902379597906006) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526963769429) (lf 819754095744565300) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 129757338239036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107144219) (lf 10939531280) (lf 9003056058540317540434) (lf 6107144219)) (node (lf 1126004372998013082) (lf 102262098051088) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450662432) (lf 864793390553235514) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609606975724) (lf 120955406614536) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826967) (lf 878301994572759086) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 9297978754052024352796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 1135024762163740756) (lf 7315742763) (lf 7315742763)) (node (lf 3326221) (lf 882786895388966932) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 93469628776486) (lf 90119)) (node (lf 3691372583) (lf 878304193998700596) (lf 3691372583) (lf 3691372583)) (node (lf 1777801) (lf 1134992876326469660) (lf 1777801) (lf 1777801)) (node (lf 110016824881924623630630956) (lf 1135026961187078234) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3457359) (lf 120960372670546) (lf 13624270987)) (node (lf 12953444525) (lf 105564055797824) (lf 12953444525) (lf 12953444525)) (node (lf 64327672045651) (lf 981879284283686956) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 13289119814) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516339626131) (lf 3244411) (lf 9003074058645175894072) (lf 99516339626131)) (node (lf 101717107859607) (lf 138549404860528) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 981883680853704756) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812229816) (lf 972888576562495562) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237020685) (lf 864776894657355804) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 117654187327504) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 105558754050112) (lf 1925283) (lf 1925283)) (node (lf 2105535) (lf 7231790286609372577804) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3227955) (lf 111062083518506) (lf 1335443)) (node (lf 162731479318536) (lf 1116999922052169780) (lf 162731479318536) (lf 162731479318536)) (node (lf 1941707) (lf 1116978477548830748) (lf 1941707) (lf 1941707)) (node (lf 7449927727) (lf 882780300131205128) (lf 7449927727) (lf 7449927727))) (node (node (lf 11610988677) (lf 3277145) (lf 972868784883204134) (lf 11610988677)) (node (lf 100617462112403) (lf 13086916686) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632852) (lf 837765193840148526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 15571083368) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 107214061027363) (lf 7453376426261984362564) (lf 14429642899)) (node (lf 66524816023605) (lf 94563637493776) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605909) (lf 9150566944242804670516) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 1062968266563772504) (lf 16980599019) (lf 16980599019))) (node (node (lf 720662262378037388) (lf 1116999920441557020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96718788228421268288241696) (lf 774704903452196892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 9150548936441364922432) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 8560036924712169029644) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 107764488110136) (lf 4764803079)) (node (lf 129204361715851) (lf 100066497790006) (lf 129204361715851) (lf 129204361715851)) (node (lf 43435743043599) (lf 819749696624312364) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896947) (lf 12819005460) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784716) (lf 3228003) (lf 7748461271151486107698) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 119859854393428) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415303) (lf 95665028497454) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393833) (lf 1004418177973239864) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14564139169) (lf 102265520603152) (lf 9003002008747719229510) (lf 14564139169)) (node (lf 67624059232299) (lf 963869282075574288) (lf 67624059232299) (lf 67624059232299)) (node (lf 794719) (lf 100062001266742) (lf 794719) (lf 794719)) (node (lf 68726792364093) (lf 666607515668217864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86441664369572614215221262) (lf 94565516541987) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 810733700068573212) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 136347495596110) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260675) (lf 118757188632596) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1140924423) (lf 3293509) (lf 15838576700) (lf 1140924423)) (node (lf 15906218125) (lf 107214866874426) (lf 15906218125) (lf 15906218125)) (node (lf 102158438020455122562727954) (lf 9150449846254446313516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415253) (lf 1044916484390510612) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013756563) (lf 3539313) (lf 1098979471933276216) (lf 12013756563)) (node (lf 134702322573461) (lf 1117010368419266646) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549304248956297302) (lf 837768491972378676) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775554777) (lf 1004418178778546244) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361555) (lf 136350381572112) (lf 9003056061838852423768) (lf 10537361555)) (node (lf 35738222026781) (lf 105558753935376) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 1135009369000886330) (lf 942183) (lf 942183)) (node (lf 1153060609204256988) (lf 8707610875103090622472) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 2214830097) (lf 95668451049518) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 7896044218846057807900) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 1135026961187029076) (lf 16040960235) (lf 16040960235)) (node (lf 3457297) (lf 990873288056471572) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 107763280150566) (lf 1106053)) (node (lf 100617059360903) (lf 98966985883700) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 85769423847452) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 138546787516512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 120960775323736) (lf 7453250302387237781643)) (node (lf 12886327468) (lf 105564055928896) (lf 12886327468) (lf 12886327468)) (node (lf 64327135158293) (lf 1135001672419639340) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 14966931530) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626117) (lf 3416479) (lf 972885277557686332) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 774704900767711248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 1135006070466002996) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 1044946171204460618) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 107212853329948) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 1135026961187029008) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 105560633098304) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 93467883945996) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 129753781469226) (lf 1409359877)) (node (lf 32438747504683) (lf 1135014320561684532) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906611403) (lf 6862999537914772619308) (lf 15906611403) (lf 15906611403)) (node (lf 131407344877742) (lf 990866691188293640) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140973579) (lf 3178845) (lf 9002893904764476096550) (lf 1140973579)) (node (lf 102816619585683) (lf 119859854393422) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426915254355) (lf 864786791201767470) (lf 65426915254355) (lf 65426915254355)) (node (lf 113038991888536552793096246) (lf 16375513183) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10134659209) (lf 117660831105059) (lf 7969939303522319876164) (lf 10134659209)) (node (lf 12416639157) (lf 1116987273641295888) (lf 12416639157) (lf 12416639157)) (node (lf 53332555767837) (lf 1135006070466150452) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 1044956066809110620) (lf 16846315707) (lf 16846315707))) (node (node (lf 990878240020267148) (lf 810742501865848876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248559289) (lf 774704905331245084) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 9150566950839874437184) (lf 6912794663) (lf 6912794663)) (node (lf 8657969249) (lf 8560235083095773691916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 118759604551736) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 1135007172595253302) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339913230) (lf 7084387488397454164012) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 1004400583371014164) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 3178861) (lf 8117450195821876772914) (lf 3422724115)) (node (lf 33538930286613) (lf 13087014996) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 1116988373153349678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 107758515421244) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 972878685320429716) (lf 107215269134352) (lf 9003002010946742485066) (lf 972878685320429716)) (node (lf 94905178124557991190806554) (lf 1135006070465789968) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827035) (lf 963870383332311094) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 93467615510536) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 1116987273641295907) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 810733702350274588) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161893) (lf 1135026961187029070) (lf 7584161893) (lf 7584161893)) (node (lf 3326211) (lf 134150351650836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122437) (lf 3227975) (lf 120959433146436) (lf 1122437)) (node (lf 11142328850567594852390) (lf 1135014320964337722) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605092909203) (lf 1135001672419491884) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 14966636582) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 3342709) (lf 9002893914660080746552) (lf 1220629)) (node (lf 1098979476296319124) (lf 119857707090010) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711885015) (lf 837768494254080052) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283625) (lf 1044942872669577284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 774704900767768604) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 105560632983568) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 102262098264122) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056863) (lf 972852292208787464) (lf 1056863) (lf 1056863))) (node (node (lf 6509830161) (lf 981891932828155950) (lf 6509830161) (lf 6509830161)) (node (lf 1630405) (lf 9297996768450533867548) (lf 1630405) (lf 1630405)) (node (lf 16040943819) (lf 136347495825492) (lf 16040943819) (lf 16040943819)) (node (lf 3293461) (lf 8117450179329202356244) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 120957419880486) (lf 1597573)) (node (lf 1035927981531652258) (lf 981891933230809140) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175256455500754599946) (lf 9150548916650155622428) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 1826879) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957921293) (lf 3391829) (lf 127558113624156) (lf 24740957921293)) (node (lf 32439284441139) (lf 1116998271643877440) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610181) (lf 810743596075876398) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040563618513076) (lf 14497079384) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838659603) (lf 3539325) (lf 990907372917112892) (lf 5838659603)) (node (lf 1515577) (lf 864776894657298448) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 98963563380788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 990907373118521426) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 963877533110681628) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 136347495825424) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 981890277923520576) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 107761535320076) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 111062620389426) (lf 4630683653)) (node (lf 102816082665643) (lf 100066497511478) (lf 102816082665643) (lf 102816082665643)) (node (lf 1941701) (lf 8043591158634331406380) (lf 1941701) (lf 1941701)) (node (lf 1657386792662171752) (lf 14966423564) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301985295) (lf 3375457) (lf 828755793951522858) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 13087146062) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426915254295) (lf 9150449847353957941294) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130743) (lf 1004418177033715754) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139159) (lf 89620666875920) (lf 9002956971651933814852) (lf 14564139159)) (node (lf 16711622839) (lf 95663149137936) (lf 16711622839) (lf 16711622839)) (node (lf 12839366271999406669852) (lf 837769593765707830) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298289549712696230074) (lf 1062977062656868447) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 837764099630121004) (lf 270351) (lf 270351)) (node (lf 565315) (lf 783712102304301084) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1135012667535917120) (lf 15638257831) (lf 15638257831)) (node (lf 17249050817) (lf 91269397528596) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 134152767569976) (lf 13355786375)) (node (lf 59927477723179) (lf 102265520767034) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026200147) (lf 837764096207568940) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880275) (lf 1004410478975811604) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 3342701) (lf 9003056040948131495986) (lf 5570256915)) (node (lf 11363464596172608782356) (lf 13087146068) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1777753) (lf 9298276001523035996206) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 118753631862844) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 13086916624) (lf 9002984000946279481426) (lf 1269787)) (node (lf 138001260044443) (lf 1116992771199516688) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695256) (lf 864793388271534138) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224719085) (lf 107761266884616) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564827) (lf 1135001675037114412) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 819740899725983772) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 981902372551442516) (lf 16712016101) (lf 16712016101)) (node (lf 3178765) (lf 7231952420594004721684) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5033271307) (lf 3162443) (lf 118760544075846) (lf 5033271307)) (node (lf 11745452199) (lf 107215269249088) (lf 11745452199) (lf 11745452199)) (node (lf 1089988771729391762) (lf 94565516869676) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329300565) (lf 12819300408) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10182836931262867980292) (lf 3408249) (lf 8117513249515194957880) (lf 10182836931262867980292)) (node (lf 1499191) (lf 10939662432) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 864790090139303988) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238713) (lf 1004413780866187334) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 783715955829489692) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977645) (lf 7516831760) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 963872582355566650) (lf 1876163) (lf 1876163)) (node (lf 974959) (lf 8117450172732132589576) (lf 974959) (lf 974959))) (node (node (lf 1581217) (lf 107214061568046) (lf 1581217) (lf 1581217)) (node (lf 1630345) (lf 8043645193033766928412) (lf 1630345) (lf 1630345)) (node (lf 15772246187) (lf 981902374027870294) (lf 15772246187) (lf 15772246187)) (node (lf 3473693) (lf 8117513229723985657876) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 8560280123490093989908) (lf 90117)) (node (lf 1400995) (lf 819754099167117364) (lf 1400995) (lf 1400995)) (node (lf 1613961) (lf 85767544750108) (lf 1613961) (lf 1613961)) (node (lf 68727060930661) (lf 1135024762163953750) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476770955) (lf 3359055) (lf 127556905664586) (lf 11476770955)) (node (lf 16040452239) (lf 981890282822516800) (lf 16040452239) (lf 16040452239)) (node (lf 64327403610195) (lf 9150548925446248644652) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434528969722038816768052) (lf 13154902084) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645553156100) (lf 3539321) (lf 8707854095871248138296) (lf 10182981059645553156100)) (node (lf 101717107957927) (lf 138551552344160) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 9150449850652492824628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136904835801273) (lf 1062958370959122502) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129505521677) (lf 878301993364799516) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311901) (lf 7516880912) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 1135009369001033786) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 9003001974662858768392) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3506479) (lf 101166478721066) (lf 1204363)) (node (lf 7046897703) (lf 98963563241524) (lf 7046897703) (lf 7046897703)) (node (lf 1053962173196812426) (lf 85769423945756) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 9127583752) (lf 7584211047) (lf 7584211047))) (node (node (lf 11610988683) (lf 3539287) (lf 134156257230956) (lf 11610988683)) (node (lf 92487031319405306755432466) (lf 1135012667535679552) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 819750795330633774) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 14967079004) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 3506559) (lf 1098997064119550012) (lf 1499287)) (node (lf 66524816023607) (lf 1134992876326060048) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 9298122882434240004148) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 990910671653404760) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682645) (lf 89620667564060) (lf 121506840682645) (lf 121506840682645)) (node (lf 70922862567481) (lf 6862963500321660567580) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676933) (lf 8043744292016778559552) (lf 15906676933) (lf 15906676933)) (node (lf 8658067577) (lf 127552744914956) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 882786900221427845) (lf 3359035) (lf 129754318340146) (lf 882786900221427845)) (node (lf 129204227498123) (lf 981891933365026870) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906611341) (lf 819749695416352812) (lf 15906611341) (lf 15906611341)) (node (lf 7986913395) (lf 990868890211549196) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 3514795) (lf 8117513241818613563434) (lf 10035172900632860393480)) (node (lf 1482805) (lf 117660831105108) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 963865983540953134) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 122607895019576) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563844233) (lf 107214463729680) (lf 9003056050843736145988) (lf 14563844233)) (node (lf 1116998273120780468) (lf 864790088797028368) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353181) (lf 100062001217590) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 8117197971152999383048) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 188431) (lf 981891932693938220) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 6715425576528734748700) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 119852807913550) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 107762072190996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 14496235580) (lf 13356032135)) (node (lf 11611234445) (lf 102265520914490) (lf 11611234445) (lf 11611234445)) (node (lf 102158438020456222141603906) (lf 7896071249239915102252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 1004421474092253204) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 3457393) (lf 990893079265771576) (lf 14161191059)) (node (lf 11363716799950966136852) (lf 117660831187030) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12691900407449987498068) (lf 9150404814656219037748) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955258445145505848) (lf 891820484734795844) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959644179) (lf 13087014928) (lf 8560280160873489334360) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 1116994970222805008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 9150449853951027707962) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 127552476479496) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826959) (lf 837765199141748782) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 7084387479601361141788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960523) (lf 119853210615892) (lf 7449960523) (lf 7449960523)) (node (lf 3375377) (lf 891794094777925652) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155655) (lf 3424553) (lf 97867675353126) (lf 155655)) (node (lf 3691307015) (lf 864790088797028387) (lf 3691307015) (lf 3691307015)) (node (lf 1908873) (lf 963856087936303132) (lf 1908873) (lf 1908873)) (node (lf 13429734148749317144620) (lf 1135026961187209306) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476885643) (lf 3490127) (lf 127557442535506) (lf 11476885643)) (node (lf 12886327468) (lf 105559559266368) (lf 12886327468) (lf 12886327468)) (node (lf 51132995624981) (lf 9298140892434703007788) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320629) (lf 13288333382) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312389) (lf 3309947) (lf 891820483057057852) (lf 10537312389)) (node (lf 135802102669479) (lf 138551552344176) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 98962489589812) (lf 121510733439131) (lf 121510733439131)) (node (lf 9187586568371679461560) (lf 1004421477716131914) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51131384569877) (lf 864780749122306076) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 1117010363385823248) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 963875879145553984) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 7748299120674179547148) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3309875) (lf 118758665027626) (lf 1597587)) (node (lf 162734700691494) (lf 1135006070465789987) (lf 162734700691494) (lf 162734700691494)) (node (lf 1663117) (lf 1134992876326748188) (lf 1663117) (lf 1663117)) (node (lf 7449731119) (lf 909801897895477256) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119757) (lf 3359067) (lf 1044926379994873894) (lf 11611119757)) (node (lf 133602945179827) (lf 117658683621454) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400518164) (lf 837765194645454894) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896951) (lf 15838576735) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 107214866432035) (lf 7748524331441874059332) (lf 12282159239)) (node (lf 8120639541) (lf 963864884028997648) (lf 8120639541) (lf 8120639541)) (node (lf 51133398294557) (lf 9298140896832749518900) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 1062972122102333528) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 1134996726765027356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601568) (lf 7895981168451274506268) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 9298122889031309770816) (lf 7986815079) (lf 7986815079)) (node (lf 8658034801) (lf 882782497342455820) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 108863999754296) (lf 2617368583)) (node (lf 6862972516324592599178) (lf 107214598438966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920488879339946054) (lf 819749697698054188) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8255332435) (lf 14966489108) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224996691971784712) (lf 3260771) (lf 882803388063383602) (lf 1224996691971784712)) (node (lf 33538661834773) (lf 6443139107) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 1116988373153251374) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295513) (lf 972882535221231672) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14564139145) (lf 107214866432016) (lf 9003074066341757288518) (lf 14564139145)) (node (lf 94902964506261946789871642) (lf 98962489376784) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 100063075008566) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 7748299118475156291592) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 94568939651116) (lf 1319067) (lf 1319067)) (node (lf 1459221260487139394) (lf 810733700471226396) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584161895) (lf 138546787287118) (lf 7584161895) (lf 7584161895)) (node (lf 3285391) (lf 120956211920916) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1140924421) (lf 3342661) (lf 16375513148) (lf 1140924421)) (node (lf 129753983303820) (lf 1116994973108994106) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020456222074355730) (lf 9298023798844391161900) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329415221) (lf 1062930883168428052) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161240211) (lf 3178869) (lf 7748515317645549535288) (lf 14161240211)) (node (lf 134702591025301) (lf 1135024766928781398) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549304248956297300) (lf 837768492375031860) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 136905775554745) (lf 972885278027612228) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361547) (lf 136352529055760) (lf 9003074076237361938520) (lf 10537361547)) (node (lf 68723839311931) (lf 963875879145439248) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 963872580610719802) (lf 942187) (lf 942187)) (node (lf 1056891) (lf 9002758780282980319240) (lf 1056891) (lf 1056891))) (node (node (lf 4362346525) (lf 95663149309998) (lf 4362346525) (lf 4362346525)) (node (lf 14430036103) (lf 837755299040804892) (lf 14430036103) (lf 14430036103)) (node (lf 16846266603) (lf 7516979284) (lf 16846266603) (lf 16846266603)) (node (lf 3490065) (lf 1098959680723976212) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 111061815083046) (lf 1138821)) (node (lf 127005875364007) (lf 107214463942708) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 1116978477548601372) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726061) (lf 1135043453861691488) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 3227987) (lf 127557845188696) (lf 1155085)) (node (lf 1573038) (lf 105560633008192) (lf 1573038) (lf 1573038)) (node (lf 51133264076869) (lf 1116987273641852972) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641205941) (lf 14094426194) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 810733704834072708) (lf 3441021) (lf 990899676335603772) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 783712100156669968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 963869282075836468) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 1062960569982378058) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 85767544397852) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 7516979216) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1116998268757852224) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 97865930522636) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 101167015591986) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 837769597188259894) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14832722061) (lf 7084360466799689891884) (lf 14832722061) (lf 14832722061)) (node (lf 70926084186217) (lf 1004423672310235144) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140973575) (lf 3244381) (lf 9002956955159259398182) (lf 1140973575)) (node (lf 133603213631667) (lf 10939531342) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587159) (lf 7896071250339426730030) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 16376389748) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416376981) (lf 119859854393379) (lf 8117513256112264724548) (lf 12416376981)) (node (lf 136901614297269) (lf 1135001672419213328) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057693) (lf 1116991671688364084) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1062970465587028060) (lf 16846250203) (lf 16846250203))) (node (node (lf 990879889489035404) (lf 810742495423397932) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17248559265) (lf 9150359765465805717532) (lf 17248559265) (lf 17248559265)) (node (lf 16040927463) (lf 9298140903429819285568) (lf 16040927463) (lf 16040927463)) (node (lf 8657969217) (lf 8117540246923703418892) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 120958627840056) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 1135014320695902262) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 837764093925867564) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 81370236289044) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 3244397) (lf 7748524321546269409330) (lf 5570207763)) (node (lf 64325524332597) (lf 7516880931) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571222) (lf 1135002771931267118) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 122608700391484) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972878684649324680) (lf 10939383824) (lf 9003074068540780544074) (lf 972878684649324680)) (node (lf 102816351084699) (lf 864791188308672528) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 1116992771199860790) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 97865662087176) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826977) (lf 1116987276527599660) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 9150395794262824747036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032805) (lf 7516979278) (lf 8121032805) (lf 8121032805)) (node (lf 3211529) (lf 7231871355800711905300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138699) (lf 3260743) (lf 127556503011396) (lf 1138699)) (node (lf 11142328850567594852366) (lf 105558351282211) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361344659) (lf 963864884029325356) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306045013) (lf 14966669354) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 29139004465171) (lf 3252619) (lf 8117477220718175928376) (lf 29139004465171)) (node (lf 1098979476296319124) (lf 119859854573658) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2040025) (lf 9150422829054728552500) (lf 2040025) (lf 2040025)) (node (lf 141303956283609) (lf 1062957271447494724) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698111123) (lf 774708756574732316) (lf 14698111123) (lf 14698111123)) (node (lf 33539064438813) (lf 1116998268757737488) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 1116994970223018042) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 990866690986704904) (lf 1007735) (lf 1007735))) (node (node (lf 6510092321) (lf 107214061436974) (lf 6510092321) (lf 6510092321)) (node (lf 14564253893) (lf 864776895597117468) (lf 14564253893) (lf 14564253893)) (node (lf 16040943787) (lf 138546787516500) (lf 16040943787) (lf 16040943787)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 127554489745446) (lf 1138823)) (node (lf 1035923583015338118) (lf 98966986031156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328513094792527882) (lf 981870487116922908) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 122608834625599) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652990688889487364) (lf 3424597) (lf 129757136912476) (lf 9887652990688889487364)) (node (lf 30240126951443) (lf 1116998268757762112) (lf 30240126951443) (lf 30240126951443)) (node (lf 48933972254741) (lf 810743596881182766) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863540) (lf 14496292952) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5838659591) (lf 3359103) (lf 1044950569250865212) (lf 5838659591)) (node (lf 35737953558581) (lf 85767544340496) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 1116991671688134708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 1004423677276291154) (lf 8255332443) (lf 8255332443))) (node (node (lf 86322065875085) (lf 981874339434151964) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 138546787516432) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 105559559405632) (lf 7852564549) (lf 7852564549)) (node (lf 1958079) (lf 108861046964236) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 115460666966066) (lf 9463472261)) (node (lf 96218878664843) (lf 107214598160438) (lf 96218878664843) (lf 96218878664843)) (node (lf 1613965) (lf 810742497369554988) (lf 1613965) (lf 1613965)) (node (lf 1657395039200723052) (lf 882782499154460684) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222795) (lf 3408225) (lf 7453313361573549899818) (lf 11745222795)) (node (lf 8929061901273753084066) (lf 136350381572174) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 65426781003847) (lf 95663149400110) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 105015306321970) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805747849) (lf 107212852920336) (lf 8117540277710028996676) (lf 10805747849)) (node (lf 12953526453) (lf 963865983540641808) (lf 12953526453) (lf 12953526453)) (node (lf 12839492372788973043740) (lf 864791189650931766) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 5460866824533992112136) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 94568939372588) (lf 778273) (lf 778273)) (node (lf 581699) (lf 783712102706954268) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1116998268758130752) (lf 16040911047) (lf 16040911047)) (node (lf 17249018049) (lf 93468420816916) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 13153894460) (lf 11208351879)) (node (lf 59926403964941) (lf 107214866595898) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033483997203) (lf 9150422824656682041388) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880243) (lf 1004411578487455764) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 3285391) (lf 891813885987225656) (lf 5570453523)) (node (lf 11363716799950966136882) (lf 136350381572180) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332287348821) (lf 7084369478396991160372) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943320) (lf 120952655151164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1946378259) (lf 117660831105040) (lf 8560280157574954451026) (lf 1946378259)) (node (lf 855786745484361882) (lf 1135007169977434128) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517664) (lf 864793388674187322) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224719069) (lf 111059801817096) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826971) (lf 1135014320024813612) (lf 1826971) (lf 1826971)) (node (lf 56630687948871) (lf 819740900531290140) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355080093924) (lf 117654187327572) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244301) (lf 7748461254658811691028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033517067) (lf 3195211) (lf 120959567364166) (lf 5033517067)) (node (lf 11745452175) (lf 105564055699520) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 1116987273641623596) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329300533) (lf 14966784056) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182981046450943836164) (lf 3424633) (lf 9002956965054864048184) (lf 10182981046450943836164)) (node (lf 65424633258007) (lf 13087146080) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398212635) (lf 7896071253637961613364) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905641107641) (lf 1004421477447696454) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8043618171440365453450) (lf 878297595318222876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 138546787237904) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 981886979791339578) (lf 1876131) (lf 1876131)) (node (lf 974943) (lf 9002893888271801679880) (lf 974943) (lf 974943))) (node (node (lf 319523) (lf 1116988376039227438) (lf 319523) (lf 319523)) (node (lf 14564253833) (lf 864776896805077020) (lf 14564253833) (lf 14564253833)) (node (lf 9224444023324234301610) (lf 9298140915524447191126) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490077) (lf 8707809040083765051412) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 9003001981259928535060) (lf 155653)) (node (lf 1466531) (lf 878301994975412276) (lf 1466531) (lf 1466531)) (node (lf 15637979273) (lf 963856087936253980) (lf 15637979273) (lf 15637979273)) (node (lf 62129722662957) (lf 119854284406874) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13624254603) (lf 3408207) (lf 134153975529546) (lf 13624254603)) (node (lf 96218744414351) (lf 981891934036115520) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 9298122878036193493036) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676543674628493180980) (lf 13154115652) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537312403) (lf 3187075) (lf 9003002001051137835064) (lf 10537312403)) (node (lf 101717107957911) (lf 136350381572208) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 9298023803242437673012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360920) (lf 1062972120894373958) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51131384602653) (lf 837759151358033948) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 136347495596048) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990891) (lf 1135009369001164858) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 8707908112678497615880) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3522863) (lf 11408998442) (lf 1335435)) (node (lf 7046750217) (lf 107214464221236) (lf 7046750217) (lf 7046750217)) (node (lf 1663173) (lf 1116978477548699676) (lf 1663173) (lf 1663173)) (node (lf 7584211023) (lf 14966390792) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 3178841) (lf 7231952430489609371686) (lf 95118293049477)) (node (lf 92487031319406406267060242) (lf 1135014321366990912) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327135043605) (lf 9150404811357684154414) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 15570821224) (lf 8121147495) (lf 8121147495))) (node (node (lf 1761431) (lf 3539327) (lf 1098999263142838332) (lf 1761431)) (node (lf 8120639543) (lf 810742494416699408) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 981883681256456244) (lf 68725987057755) (lf 68725987057755)) (node (lf 114248065300118170422165562) (lf 1004423677678944344) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 121506840682637) (lf 107212853608476) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 7084324429206577840156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 963875879816708160) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 129751768203276) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3391803) (lf 134152364916786) (lf 1105927)) (node (lf 102816082649227) (lf 100066497658934) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062970471896088716) (lf 819749695819005996) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679251) (lf 1004423672578670604) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 3539297) (lf 9003001993354556440618) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 119852807913507) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215151126) (lf 981880382318870574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 1004410481391730744) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14564139157) (lf 100066497314832) (lf 8117513257211776352326) (lf 14564139157)) (node (lf 1531963) (lf 98961281417232) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 963870381587464246) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329366077) (lf 8559919828922833928200) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 516119) (lf 94568939520044) (lf 516119) (lf 516119)) (node (lf 1663171) (lf 6862999529118679597084) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 6443139150) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 111060607123476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 14764703804) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 107214866743354) (lf 15906218155) (lf 15906218155)) (node (lf 102157552558725185994768402) (lf 864785692898099244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306159701) (lf 990873288258060308) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013723795) (lf 3482023) (lf 1044936275599523896) (lf 12013723795)) (node (lf 101716973740181) (lf 117658683834454) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549291054346977364) (lf 9297978767246163886132) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 113643749955257345633878072) (lf 909834883244310596) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107127827) (lf 10939662352) (lf 9003002018643323879512) (lf 6107127827)) (node (lf 35738222026805) (lf 1135009369000722448) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 9298023806540972556346) (lf 876645) (lf 876645)) (node (lf 1153060609606910172) (lf 129751499767816) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8191210140627507527822) (lf 107214061289518) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 837755297832845340) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255266891) (lf 119854284357716) (lf 8255266891) (lf 8255266891)) (node (lf 3408145) (lf 945837291111677972) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155659) (lf 3457321) (lf 101166210285606) (lf 155659)) (node (lf 6912663591) (lf 864790095440904244) (lf 6912663591) (lf 6912663591)) (node (lf 15638143113) (lf 981870486714220572) (lf 15638143113) (lf 15638143113)) (node (lf 13429788191944845590572) (lf 9298276025712291807322) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624369291) (lf 3539279) (lf 129756465823826) (lf 13624369291)) (node (lf 12886327468) (lf 107215269396544) (lf 12886327468) (lf 12886327468)) (node (lf 64327135158341) (lf 94565516967980) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 14966898758) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147990677) (lf 3375485) (lf 909834881834975292) (lf 12147990677)) (node (lf 135801968418983) (lf 1135043456478969976) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 98963563331636) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302006923448) (lf 990902975072010314) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51131384569869) (lf 878307490923020316) (lf 51131384569869) (lf 51131384569869)) (node (lf 95507501207548606221221916) (lf 1135024762163740688) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1990819) (lf 981890277923471424) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 7969660049559096819724) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 120957688315946) (lf 7158066364012550996100)) (node (lf 162734700691464) (lf 1135006073083625524) (lf 162734700691464) (lf 162734700691464)) (node (lf 14832722117) (lf 9298275991627431346204) (lf 14832722117) (lf 14832722117)) (node (lf 16040943791) (lf 1004418174752014344) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907278172292) (lf 3391835) (lf 1098969576328626214) (lf 774704907278172292)) (node (lf 102816485367955) (lf 117660831105102) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 837765195719196718) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 15839518828) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 10939383875) (lf 7748542345840383574084) (lf 14429642887)) (node (lf 8120705081) (lf 94564442800144) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 98963563479092) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 1098997064119550015) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084564) (lf 1135014318951071772) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705568800) (lf 8043555121041219354652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 981890278326222912) (lf 7047274567) (lf 7047274567)) (node (lf 8658034785) (lf 972854491232043020) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764852231) (lf 3178813) (lf 111063023042616) (lf 4764852231)) (node (lf 8633913991695816810658) (lf 1116992774085738550) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12322848423038629232654) (lf 9150404810258172526636) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8255332403) (lf 1004393986301149204) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971768328) (lf 3309923) (lf 945853783786094642) (lf 1224996691971768328)) (node (lf 64325524299827) (lf 10939531348) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164759) (lf 1135002771931168814) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295481) (lf 1004421476508172344) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 828750302433935496) (lf 105564055535632) (lf 8117513259410799607882) (lf 828750302433935496)) (node (lf 94905178124558541550665754) (lf 98963563118608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1116992771199762486) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 8117233999950018412552) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319063) (lf 94565516730412) (lf 1319063) (lf 1319063)) (node (lf 1459212463387459588) (lf 8043591149838238384156) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8121032807) (lf 117654187327566) (lf 8121032807) (lf 8121032807)) (node (lf 3293443) (lf 127553281785876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188959098322862084) (lf 3162439) (lf 115461874925636) (lf 1188959098322862084)) (node (lf 1433647) (lf 1116999922454822970) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 94563637772332) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867109) (lf 1062972117538930708) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 3277173) (lf 7969876246530466807864) (lf 14161436819)) (node (lf 101167217918100) (lf 119857706958938) (lf 101167217918100) (lf 101167217918100)) (node (lf 16711885015) (lf 7896044232040197341236) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 1004421477313478724) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550643867) (lf 138549404860432) (lf 8707908158857985982556) (lf 12550643867)) (node (lf 33539064504365) (lf 981890277923356688) (lf 33539064504365) (lf 33539064504365)) (node (lf 876579) (lf 981886979388637242) (lf 876579) (lf 876579)) (node (lf 1056887) (lf 7231952413996934955016) (lf 1056887) (lf 1056887))) (node (node (lf 6509830173) (lf 107214061338670) (lf 6509830173) (lf 6509830173)) (node (lf 15503777927) (lf 837755300114546716) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 136347495694420) (lf 15906726091) (lf 15906726091)) (node (lf 3522833) (lf 7748515297854340235284) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 115459861659686) (lf 1204357)) (node (lf 127005338427527) (lf 107214463991860) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033081278475) (lf 1134992876326518812) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484325) (lf 1135043453861691504) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944059559947) (lf 3277139) (lf 129756868477016) (lf 15944059559947)) (node (lf 1573036) (lf 107215269527616) (lf 1573036) (lf 1573036)) (node (lf 64327672078421) (lf 1135001672419770412) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104664461493) (lf 14093639762) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 3473789) (lf 1098986069003108412) (lf 1237015)) (node (lf 9076653869361651826838) (lf 810733698323546128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 981883680853753908) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615723) (lf 1099000918181838922) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 89620667334684) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 136347495694352) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 1135012667535769664) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 101164465455116) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 11945869362) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 878304194132918326) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906463885) (lf 810742496161595436) (lf 15906463885) (lf 15906463885)) (node (lf 13577380161132323242088) (lf 1044909887320743944) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154255887) (lf 3277149) (lf 9002983976757023670310) (lf 3154255887)) (node (lf 133602945163411) (lf 13087014990) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426915254343) (lf 864786792409727022) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130791) (lf 1004418176765280294) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860629) (lf 13087014947) (lf 8560235113882099269700) (lf 14563860629)) (node (lf 12953526455) (lf 810743593928343568) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556701) (lf 1135006070466281524) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 1062972122370768988) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 878300894926897196) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 9297933718055750565916) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 105560633245760) (lf 16577798375) (lf 16577798375)) (node (lf 8657838145) (lf 9002983962463372509196) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 127555697705016) (lf 10134560903)) (node (lf 1417261) (lf 864793393975787578) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 837764094328520748) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 122605479100436) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 3260781) (lf 8117513246216660074546) (lf 5570224147)) (node (lf 64325255864341) (lf 10939662420) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 1116988373153480750) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 122609103093820) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 972878685320429704) (lf 13086867472) (lf 8117540285406610391122) (lf 972878685320429704)) (node (lf 138001260109995) (lf 100061195714576) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555800609) (lf 1116992771199991862) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105067245805) (lf 101164197019656) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269911) (lf 1116987273641484332) (lf 1269911) (lf 1269911)) (node (lf 1876165) (lf 9297969746852769595420) (lf 1876165) (lf 1876165)) (node (lf 8121098345) (lf 136347495694414) (lf 8121098345) (lf 8121098345)) (node (lf 3326217) (lf 7748380189865518874644) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1812045835) (lf 3293511) (lf 129755526299716) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 105564055650368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 981879282807242796) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306044981) (lf 12819251250) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 46731190509587) (lf 3277175) (lf 8707773031077955321912) (lf 46731190509587)) (node (lf 134152566751380) (lf 1117012567442522202) (lf 134152566751380) (lf 134152566751380)) (node (lf 1794139) (lf 9297996781644673400884) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 1099000917779185732) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627467) (lf 774704902311346204) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 1135012667535654928) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 1135009369000935482) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 7748515291257270468616) (lf 1007727) (lf 1007727))) (node (node (lf 1319069) (lf 95665028186147) (lf 1319069) (lf 1319069)) (node (lf 1777863) (lf 864776895999770652) (lf 1777863) (lf 1777863)) (node (lf 16846250187) (lf 1135043453861691476) (lf 16846250187) (lf 16846250187)) (node (lf 3391773) (lf 9002893894868871446548) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 129753513033766) (lf 1204359)) (node (lf 1035927981061849222) (lf 107214464090164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328519691862294538) (lf 981870488190664732) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135037413930598572) (lf 122610042732607) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887652997285959254020) (lf 3408215) (lf 134155183489116) (lf 9887652997285959254020)) (node (lf 63225610018867) (lf 1116999922857476160) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327403610133) (lf 810743597954924590) (lf 64327403610133) (lf 64327403610133)) (node (lf 1117027414004498612) (lf 14967046232) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838921751) (lf 3383707) (lf 1098993765584617532) (lf 5838921751)) (node (lf 3825655861) (lf 85768349646864) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029609626) (lf 1135006070466052148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332411) (lf 1044950569250971730) (lf 8255332411) (lf 8255332411))) (node (node (lf 121506572230805) (lf 981891931620196380) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 1135043453861691408) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 105560633147456) (lf 15906709733) (lf 15906709733)) (node (lf 1827007) (lf 115458116829196) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000343173) (lf 3473719) (lf 118759201898546) (lf 10000343173)) (node (lf 129204361732267) (lf 107214598209590) (lf 129204361732267) (lf 129204361732267)) (node (lf 1941725) (lf 810742498443296812) (lf 1941725) (lf 1941725)) (node (lf 1657395039200723048) (lf 1004413776973873164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 3440993) (lf 882798990016872490) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 136352529055822) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 95663954706478) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 882803389875388466) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416458901) (lf 94568939094032) (lf 9002983993249698086980) (lf 12416458901)) (node (lf 136902151184565) (lf 1116988373152940048) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353243) (lf 864791190456238134) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084829) (lf 76974940848136) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 221207) (lf 107213927071788) (lf 221207) (lf 221207)) (node (lf 614467) (lf 783712103512260636) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1135012667536048192) (lf 16040911015) (lf 16040911015)) (node (lf 141304157634752) (lf 97866467393556) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13288128572) (lf 13355835527)) (node (lf 59927477723149) (lf 107214866645050) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618214931) (lf 9297996777246626889772) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 909808494965243924) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 3375473) (lf 909828284765143096) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 136352529055828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 819754093865517108) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943288) (lf 122610311200828) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378251) (lf 119857706909712) (lf 9003002015344788996178) (lf 1946378251)) (node (lf 1126004372998078634) (lf 864793387331960848) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095537184) (lf 7896071256936496496698) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527069) (lf 115457848393736) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237135) (lf 810743601377476654) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 819740901605031964) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255283307) (lf 117655261069396) (lf 8255283307) (lf 8255283307)) (node (lf 3260685) (lf 8117396136133673811988) (lf 3260685) (lf 3260685)))) (node (node (node (lf 80396297311661228071944203) (lf 3244363) (lf 129755660517446) (lf 80396297311661228071944203)) (node (lf 16040452267) (lf 107215269298240) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 1135001672419541036) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329169461) (lf 1564732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645553156114) (lf 3449251) (lf 8117540271112959230008) (lf 10182981059645553156114)) (node (lf 93696104730989123407855654) (lf 136350381572192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626072629275) (lf 8043645206227906461748) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956185305) (lf 990900776048754758) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1286173) (lf 810737553593761820) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 117653516222480) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 9150566947541339553850) (lf 1925351) (lf 1925351)) (node (lf 909407) (lf 8117513223126915891208) (lf 909407) (lf 909407))) (node (node (lf 352291) (lf 1116999921649516590) (lf 352291) (lf 352291)) (node (lf 15637995657) (lf 864776897878818844) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 117655261151318) (lf 1941613) (lf 1941613)) (node (lf 3522845) (lf 9002956945263654748180) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 9003056024455457079316) (lf 286725)) (node (lf 1368103) (lf 837768497676632116) (lf 1368103) (lf 1368103)) (node (lf 1908953) (lf 85768350056476) (lf 1908953) (lf 1908953)) (node (lf 68727060930605) (lf 1117012562409160794) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3440975) (lf 118761349382226) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 105559559241763) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 981879283209945132) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187076642734132) (lf 14966882372) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12147925139) (lf 3219847) (lf 8707908139066776682552) (lf 12147925139)) (node (lf 135802102669491) (lf 136352529055856) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825607806998102042) (lf 98961684283444) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302812360888) (lf 1004418179181199434) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 878304192388087836) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 138546787287056) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925315) (lf 9298276008120105762874) (lf 1925315) (lf 1925315)) (node (lf 2105567) (lf 81373255860236) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3162419) (lf 107763548586026) (lf 1597579)) (node (lf 7046897673) (lf 1116991674574110772) (lf 7046897673) (lf 7046897673)) (node (lf 1810635) (lf 1134992876326617116) (lf 1810635) (lf 1810635)) (node (lf 7584210991) (lf 1004403881100640264) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3211609) (lf 8707691956389057855526) (lf 10537246853)) (node (lf 102816619602099) (lf 10939433038) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632900) (lf 837765193437495342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 15570108511) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 107212852977692) (lf 1099005860212703292) (lf 12282159251)) (node (lf 4362543157) (lf 864785690750451728) (lf 4362543157) (lf 4362543157)) (node (lf 53332555816989) (lf 981883682330198068) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1044953867785855064) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572181645) (lf 1116982328255512604) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 774704903049543708) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008067021611204) (lf 963875880890449984) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067553) (lf 134149814779916) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 12348522552) (lf 2617319431)) (node (lf 129205167055019) (lf 107214598307894) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 7896026213243641315372) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 1062926485121916940) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 3162467) (lf 828760191998033970) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 119857706909780) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 95663954755630) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 1004413779926663224) (lf 2039929) (lf 2039929))) (node (node (lf 12416458889) (lf 107214597963792) (lf 9002956972751445442630) (lf 12416458889)) (node (lf 33539064487979) (lf 98961684070416) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 981884780365381686) (lf 1826911) (lf 1826911)) (node (lf 68727329235005) (lf 81372987424776) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778255) (lf 107213927219244) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 7084360458003596869660) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 7516880974) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 115458653700116) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3260741) (lf 15570108476) (lf 1122313)) (node (lf 130303739125901) (lf 102265521045562) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438002440724053245970) (lf 864785693971841068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159669) (lf 1004423673115541524) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161207443) (lf 3506545) (lf 1062950674377441336) (lf 14161207443)) (node (lf 134702591025331) (lf 117660831318102) (lf 134702591025331) (lf 134702591025331)) (node (lf 1549304248486510676) (lf 7084387492795500675124) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905775554793) (lf 1004413780731969604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 13087146000) (lf 8707908156658962727000) (lf 6107389979)) (node (lf 35738222026797) (lf 105558351282192) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 102261024473146) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 134149546344456) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1318945) (lf 95663149137955) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 837755298235498524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 1117012562409111636) (lf 7181262891) (lf 7181262891)) (node (lf 3440913) (lf 972858889278554132) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522857) (lf 11140562982) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 864790088998453300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874094915720) (lf 85768350105628) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16980484331) (lf 136347495825504) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 3162451) (lf 134154512400466) (lf 13624500363)) (node (lf 1425580) (lf 105560632983587) (lf 1425580) (lf 1425580)) (node (lf 46734814781461) (lf 1116987273641721900) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 13556768842) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925125) (lf 3391869) (lf 945863679390810172) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 1135043458626453624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 1116991671688085556) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854496202495295672) (lf 1004423676739420234) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85835946946058649289785356) (lf 89620667285532) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 95509714830349899919687724) (lf 119853210615824) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8929278100447367282850) (lf 105559559356480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 91268860657676) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3375413) (lf 127554758180906) (lf 872488965)) (node (lf 1400875) (lf 1135006070465912884) (lf 1400875) (lf 1400875)) (node (lf 15906463941) (lf 6715425585324827770924) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 972852292678778888) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3490139) (lf 7748515307749944885286) (lf 1171471)) (node (lf 133603213615283) (lf 119857706909774) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 9150422825756193669166) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 16376127604) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 13086916643) (lf 8117477227315245695044) (lf 14429905047)) (node (lf 106115288719541) (lf 94565516541968) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725987057749) (lf 1116991671688233012) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 1099000919121363032) (lf 16846315739) (lf 16846315739))) (node (node (lf 990879889489084556) (lf 810742494416699427) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526433) (lf 774704904257503260) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 981890279399964736) (lf 7047274535) (lf 7047274535)) (node (lf 8658034753) (lf 8117450174931155845132) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764917767) (lf 3326269) (lf 115461069619256) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 1116999922186387510) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879339945998) (lf 9297978762848117375020) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 1004396185324437524) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 3342691) (lf 1044932977064640562) (lf 1204243)) (node (lf 64324987412501) (lf 6443139139) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 95665028595758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122665) (lf 1099000916973879352) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 972865490509791368) (lf 105557613084688) (lf 9002956974950468698186) (lf 972865490509791368)) (node (lf 94905178124558541550600218) (lf 1116991671687872528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1135007169977679926) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 91268592222216) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 107213927350316) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 810733701276532764) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 119853210615886) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 129752305074196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3211591) (lf 118760409858116) (lf 1122439)) (node (lf 11142112669538808283150) (lf 1135009371618508858) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410953375891) (lf 1116987273641574444) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 1099000914557960212) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 8117450199120411656248) (lf 7748434236364146507923)) (node (lf 134152768102578) (lf 119859854442586) (lf 134152768102578) (lf 134152768102578)) (node (lf 1777879) (lf 837768493180338228) (lf 1777879) (lf 1777879)) (node (lf 136905775456441) (lf 990899676537126980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 138551552344080) (lf 9003056064037875679324) (lf 14698127515)) (node (lf 33539064504349) (lf 105559559241744) (lf 33539064504349) (lf 33539064504349)) (node (lf 942115) (lf 102261024522298) (lf 942115) (lf 942115)) (node (lf 1056879) (lf 8707691939896383438856) (lf 1056879) (lf 1056879))) (node (node (lf 4362346513) (lf 963877534318641198) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 9150422815860589019164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 138546787385428) (lf 15906726059) (lf 15906726059)) (node (lf 3277077) (lf 7969876226739257507860) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 118758396592166) (lf 1335429)) (node (lf 819750800901554310) (lf 963877534721294388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519692063694914) (lf 963856088607408156) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127590573) (lf 122605479125012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944059559941) (lf 3293523) (lf 134154915053656) (lf 15944059559941)) (node (lf 1466419) (lf 1116998268757737507) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 9298276000423524368428) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982863588) (lf 14966997074) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691175955) (lf 3506557) (lf 972892974139195452) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 837755296490422288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 98962489638964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 1004421478253002834) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 107212853379100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 138546787385360) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 963875879145603136) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 9395732492) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 107764085456946) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 864791194952532022) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810629) (lf 810742496564248620) (lf 1810629) (lf 1810629)) (node (lf 13577380161132323242088) (lf 9396019212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 3318163) (lf 8707908129171172032550) (lf 5301739535)) (node (lf 133603213598867) (lf 10939662414) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106488855) (lf 864786793483468846) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 1044926379995160614) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416376969) (lf 136352529055779) (lf 8707809066472044118084) (lf 12416376969)) (node (lf 136902151184567) (lf 864786790262095888) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839492374438441861204) (lf 9298276004821570879540) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 1099000919389798492) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 878301994438541356) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 6641611578635998052380) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 1116998268757999680) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 8560280119092047478796) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 129754720993336) (lf 11208302727)) (node (lf 33538124898317) (lf 878307492936286266) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834460741651) (lf 837764095133827116) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662515) (lf 882786897200971796) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422773267) (lf 3309933) (lf 9003001997752602951730) (lf 3422773267)) (node (lf 64325524299797) (lf 7516880963) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 1135002771931398190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024345) (lf 122609640030268) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 972878685320413320) (lf 10939432976) (lf 8560262143176444936274) (lf 972878685320413320)) (node (lf 138001260109979) (lf 963870381587218448) (lf 138001260109979) (lf 138001260109979)) (node (lf 70925010313249) (lf 9298276005921082507318) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067245789) (lf 9127297032) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269903) (lf 1116999921515298860) (lf 1269903) (lf 1269903)) (node (lf 1613957) (lf 7084369465202851627036) (lf 1613957) (lf 1613957)) (node (lf 16712016103) (lf 138546787385422) (lf 16712016103) (lf 16712016103)) (node (lf 3457291) (lf 9002758786880050085908) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2885787659) (lf 3342663) (lf 134153572876356) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 105558351306816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 981902380672499858) (lf 94564443127852) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305913909) (lf 14966734898) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 3375481) (lf 7969939296925250109496) (lf 46732801187861)) (node (lf 134152768102548) (lf 1135026965952036954) (lf 134152768102548) (lf 134152768102548)) (node (lf 51133398278219) (lf 864790089736650804) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238745) (lf 909835982755938374) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111115) (lf 878296495806578716) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 6443089936) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 963872581281824826) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 7969876220142187741192) (lf 1007711) (lf 1007711))) (node (node (lf 12953329821) (lf 95668451278894) (lf 12953329821) (lf 12953329821)) (node (lf 1908935) (lf 7896071240443822080028) (lf 1908935) (lf 1908935)) (node (lf 16846250155) (lf 981902372954128470) (lf 16846250155) (lf 16846250155)) (node (lf 3440925) (lf 7969939277134040809492) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 134151559610406) (lf 1335431)) (node (lf 8486322024707295297670) (lf 98963563118627) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772377291) (lf 9150566931048665137180) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 1004384089891045384) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 3424599) (lf 129757942218856) (lf 95118293049483)) (node (lf 63225878437907) (lf 1135012667535654947) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672045637) (lf 9150395804158429397038) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980596) (lf 14765514844) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237139) (lf 3441023) (lf 990910671452045372) (lf 1237139)) (node (lf 66524279136309) (lf 85769423388688) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 963869282746941492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266907) (lf 1062972121699680338) (lf 8255266907) (lf 8255266907))) (node (node (lf 121506572230797) (lf 89620667432988) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564847) (lf 6641602571436743295004) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 1116998268757901376) (lf 16443580645) (lf 16443580645)) (node (lf 9445859000902036996286) (lf 118756651761676) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 120958225186866) (lf 10000375941)) (node (lf 102815948431499) (lf 963877534855512118) (lf 102815948431499) (lf 102815948431499)) (node (lf 1810573) (lf 9150395803058917769260) (lf 1810573) (lf 1810573)) (node (lf 1657395039200706664) (lf 1004418175020449804) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 95667109314694) (lf 3473761) (lf 909820588183748650) (lf 95667109314694)) (node (lf 8929061900174174208146) (lf 138551552344142) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426780905495) (lf 1116988373153202222) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 1004421476105519154) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942549) (lf 107213926793232) (lf 8560280149878373056580) (lf 14563942549)) (node (lf 16711622837) (lf 819754091852234768) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 864791191529979958) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084797) (lf 6124949611188743929864) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 221199) (lf 107213927120940) (lf 221199) (lf 221199)) (node (lf 680003) (lf 783712104586002460) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 9298276011418640646208) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 101165002326036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 13556596796) (lf 11208417415)) (node (lf 1351112876580225036) (lf 963877535123947578) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 63227757748243) (lf 864785691690139692) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315699) (lf 1004413777510744084) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 3408241) (lf 945857082320977976) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 138551552344148) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 66526963769431) (lf 819754094670823476) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 129749620613180) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959660571) (lf 119859854393360) (lf 8707908153360427843666) (lf 3959660571)) (node (lf 1126004372998078618) (lf 102260219002896) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695200) (lf 864793389479493690) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 118756383326216) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564823) (lf 819750800632234030) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 9150404801462079504412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 1117010363385823316) (lf 7315742795) (lf 7315742795)) (node (lf 3293453) (lf 9002839851673342902292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597722763) (lf 3260747) (lf 134153707094086) (lf 9597722763)) (node (lf 11745419407) (lf 963875879145439267) (lf 11745419407) (lf 11745419407)) (node (lf 51133264076883) (lf 963864884700430380) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582389332) (lf 778300) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981059645083369476) (lf 3473785) (lf 9002983986652628320312) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 136352529055840) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 864790090944610356) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185273) (lf 1004423676470984774) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237069837) (lf 878300893853155356) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 119852807913488) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 102262098362426) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 8560235080896750436360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 417827) (lf 1135002774548742190) (lf 417827) (lf 417827)) (node (lf 1777861) (lf 9150449837458353291292) (lf 1777861) (lf 1777861)) (node (lf 68727060930667) (lf 1135024762163822678) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359007) (lf 8117540251321749930004) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p37831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12442468fd2a58f14c494f52c5824a42ca961c1eb06d24b060af8192a57f124489952bd8f5a153495b8455115622b448e89111172227492081b709894aee3d684e10a623d0c95cc1ed118a064c3fec85f0ff94a7e0f9929ea56f059c39184550a054ad6396835ca56749c48368fc3091641c2958c4e109ba36922b0c5490ac14abe1ce8123061d3dce2a487ad24821b6c7a6c8bd11f723f447d4f438a9207b4298855c9e8336746d384551b5d3cee7a08f430316063479d4f439e9a061c7a14f498b72176a7a0cf491e8206247b952ad84f20932955cff5227a121489c52a9a00a4504247915ca54f1e0c3c5875ea54b0ee401c80ff1efa0f4223cc66108f14a8e0b5809f035142ce2a986bf07d21352858c55323324a0c35f84d49faf3f5c859848f21614a867f5911d091e445223cc0ed08f14a7e2a487b50aba481c8ca529d82c211542805279a4f231a41b48c5aa53700fc94cc26323950d7e1cd835ea52f072c0ea814ca52b178403b8571046a233c40bc851102d4a4e0e981e102994a4693d928f83ea07540d6528d81c611ea945d28b090e11fc837528ba10e124c83652899d463a5c23f8e9ca50f0b040168245250b05d41b0528380ae0872940c5510aa611d293fc5c10b7a1e7a93ec23906b90a860ff82a0a4f707d40a6527986e60dfc6b15277982635cc1b48d9ea4eb0f1c0718478a4e71cb41af5271a4e23f1c2438fcaa4e312842479088876b1ee41da526f878e11e2936c123062949ae10085b9043146f61cc81f9076920768de881ca4d302d413a436187360d82933c39b0e5a0d82932c16d035d498e2fc808f04a149863d186710e9d497e317862d0b1d497625784e6879b0ee41e6524b84b6492a92dc3ef081d49663c587810e19495e3d2874ea4ab049426951b1877a179c8d8924ca4a700dc1e95251839607540a7524f8736194c32b835ca49b07f403d823687a716641e9524b8b3217841dc81fd00ee00dc11b881107a521a645b8868a493072c0ea81548fe322dc3f84f83840a0484072821d0afe0af27bec86b0fe721443f94f799efa3e0c2468f78a48f15f42bf8738a48b15d42bb873891831ed41b481eb02ce0e4c45c88bb1182247448888c310861fd442d91fb032645c414b80f106320bc28ccc5c32331490e07b8192842b1e443c68215050d4906270855ca47f1ee43b2523d8c4e0e5c05a827287571e9c1c881f307020eaa91dc6270c0e18ea91cc7a9075148de2a487b10abd48d690b87b70f3d48ce37786ff0f3d48c603d8234904f24144134157a0ea165c83b415382a607340ab522f81da11f217fc39505fd1c3e01983cf00da1c3c431520187224802916c033079d086e10080630502086a915c303233148a648e881ca44f15242af8191244b22ec911c9110fe948860fc921f824a055290ec7b10a921894228921b8c7a48668de8882a42f1ca4393858ea42b080410d519984024662909c399076948462cf86f90bb5483e39585410ec92cee59d828916554836313863ca417189c1048274a41315240f992010abe481e42d920591862302901c395064248060f983aca3ff00fc06e802ca3fb048c0fc833502a947ee3918167069947e62a8839b0e6e1e7a8fbc66101da0af20d9c6510b1e1ad434e41b18362072c0d951f18ae247c430647d38b6201441f2470f920e1f4a385c70f0f061c2a8fac7430c1947ce3e08860a3e3234448288c6a3df178412d860aa3db07d40a851eb815a066c0d081e4a3d30f3c8f3c60d23c72194469c8f311a520468f188108f971f2c4768684a3cb1b0c0978312a3c302048f0487990f2478e4828860a3c301fc8efc13b026207928eec59b007212941e951db8cbe1cdc15f51d98922034c08051d78d8604bc26951d583da07242ae87ff123a22e23f7c8db0fdd474e43c89050fb1474637386f10f3d473e41c891d11ed4736395851aa397020c05651c98dda1bf43cf51c78b720c2402f821ca38b04f409981e4a387177c30651c18b1e18c4329879e81bf020c13c824e81bb037c06e81e48ed3096481647678ece1e043b4518d840a0ba48c64875916e21d28d4d1a9102146fe3bf863d123646f648e88dc90db241443c47c18f8221b28ddc5e10bbe40a28dcc905102146de12c905aa36b008c08951b38f8a21ea003c0070006178411a4895824a0792437c7cb11291f163e2886ea363106c8d7c7cf102946b6019802f1f3210047d151ab8c1a21e48d4c90511a122063d2863c9053038408947cf8f9e2202404c9051011204e41488f31025469e0718112a34b03348d1c8bf0fd323943f451a1825204b4016519f8256049c016519d8242047c016519b816a032a8ccc0630439465e421891d121946561c883aaa327021c13d82528d430b9407082bc8d371a842bb869aa3230c9c195831d1a812df65c28b8109be2df28c7d18f08fe124c875518fa1da121c87b518d81c2195c15e518b839a07540d7518983ea048c0aa51878f121e1c0ce81a303c9461610080210b02087a8bfc1cf03ae06ba8bec49f090e43ea164d17d22fe0b2483551838f121e0411f8360a2fb45f416982c5208946063c4878102da0d7a164c2c9206945fe823917da0b20b34819517b80b6017c0f251798f0e1e040bc851aa2ef00fc08951758902124c7fc5173a2e645d40178f86a2eb3d1c8b9c031006a3cf28b8c1f30751) (ReplayFast.packedGroup 6 0x4934993d22503294bc63da92f0a64b054c0918342a64702dc227532191c618f298fc15f03294c762988d1aa6371cac28e531990ba23a298bd30b0ac14c560df834ea627058438b931188aa140a987c6250c794c362af930ba40a239a94ad29501954c2644187e284eb18ac13a53078b724a0a982c0cb26074a5431e53018fd21fe297fc86f10cd4bf638b8502a5f707740aa52f98ea24bde46d88baa5eb4934979d1a301954bc68ca885b240a157a976c3cf25c321a44014817902e201296ec16f1a514b5684c822320310156029805503c94af63e68802a56f16dc956c59d0bb546968d2924ca5570724467529d819218ec94ac7ed11d14a1e2cd92dca4fb16747a4526d8a5e346a934c0b7019549063d385330ab948ee42588c4a47308bc1a7523181da198415f522d8022007408952278e9e165c3a85209840a4a1a8f5c03f23d5480e0fe92949183149c46051d58a9247528f4c3b923d147d610092eca163080485851b18d4e4af27b9c4e11ee5466e1ce926ca2e307b4913470f87721c3a7c1c20125a924967ea92aa9247152c94e49218f5a490248fc7a5247524762cb91f492370e44904491187364b82487c54b256d242e03d91b0921308049564907872e49a2482c39f24f923f60918f8291e70e4491c43d387720f4a472c3b92459230e2f39230916f1ed490140df8406037a1d6c391075909ce1cb8272846707f4119423783fa08da11ac1fd046922be0f7919a8abf15242af43df87760f7a1f2c3bb07c90c061ca8300841f07ec1074275872e09d2137c39704dd106e1de841a85fb0e5417e4277872e09da138c39704e10a960ff82a4854707fc151485f872245c21d4c39107510e9e1c883a6874b0e441d243cf87720f3a1e5c3b90795119e1df846687c30eec1f043e387760f8a1f3c3bb07cd118e1df846288d70efc2354465877e1192280c54b0a0114162a58504889f153c22744ff8a9613fa3ffc85f0ffd217642f885c9097217c425484190be2102412c85f1049203e42f880e8fdb217c3f641c9918607223fdc8c30ff5222e461888a90a3230c45747eb91861faa007c851001d213e428884e8fc321443f047d590a21f52416c85110591f3645b87cc8fbf22dc3ef4897916e225a03ec8e500f9238e47288e291132394444482191ca208240dc8e510352036472880c913723f444d483391fa20ca44fc8fd113d236e488890e915b2444456489992222262422c911108920c648888309033244440c48cb923a232a3e8c91d0fa122ae48e88aa910724744414843923a210a41cc91d10711ac646d86b091db236c47648b591b622d2454c8db11511c964798724916723cc459487d91e621f23edc8f30fb5229e48388a6900f241440347bf920a1efa447c905111d1dfe490877e91eb24943bf48cf92461dfa466c91f0efd232e48d877e8e4b242439248c992161c92358c8f50d6115c64658570918f23242b84807918e15c2402c8cf0ae1200e4668570839320140e44801900607223ffc80703911f5e40081c88fa31ffc0e4407d8fae01f2007c7d1001d1f363e6800e8f931f2400747c78f8e003a3e1c7c3001d1efe3df800e8feb07b42a4855f117624443fa815f0326243c38c874f1172247442182cf06990d461c9835086970e4c1a5434d87260d321a7c393069d141e2a585068a07152c28144c18a9a1302262c54d0989130e2a684c2898f1534263444d8a9e1132225c54f089511462a7845088330ef420c441d877a107220bc3bd082d11a61df84688abb15242ae45598a9215622adc5490ab545d624d9174a5b3080c96c52c783e64b1a95ac39b256947362a891cc876b0e641da528384024a0a92ac55324a949ce1cd9272a51b0f1c94652ef867646f2915c5c3245549360f89236a4031ed490042158bce493205ec0bd042948be330922ea3bb0ee48ee51db840a476a8fdc39323f51f4e1dd87d2850f0e7c143424b8406092a127c203049d0936101824c8a2f154428b4423878a108a350c2050d410c461ce8310862b0e7418a4317873a0c5a23ac3c708e90d8e1cd836286bb0e6c1ae435b87360d6a10ec201043908661008218843f080410f4251840609428c9c20323250ae610282b8857b081415e447d878e11f223bc3c708ed085e100821689af154c26b44d58aa61352269c55309a50c3e1ce830e86270e7418942c1840a0b0215dc20505750afe10282be84a7080c12943ef87860fba23dc3c708f5133e2a984ce89a3154c268451f8aa2147a28dc5510a3514662a885188a3b154428e52d187864b42964c33925914b1627792c4a5030f1c94052638406498a8ebc55323ad47de10291f6a3cb0e748f251c78402471a976d199043a16e4207421b8b86086a975c03907a14ba608092e79efa0f42972c44103614b8e2bf8698901723f440550b1824a42c40a748a19186228241dc8fd10754b8611c835aa5bf05b40d452dd8d060f4496dc86911dd3f5e06892a49fa73f4c7eb52d984f6021c12752d78fe223ba96ac05b259a4852969c05700c6103a968c0630b860fba967c2050e5a1c9c16052cd817a02ec01643d187720f42965c58100424852964c39d0d72048c18952c78a921ed42ae518382ea460a7eacfd50906127424c8feca15f0da49634fd59faa12442468fee9fab3fdc252913088f30f1c23c4fd39fa63f5425290ae9fa7)) (q (ReplayFast.packedGroup 6 0x50fe33182f4a87b30b41928be0a5ef4bdc3a9535186ee4d42a1dc8bd117e23ec47186e30ef218d2420c841118950e68cf802d05520c4aa1bc6250c7547fe041820323fd50d6296852b1bdd50ce0f681610a4e4c9e993855ca8631dd431a4f8d831606347c6542f8a4a14cc5d6530f8baa4c3aa16c12f09ad50ae38b92f8a8531a9c36f542782d206a2a12c0eb01ce0792a11c1af24ca05ac1285421873605b40f2541f82da0d82a0ec16f083e1472a0dd2db0cfd4f5e08e93d6a8330b0c9f682c8a82f211442a532b83e64caaa0ac16d24e5504e32b869ca8230584295924297a7232c5e9540f8f4a07c429793a6a81b07a43d88531274d502e05b81e928134e04a03d1a3019150160b68d28a80708e41b04d2f8f6207c4697540190de11a28bcc78122f130fe61f80c8a7ff00ec05653f9a7f205cc15c53f9a3ee4fe415d53fd83da4e029fdc7170ea14f1e9e38192a7f3197c28d53e98a5e4fa294ac0b5252a247a9fbc44f27eb222445f53f3815606a29f8c29923f54fbe14c834ca7db038415c53eb825e13529f4d25725ee49329f3c12509a94f962979332a7c715749f0d2f70e9d4f7e17f884111e94f7605b80b5197d4be63d392f8a7b70f1c1e28518a7b305b40d653d78d5e0bfa9eac42102ee14729e9c7a503d2181c04c929ca7a30afc18953cf82e607929e6c06701954f2e98480ca9afb1c6438b8d7ca7934d3c0ca53c78ff621229a8c15f0e324d440ca53338c0e4cca9e2c03f23954f0e01f80ac8feb14cc3fa53c1852e0c4a9c9c1610a054df6228844f0b5a4e4c20e517982f24df48bc416382c60d329dfc7e110d54ef63e68814a65303cc99453bb90fa1f1a9dcc7910ec94ede0da8502a76b1cd4120836080ab00f402a802ca767448c7f384a522214ec697b855ca75f02e4117939ca75b048c0a853ab8aea161434e53a98e5209429ccc22f06c14e1e2cf869ca70b07d40d75359915a22ea936d195032a1fec42d4d37816e0322699c7650b4a1c9c34e4d2f8c4a02dc94e4d298472499a1a7c15f069d346e313920b103a18ea687c16902d600b21a7c377069d33ce0b781ae99c7195493a4c3f8fd220025e9c8dd0c752d3e0b69266944f289c6978b4f24da34dc14a8bd303ee1ee461f8441241e346a61fc521035e05bc68d4b4f987e34cc14a8b4f249a22fc47187e9117222ac3d881f117a6338c2fe86071a6e1ee42a1920f0eca1d9c69487110e4e1cb467981670a0a104468780932709343e2228d038b4a1a72671c63b0c4a343a64fc627016a22e445f92290fd2238c91e93990191289e6978d33144e34dc64f82891a061ec45a781f117a602ac30d85430ece06c48c5826b04f208e467183ad1236216c4458d1b02de1cac9ac4ce386320c846718105062a0c3c32882be993f327c14953398f061e2c3b24c9f993e289c69b8d2f1a661ec45a781f117a607dc3dc937f249a148496ec0ab0c3649940d7876502d61ca4129826a944f34bc69987b1169e07c45e980ab25ba0a246818a2726720dac6798a2983ea4992513c2891a060e7c5e980ab169e07c45148a270a4210f448d92f106420dac6718cf303ea048c0b68911047206a4070938706c24b343c781e4a5bb34cc5a78c9f05261ec40f881f725ba4e9e9bf924ca74b1cb43b253a38f520dac9aa53a18d761e7a9cfc62b089d196e32d879ea73b18ac139539b83ee49929ccc25b0c754e5e2118444a72b216c9028560a7271f3c4015391806e02729c7c5f704a54b76290852525ba06ba9c6c5fd0ec94e0e05a862725394d0e1c19342a6774c24064462986ee18a298ec0b501912f4e5e98b4f1a5e4e0c69b8a29144e34cc3d8931d1a060a54149933b0c360da4679823924ce07540eb817902e205d4694852712360c641908ce3270e00b49c5c211062a4e263c98286a70f02a4135531d9a662d3c98e87b103d2157c45f937f0fd2327c1448c3f01324e1606480b71a1d4e0e0f485330f4e4e04699935f26fe340c64f8289187e0e2c35653818a661e9c2af537f917e238c3f488b9245202d4313920d120e0894065535f87064d7a99dcb4f1a5e07a499d434f8e320d3a9bed1f706bd22562a98894a6f746549bcc75126ef236c42a537582160414016537384620d3a68dcd290a46346a9b8c1f325e14dbe98b863aa6db17f422253538f664d4a9b5d1a30ac14da691487e2a6cf07740a65365847a17ea9b1d19f06294d8629986aca6bf07ac29992f0a6bb1cdc28f532982b6064a356c1ed0132493499488bf037e1fa406446298e32057c1c985330f4e07b42a488b91176210c91188db069e0d340c981950ea21d3c91380770bc2191c068860b11a246e44138807046a0a84356862911954d6e0918312a6b314746878411264718949915357816a4d568ca932d01914d4e99b93190c754d463a8934f8ffa24629a6c1670e460d3a980c195260203229a5c1cf03ba053a9a4c5b9268f015c90a52f9a5f2157a9a2c5b924294d0e3d49194a68305bc28e533f8c4a113a99ec1610a5a1c5c282533ba63a4bc2994c1ed26514ce693692f0a6671e94999924ca62b1c6448f8627046223749148843262a09ca3b7c1790e6e147231fc79309a918e631f876f0c714cde0f59334a66722ec45f88db11c64cca99ac7b323294cce3a887750c754cc61188272a65f032c996c7eb10b54cae3da9194a653) (q (ReplayFast.packedGroup 6 0x11741ee87be9ddb003c7768eb29e6b02dc0f88f0fa6d6032a776c00f1d463874258848709ee154477684f31bcd3bb675486d31dcf051473d44b19d523b9c77a84b10da6051476244b19dea53f4774848909ee1e1c3ca84b11dfd1f261de953b01b61f2270ecea3001e3aa43c387950e0a38747738ef51dda1b4424a8eff09ee3c16a7e8ee89dff15446f344fb89f613e49554e1d8f2a003c3c387051d463aa47598e1d0da23a7277dc141081d38ce27b8de309be376270ece1d1e2a3cbc24994fd0aa23c84716c4f71bcd38763c787870aa2127c6f38ded0a4a1d8c6fa4e1b81c20afa258c1450e0d003e0078ea309622224562c4871d0d22269408e9690ef00dc04e88758fc221ac1e7477f828638b2258ce91250212c4325c4f71d2d12c62a8809303a6076c25881af181912c60c68e8088c31ec426c936e81b34c2c31d400fa5023aa43c787870aa6154421c83ff08060fc40078f071e163c3c77c847f095e376c6ec85250eca37ea007d281001e3a5c94480790aa6151c2a884f71bc6370c5628dd916fe37940f880b70c4a1ec42308e1b1e0a3bec22885df096612c44468889294a1ffc3bf887f01b2192ca004461877a151c25784bb1c3a3cac2b085910bbe22e444188cb0c964df2007c079077a4a042a98f251e363cd47198eff0b22177c01780490b5a12bc1f2887710e221d443e841d25122b044018461001d39b627b85511cda31d45d68531190d39b627b953d1cda16442ef94a510da23448e1953f8e923952a9ed53d031a3952a9ec551181a306c297861b184154ee27b94c4a5af195c07082e9057d476632292d723b11f2643787c8aa733d3437147d7913e1f5aa9bc87907a554d62ef889310de21f4433841d00060f4aa99c7431bd11f2e3e58866aa63024c0e981db0aa203c40c481ab09ee122c606552f89be379aa53c25b294d534ea69886aaa5b154460a8de90a4e37baa95c5512a53023c2fc8422aa4f195c15f55258e761512a91c01b01595486476867eaa3f4ddc3a6551d8aa61544a7c52d7a5ae1a12a8dc78f0f0e1d929cec0b9273954662208764aa2f07b43ed855eaa2b365c9b88ddaaa27154c2a885250a5e37626fdc5530aa237842918dfaaa233df407d550f89ca218e4538862aa1b034c32292bcaa171ecc31281ef2a0b54141d655098f6249343edd30b0c791f1e3ed87c6aa0f1ecc1d35505a6422162a81d3770e9d5406a7e8e3ea9ff17bc30e54fd8aa61544a7d52818caa4a02a7dc0e308ed53e61e3922e8ea71e9c3a954f7982a53d62928c0ca9e71cdc0bc8360a6f71ea438b937aa9e31524297866f12423d3436f54efa84a49baa52c079294953b67a982cf1e8d53ae2b58468a9d31fbc3ee54e78e56145aa72c57d242901d61df80d900ea1efaa71c14902720792a70c16f0a3d537e0fa81a8a9b701e4a6d54dd8b5a01241f154db8bbe106aa6cc3030439535e3968760a9ab0c0c15e54d38fe603faa68c12509a1533e3c58783299b1a543b0542d8d8650b2a65c23f02ea0d6aa09c2e928255326284928ca98f1ed42af420d86ee1a12105c1fb0416083495e526d83d649b23fbc8fb0fed531606d864f08d1530e3ae94c18b421a7aa5fc0d101f152f600682a2a977178430654b986d630caa5bc6fb0d3552d642e890291ab23b446a4805854620b440254b38f5e1b7ca58c90310ba0eb2a57c7af075952b62ba93a38b0a1a5a400c1ef274501f603e8800a9570ddc6ad54a78bc22472a52c4f70839525e32a926ea8df1bdc0aa546d90ea200a752c811079d3a0e75285951d0551a641d87d69d5f034c0c581009d3f036c3df4e9981c20b02749d469103a241a744c3211a9939f62d0875d0d2d39e62528fd69ceb1b4c5134e498b0a1a62710ce830586529473a94ab1cf2388475782cf28de3922710c2c3294a39d4a558e791c4239241658e7c9c431684a4b8e8928da388402480331d4a16b40ef8797028a135474c94a70eba3a7c24983d110c21f041f284af19c63a4aa55c2c51cf9529e1ce839f294e1a7aa37c39d073251baa54c39b073a0e7c10b801d0582529e2bf8218a94b0e6c1ce839f05760ae42bf801d043d528e2fc808f04a552862f08806a93f179c20d549d85860aeaa4dc467293321bc43947c38f8a1f0aa4bc39d073e170c031821ea92b12bc6ef54938b5a0f7aa48c07b0bce1072a47c079013952361b483831ae9522e32a8696a91303b433082c0a8fb0e6c1cf947c9057191c068882b064603fc96b8682a90f195c15d548586d233d2a41c077013952060d39176a8ff2f1c5e2836b17a951f6041824aa8f716b402483e4a8f3193c06d8466a8ef150c3b2482b854220ac3f880fea8df51bc1a1428b873e0e641455475864233e2a39c39f07320a4aa38c655251951be3c487970e0e0514382546d873a0e7ca35c057042d51a6313863aa8cf0df4479546587261c6446553f3839e075c9f954638f664d560f79354a8c311c426b465b8cbe196aa2fc6a905320c7c17e545d8e321d429e6c5c7279a103a9cfc0b9273d516e4378570a8b304940a75457837e032a9c0c5250e2e1e9c0f6938107124f829fbc1f1016e4fdc2b0545582f21cdc28d53e38f4e4f8aa29d32d075951460af944f8e320d32a26c61b0ec9512e3d385250abd51260f88d36a88f07c42b054458d5e047418054438a660652a20c83b108d) (ReplayFast.packedGroup 6 0x7541874f1f83ee484a78dc6252a113c2e19f81509e0f121424e849b1e0e3bd276ec1611c8939b626d890f26b2156a730c1f1289539160f681949c7b1eb4a1446d78c8e0a8203ec2cf1ced013603e804d25021b5c71e8e411e2e10dc2e3800f1e4a54c42128f0a9c7b01349408e3d1c8a10dc78d4e459c7a1b5c02685c71cc203c400784371c8939860c1804d095e10dc7258e610dae38f42a981d303b639140d58c0b030e3b7271ec1830dae01342e3888908fe12bc290855303a6076c78f8c0b035603c40078e6d09ee109471e4f1f88fe12bc2a98e6d0a4e376a736c5530aa212bc23f8dd88daf10ec026c07d1d3a171c026800f1c721b5c2e3804d1c9653f40c18e171d0e16541ee842b077639dc74b8ead1d2207fc257864f01b612042ef8e6c9bf312bca3c46d7809a392c738918d060639ec0c185c700fa3a1c0268e4b29fa39c48c683031d3a1e543c3870d0aa61b6474b84af0902377a026c04d0dad2d5e17382bc8daf01f474e404d9e3e019c7438e6100fa060c2ca803907a2219c454886b0fe621843e0804d095e2222027c52716fd013673080f103060f742a9855107ca139c272800b009e013436b86cb0db203ec0f68b570a4e17546fc4b5783c2154c0e9891b0abe22f445f883b0fd20c040658b5716d63cae19a81509e3f03c403e8e509e0f4a047744eff89e61a72776d4f7181d3b9e7738e4a80fb01f4733c3ff1d0d01f62e3859500fa22247338e811c72003c01a81871cc2034c16892e89ccf39ec0a28e4b0072165473083d110d61fcc444807d1ce2399c06980391c723a0425e8187020101f6444807d08823ab2767c7ad286501f676781451c96024c03e8eec9ccf0b9c7334ef99d46062c74044bd9cee0b2c740407d83060f7401c85951cc20f4443087c100920f9425e94dd10d61f543f9888f01a639c41dd8547254a03ec03682c303d202dc70c8e671cee07fc32794c50f7e201c2ab841302c201f2733c78f03b6195c18182bd057600747334eed82963892767ce7b044e10247124ec7810609e41254eb9a8ea337275ac4f729d65292739c00107a139b6a2d84669ccf085c13c83609cc339847338e87094a3aca733c8891cc2123c7434e61886e0ffc73092811cce3cdc24e8f249ccf128c24b8f2e9cc3398424b848b1e2d398678d84851e49397e3b085449cb754ac3c7878703b615443b283610bda0afc01184229cab0da40804e5183c2074c0a741838aa6060a727c303068538ce20481509c3f0c0c15e801d29b10f762a983dc9c2f003c2208e389c1707c48d2455783fa1644a5044b18aae30aa007c00f085212c2451c2570adb063404e44b1801e3aa475688a30ada54ac7278591085a396401b84b1079d15b67548ead1146003ca958e4f1cce15b42f0825b0b2200dca9f91e891473ab4007952b1d5239cc2138ea31146109474348a38bc2096c03b8591077200dc4518eb329fa3a5c2439253249621844358865068a223c3f088d325ae02743068e770a5a53126f3c52d180b14cc6f144b18bc2096c03b80370961228e1dc849f294e478c929477f8cee37ca367c17d02251b2641882e28bc7024c135456d884a39622abce0b0a4e3842106c36f041914e61e893bf013912c62a8856c801f003c25885391d5a3a442ab85df1d521644364873b0c1a235c43485e28d93003c25885391d5a3aa42c885571d2201e42a8854502fa02743f0886b0bc710dc1e78e868adb21ac43287e111a60274306817d2a49155e01b84371d0d14e62588ead04ba3a02258c43d001d0fee2f7825087bb16bc2d681839ce24b4474640d783e61ed41d69207258d003e0498ea90aa6074c0ed800f0962399c72f81ab1c661dfc06b8e5b25a20fec72682251c3d035e7378e671cb2127c2c9803707a2218443680790126074c0ed81ab09b21b2420e85e50bc615b42b584191d6a1f041de84490306035c1f280490812387a06bc49f0b2600dc1e8886107ba035c3df41839cde399c72c849f0126074c0ed81ab0aa23034736809916fd035e08c849f0b2600dc1e88867116a23b470b85530a8e154473083c7245e394406b81830d4e379a0c1c4c51146227c3ff88cd0306155c29c46c99d6a127c2c9803707a2219c47688610f820ef470b85530a8e154427b84f91cc20f1c9178e5103fe191c72a86c90d9e201c2f18413119e228460284c1098a013c1f14c058aa637342938c049d6b154c2d785ad1c9a4b4472d4e558c8e379e33f87471ca91dfe7378e671cb2127c75487870f2a154473187050da21dfc6f34e339cde3aa43c3879507fe398c38286d1092a38b677f877f9bda149c60944b1801e3a8c258877f1c660ffca7e87870f2a15443828e2d1d6a13dc23f8de69d6b1e3c3c385511e4212546f38ded0a4a37d421c875e9c5b15447978f17091238b2719cea3001e12c43bf94fd07fe154c2a88eb51e5e3c8423f8e329d6b3aa43c787870aa21b4478b848909ee10e43af95331e55387670e86d30da23b3270ecf2f0db23b3a3bfcea91e2a38743bf86d30da23b1c0a28f0a9c3b1e1c3ca83ff0e091dfe78a94fd1e0e12243bf83ff1e151dfea7e8f070aa60fc4a4a8ef889633a8c0078e1d09621dfc7488ea90b2a53f474b8037090e529443c83d08eff387475494fd1dda3c1c2ef85e71e3e3ae43bf94fd04ca089414782791d693bb67768e9088bb)))) (q (q (ReplayFast.packedGroup 6 0x458ab26c6a70981592e1e183c1081d5896b12836b07062faab12cd8306d2309aa66c239283d1d4638c815f0ea14d3e38b81610a5a140a3a8d34f0ea118be31794cd0d1a5892a66c78d0f0a1d84a66868d24bd48ee9fe923b069d5926b24836b07062fbab24cc2d06d2361aa00c833280156860ac95a0aab31eb426f95591c79591eb188b74ac8b07540ee809123391e663cd87990be6094cb07808703c954c6a989643837a0d32b20c66f09c214bc9f1563fa96a1b82b1ecb7507122d0ab13c37d2c4d51363c687850a865132b18d63116320ddc5ae563ba166163ab1cc36f06e23002b1bc37b06ca2c5ab1ac0b7016a32f2b19c3891b0558c61b58383162d57deae995f70d3958bea5a9428ac5b14945fc562b83e61582b14c61b247d589e1b88d60ac4b17a4b11c6170b1d588646d874a818b03142af555d8f5a1a9c26f955cac3f03b423d561d821a49eab0dc10d05ed578615395e106bd55e60289578ac331e9ca6e5617ac2e0df41c18b14ac2f2c8c1bd8b50ac2b17848f4561386de358a9d8c5332761584634682ab05dd583e04595feac1b2fec6af83771b71582e1b48d68ac131a743af560799f6339c67e890f19f1581632b82bcabe357c46808d6106de2ff2b01c7ad0f5e36d2b00c6a70d523542affc5f304a557de2b995f6abfb36f45fe83771ac157ee60085271b652fc61b2837b06fa2fc2afcd25b0b76103aafbc5750c6157d61bd837d185957ce1bd836517dd57c6af88bd106d233c2af8c37b06ca2fb2af7c37b06fa30aaaf6c08100fe0792af5c5f3049d57a614c93d6abcf4c2cabf55e589de4f9aaead19d2baa00b28eac4df023a4752af1c2a724e657860ea8312abbf19c43378bcaab231b4c8b251d58a4e05848ea54438a665644a2155dd8be60932aabc2af2aad576e1049444abb3222c42d55d781c25202aeac107029956ce19895b2aaf70ca4abd55d38afe161431855d1aba22e7c1b48c30aba30dec1b28ba282570c4c188812b2429567e29a959eab471e8c0f695a2ab9f057c1b79242ab9b17a430e55cb82da5726153835eab8f08041028310ab8b3d3437055a3871214cc33895a30ab9570e3c687850ec15706a32871906ee24343a755bf8b66176aadecbb107063252addc7a30cde1b7aadcc389174956de10283c70cc2163aadac9d313ae163a4e3c9c5138e163aad9c2ab26b556c616b90968edb0b3c81e46e58e46059c28146e18dca1db437055af82de06aaad6c66f0e9d56ae05f81e4ab5307b458c55a78a7a1472ad2c67d01ee12a2ad1c8bd117623ec46d86df0ee64982722ce450ab55686229851eab171354ac584ceab3f1d3c9a7d34f0325567633e8a26a7634ec4a2e53418a824d023e3c7c70139566e3d68560ab33008c00e80beab2f0a9c8f25595825e0c5a3a9d3b10ea5564e08e84c4a5ef14cc9fe838925ed4ae695c855eab2348942ae558f9f9a563c8504e45a44a3912ac7c2cf208156362998383258d562e094847aab130a9c939558783da4c7e1b9931eab0b147428b817324dd560e9469254ab031ec42b0557f8f621562abec7490e8a4412abdc37b258d55e62d883e6aaef05e40b8847aaaeb04bc18a40c5a34603129e4c10d278506d60f5838311e506660b093c927f5065e0cb81b5033153363c6878529991fd63d387f4aae70c9469f557180be0872ab7c17906c555b60319214aad3017cab454eda9da3d9a3bfc6710efd401e3548e829fe73fcc8019006aa470044a91556b9f720b3c805556986120872463c1f3118d559e0188f58aacb038415e52c7a58e481c42f48c78f6a4e5442f47258e4a231aab1cc3718fa19c463d5561804602b2aafd42508f95576a9c8560aab71aa437155599e9a1582aabc16d06bd317647d88e08c6b238c31a4c5198a20df41b28c5c98a331441b88c6aaaab19f433b8c96aaa7177c8f455518202003404e46d781a21b5aaa7c01b049d1f260ff87c8a3b312448ec54efa50253ba415c2d51055480e12d9202a3d316648f455418d76550229dc4870a7539b62918e6c914701dc45154f1806e0f3a741c7a329e138867418e20a8571494a154e938c4e3a4aa21c1ed28854c561ba9314a6af07bc9ab51b189be46c23fac3710fe9553624c9542a8b707b4a2d53cf83e24f3a76ec5271db94bae2ca92eaaa2700dc1e84dfbaa2637ea8e1c599238550d62939434aa9707bc98e536187164d82978c1f125e14c4e2959312924714ac49149218a922482905c3972415551e12d9546a8c30dfc99b54518d765182a0ec37728a14d0e29f941ca5df07ac9a152538772494a461c1fd1185037e13180de90bf1ed442f4aa18f724bba4d5caa12a9629bc1b489aaaa970dac1c18984954329545508377131555262ca88e4aa8f01dc2f08234aa8b126c1e855438b360f42aa0c58d0b16468401683eb09a954fe06e8112a7d71b0c9f5553d8b6616d43cf55338cae0b9c34e54f189c253c2a98c6a905fd53ae11c94f2a9bb157c9fa8450a94f05bc28d446d8e5e05bc236853f0a35528602e81e4a92b3f24165903ca007127c2529002a8eb196c15f545b8a4e157271ec4df1c7914ee27b953b0a7622cc449543386ca0da45e7540185320b729e7c0b5280e493248dc7b512354dae30387a50c754a2605b862508a148be32b8696a3c7020c12851a58f6e1c1279bc551279d3c9639682a706be) (q (ReplayFast.packedGroup 6 0x481cb2f57738a52243a9c9c52b27252276456889ca64f07b499357718caa4952bb7c53d27a95d760bb975cae9700ecba54edb824a3b460fa814e923324643a64e539db63b442508e528bdb1ccc2f6851caedb1f041ef576b866e3c7abb3c17926ba11e4bb3576982f25d9e39b835eaecb0d048de4919923221748ca5763a96a1b72bb0c57b0b1a1a5a2f6c3c50b4217b2bafc34105255d760b9802caeb70cfc0a953798f6e0cfc38443a9a6f20ea29aec17926b91cce39787330b1d5d662a785491b895d5e13c956cae9f153c2a5974eaeab127c79145ed8bda163aba9c0372e8221e41e748b1ae8622c4ba3575184da0a3aba7c8710f8221f4430841900060f3aba0c54f0a965d02ba6c49f2e8f152c2a49746ae9702140165749810600b2ba3c7430a6d5d1644788a4ae87153c2a585df082d524e2a7854d29255d0603c8418ae7f152c2a680d308c922c643688b0ae7b038c016563b87820f54b1d573b80920f82150c64f05415ce62a196d8ae6f177c20e57358c4a14c4a8b573389e25c0ab98c7450b2e182240bc1fd102d45ee1ce86b90f3d087e8bd821eae5f1afc26a572d8cb60aea9e3c15f278e0d3ab95d72b15be2c3c33b8a30ae57567456e867114295676337959cae53197432c879eae4f1aec3cf865d09ad5c96244906cae4712348445721893e12947e5571f8b7208728cbc7a30e320d3c8cb874eae3b194c328879eac5f07bc3d7962f07595c6e0f4838b013206523a5c7170a521d2a9f0c10902224b32766d3e10ab109d605c82749d973b3476581e4ae3318ac1048906a72b1ed49ca57178f664e560f99394ae2b1ad4359858eac471844b11570f8f760cf478f50ff83de5c3a876d0f721fe1234876571383de02dc3d9862526095c4619c919aae1f514c06542ff85360bfab86c5d72e19562e39587270f1613b48d2868f2b160fa490b54478f62511aa58c7ad065252c471e570d8bb2485ab85c7b70ebd20762ea87ab016a483440e920aae131eaca2388bd117e23ec47186db2e0f1de431e57058d124692b81c6b709a911ce239851e8b7f16fc3cf56098aea1614b045701a4a206aa8b0c487093e4582b7fc10b020a0e7c96681e502d64dd2b7ec5d52b1d58263949608adf7080414356f9835e05ac21156f783de5a8a9c4d389062d5bd61408f4eade7175487256f186e20df46ad56ef83de4652b76c10d03615bae294845522b95ba6a2980c8adcf048c0a653a38b424e8c30e56e58caa11d2b71c6252d455b8632b82c0adbf15cc2be861cadbb427c817825920cd5b6e0eb81aca97330c4a5c8c40adb3186c3b3419983d20e2c04c8198ad9f478cb678250adaf17ac30e564390ae214c41d88432c860bfab6ac1f907695b4e34887668207013475440fd8206001407e56d19a3233e45a3950b1a0d5b3e04581aeaa2f1ec4a8b56c587865b12b66cbf31ab20ddc6ca56cb86d630aab06d6252c195b263d887a71b7959c6298852317f155167028e110a5a308a018c0312a8953c62cc94f0a363148c8d85285847e4a12b25c5fd2ce1580e3d59602aa9b00ccaa655b38d7a56caaabc7312aad4d063959340aaeb1b0caba556d8b8655b2a28c12928a14d0e399934289f7152c27d445d87761172402c1ff1009346e1cb8d1aa5bb150c96e525bac96496aafcd64b2bf159a6b349580ad8f424c1119016ad8b16ec2c756c38f5a1572b60cf9120d15afe4058856ad572b9c579845515b13e46b55825d04b23e42b55d6ab1f2d5af6045835301d205eab5dc13703c95ae62d98630ad6f24947ea849b09023ff2b5acd9b17ea149c6cc568780ae5a1a459c8b310c95ace046851302f55a0eb5996831fa15ace24684a51f8d5ac6028820e9e773cec0c69690ad43061c7e6557fad420c841968d5281b31ec406c957ea03340647b056af8172482a2dec5bd0431205e2f3881711854c363d8930d0c755a7eb4f965ea1770a9c95a50b7886e103a7a2c5df0bc242ea79fcf4504463cfa7c2c5210ec93da685b8f8504463da285bc227044242dab56d0571eca088480e56ab84b6097481256a99e7a096c7a856a7ad1a3d92b52c5bb0c61596e2ea965aad475a7c99a56a19b6e0c9469e569fa6325972a4fc07b293d5a76242849722b95a6e24e849509063fe2b4cd65118cd3e0624f84871f015a5e110901ead2b3cf412b8f50ad27014495e56919f4608947c75019a132089480c568fa1123f2c248909ca107166c8505013a1060894809568da03a089484f4fdb9fb23f7c2468fdaad17034c24792a49e9f406c7b18f4f04463d5280dd68b044e088480d568ba01a089482a56898b32165484f56878b7a4852943c033250d5a16b4284a5091e43eab42d0f1092243aab41c48f211d5a068399011044a3d62b3fcf5720ce0894807567da0da3f0c2489076acf70bac0a74e4583da3912b32c3692cc959e634891a4acef40bc1129008aceb46740aa567380721294943561f8cc2587ab38c59902ad59be191891aacdb1a542d3566b8f1a1e143b256698f621f6ab33c4ef243d59960af926cac7f1ebcb1f83acacc7509423b5651aca22ec41b38becacc33fe42468ff0acbf1ecc1d642fd8d520bf2b2ec7b30c75596eabf930ba61618e29cad395240159663d8936eacaf07cc3da8561240e4caa31bc7b30c6d59563488706aca74c6499a565186fe0da462c564fab22) (ReplayFast.packedGroup 6 0x46f262ec6630e5a26443dc839f24e60d74c1281cb03b609f41da879f0d461bac4d487ab0baa50dc62e86dc8a7725fc2c5802b07820f141e38987057e0db482f9061206a416c29d9064b04b0cac18e89a92592260ac10ca25142634bc50e581d878a0f1ca73536d8c4a5962730d3fd0fea18a2552c0b70c4a4f4a54eca9d0a6a14cc5684a9d932e14bc4d04a95917e1fa4a244a8d854e0bba542c25d289129f607b867d2b3d29e63df84578232115c2624a5787860f1c4c6c12509de13424a8c37728b9190e4a88a9d154a2a5453c80b704da0f041e18a8d03e2190c542944b0a4a29f445f8f1b0fd24f32321c1f10c4a0f041e2864327b62634a05853301264db49864643878e0f149ae8a570e3207c43d286250a9e0edc290853f0abe4c3478d898d117222ec30185cb28160ddc91d946511b6480c3219256953b0f141e38a9d303a2a1254ece61152a254453c83c107862a3453e840f0b8e608478d4a7d89e629f454e85233047175478d4e61952a254453c80b700ce39845528a8d303e2a140f880cb0fd222fc92698218a4629f2c0fc3c5078e6076395853d0a2d606e29f93da9cc3019c54a8a79151a02dc0f880cb0fd222fc9268e6127fa148454293db131960661e083c7302f455489d848d22c91da68328769213560460558444a7b705bc9ed44b9932e03365689811019a05bc564816d14ba07540ac8959301e07c4c0985fd0a961c8c1c983c3078e2b643d898150c764dbc47388dd09b2072446584d109722b0ac0ac6251551604e1e083c508896046066816d14ba2b44c088a7d12b21ed4049980f015626fc1b39354b02303344ac980f15a205bc5648ad90f6207c404983c7088203243f488bf2f5a512c2b08add15be136426f933924aa2b0ac07c0b7155103360668a15301b07d408681ac945328f4a168ac2819b4e140668adf14520e1c05589be94532b440668adf27b62b242929064819b0b0c2c58579019a1a743b3980d088228a2c06c2c30af2162c066869d15ba00ac1e183c714ba0afc0fa81ad0592051409984d115a22b0c26f980d147a0a6481e580d866a29f41b29062819b0b0c9ed8ac90b1600ac0668a3d057a505452e872305320f1cbd697cd14fa2b0c18d836515a21abcb21885e819b0b0c2c5802b00424b2415f872d283e28a40669710b017197423a53ad86724eb2c04c1f52841601e1c18be2a90b2f8c5f89484ab5f07d4ad752ff869e357a234d2ff08d160161b596409e1704942788f0ab0075f3491892c8b00360047e882cd1f79600616582d720895ffe3cf85112f755ff619a92aeaff7477c0d557f98a624c9abfbc1ed0a4e4ae297cc53303da4be22f5c08d084517a62f485eb0f3d56aeaf695aaafeb168432a869eafe71864309858eafe330446ce8deb2b1a37cabf7c7b70e195ea6bd48fc8abfb57f4b65d6cb17da0e0c6c256cb86d25b2a724c5751c915fb68379087091e3f22bf5c65508f55fa604380890bf55f9e3c987850e195a26b4490750b2241cabf2c6890d1e163abf1d0930da6425a9d9c1f52dfe05427f5d3b32fc63f8424c8feaafc7126c24e9114afc30e246b257df8f72535abeed0eb090643c2bedcff5092a3fc2ba4c20300b20f0c01d9748afb31adc26957d79f9a0b2c82057d5a45e0bb2be9c039079d11c61e183e90252134c238858eafa341543689058af9f09b4ab654bd868e52f411b57cd824a1adc27884d2af9708e414357ab82c25eaabe4c1ed0a4e157abe3c52726195f161928cdaab3707c4acd57c3824655c2973d2e701f956563619594af8307e4b73544186e20a649f8944127ad117e02483bf0f821efc22f947aaf075e0c96857bf819e12b423e57bdaf5a0a4abddd72908f55ee62d2869e8a131954284847aaf6f44942529112ae231ae4b8857b589ba1b8abd9c53112354cb699680c6af630a9c964533786d24cda8d4c2590c1a46a410a57af82be0ddc0ca57ad8f765d92a3bc7b928ed5eae0f68527246e4d64281547f8aea161434f4be3a8fe2fc4b1c8be28adb01e42b6573d893e544a9d0c55327415b3e32d82c08697057c1a554e584fe48520dcd18b22fe07d4a1096ce81bf00f4b9e40cd84f2539406f40c7818e06e406657078f56215c42c88fb11c65c1c37157a9af52128c24b9096af53427424e909083a307440ef814e91331574255889911755e9e3d481610a5a49b29e5c0b727964a22bd2c55f26b21412bd1c607033147563d691d4af43088411286e2af3f1cb491f579dadbe4ab2bcdc5730afe1a7aaa7c219042e15f4aa757998f763c7a985d30b249920be1b8882eaed71eecbb5443582de4d042a0920f086a06babcbc5430ecd5e561969200a6d3082405a8627120e4da406557938c4e5a163d887db288d327e3d88c9f288d3f6eb428fdaaf2315f42c282bf02550a8606d82a0af1f080c135578daec20bbabc5c25d1f29420e2ca9082af1315f42ba85daaf0f16042bc85daaf0b160c2bd85daadf7080cb7d5783a3ae4662bc0d3eb2ada55d216ec32906fa19c416e577f8d720c4abbec2a9061d5dee68781a8aef300d40c3809caeef0e6c1ce82e505715a4e01e953f033a477a9bcc69126f14efe9df83ccaa6307ecb4947538f4e1d4aa00c64508d120be18f82990e3219c4a00882f05b5500641c88432a61211ea008846aeeb14cc0f693e2a86350c43a65207a88e))) (q (ReplayFast.packedGroup 6 0x424484b906305d240f40ff864f01b626f41e7886110d6209c3df87e105460a84028809d05f2405c1b480d9230926f62cc843d212924fe1e190791322019c2c585790b0e16041e29081127e273c4e389bd03e2511c22492f2b0670f048375831878a0f1c84084f7210d60be849982d844a405ac15d2cb2e215e1e2cc88e4ad97189455e4a25a3e60f42509c78b0f021c224c8c3c30782103c50983c30782103c4c88afb0f6a58ac462885d24020c649959787116e0c9c5258a250d724d6c8c49379054e5b2a4c8c9910f66604cc12d7ad14d126464c889633046258c1e183c1081e171c1e39787156a1894a85863d06320c9c19088e711d2054c50e8a470ff62174078810d0d724b2456889a126f20a9c94592ef2586360ac11c3c30782103c2e380d914d227cc31380b50c7a2374914920b23fa291a4c8c3c30782103c3d889912c56284e53497ad2f0d26463d883c30782103c2e388bf11c618f43128627118a21744aa89e503e20364b2f978706320c9c1908a1314761ae48c4937913224bbc55f47db8f62511c31287daad6f13dca4856ab87420a52800d001091e4562a03c78b0ec14d66529942d15d54c161ca839713c129a606c8292936f1364b5b497f83e20322321c1f1280e157a29dc10d0d3d0a6e29981ed0f4e136c98993590ab90366321853b01b229a44bf89b7260a0a6c512935111ce0a245128a130c4a26d49b5854314614d462909205249a287214dc2f90af2162c01582bd0536069c2a1869f30020b241a0972b20d50a6e144858b0a8615e434f853f00420be42c0821d00560af42c383b707820f0c1e283c70c3a5eb452b97872e565a24851908f210a41fc82290a120ee3e9c80f96ab0bbe0a7414d85cb006e01e4a98530581b214841e083c31322269405b8625134207c49269509117e17543f489a909e64f324dbc2f915420364290982b2e1e07dc2c5802b067604344db82ed304a06a2527c7ab13af02dc31285d5260925fe321853b14d225fc06c852126a2275c4c18a3b2e1e293c5259823148d275e3218a690a76036429089d7305726444d689a50c4a60ac1448976b0574dac4739205249a26824ebc643065e5c3c2c585790d2e586a4dbc58b0af2069c34b82f692ff03649a8897f13ae0a244db83350b1615e45298a05070e5eb434c8a4f2f4719c48354d37866a291a4dbc335136d275e06c85210b1615e42c385810512187478f87bb1a6e5e8c4de89d73046271a69bc3c3078e2c2c5128afb160e292c0f88671065650b469b57a3af46181cac3838714262874312982983e24c32bd1cabf1606608c58755878c0e41a24bfc97f051226944d6852112ee0e1c99989a0a6a3150c4c18c5d83f20cd41da4a698c8614ecac3828914d12a962a4854f156929a606c8a6913b614842c585790b0e16044e389bd016e07a41e083c327fa22fc3f489cf1e3617549e684f313ad29a606c809903d214841e283c7154a2ae458580b701921f94911971b2f5e0584534935d15e52a9606c809903d2148462e8aa5157e29c405b815f06e64c02552c09903d21e943039351154a296a62ec3c7078a4d7406c809903d2148462e838b157e02dc06487e9117e49345814c5d81b2026429097a30d5a2bcc5858c5d1db95e8e57d8b0315de1e94bd155878c8614ec06c852130525b540be8027003202b42c585790b0e1604ac389bd139e271c78d85d50682275aac3c1e9078a0f1c04c982b15722beca2487e50fd2488c45f95870abe29a4c09935d067a2bcc51283851db960ae04c80210b020d0419a8aa12f0e0874b488e0b15fe28742ea838520cd60a6144864292cf291ca168ae281b3258c4b380d92f5a25aabb5c60728b9251e4a3942d12b5036629080d91276255431285d52a2d250e0e5921281b325542a78521078a0f1c06c8947072a250c4b587ad0d52259c31295391172232c38894e112be1c5c2a1896eaa731eb42ac84df14ae256a4a1d70f1286150c4b789670af2161c144893f0c3a4606303838720d1036606c976b12d503661e183c7285a256c0fb895509be46044a1832f076a25bc4b382890c4a0364303893ea3030f0c1e3942d12b61a9c26f87ad0656259c2ea95390ab114ee321853b2f5a25ac4b385d512ce25544b1895912d61eac31284e123021f6c2ac51818a62148c49d93db12bd14ee32191810a75604ec098aff0f622c1ac09c7ab0f5a2beabe3d6a720321d24b3f5181af8e6084144858b005600842bc85811e3e1e0c3c087bb0d2e460413c821d283e4d6cb0d82bea3031e0c8cd817d0972604c086858b0af21a5c015972b057a460416489b5141228c41ba906ab04b05b4160582183ee0ed2be3c28930420d0401085812f0e5f1c0fb80270b0e60940d881ad03ae05b412882870f1a1104a3b582587820f0cc125827a2fe0a1ac10c28906820f040fb9821035a0f0cbc39825828a3beac10c5790b0e18740be84b907820f14c09819b0889604e1e083c725655f1e19a821c8a77190c01380190a760a240564d3795f62c1caac8ae698bb07a43fc92230fd222ec9fe8d37156914ee29d98130af2161c144861c8a77604c2fe858b0af2161c2c0861b303a14ec0f48aa118ba26f44e789c30c4a5f1c4e34c5d813260841c28f968a77604c30d87b90bfa25dc4d2982515421ee439d858b005625fc15e853b0e5a31743b15825866a) (q (ReplayFast.packedGroup 6 0xf041e3928aa90b05f427e94852fee12e2a0bc47f1fd94f361c197a689fb10fc27e50fbafba126424090fa8547193c15153b783ea06a4997c1d502a1432e92e84af01b6193cba2846695d32b0c2708ae8937f07d496f44eb89d6218c1e648e9a82e2bfa29dc383304913f647484fd219643344df854d0a760a5c26c83c10786103c21e806712c62ad405b932f160654d4c0f81e915a22bbc26e816115fe4b240658a470fc604743e8532f816e433488589bf0a9a14ec14b85210f4a4cbc4d0853f15a22bbc26e84550e2e2bfc9648a470d5e232c46787e310a24edc065532f816e07a49e680d9265e4bba9e6c1e9016e442c2c585790b0e16044f993d30196271c3f19229304609ca866c391072e03644f950cb937e148426c83c10786136c2078067219607c492688bf0fd2603c06548e9937e2bec26d8ad889fb171c2c585790b0e160486684fd13e610f4a4f88e711ba23a43f5922910ba4f343d98963247a552cb77982b04ae271ac15d23d304708bc13553cda19a136453493cd12c6102cc11580795de4d74532549fa2164614534863d279b5eb4c0951858f6618f227ed0cd137e258c06c87b307222ad488585c70a9a13641e283c703de542c05b863d0632102c47388dd11164a2499f9249096a12dc8df87d10e2213f428f8aeea217189455a50cd8b8e26fc29090cb1e36136c55450cb89b625627f1c3c107864f3431e49bf89b226f45718ac30a760a5c29084e115d226fc4cc8a0509c246145744a05af5a29a41c1837b15d6285c34889c1867e0bba4dfcac309c22ba42bc858b0a760a5c4df89c1300e2bac34f949f067e0bb24dfcac309c22ba429097ad219629a229dca05137e14ec4cc8fe315d6162c2bc8ac322165214c03869f2e1e29a41b590cd14bd601e57583c1078e26dca4fd7ad021a29a41be8a16a90b2b0c57484e115c5442e5618fe315d6162c2bc83c1078e442c57486970cde44742409114a2175eb4534852115c6432e978895a9fc714845618ae309c22ba4bd68a6926e227062c58ae309c22ba4bd68a6900563f8c0868a1706f20d944e08a5f280a5054c1582bc9fc72b8c2708ae92f5a29a40fa83c1078e26dc0d4869102da285c1b28a5e8a7726fc290858b0af20f1cc0394d3290a2a54a0090cb221612642408fe30a764472a00d49f2801601ea9a84db0a86265aa9ac54313415216a4295352fef136c26e8afeaa6b5214a4f8adca9a72c0c26d8adea90b5eb4534837d06d6531426d9485132d53164d08a1d14ca43360fa90cca90b07d4a42549f89be2b42a42d7ad14d20df41b58a1514ba433608692de937f26fc86684df282f137456850cd937e281457184e11585432e01583c100320f1c88590cd221e432c7f0848302260ba488a4fe584720a4a7f1c3c3078e3f8c2578fe4a19b00ac00c83c7219926fe0be8a050a4200ac00c83c7282e26fc54a9401219b442c2408499219a3f9488e82e90225500656e8ad12f5a4dc453449bfa90a2b74bd68a6906d20e0c1bd837f14ba2b7c50a9401137d52162c585790b0e160426d8aff2f5a29a41b4838306f60dfc5328b03143a50044e354178a422b0c5748ae32f5a29a48c2836907060dec1bf8a5f15d6285c4e094018e5a1edc348861b0ec14616bd68a690f6a442c8c28ae124db0584bfb518583da0f141e3935d14be057c95c510b87820f1c87bc4850936443a54ac3c107860f1c88784af2215281626c89bc93b7297c9ae8ae0937b0f0c1e394d0936b505ca0e4977813249b249fc1db0f3d224e502942d142d21a618c92ae9057095414a43118d720c42409c0d913d91f3e01a882a8547036c1a382a310260852367c16d06b51a0e54a944688bb15342a5846a85432b24c0e93db153a2b7a133d807290908364c883c721ee05047fb405180a2009c2c383c5078e4204843820d2056418c13389b5049e094406c935d06fa0dec4e189db12ee13dc2a1909084cf0144106902b04ce418c1e39087078a42041e0906f005600641508f9f00f21174bbc809d0d9e3f2222ec7d90fc221b443583cf0aca52944de909085430834131902a84cf418c1e0906f006e3e7c13183c120de00e47e480371f3e0f1c84383c52102009c2c389b5049e094406c935d06f6270c4bb84f7034e4242106c3c5210201442c5802b041a205410a8345057e40f41a39062841b0f1484085e700f60f1c84383c120de00ac43487cf083a13dc84889bd079e0f2c01b97ed29023e7a028c0511f3e0f14840893f30660f041e3820d000a00e47e4843f212260c494582a1112654d443e90952922099c815420d80a23e7c49f983307820f1c106843f21224a2cc1883c521020f34430886d111e0a84a48800d20565cdc133909485430f1c84383c5210260c4a9d9401207a0ba484b420d878e421cc1982c307820832028c3c7210e60cc16183c1006e0144106cfc92fda034c04dd4d3079901461e2908100f260cc01b8051079a21ac3f0809b013a07a410690910ada418a106c037078a42041e6886711da21840788079078641e41e390870586264429082a1212e166c3228683041a40f4172905108165f8a106c6450d0a223c436882703fe036ca6282a328f21174106949f278d0a8644783c320f20f1c84382e9125e40f4a62947908ba2aa2028c3c5210201e4c198037078641e41e3908705860edc1e0928b091a) (ReplayFast.packedGroup 6 0x162c2bc84490d2e0d1433c91b10a760dac1b88a1905e30434178453ba3621c64b2081f112bd0d262248b03089206d44d683490cf2281456f83930a921eb43e78af70a4614ec45c88cb157e189458547cf889206d4c0d89ac8cdb0c8c42f453b8f5a24da1a4c3c5078e1c4439194e115ed06d60da84490f9e03645008679160607b415087ad15be14ec2ae88b9118a217433692290ffa0d249ce8abe8ffb1f3c0da84490cf22b7c29d8b0303da0a843d6855d1176488cae78a3102be162c2bc8697068a064c07882f08f9f19e422481b5160607b415087ad15be14ec2ae88c510ba0da4196885e8cdb07b43d68549140a0e4c465866d14020364366c369232919b63158abe8a7714c458141b582fa2a7429d81b503da2b420dacaa50a762aa426b86790f461b344f680d9036a189429d8ad8836b0ddc3d1871902be0e4c47a95c10ffa2174425866d032a4b040da87cf28391b3638c8393054218ac46792050aba2b4229dc58b0af2112434b867906ee19bc1e083c72542162c2bc84490d2e1c6433c87a306ee19bc3a789170ff6244c47d82a12eea05f4015801901e2044c96180d914d20cec150853b0286425a29dc67905424b2c7a785c712ce1b6a224d81f0891141e1e083c50c36604226bc67907860f1c4a344498cf20a841e183c73026112456c8afb15e646c42918ae7285a292c26b8559117a23ec28380d913f218ac55c45078d520a8419192c70dbe0d9c1b48663139e5ce44d244d787860f1c8d88ae7285a292c35487230a92148c1c982a10d991126c09867908922b245778ab10a9214ec1c982a10c4a135c91488cb0e221c743908507133a07b42988f431176488cae78a19303a0a8485745078c4a24cc39d8507054258ac462885d117e238c0f983b7232a596431e83670b92173e2e791f08a0f150c06c8a6913e258a405c93311385135e15088b9288e257a224d813072619e415083c3078e152c391816709ae259c568910b1196233c3f1885311ba22844288ab513ca291ca168ae308aa59349c98507098a11244d08115036e258c4f78a692cbe3f8c18c83290812587450e49ef9a6e60824f2c54b3026442c33c8967119e228456882a113531a944aaca5715c51a9622a959289af604c26b86a4928f1a9c3548a288d9b232c45c85588d4b1c8c2a583930cf225648d88523128e1aa435288cb117254e2352c62512a9135e0b387230a960e4c33c82a103e2511c45c84d70d4e39b435244d78542511c45c854b0cf20f0c1e384d7158650b451e86a90d4b605446544d78542511c45c88ab03e2152c39d85232f4a140c22c84d712621a9435488cb0c4a2ab2352c2a1288e22fc47188b903e20edc4f288cb0c76542435285df0b9e1b348f89207193e03644f744d78542511c46288b903e20f0c1e389a913ca232c35184d7022a1ffc05b8a3a93cb189451d49a98542511c45c81f10d52232c312862713ca0364191920692d70c8c900453b87860f1c35386a90a7519e657f8b07302626a433c89fd14da25aa33ccadd15fe2c1cb65867915ea26a445f87e9118a217406c8abd12d607cc291965f016e5424895c22701952c3e2c891f094db07c49bf49a995fe2b7433c8af50a46604c49bc2a10ab119e633c981b135119e656e8aff303e2c3c29783c7078a4d74536871909ea2c1cb659813126e0a841db83c1078607b47a1837702be22e445d93e32762510c4218883244619e433486070bfe0d3c960805100ee12442528407226a44b48958abd08924df2c0ecaa114d15fde2ca92eb0b5a4b82beec0af0191516e3d6945a9d9f1eb4a2d88bb244607b429381611d9e0b440c84a0587860f1c3538a04993f07c464f57a7866a4b2c8cd562186fa0ca442f55db878a0f1c46594650e2e601a449c3c3078e1a9c3548892a5e707c497954d3854e0bb2a4fc78323355216bca8a6885e3162c01580d914d24b2c0fc833b24260bc43c1919b05815006196958c92cf0f0c1e386a70d52259a570c54d0a962b829acc0b715694b061bb92c094770f0c1e38a3b285a2ab24a3c3c3078e251a88cc37702be03c40c94ae982ca4bf254ac7ad05420f0c1e386df1c7a2816354935893df0f0c1e389e1285a27ba4dec781242523a605581b08a772b84a168a4289fb588445d42a189b226f415084fd0a762c0a27ec2a109fa23a456894851342281401583c100320f1cc0e8aef08aa14ac899949f0932044c348915c8a7713f447482a115a252144d08a05078e2a7429d8a9509024462474c2a111d22812150ca0509b6137c1508adc942b0c74aed42a1940a136ca428997140a136c27e82a10a765eb4534837b06d22ba43db8a1514ba1a4483dc72d0ec52ba6a698a0485430a842938a0509fa0f0c1e3907b095e4222150ca0509b613f41509400940b2b0c5719485133213f401583c100320f1c5748531293e044cbd39133093245741748a0522315e9e00c948500562664298949f02262ba427e83c10902120c8a082e9140a444aa4fc4fd07820f1cbd3548589fa0f041e393db293e2b845618ae30a465214bd3d1751fe25d162429132a90b1364a4284fd293e2b8c9ed8ae11586148cba28a3f021a285c18e97a70682246c53457a789fa0f041e390f9090243baba2c1f52e224eb4965810d01b2285ca9ac3271235527e27e93db02fa12e426d8aef08aa13f41e3908909b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac4312933f07b6232c2f2811b0baa1b6a08dc6650ce61c9208cc6790f5a0a8445e889f0d4e13140de88b91156008439d83c70a02140c2f2871b04ee106c22381190da6046c203840922b63dfc21e843f0066457c7d891e904ba446a08dc2a1078e264420591568233129433c86730cee0a8445e889f0d4e131408d811d023206dc26088c510ba23ec0da83b72f6a16b4402820d00421cec1db83c7081211247fc8f4b087a10fc019870f2a923fec7c5886123d2201c04c8926889300840158019078e044c0a28aa1219229a4153965f1495111e1e383c120d9106e45c88ab054222f444f86790d4e13140de85030e3614042f284c1117e1fa447d80210e760edc1e083c7125e25644cb841b226644c4203843d15b244d4554910f226e16b454285ce883724bc33c87ad0d4e008439d82a1076e166c1e5886110ce21b440388ed0b5a0f6c34286e3083601e47674277917222ac15088bd113e19e435384c5037a140c38d85010bca1eb426088fb076e1b6c2d68277125e265c22385950ff9111e010873b0b1615e41db83c1078e44e4899869d1cfa2a84887913714d20dfc5874277854219e435388bd11f61eb444f84c10db616b445c88ab098a06f4281871b0eea14042f281c3118a2174914889b076e12a425380390b2a0f3c430880703f607f413b89292f2a0362010c4491606008426b86790cde1e8c224884b0a9e162c2bc8697036a0f0c1e283c714ca43344b3935d15de14a43a58893121a576c223853b087a454a010c44909ae06d41e283c7004214a4c034021804212e22c0c3c5078e276a25cc4d70cf219bc3d184491096153c0da82a1078a0f1c53290cd12ce4d7457787170e9e244c48688fb2bb656ec31589f3065a0362010c4490e8200845238449036a162c2bc85870b0212e4534837d07060e044d089c70156531225cc449078e0f140da8a6526ba2bbc33c8967219a1e8c425854f09ae0a841d080d913e618ac46788a1135100861e183c7285a135c33c866f0f461124425854f0b1615e434b81b50042009c1e28a65219a259c571935d02462bbcb7584550a8a453c790914702da07d4c04843f088e2bec4b180bf0352233c06c810d06fa4d42224c95f089224dc25c83311025224e8a4843d229512e633c889301b20a844a384d70a5e12e445e88fb065a56ea49bc89301b20f0c1e38449285a257c150867909ae251c29784b9117a23ec49b87ad142e0cb4a1448938cf225bc196889292df224c15084d7128e14bc06b48938892257c150867909ae251c29784b9117a23ec534896f2b76224c197881292df0f1c224895f054219e426b89470a5e12e445e88fb126e1eb42c585790d2e0f0418c88130db64b2c11382231ed642d40a18fd290270f0c1e3942d036a19e435186a71126297c153935a88930a8433c84d7128e14bc25c88bd11f606d4224881314691126150867909ae251c29784b9117a23ec40983c7078a4d7415084d7128e14bc521896f01b20e8422480d692df19e43d6894709ae0a8429784b90e2e4814425854f260a278431588cf0d4e295c51f495f854219e426b89470a5e12e4462885d117248a445e88fb126e212c0da858b00560f141e382c32c4203644af82bd12de278451a935d14864e044c193af0d9d25be354831f2b75257e150867909ae251c29784b9118a2174b108a6901b20cd40fc92130f065e9a4a3c93709ae06d433c82a1078a0f1c538935d15ee148c25c88bd11f62a544a3832b1461251e49b86790542135c1e383c5036a29c49ae8af70a4612e445e88fb152a0c6444f8a050b1615e434b83c3064a294ca168aeb08aa45748ac84c50a8a102408a961c926f0a8433c84d70cde0f1c1e281b514e24d7457b8523097222e444188bd113e2814b9586650ce619dc42583b7078625bc58580b725124cfc209893714a650b41538aeb08aa0f6c262811906624d6c402878b21aa572c2a2493785421a9452b8aea9097135c0da867905420f141e38abf14b62ad49ae852f09722ac445e88b9113e23ec455884b14761a9c22a88f5898a06f497e484b8542204e35483252b75135e55482a10cf22b7c1e383c5036a29749ae8ac915a2149425c88b90e2e152c3d184d70cda232c3128ad88ffb201c43083ca8cdb0e441cb88128a770f041e283c7225e4534246915089731eb42ac434982da162c015834928291126534832d0cf10d26c0682bc85e31e2c3b141b585e206d433c83491342265c33680d912f62694a07893a85e30d243fe93db08922b44577852905e111263fe81b509724f6c33c83490f461c642c5857908921a5c1a282a10056009c2c3866f0a5e19b429d80d90582094c86b90c5068e3b323fec5210a7e0bc23e7c7cf122d19b638c81f330090bc652b853b069219e4150866d05e22b8c4b38aef148e1a9444e977285e314ec178866d95c219e41a487a30e320e4c15084d715a228f455487cf10b6233c31589ed01b20dac336453b8cf20d243d1871907260a841e183c7285a2b8429d84d715a22aa43e788cf0c5627b406c836b253d1f3e90285588a770f0c1e3942d15c219e41a487a30e32162c2bc84490d2e0e4c1e2866f0a762b8c4b38aef2ee61154428914f228e233c2238ab48a770f0c1e3942d05e314ec1a487190b1615e422486970cf20bc4b2081f112b50bc61a2836b06e20bc450b453b8692) (q (ReplayFast.packedGroup 6 0x7744b7897b12f22b924bdc57b0402160cb8185db2cfd25e626d8ad492df08041fb967e92c71a9455b888b09b21524100820308a2113c1ec841112de0a1c0eb89630f161c449f388cb096a2b924b1c5210a3a258c578496f88220f6429084d90f261e349f38ae5096e12d40e484fb02b21474578495992b224e2499c92b1265259e2708a7a92c7148c56a495f8402080c2a1944d0156609a4adc0b721fd2566298895692ab14c453d494b8a622a9a4a3c99f06d2298a434c2050402251c1b48869131d251e102820114b221a6a2487e910b24804434866c928725344a48369127118de31b93192a0d24ee0f9930c926f24ec5768937133d24ee49d899b0a46265249dc5270a622b1a49bc52b159924d60f7965e926726ec1b38a589263272c548836714cd24be19685d5032124ae102820306b60d740eb878d2df524a6b488f3c8cdb0c84336492783ba0a1a492ca0d145a0dac503489d83de5b8a449c36b2ddd212e2fe826a9027227448744bf82be0e4c0f4854f0e321e944a88917121a222c0e488cb097e4a22230c62508c120162fe978e8ffb03fc0c747d78b1a15ec77f474b8c3609aa352c293040a080435297fd13bd1a96bd686a48e4b1e94303874c8d4b1a944fd8725064a27dcbc296f28d4b0cec4ee89f70d4a278c4fd82990e4a08142ea9785219d1c9639286a513c61634102857b0e961f5c4ee89f72f5a0cd44fd978513be175414c869d21b11f5e19d874b8d4a278c102874b13ba0bbc55089ff06ee25e4b8797608e971a944f1836f06e225e4c1089fe8e4b0814331872505920bbc4ee47258e4a0cec4ee4725af5a27a433b89fa8e3f1754833470f8f4a5daa352c20504061a941ad81cb06ba1e0419d92128d4b081410186cf12f216342bd89dd256a0d6c1ae89ff03961e041c492130d4a1a7c83546a593ba19c41a089fa8cf3081410192b48cdb28cc99b89808b9f18b4143458b86820cec34d45878baa14022c0c32f1e3d15e60f685332d8514ee3c5878312860d7a283c7ad2ab514060f984d78c4a064225cc6e90de61e7a20dc039083512ae3c987850e09112635a85c4888f00e4069841baa220f421e3cfd5124a26dc80043c5839e5b6a1d3c7a92a060e9a1e1c7b521fd0f06299891a876f1a841af4349844a4052152c5b12a610a8601991e884ef12642419132841b1254249847f2271071629585350a6238220dcc3771a0906de0f681eb03d22dba0dac1b506fa0dec60a41b59a3a0e0c5e541918f66541208dc341304103661a0829480a31abc352401985420064279805104aa036415080510233095414740d9ad56036207ac7b72ca903360e69212805702dc7874027ad523d92010c78d0ec50066010981f036a19e415080270b0e0f041e183c5078e00642a18507019a00ac4958a6514c2252c10682510f5a148c0f88a57229a451489990c31242297c2f388bd11721a9c44f88ab098a06f4281871b023219dc2528a09021a3fe2015c0190042150c06685070cf20a840138587169e05b412780d90056258c4aa980d143a19dc194962e8057008400c85430a0e00ac75180270b0e00845a7824f02da1cb41cd80cd0542162c2bc81f5069260340dc81ad02461a748f598190ec60a140a2949e8057008400c85430a0e009c2c38b4f049e03640f9816d019a607c0da86790a46295cc068581143219dca5840198042607c00c802b1592265c2938ad0805700ac2918531133900ae4d0852b15dd0066010981f0cf20a8407a811b032243344b3896313422bbc9ac895502c207a42a58019148e1a9408e87d68033258c010867905423174534801906320cc450e86772c5d00660108c5d14d206dc33c858b005615e41e08019078e1a740898a1d06523f6a0dbc021036a299479290bb04f24b2a0c8c2a10f5a24847a181f11275046e33c82a11592265ca2d8ad081eb0084c0f8679118a217408d80f50cda2b244ac899715a2603c8ea8a3d18ba521207ac11b01ea231442e8021303e19e422a8aef133a064433b81c4832319e4010981f15de22f447d82a11c7a0c640c88a192af65b5453441918cf20084c0f8aef118a21740db411b836a295c2c08ac30cf22554462885d0042295c4ad899902c209dc0c880f7023506464aa81f10cf21eb445f88e31176488c45c8883117a226c010873b054212ac0c8809701322b9c55680b70c4a18ecaa9933e84ef008413b8678841b0084c0f81b514ba298422a8a5714bd03d6462885d117222ac45e889f0042607c0da8679054203d452e892b14ca261c53087ad2726295c3b9871b0e3e297c26081190cee06dc504411991f6226c33c82a1076e083207ac679023225543d688c510ba22e445588bd004206d452b8ac30b0226649c987730e361c7c07a82778cee046e0db8a1681eb24c456188fb113600840da867905420edc1e183c70db61b7c25484a70b2a03d407b8039142e0f3c550886114d2209c4038323054a16b451f82a721a5046645c88ab117a23ec44d889f0042607c33c82a1076e1a9c26084c5023a0464568893513422bbc5238923272617943b5871b0236083636d84a9094e16b42ca803925d9046e56886790cc619dc50e83311519046633c87ad0232046a0e2ca19036f2a84a42411b836a0084c0f82a1117a227c33c86a7098a24cc56481c5038613042a688b9110623ec39d83b715e6) (ReplayFast.packedGroup 6 0x552a326c0f1287d1626091831689f7179c8d4402980520c4600b802b84da0a4a014c02912da2c24bd68017161a207438f8a50805300a4015857b0b060c44102820312b2162451083710712299c36789a2805700a400f802b0c9a255c4ac858909f5205e0af8a7c8fb702ac34c464d802e189c3d38201016a07c49bf924d27fa512c290864d01264e0c06485fd0fd65f1c47388168c9b005c05a820304d617f468d864d0d321c7c4c0469983ee33ca326c71f1481178e2fe85e280535eb4014871f2f0a15ec2c68699040a193416487db02822c34b7e8b088c9b19344a047db802e081410082c90282600483586710d4a2932326c01714421934513471f840a0804bfe46a58412403a326c81d140513ee102820312820dc41c489490d9e24e2015cb01005613ec50d8589af5a00a227dc20504060dc41c48a630d9e267a015c20115f200acbd68afd2f0a1754855402b802e081410082092ffa291200fd751002f15ec2c486a5002e007c0158a8915f20a244e284fb16021874ac344fb802e00ac54484fb2daa005c0158a8908162be400f83410e3e2bf227dc01700562a2400f857b0b062564188d7ad0bb500ae01582552d5500ae1c8801f002e2acc2a78961016e07bc57c87b3266a216c42988590fd6222c471864c803f005c352892b14c6007c544836706d60da44e28b0112be267a00fd7ad003d005e00b84fb06225eb401585c72cae005c4a68a750fb62a42015c4fb09e6005c27d83112f5a08044348f4f0632231c4a681f114ea2a443d894470c4a00ac45f982d264121a600b84fb06225eb4100806708125b1c463894d14ea07c401587b115212016b6390508cdb088480b431189f65eb4352892b09f6005c40287b52c56231442e82050402480445b8319064e0c444928a4905da043433648058d4a24ac00b8549129a29d452a81f1016e0e4c54887b1288e189445c88bf26de220c3f488e3150a193227dc01709f62014bc28017040207cc3da8561118a217490083192d8e10247a74805929a29d454c87ad2b3622fc471930f15211f5e2ea863c89f7005cbc2801f12b21024831401f8d4a24744958029100a21a400f854330421f5c0a292e50ecd00a61028028802f081426c801709f6007cbd6802986762a84bc6401f8d4a2474495858d0af620143dc886903ee150c78f84352eca5e1400f869d0ecd007e352858d0052007c220843922fe06c4b7d81410f2657e423d925490d321a449689b9070a2612496c36d06de25ca434c9b1140e0dcc4be4805900a26c45038375145920164028371070e26e2402c9d906da29ba27dc01709f621a4352892b125a57c4352892b12be2014b138b08925b1a94495893090d3005c43484fb05861a94495893114ce20141b489a2924b0c845014869952213ee3528017125613ec4a6894312920d9c1b28805127913ee00b84fb124a1a94495893314b221a41b28804924b189414a81f10d4a24ac10188690156201413583270bfa5a7a434c9ab10d2186c049978e900b1a9449582030156257c1358925087a5bb227dc96509f60fc41fc892c89f7258c4b38a98802f1524100880512a607c400b8a75016e2a443d8862512ca256403383f913ae49a454c87e30fd25c444ae8883117e28dc540933f249a0e5408e86af082214843e888cb09f60564388851d15052596bc283f712c7257454084db14f52576092973292b30804b3f492d94ea18943d880b703e21364100840f07b24a2490e94dd111a1fb406582252022124c53d4017802e5eb458284e115a9005e00b89530f621a940f8892d051208044dd89592cfe019c4eb97ad13a525661a09784925b1ec435281f10b1a15ec2c482010b060a244dd91bd0f76176cada901b13ad005e2bd858904aa005c30e82032d8210ec049895312ae24b24a5c7b10c4a4c0ca24492d8f6207c4100967f20b6019c70597ad09262a9c4eb8ada802f1a9410085830406252c00b81f728ee150c4964017929609540128203002e02b4b60494b92a61ec40f884d90bfa110421e842912b225744c7894b0d5925763d885490d4a081410082030d9e4d0452c917f23162abc1c996fb27121c8c30f8a3917a61aa408d8aba92b310e42fe943711ce1fac44592692512019c1ec840f12af5eb4bc2495392ca20144a6857b0b065eb42ed871f12d124b63b398210f1a4844143967f03ae05040d6491d85121a92402c3a10f6a4cac9b8885b10b21fac471829512c6201404980ab12b21a941009355018e02bc03396fb2cfe187c40bc5c70c7920164b183a1052a1a940f98817015e5bec30f88052d45205e4b183a1052a4cac42d888b26e2205c4a9933f0822255c29785230a6225b44ae93411271205e12a932b10b2238c42d888b0fd6215c47d885326e21ed40f983910a9215ec100858304064d54065864d102e176c55d9677065a17540c886390ef21884aa386dd2372234448e481780ce4cac42c88e30f6a07cc35282010406205c30f828712de24b240bc63d102e5a8a496c4d903ba5c0c55584db154d205e1009711147224b410282030b8e16442e582252cee406c8059203067e0a74508464d8196081410082030c4a4a24a1b933f0c7a0eec2e385910b960894b3b900b102e192432688ca92c74cac42d87eb26e2214c3da81f307221364352820104062adc4b280b724d2019c4b1861f050e))) (q (ReplayFast.packedGroup 6 0x28342cf8551076e24dc3ce878f03c21e1c0e987952526504c1898e71135a0874008801b080e25ea516ca0d0df228243c787870a42167c518869d0eca0bac3ce92ad135a28b47264a31941a15fc9084a2d83c2074c0788a29880e053a510cc0f143b302c26f8c12943708947124a19941214843c7878708721d92508c78f14121e1c2908a110ec9285e0078e3e942328349408e9708722b12506c7870f1e14845048a0d0ebd28261db8a11141254b2508c551038a28442918529184d28462a881c5184214bc60d4a0d941a286450894fd142e128c7254a179cde128450b4a198912121c50bc4391de92846790849f08723ba2506c3b70a421e3c3c38a090ec654b2504c3b70aa22824a7a8c0e941315446f34a07876e154468b8d150a4e2f2a500c1e103a610340a6458189be37d21dbc52103a6076c2a881af015628042c083b713fe281663e852518e927fe297852319150ede0ed852103a606bc0d680ab140216046fd89ff012615441db852f0a46136c6e88a0303e202dc5038a09140a1582504c7ad0f6a3834b878db2940f1e1c0e985511a560de46d99213028a3a721dbc1db0a42074c0d781ad015628042c089ff29fa1e3c1db8525140e34741b68d75283e54ac3254a0783b66032502c8bf0fd225fa1dbc78f0f0e076c2a88de9070e0e041ba8d151b320edc6b649ffa9fa154476b843b085611047698ed51dc2121c27b8de918ea181c6f2458183b614840e981af015615445048a050b0210ec2158ed313fe3b52502c5530aa231fc643845518ed16065008a09140a14840e981db035a1e3c1c3838106ea160427b8529140e35bca95941e8b031e3c3c381db0aa234946d68d7b076f160478f9557076d282629081d303b606b4a7e8e96940f076c29081d3035e02ac63b81ad0f0e3b543a3838707023c5468b8d9b05d63c7a502c5530aa237fc70484551bdd280e5bf852f1721280629081d303b606bc3c787872a3127fe27b84871bc5192e3258e9093fb3b9c74e407d9c9601f475949fb89c23d0a4fcc3390d725c4438685b9268e48540a99189245927de23d86550e4e1d8a4f9c67d0a6a1d3a31bc32d0baa18da29dc6af2b250336197853b2bc20c4c3c080cc8f9f1e9c3e7925693e3183c30a898493df022c0a396ba93db1a4c345858e93d3166c24f87430f960f4a4d0d4f3058104a64d0812909a127968fb935c93c72f3c2968d2484e709cc3ba937286c70564388836293c30264a0449df9ffe45d47f849dd8f6218f210ac2152739276e911971a93b325540a749d78b3e1a7a4e9c0612941273e2ec85d70b1d0666296819893971e9433883290e9a4ddca8349c782f21cdcae449c582f21cdca2a847906bd270e04c9354811f023c2fc824e937705b44dcc1f5035926de0fa9297035126c615f82c8935b081c93f85b90205211e42393f093570a2496e49a9a0d60b3c81a49a783e259024ccc9990482533c2c748178e32205a4d2c6552aee49ca4d1c1f125e9268626793eb0d760af207fc001001603fa1f1d46d07c5267e2c185b90b6e01940164897912e235a2dfc72b0ec116ee2dd85be9027204c028401980324eca4cec0192fc9266e00c97f293330064b11462f803218ba06fc01901bd17b600c85ec932f0064ba5473380321cca4cac0192eb9264600c977a931f0064687498b80325c324c3c0192b15261600c9714930700649f0498180325bfa4bec01926c525ee00c967492f30064b22496f803257524b6c019287125ae00c937492d300648ff49678032497a02ac01900a9259600c8f8292c700649044961803248d20d9c0190365257e00c921692b300648e049578032467a4aac0192339254e00c91a0805b0064016458f8032163a4a6c5d52e0d2526b3b8f50927f076449f48b783da22da449c7a911251c3e1ba870e8b0f0cb42c34277892a09da4a3c6272309099e1d0826685ff07cc9034117822e0bfa4a2c7b52c55250e39595a69283166cb9e493d866a5f02093c1272ef911ce0b9847292731accb8249338f6a5b22498c0e12eed24b600c826d002e4b323a8c3770ea124ae0f692b8818b07c406248b78f4e4ec2434c7a725ed1d2e32a94ee8e3f1274b4e431186ca58e2014c49b25cd007e00b801f04da00a418881f70f724b7414746a5af5a289a2f1c81d144d007e102820300524ad435285e3003e298c45b899e803f007c2f186a5040a080c01492b514ce268c1b78940803f178c00f8203002e189c38f826b01261d2c9e789392a2e1754bd689688e97007c2f180290a4224acb14471f927a007a2f1c5e30d4a262c102820300524ad400f8a891522005c30d826b0126250c4aa93ce8bc7007c10180290e9608141018029256a1a944a3871f003e005c049886906d20dec5338a070c4e250c13485e3279e25ac29096d314d521a63528205040600a495a898506ca25f400b89a30c4e007c4a380930e3e250c13485e3279e25ac29096d3134d1c7e18886a5040a080c01492b50e3e28cc55088688d4b007c49689310d4a0c4401489811266005c4a28a490f624dfc2af97c90a422904395962892832a84510493d8c3600a2499c1f103da24e2498c92d148a1a9600b82010d4924b638f831092571cac49b492583da48da48ec7110ec9231e395923e916f0dbc5508a1a90d326041b78a028bc72164471885b0fd6005c101965d0bc6) (q (ReplayFast.packedGroup 6 0x5d453dc17100591ace38486b3057929d60e7936694e30e7409181da93f30ce435c84f30f6e5fbc38485d70bb226742a3862d13f129bea79961e94db041c087892c935326a47e04a6b86625872066c2a7019929a624984e494cf59ec0aa40ff8a6a03fa532c32d2ae5298e4b38a61925a0a1a52fc05f00b6076a52ec6fb0ae61a7252dd57508f11b5e16786d694b325a40cd81da94af1eac19285d527ae473c36e485f8636217a52aca5514ae3ff424f8fec94af121c2448ff494ab59848024a538116076a528c71906ee5dd2526c1f725bd292e2d0947f0c39292635b84ed0e19274e1fc840909a9003e00789d28b77003c2dd49ef801e27ba25cc00f0971291e007972c948b003cad54a43801e5fea2f4c00f0bd1290600797fe947f003cbdd4a3d801e602200cc00f003128ee00791c89473003ca714a37801e5b3a51ac00f2d2528ce00796629453003cb934a1b801e51d24c0c00f1301285e00795ec9423003cb944a01801e5c7210fc00f043d27f6007917a92d3003ca9f4961801e477a4acc00f2a79196e007865a9113003ca1047d5801e25a23cfc00f2849015600780548f2b003c8f54787801e49fa2a9c00f2465151e007896087bb003c8e843b7801e47820f2c00f2389078e007895881bb003c06e41e1801e1e7a0edc00f03c9074e0b78541270903fe3d195ac80fb003cb94955e80db0cb427080d6809b003c10087550eb2183c93f858e801f01344fe807d00da076c2058ea90b2a03fc78b968b03c63a8c007843f1c8103fe02681db29fa398c4fe92812a3a3cbc3ea8ebe809b074c2a380ff009a12bc0f08e4b001e54020f0c9fd01fe013425788891d5201b475986d1076d03fe03e83f91d1901364fe83d909b20f2403e806d03c63a8c21f840b1d520f742ca81e10796218443588670f821fcc45487d307ca139c02680ff1c3a1b4477d8e6e83c327f41e48a0109023c1c9408a1683b7102403e41d3881601f60ed831903c2074c03e8154876f0edcb39407d80fa389411381db83b6399c0ed8e7b00fa051472583c900da3a1c2ca968b1d2e4a04a8e8eb30faa39da0edce9d1c4a39ec3ca81db0aa607840e9814f05d63aca2a9c06d144e1e1c03685530f1f138426e8d1e83b7078c751843703b601b473d8795144e198c500878780da154c2a8cd1709be344a0edc66303c63a8c3c787870aa2394408681da941309e413549ad8aee176a3cac6c70f2a1be44d64a019e0e280477a8e6f090253f47904a019e0e12642418f051cb126b60368eb3076e26b472594fd1d2e120c94389fd94023a1a4d6c3b700da59cc2008e868f2b1e1c3ca8ea90e0a286c02647d58b3628422bcc32d2c91155e32285568a8f078c21f8ea288cf034408041db887a397a0c1c57f0d39040e314857880fb101c754406d946a01b40ed8a331cee195c1618183145201f408181e31d46530c5008e9702963a7424283f91d2e3a347568e87097a166401c8a2483b738940c18ea900da0894081418380da28d451986f90b3e54cc73b406d9d663a0451c8645146a0b5c7258a011d0e166c246806d1d5226b40a086d11c4a385caa68ead10ce1d14a90406d94023a1c16b8e4b146639dc51a89ad03b621843e081831ce216e4181928300d9076e51a954d028238920c1c2d7135a28e403683fd097a3a32036ce25147228047438033091a0b5c7258a331cee038470c864500fa28d40ed82c303c63a8c2a98547290238e44fe954d10c221ac43387c1111e1f544548a09030639c451b804924ba0c0c5608d4508ce0f846ed807500da1aa406a8117016e07c4a344a09897a282251cce9700fb114c94094fd00f928d60ed8e7a9467076c1618e81059a0b2c7598e7b0f3a28a67548e4b0206050450d4a0987ee3a32500c1e3086e3a8a4d6c1db13f91e7637c82478b3e4e1c2bf85da83b728cc0ed8ea90446040a0edc31903b6280450441db9466167c18c82c30f3a1e3c0f0878703b61e5451495c706260c5432b92d7282626b42c783610dee091c4fc4a0994660c640f081d30f2a282410383151469282651983190206167c5048a3306320b0c3ce878f03c21e1c0ed87951452571c18983150cae504c96b89ad0b1e27e41238360946f3a5c2578182946b28a40a84a339d660b4c7404a31807a044a514d18d1cee0b147404a19a5a60872508c2cf1cf12836436888f1d69278e4f185330a4a2f32504ce7b1c960b447404a07895e12f4a4c9478926f09e4131828e8c9700e49734101807204047be83cc897b12bc3e9407d8aa2154c03e94f91d2d0ede32286471d2e547473b41e383c628341db814b126e28c21dbca0d126e040c7548223141a24dc0818ea9076e089471343b7926e3aa450c8ec50b2a28349408ec903c628440a18e4b088e062c76141e3926e3aa41db8a29097a078c36c8e7a83c7283449b84bd0206078475481e303a6076c1118eca897b28cc1db8a29141a24dc7548a1914224a0429085d31d0e3a5c0a08e4b1df2111a1dbca0d126e28445048691140e1a2494083b70a421544a8d8e17097a3be472d864b181928ce49b8a0d1463040c50d8ea8945328441db8e2c926f28340f081d3081624dc37c8a31270e0bac5144937881628340f081d328de154450883b70f0e074c90996b5126e081c3ca81e1062a39ec516c32d1d1124de2058a0d03c2074c516946f145a) (ReplayFast.packedGroup 6 0x574272cce591e5d37ee1bc8ed483bf077c6fd49a18cae2682317c01f0c5d261e4c58986855f1cc41574e278f56389a83dc1ed24812d5e32b8b56951305dc5444a6b824629aa76bc7b920f527ee3d689fa8e5f197c76b44738e5e11ca869c01f0b1d433e2e081e0897f02dc25f4a7d8f5650ea2b7c38914f9117e2b7845e9277189449d50cd8f564c3a4bbc37f12ed43261bb9196a18b0ddc9e350b583ea5c024b6d5c712d93fbe8f282132b6d2ae600f8083239625ac55c42b782e20ada60ec49318392bd67f78af52fb5026e01c809a9fdf44ec89e84a31fdd42aea4482412b6d28b65168d3b064a367a4f7c08713dd40be198919a983b126460e501ba03640bc1be8383179d4296166903e92af0c4cae389569ca33944100830e961f122c5879138a13715f400d9214a05f33fc1c48bfaa037309c6dc837b1a6140560da90139b420e245fa5011a4ea147a4bed5c712f90ade00f82b706c1402607481da855f0abc1ae4bd797fe0c945eb5005820e0542800d001200a33fc1b78d5ea00b50cc1bd8ceea0032feca198bea9ffb0ab41ad43a983d61ea41d44ffba92a418a7fccdef1ade0dac6cd48f38f52547c4794ff58f4619c436e4fedac26289a15bc241056e0d7a0dcc1b919cd3f8e18897e09fbb022c1294fdb8d4e5ed2586d2a9161a4afc52a4fd58f3e28fa27ec7a709fa157a7e9c95d024a13c41fe815496172c2c0f04f5b98823d6c6194fb798a252e2797cf2f2b7231aa45bc377116d385e4c28e170eaa07827d8c32b1eda31a27c5c2c3068537460b78dd09f0714cc64b4f7f8f5a19dcae289fa9efb28049c34f6d864e0cb45134f6baada3d3a7adc383173d3d2e39581e09e8760bc7af4dd183b224fc0b68dd09e5f0df41bd8bb49e4b3d5c110900e9e2b411c787d067044e3d5a641d047201e088c8334c7f9e1e320c64784dd18fd320e78a84db19053c3e63d8f0f18ed23660878107005920b641688d89e43515423c8de69e2f08643c3d4730f0d3c562708f0f89be31ca643c529190d3c1e63b942f18f93c1685282251ed93bfe4ca85189df73e8412b902c9df359c4b5a4ef583aa02444ab4ee99cb22f1c1c08bd49dcf0dcc5e34ee1acfe5a54b3b82572d213b6e23c83c69daf0d5c07482c09dab0d9c1bf8bc49da70d840b88aad06b93b3e1ce8957005a076c07483169d9b418c7cf825720553b2e2d08ec29d9350d4ac68de89d8b0a9c63a4ec394021a5a75fc5330ea528a6514972f0b1d3ad601c8f86960b2c146cf4eb38736076a738d1911ce1308601f896887df148c610406180c204941f74ead9ea209647ab4ea9a0263d6a751d6c11f4a095c8184e9d8ae615fc34b4e9785d65202748d02304b2411a746d00904b2403a744c955005a03740a842a587760a92743c5f703c13a06a5a85069cf7080c09980dd0082076c032808b005939e6113909f1f46096c8174e77a126089c7af4e71944e0cb4be24e6fa0ae3e5412d90229ccf59fcb53825d1251398e1ac893e9cbf01944c74e5b9402196c17a4e5986f20e141c38c009ca31af41894e4d8d7a4d6a725c1dd039e29d420681509c83471c0a74ab9957200ec0a9421f83f20e648fe9249043d38fe045825088e3550423894508e6b1cd439889ce9c7b16747044e3992b24842716c7ab0dc5389e3d687a31c2138962cd964b21453876500869c983b2bd4802421f8b72087a258c4b10a66149460e4e198f261e143844e17930a1c12705c5332c5938262f4861c9bf703945564de78e6e55ba6e8c5e90e7129263dd8a489af7003c1f74d4581322f4269bc023017d346e500869d0ae61b12689ca5f042d343e35e81e0859f416481982cf1f7d33ce2778eda805300e40144c9f8f6e27f2645c12100c931d6198935a97a71e1c10e4b91a3ee04a25bfc4a1094a4272587c4a114a92c3652a84a525512c2e9d086bf0b1d2ad655a8db68edb3f243b69096961316141284b078a5236b2501ca030a4614945c34b05982637b4ac68df4960707e44b44b019f661b647db4aff8f3e49ba57ecafd0942128c8784afda1de12948824afb893e3f7257ccded1bea14cc6094af7985a14bc6124af58936127424b91408d7b1b0435e858e95e71ccc578c9950a3917d62fa81e095df1bac37a81e0948707d45214aeda0de2bae7e484a121212b9e32d86a0829b073c0ee8a6d02992b9604380be95c72ff41b98d6095bf2b7c57191270daa4482571c6d30db2448a383c9850e0d2b8609a813f03b52b7e87490e50da2438207acad90f1603d256ec08101592b6ea39865b061a17a42c74ad98d222b563db876095a308744c7895703b506963c587810e0d067e0d2819f03b52b36156802c959307d444a42b7856e163a563c75914012b160a38137142d2b0e0a3813703b52b0616a906a957f263c0ed44c381c200b2260c8bd1172227c45584c109861dcc0de8502957b075c0ee80ee8ebf1edc4af875e95771ccc2114ab9803e02b455bc95523d92ad618f8d3c9563265428d4aaf8e66145a3efc0350fe21f7caa8495392a61342046c8a909c50226046808912c12ab632d82bc955732d46c796af1a79108e2fa84228a2b145449f4aa986b20942553c079031200d404e94e901f92a96399851c953b0d641294a998e5605ea54ac4af01a61914a4d84bc9523265421080909513108428c4a83a05a3e8412d909a9503)))) (q (q (ReplayFast.packedGroup 6 0x26da5ebcbd7065a0c845ef4ab596ea14cc58c49e183e22782236d34308da163a191cab5144e33fc1918cdea6ef1eb436d537592be1d829b9c00f03b6021c0164ab5956a0c6c1948d52a6df255403253678d7a466a9b1c10d136d4d66052809f26ab255493d4a53810e294a9a8c14d050d4cee00a9560985f1f545138325185d4cc6195831d1a994cae05380a112a94a1609a9103942e4f0a50dc0e114353f7e5fa8d990a5a36827ecc1ad087e06a248cd57d22121d1c88147a98f52246239cc3550e713ab67568f6495fb585cb1e8b1895f72bf47ec8afb1fbd3a1ea3e8e8723c53bd60ee8ef4a3b324b40ed510785ae476287dc78b0b8943b61c5837517dd381e2968e06a14f00cc7aa4e919d22415a566d285159a0d72110c9070442032a7b7cf6f214e08948834b89a1f643b25beca1108e91e3e5be878f171213745ca4e99a25a58342708ff097170bbc74c82f68f1f138426d8b8a8aa3289c3c78550a3b31d148ec4ff1ac923fc2976c01d25d9432633790c88e7317dc39c44cd899a2bfa990cb0d05794c3e0928b0b0c7e1e4cbb896c4a60b01044b452a1a5424142981cd1b03c14bee0fc897aa5d31694a4552b9824a4facb97821ca24f007c4bc500d84064b8c4f689d69f635eb414a4795840600fc041947d12aa1e527d4c1cf25f53a361f58064804f009c14a4e779eda3ec46194ab987ee0192013c1f923fa055409080271cee5c7c3364027af5a48840138c7e8fab0cac18e8c4c804f1f540fc91fd02aa04847a792f723ea10e421d80268fab100455c828b03f2054c0aa812123fa5c7c7d481dd25d21f5474696ac957307e40aa812123fa5c7c0a989ad023e488455c82bd07ee4e1c93a90fb201a4ae481945518aa2289a7d4d7890b3a0ed430e4ab985163ea40fc8155024247f4b8f96ad1d22054c0fc81550242043c55c8686a13718a483d4fa9a55a16d42ce95bf2f1249f4bce8295051e1ee41da8959039a073c8c2872d062a0a1c1288023224d3cfe4ac858e8cdb19b48284e779cee414273cce79212939be79f822704423ea2126c27925ee0a34066824d2136092a56dc21315b5009e0138e6ea5ef09e4aa752f583c216ec36252ed803605ec52f4e8d9d1a088475652e9ad5a3c9412e8f3d04423e3a973c5950b32441a972c59f0bb54b8e2f985f707b9296e52d94888d0f1a1c82b52dd961a0b02046c8670da20232343d78b208d1a0634385670d014b3ea1b92192511066630387a503314b36c108294a5974a2405b933aa58f020c95fc27d2bd539e6815825920c5009e73c802693af1bc437389d6a573412c503904e899f475c8cc84cf09a21704ab849d78a8e28044eb52a9af02085cab68219025a5cba336c66d1ebd4a8683182d3212d4a7e58682bea5275e6414a5287a8aa47dcbb44d8786de0e246c352819f1e061c7dc527f86ba0d7c1228a7aa4bf57f48ff85d51fe149766078d9b06d235ba920d65f075a580c70743ef838a14bc1f7523599de0dac69852338e6a0d727f8cff11ac60ddc6df5013836a404c67c4467a25a119a8d4c69122762b628bac37d1bdd277e8ba89df092e505a4efd1752e8a277a60ec6f5140246a257acc1d15e9485e249849520ed48464ad8b86a3db06c4896511b8b0a446a896d1ed225a52ac6d052099b7a14946d752079abe0dc46dc51c7a12a471c7cf51ffabfa1754b2443118622099c6ad51eda91a44b28f5d6832cf9120e241849d1f8d47862e2899aa3bf186c14a51d58f1a0a1a8e8cb050baa5fc28e7c4ed27d5204e69e8dad1b4a204c6af51c9a10e3f242489096a38f097483151c58e0a28444e74f9198c2246c63b4ea39f223a8a2e7c57d2506173a8e0c3832c1546be3138625177146a639c8aee875333e46758d1d1a2e2f2c13387190a660ea28d0d077059a40da70bc6111c2d467e83b906f221b120c8364963961a258a4d4d801135142f67e08fe18936416a7d7c5d524ed3e267f08faf03163e227f8d64917fd3f860c681871fe13eae3c2828688cf3e5c81a8fc120b6119c83247dfa21a3f8488990bd1f56230c0c487df10294676bb48544a32f37842928dd89e5f07547975191932a147a804c57325c52c3e01c92e8961b03948044ae3aca22b8cb4c4a55961a29542518b0ea30b16842f487550c39119e0c484669fab1d5c39584230889145628a8fd4a2f7581432b8eb381d2039475982ba841f16bc107515f8926126c7e5510b9a0e256c5a350038426266a7f9cff32006442a7a5c7b91e9517d6ae98a008be317c42fa5157a4221ee43aa8958a2a701e43e151519a2e3464b8b8cf897a727f45e9514f87160dfc6824a298bee17cc577463f8c7e28a2801cff3200612848b7514d8f6e1c1a8a5c7b70ec5343e1ce8d0e9c2f185c70b51499f66061c7ff51478d824d1a75ac0371d6945160b68fdca2771e2c3c08704a273175463d49ad8afe26b289bc49f212d2dfe57a972116fe3f4270bc7b71c2d44b65f38c1506d62fd2893d2cf05dd446e2bb861ca21f5504859899aa217450c251913e8ea314d43a850e183d2293a86cc5d517dd435e81b8fc30596416a86ac8c3235e5242618cb9f18820ddc6184f2f839a06a210fd349043d27e61ce89f894af1abc52b404d8c2a01324e1c37f13853b5629a95a4902f0dc440b49f3871227ca223c48f088d264600f8990930307d44c04dfb9bf6) (q (ReplayFast.packedGroup 6 0x447c892849922252c161328269160a05140d88a551fe6228c4d48fe9277f4efc298852f0c362f529dfcbcf0a6a186c6984fe984ca2c140a28a551fe6228c32e89a904d206c426c810306323fa49df80d7178e339c1bb861b1a0919761ae835b0cba55da9dfd3bf20353fce1988ff305e93fa6bdb8fe8a77f05149df8701229613c43c687910e562df29dfd3bf14de0bd41a153bf8662228c95a900120c94dee2ea8638a41b1754906531982de1462583cb071b714846b0694f3038a45a66138529183544f6508899a960b186c5824ec98baa557253ec5d514f92c167648b05020609a40a296ed05ea09a405d814500861ef4203913d05254546a549168a27b18640a28331003e09941cf9151050209fc72d8a39227a266a8a8c01f2cfe44b4531c2af055a298a764c33f1609388676494f6960b040c05d826504d2388430d8b04a21f366c1bd8c0e960b05140d884d906322c148878cf91a2e3474a008bcaa21f05140d889a91c9e101c88749cb9b36272c6f74e2189b2040c05d826504d20c64380870302920ce40a281b122a226a4710876323c31e343c8872d148d38864d4910f1c4245a4140827f161a2ab2887d67f20320c46188901b036a53cc7058da082070cec08150ff8f161e4c5854ff385ca29bc52a4edb835e05ac4b54dd18d420af408f814e91474784b0f45b58362499470d41df99ba345c64c8d19168e08243d88e9282070a241d883af073202ec132826904aa186c19a97ad03be289ca0481031ba216d44d692ad258a2dfc2a89275263116d64518f4282070cd4bd68a27281213640a281b114aa47dc87f81030baa101c7f941039a5a2f445118d3519e2287c08141dfaf5a0cd430c861b05120ec41d7839901760994134937b0b6a374488789ad255a56fc96281df1db61f7c43492750419443e45193be9ba3086468982170b7a17042bf92511ba248b2451d217203116d6134826501760ebc1d882890c360cd4bd6937b0c32228c4d692ad2b7e16d496281df0fbe21a42c0921127b62be41c497a283bf55940ef814e914709a413280bb07320ebc1d882890c360cd4bd6937b277e228cab6840e9147186cb3f88a3036204140d7918b021605ac30d801f221e47542c048a3a0324f6c57c818d11454efe3ef91691e854dee26c8145036226a45378a5527b647441c48de0a63344c4c0b52119ba206ba8f0d4f32461476632d899aa3ab4064b3f8747217d47466f78b87199a37d46f985d52f2521a64349064a2d30864689913d8e5e1e1a89bd4f327f1442e07596b2a1ff0d741ad81450e6255dc52a50bf9ece4284112901ea14b127c243908ea0573d9c1668f52a05324b48ea4fa1a63218e27c3ccf91796347468a81eb036a4dea767d61f29d648c2757cfcd05ae42824b1d08720564204151903c91473e9c3688fa2879b00dc0c6902882033ad41e6886b0fe604047c38f9d1d5e3e82080c3cd10d61f84451818702020034bbc48a39f76228c7e5456d9d9e435c1e6886b0fc215b47cb8de1214915b676790d7079a21ac3f0856d0596258c0c5903ea14b520c04e8079217d40a6a41809d00f240a22b6cfc50ada3e1a767ceb521ad258e16590d71f26258c810456d8ada3f2a759cc2706e22faa579d1f71351258e9df948290d3429484e47dfa0c6192e84b82cd20790ea63c587930f2e2c2a15aceb3057902ee1d4833104d20c6420483f908164fac3258293028201c419c814700de264430d843d08521a6c05d855116fe21a205dc61b0d3609a44c893eb04ca17f418c89a91db6393c3ef8581056a02ec0488175225a41ac338893b95f2367c6f68df11276372215ac01f0c32184c35e802d1d9e0ad414191e08fbf1a6c9e38b0523a23054aef91688c970cd41d4c26504d20c64204840b226e0a4c0a0813700e2051c037899123be186421e842907520b0c19f864b05ce1a5ca45924f15e6119a325c2c313220e7c136801f04aa0bd45bf88690c963a6456682ad0e5e4762325c7df210637843258fc090d3474484943a987f244dc038814700de050418c834312ba09a44c8840b0812019c00f82650bfa477c30c843d0852184c4c2886912c65fd4a60924f07522bce4ef97ec92c71c145bf87a1221633e2434c61923be09a44c8829300ce007c13285fd12c6198cbfa979b29822bcc92786571ff6277c43493c31bdd21a649990ff10d22fd458d895b180543fe6d092111b95258e1348991073e019c89d89a91db643fc941827f0afe258a87fc01f0c32184c4c287050f4212ac89d91df04ca09a414380af03ae0d841888de117ea43fc58d513782824f82898d137227a122489853e186764f82537ca6f29114f8614483b1075e0e641fc840904d20d0409b807100de26449f04edb9db626a29f0c01f04d2186c30c843d0c261a6c31f93e1144e1544bd494099932346466e881d168d4f864d48edb27b64f1c2c0838920d641943388af8a7b7304c6088bd91776207458d53cf8b76163a6f0d0651f8206247cb45819bc216046f753c7a0c63e7c0c69090a78735246ed8d6f2882378a9d9cf3d044e3e8a9d8cb6306d22c829d0c21127414ebe1538ec50f160d729d0c123130249ea54cc2190f0e1cb454c53938ae615f42bf8e1b1c992a66a398219042e344c3c3801b003a2a629c4c22721314e06607809917012aa60458aa8a6b31ccc28f5343a6b2) (ReplayFast.packedGroup 6 0xdc45f74eb39d660dbcb194e079c0e384a5c7c1ed0ac12be65cb8529171d2bde57c8af70a6214d47094edb803e3b6c85a5131a082419c16690a0a25f1eb436f4d37a45a25a469b8112a22b06bc9328fdca22300cc01c8f4694fb29f42b0409f813e0294016510f813e02940fa896b13b117d62fa869ca1ff33e46ad836f17e9434693a94fb0afe2a92860c4f3068542960eb81cf03512c1e0e283ef160e2c74b7b8c2286af0c141838357127e076a80ac18d0e8e3e9a7f4c6250c4e5b348d7838319813f8e1ec928897c742fc166902b201608948204267a0ce418c368906a837306e45f182671fc506e613381b917c52276299852d1c0a36b46e7889d171d385610b926b25a504060808f8899db389c3d387b11c2918c631881e0960b07c49b640218f0a00824b1cb0d146d0bc63c182f08b13277c8f6446792c6418a05dc5890685018e7f4806308ce1bec37586f50df2168405d82650c365e6cbfa94c1087a10a49278ced003e2abc2079783160933b61cc82890be92c1618c9255160a33b41ae967e99db4a2c80c4b059e8633b45828d1699db59fc52084db19f633b41b58d229fd30cfc2334fdfac0235543578e0088cf018c2338fa18c361a6a233c33b00c60bac16185a12a660994134861b29161a5c21e924f03624acc2334f81890212648474f7ba10e123484b447388e60ae27bad5430b36506a79dd041201608947a94e99834606740ed4e81ab2a228c8eb46318f0e18c2031c43d00c535d65b48b1b06d22d7a1d3c36b074d353e6c08db706d23092582c9cb222523ce5018b4a8cf7197ca0f435783b60d5c94f464b98222fd458d889d180518de395980a8c2336846f98dcb113a2e1a188c2692dd9086e10d90a506211556b3f8f3b20310c5e530829285bb458416e42a3a1a2430489982a3225d09de325827686235c9483b42dda26a12248a1421ba13a5c8c8384103a2de44fc246915a81af3e047ba84891ef5018e05d826504d2040c58280d70c6e184403188a3043606c48c5917f01e2038430d82dd0622272c2da8a3d27da0d7419c8303135a59fa188d1db294d0b7614b83191b3637ac68b8def2282541c42b883310760b746f697d91bb64f5c740421b84ca18dc03188a3052e184406b8b05020617f418c8e210c360c4410d88c1062e44dc7ef91972402215c41d93d71a8e14946a7431786722874831421b86223a62031c6110c6e035c58281030176007c13282690bfa0c6410d81b122fe1b3c0fa8105021606bc0b7861b11e6272c3ef835d0aaa018c19c83170a4a379433d8d9880c70d0c3de80630b02465c292952e939734742928d1491e70c646cd8deb1a2e29046f78d6f1bc6541c38c88531396210c6f693f11d0119eeb4f87750c42188c479867b0cd63d5c82d903511ca0ee40ff92e086bb5bc46d083651ae9086e308863701ae2c14081801f04ca17f418c8e210fbe26a4099861b0622184ca398e990aaa086c19c8fa106ba1cc44e7913a9f430c5c2998bf518222f9c5ec92012d3e1c6414c87792c850c5e6d08df31aea353c900969f05321de43ba96428437184c30c801f06861ef450e86bd062e475c9f585c304353a6618c8d9b1bd637bc60795070a5a214c6f1884329e635bc38c941d13960a646f68e8186723522710cd17179614cc30d8d1c8c2318dc06b8b050206099430888a30c97083489846118c220994134864b277e1b3c0fa81af02de186c5208dd98a4614bc695464ba42e192a605c287052529067f4863fa40e0df41b28d828c6f035c58281030176007c13282690bfa0c64198833f2dda302c31f82e514de074430d8af90c32184c31b93c3143a290231fcc0b04d25bb419f833101ae2c1408180bb003e09942fe831905ea04cc30d87bd15f2186430986371482287431f912d073619749e14a1d8b0214cc50e463fa8e6007c87f84d50c7e4adcb3f46379b3637ac7f986370c4a37126b5cfa12cbd302e13496ed067e0cc406b8b050206099418c86110c364844298852f07de300457b8be129e647fc90084e11d012906831912d29e638847ef439da5a647d210dc21b2279018e1ce91d70d864facaca8063043600b44c78a41012118463088493092a4452308d123093e444206bcb05020602ec132826906323a6406b911310d2184483290150362462c8bf85b5147a4fb419c8303135a4062308c319222621a445188c11ad6393c80c89ad0b6a419460586108b6b07d42da4d6b86721edc8f0914a9817424450e837b22e92306be691d7068518466cd910f06ca2d3c6b740d79d322c1408180bb04ca09a418c8331067e5bb4832923505ca29bc0e892510c2244b47f9836101ae1e2c92a8581143a0e0c8ba461184d25bb400f82650c2e184493391cd24ee4974b0180d709be4f0c6ec8c0b1b2e35ac46097c8a7870494269878321fd48d65828e9920ca09a4b76833f0206099418c861b225a3fcc32e835d0f164954848891b22eb367c8aec4df1b2d45068ba8d9aa22733e448d8d169fe7366c60783831bdd035e7d980d71ffe061c5fa4e99960a007c13482771d3206c407181f5021606bc0b5816f251a11dc2c285770cb211c27f4d23519fd3a661328b0504ee19747f481030c363a644518be304ce21a40dc4e998cba0cfc74c90908c7f4664a3984d50f0618fa32ed4f32c3e197213bd81704ee4504240915c9fd3))) (q (ReplayFast.packedGroup 6 0x6e4809865d08720f1a451c20d04d2018c13282930c32184c00f88a30b8e4ab493e89ad0b664b149b3828724ea249c7388fa92da210145c448a3841a09a4031826505260e7c30c8613003e10f46ec922d13ae228c07093c3022600f41eb8fa9081e57e4bc1828693af0b247268a271b0e39c4880420d852608344eb84f302a601bc038861b04ca5304bfa979b0cae4b2410e8abd08165f9a55ec287157a29824ebc01f04d213cc132861b0c320a4c106843d1bb25fd41cf94c12f3648b432b924f259206e410e8e0913ae187c83285fd003e10a45578b070c2138260dc8c82841b13cc385820d1c0f102c0a9420d803e09a427982650c36284c21e8dd90bfa381c95082c905a6228c0708113007a0f5c924820d0a36404c3084e07803e09a4279861b0c321c2c21e8dd91b0e100400f84f30e1617f41fb84290816257492490d10a3209dc7c34dd983ea042c8c5940900de0552169d05320ca0b4c84e4dc389c2137460b44318c3609a4924936308624d642a24529a87e376469885291a49078e2f485a12f36078a6b2c98f01dd2bd626c8af49307007c4c149df89b2277a628cd6518a10a1602d82849a370e647a544c3840a130a654c7b126fd2df60a08e7a95a308045684b038e66404256dc7831a3511c62bb847094b307a498043e387760f8a25fc625097d266601f8a588cf319e44cc4a5587765fda2f6c5a10bd9266e7f79574913b13847bf472f87322c0a1e6c44100c710e403143599dda0fbc8b4406389de13642fe83cd0732018c3978319028a0cec19a83b106b2185421e941b03620bc476b8f4b16fa291c52a89a914fa289a1acc4ef079a0e640fc8063051e1cbc0a2833b02960cd4b6f911b2f3a10f41d886c51c12010c09c831909b217f400f83f50852227413d827904fa28e403281e1132a0d64922489d83620a3c4cd887515ee22744d48ee114fa09fc57f91ea913b228c4f2889c933706c4147940113363834773499b9352228c990821b04fe475463e472f887a007c1e68063051e5b54bce872f03f2484c3c0911b09de1024214958508ea266c44e89cb84f23d3a4cdc21b1e0e3d8244ec8750436280a397d6d503f213bc21e8429036245fc34c939b2872381c086810b020a2274a0c821b186e345c4e5887480c70f340fc84ef0c360994031828924261e04397961b05ee0bbc0a18479087a136420384290a2e3c547b0821b1dda40548e8472f8e5e10f40fc806324261e0430d84d90bfa102420384291b860b24451851704363c548e88b0507120cac77690528e5f10f40fc806324261e8430d839909de13642fe801f11d245fc34c939b0216050c51984071cbe081c3978f61043650fa397c21b1e2a47441b88ca916be3a4c6b843cd803e477c14a82930f7a184c30c826500c60e7c21e83cd13360bdc177814314da2b8456d92170e5e3d3c1cf82810f0e47624cdc29500c6477c3de82930c32184c00f8409080e420c7a7839f0502196c4cd5083859239346c38e7120a5266e00f899b0426249c6e1cd871ec10f3612a88e92c36042c0828143080e420c8bf801f0852227473883cd1e29280e5018eed286a02646e18de92816378aa07c6210c46201a5bfd1ed20c62dfca07543f9396345aa1dc0991f2d50e69cd81af02d60feaa19d09720c642443a391d0a85f11e4bc08a6e95b72b6c35e542591da1a028bac7df2841381e8ba857724e9307e7038c25185a149460f54219d9a119a493d36f2aca0b2235ec2ab0d7a0c544b389269df714cc63b48759df641921e6d0531f2a412401b88750799506e01095cc960b37b45c28df1160a372272fc43d1cbd505e946911b0f7227daa07cc3717960e2c68e5409931e06ba706cc41173e14cc61d4d6586f20db41c38d649c0f381c29985271c1950065d98c6f191e2cc464993e183d24db256dc28115b519ee070867aa1e345f4878467baaca19ec15c4d7b8152010a0e8c1d11af54f1e5508294a77f2e945d78bb105fe2c42933cd9f272a37b2870cbcb168e34648708d069af7494420794591af534be6978d0694fb345c5e58d1903da1eb453e4ee79876596c61e42bb857a0aec0749266986737ec6738ee718654e2e27792549deb386cab281231479397e1fa917f2316397c0d7489d9dea22749c5802ca71301bc4c85265a4ca4a8c0528ab6a6df4dbc560d38915823f029c4c2d305a23f429b7d04720b20b5c7df52b780e24a2e037802ca4cb4d0c20493b687531e0c1d4523583e22d0a7b5cf6b081d3d867b0938920a5485e7a495bf26a1484611c8e1a9ef307c4ad440d781ae3de215bc2bd056e0aea880d10521fa1b448805207925a0a4a5a9c32d064a2d4a8ffcb0d057147b683195b11f91478641d93d697c72f8cb3f51db8872018a8e6d6472c622d941b48b22a35f120c8cbd08f090a3f4244ec16b0121204e4098d9a8c23192c44e8610a2ab121424e911c9fff3ffc8b2849122a945d6a7d816f21a10a16142821695f33b6c8bf80649407280c57c516181c6254a8add4d50afe5362841d08320ee164c83940eb81d600b28a5cd870aa242428a1c39b057128d651a81a8a2834bb490a513fa0760b34847513d86d2329a4f2c9e50575443624c910c8cbf0ae432f8360a26f021c02e80bea26b137c690498393064292899d36f005938863ba930c9b0f4efc7104af995f22e025f7cd87185a) (q (ReplayFast.packedGroup 6 0x56f463347398cb61ce40f04763ab861d8a770c6f7048d3b6e14683350431397e72f8f7b233d3ae608f90048ee71dcc36e430f861e451c9ad4e939c7e0a1a73dc70b2fde1a7a738d12d26e1399ea76958f044a55ac85f4e5f9f02467a4ecc01f13b12a767a68e2c927f3ae4193831d1a75022e045893f0bee2a7272cc0792e6d39361bd8c369c97060c90a4e25ab3a55546204e0d9c1a14c42978bb482af38940ab4e0d992214d45d74e0b84ba3da2704c25d1ead376621b8766830715cc0c1451f8e6e147a6e6c72b2b09361e298892a8a3f5154213851e9afb2c341a98a369613022c1a98b09253d359632b82ba95eb2c3457a4ce5866a2f168cd8b918f06484a5c4c35323fd1e263c493b896ff478445e46539cb2194a583c29920692c1689a8a268ca7194c7ad4af5a642574c2b64acdafae419a563c1b92cfd1f2e2cd87ca957b1e2c3c09184955b1b64ac84a7d91c6433253dd1211ee20894854465f8cbe3742519c25d1f45278e75192f71ccd1e463c8876093bf47e4183976893af2db45b7852516e924ee70595fa91475a9c4a482592cfd1d8e3b090fb26e91c265d78c9106ee315a383d3eb17211af63ef86a123d91a668d0905a8ca7453c774464b8e2e36b2056c01f005a3594056456da2862ab2048c175048a02421f6c5e9279d04a603180d902510d26845828b86923d720efc07f017d04a609481d180c60a52094c28b00c6007c1cc83b1051e04a40e885a10ada1d5419a833b07da050420791990b76077c2c28ac708824c3c13e8ee118fe3d0a1f6c0630eaa1d742d0828f003e194c0ef8585158e195432b8441261e10a413e83ed036231fc2a889df0c962882329c5a10305192e1c28de087db3feca1041df803e183c2c741d18252018c14783b1075e0e6414583190bfa007c19a833b087a110430a802105e23b5c3b18d1b148e1c9c4af92c503a20504099928d04ee077c93e83f715f20fb43ef878f18fe28841c2943a87db289c2a88a7c83bf4b1400f840f07b246641f68981203224a47a1967f17c6063451381df17922f443d592ce83a306c44d4980b144e154413b8a7c8253018c9d18063087a10a488d979d08825b7c1d7828b066a0cec50c812902821a8420781d10d3250e40828edb282e0fac8ba8ee118fd0746031979d05160ebc19a833b0252050488d86a12dbe286421e8429088207443b79019125259fc5f189e3031a2f520e8d019125259fc5f1818d178a2e7c1ba8bd48253018cbce96df087a11040e881b116fe019c1fc8af50c9626a48fb81290b02288463f83871bc1192e8708a268adb0e648ab979c85170c6403185fd09b2101c204828b051e0a541e685a1085210f40a2833b0b1654cc34e8ac70caa09f41408441256606c45828a7d1dc215b2318c3b9077644a230cd2491f520242309c5e90c61077e0ef8a268c2315242a6854f1b9916ce03789d88b1313cc34d451b89023f1a218d23519fd10be0f7945301850d461ad94cb14f50b7610c85bd248e433a151c15f06a1078e92894de83bf2d2c26f8b4880c7476c03141858c5e0a1a081d123222e12447f3410185ba040a031c1e300c6186430d81df0586099412a81011d3a1a5ca45922f255a1944ad9925505da0434151828903f2484c10c87a10bfa007c21e842908ce2abc3c78c8307de0d64a1a8185031a07146f2938319890fbe96a90528547077c30c861b03c6040491782ed021a018c34b948b04ca194c74e82c30526186430d85fd003e10e421e8429155e0a8a134c1cf03ba29b40a8410180c6184c00f81df03c627b42eb9259258a5eb4149868b0c360b0c134826504aa17f421c843d08525bb4ac296e505460ba40a9807100de2b341f789df0b12040432543efa0c65fb489642a384aa2414233842f054641940e28358854758341f782a3055f120484441e3855e077c17b810f2c360bbc03186190c26186c13482650bfa007c21c843d085225e40f18399051207e4909942f02aa1e049e1827700de102c28b9433159a28842c0843115be37b46be92f8886340541bb90991ae617546b841e3887a10e4b0d82ef0c32186c13285fd003e0a4c0f18a6f04ee28b4828893b2fa2102c90b42af83be0bdc083810f2c360bbc03186190c26186c13285fd003e5eb43858e1914260a4c2eb89cf14c2078cadb82af25064924218851b087209dc217d12d0c224192031c1df0c32186c279826900c648bc1768143021a04fc34b8265249e3a74956948b003e10f42148aaf085e0e6414491411e9d10be14987bd073e5bd476142abafaa0bda080c1011bc108360eb940283c7186430986bd0556400a0efc1e3041a0a2430c86130c3609a42fe801f0d36018c21792ad043e26b49629367124e077c513855120a2425c192866f19c910be10681e30c361a6c0fc826900c60a241cc82650bfa007c2d9815326de0544038806f03ba048c4aa812512f22a440ef8a33085e47aa2d9c439041a078c30d869b03f209a403182890732007c2d980e31ed601c40378113087a50222d9c61b0d36186430993c3087a37648a5827725420b4c510858115ee0e2456f41e3841a0a241cc86190c26186c00f87bb130a16cc0f187088b67101c106801f0c2618643dd898505120e6430d81e30e0d083630d826904ca0a4c1068fa100c6228c4eb92ad24fa16cc725828693af4dbc51393b715be) (ReplayFast.packedGroup 6 0x1d9a364c6c911f138e619683211aad321e99c966b0a8d27fe3c1878b0f2606ca3c2c26327360a2412942f3852a3c7c3c282f29233246487490e30e86439a14fc9ff190e32420b1c71d053e058a713c53f036114e601b85389c3f16643a4479b8f361e143c98e3c9bf71c1c23c4a4383ea290a6efc01f221d0e061c081f509e64a8c636c0ab18a307d400f94df284e4adc928438181b2307a1b3cc5107020d9a619c1f5003e06b40d89251010205a401d928a86cf3414620836719e90e0639d8fb706ea0e046734c1f983e4a4a234c4692fd9307e00f81f509e64992521c151276e007c9954a358a8606b24ddcb8126e22da237ec9bb0dfa04cc51e810b020a24b4baf46fd82160414279816d073607d437e89bf146a258403f917e946b28d4279810d231219ea51ac1f5073605b42798105021626fc37e8083010e08fc5218026937f007c02a897a8dfb043427997ad0dfa19ec4df81a702160434082816d073607d400f892d048a28d44bd49bf821a19ec08581f5003e26fc4448955047e0a424dfcfa9010e3dea33dc16d0cf60d6a37ec10b020a13cc0b6839b03ea5c448c48a7114be24b4572934924b2507a359d18d0d651bb637e86ed1c7926ee4dd843f137d302e14b92c897a709f4b5c4bb58b361a1232dd281201d0d5e32d8356976708742bf92dc97633a7417747878f161e0c3c38f70975f1e0c183856c81eb018c07a4bad8cca19cc8f840f58d2215ec07a47af8f5e46a25d5d2592fce2f4a5d4c1cf03ba054216ad1dd05aa50944334ba7858648c2075c13f250902b602b82010076050409b8147158a02b407581da973f041499d433386665dfa580c407004d2b5691895949453297cb8f41b383c212e49d581b2943309e41494a03a65a24d21cfc61b01560e7a4cfc9672bfd0e7e7bf9739008202ac2a185a5289a100c1ff83f1073d1e2632b82e91de90e7e1cf826b003e267c00d823b281207dc149439f84d61e2499c8109003e5fbc5148547073e09e4224499f84d6462c8bf8a03133e0a4c17598209407007c13c8a028f231d9c74c91870f21267e9d5839e821302ac084498b84c6302a2d1c783280d15ee00f8ad4822307d40389388821304242cf97388213102c031947304d6262c7bf857b30420a4c13d823b2e7256fc2ed9789003e091c2d181110212462c4cf457ba8e615ecb9c498b8c36262a501c06512d5262ea39801f15aa09ac00f868925c6273a459c75b0eae1a444ac85da8f5f007c4c58ad88b471d6c3ab8a011e7d15ee12382eb03621d6c3ab8e38897f1ebc36e439f84d607d488a42f394c20a3a073ceb507a1024645983d080a7168c0948615051e16842ce870b00a611042bd843d0852039c01383f9052a0244513806f00e207e490982d30f022bc460f40918bfa16842d1859d052a009c2bd85770ae60e7c385806f00e207e41348e891d722bdc048870b05e64fac5cf8d731b9237c45c28c131bea12fc6ef42f394320fba073c0e70aee15ec21e8429024a009c1fc806f00e2274ca68878b15e20a540fc928d02a1039e214843d00a611042d185a10b3a15ec2bb802700de01c4501927508ea11e4073876f05e60b240fc8c3315bd280e01380671c4e09dc77f870b140631b45948c7718fe3cd2501c70b14064404580964f0f1e02645104ba58c4a189c65f4ba39c264f4c6124ba1afa21b6436a90a0973f49bc13b4a79831a0e62029c5a302520a3c14a8441087a009c9cd857b036229e400d805300ae0fec14387851e3d2c460eb816d1d2529e6098898086af0d5c15a451b8aee15cc70f446988d2126c28d4469a0da12147e140038c8a0034001848d08d20f424bad1f728aa4fe22abc3bf0aad25ce4d48550921f0584988439997522ebc58881f1121e136427084db17662eac4ae83d9174e02dc1cc8bb51c1a58643128bb087335f3435b8a7912e61edc4c3937913fa07845cf91f717420e641cd8ba5174637ec14c8eba921f243c5d84971918a2174bca490f975a1cec4878bb3162207c4ac088c510ba22fc471897512e25e549bd85d5174a59a4b848aa10c42188c2cb91f10cce2e7a7d0c5d52e112eb65da890f17662c442ea97090cde2ea2487cb1103e25604462885d117222ac4878ba12f5a2e9419093be921f1ec435c890f2f5a2c445d28fa12ddd243e9648a79193e1cb43958ba917462eb4b0f8523121e5f345d54fa1974a2c445da865311263b145d14a79975e3f9c5d38b11016e07c47d08a7901913f9e5d88fef1fce2ea27f7cbb117661e343c2861f0f2613cc588870d06320d045d28ba903de2ebc48d969f0a424e347064fe79622171c30f8793175e07c4b3484db17560fdcaf24fad8f624c5c8664a799f5a07c47d09269016e1eb430f959b27ee22e4441845107b20124acd88bd113e01e4017879312ea25c4af28bab17521a9c04e8a790fb13eb62708ba89f4302dc30f87930fc61fa444188bf08a2566c1ec84df2bca2eaa56ac98b15a908de2f08236936b26d49774947aca6251a7c6d18f21de43e424090fc9f0f468c06340e7a4de49d40738150849f080c4aa824e8e931d24306424f84a2093c4968a3c9eff150c0d84f7b80a602fa7b8c30b04313dae21c81289eb7498c2224f4b8bee093a783cf071f1a4522783cfe71f5a062488f4eed803e469489d89f115a93ba618182b496130c1458481da9dcf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a441d88fb1116045c36e8ff5264619d4333807909f2179410587cd28be23223edcccb1992175459c81f103f21f6c64c832b2aba330cb338067149e32ea5ddc08901bd1f6e6648aa1199a0a3c8ba85210a6614945dd87db198945d666585d516723c6c65d516982c22962558c02d08de2ac28accd190efe37c28abc60726193ffeaf28c7e8f2f4ce4386471fa67217143cb448989121c7cb4d8fd09a1f343c2b644f7a09a413c27b90529fef057c1a644898e3e3ffc7e884891fed3e8e7d18f94a29f427c111901c9f473e8c1118f8ea2971b140f051499f465a84833407da8e601f2585d47316152b16a398ac4861351cc1844797a8e61e5a561d4731585451ea3992dc976751cc5d949ffa8e627fa4dfd473137d1bb6a3986ec990f51cc6434089a8e60222529d47314a506cea3981b2916751cc4594baba8e62eaa056d473015928a6a398a2886af51cc1ab4613a8e6184a2fad4730be9450ea3993029afb51cc6be4b89a8e62e228a0d47326092bd6a398af4984351cc6104739a8e61ce289ed47323fd0fb6a3983ec9d9751cc76542dda8e60b7289ad47322813a66a398e989a6f51cc69b4963a8e6258a70bd4731c2d286ea398a1a833f51cc0cf4e1da8e638720e6d47303992b6ea398adaa25351cc9875121a8e64bd260ed47318394036a3992ec9e6f51cc8064b0da8e62c3255ed47315792bfea398afe8be351cc2f84ec3a8e647125bed47316f93a26a398ec29cb751cc72d4de9a8e63a22570d47315c12bbea398aee9a2751cc6894ac9a8e62b2252fd47314bd2b46a398ad0809b51cc026400fa8e6003a2ddd4730b7527bea3989ee897351cc25c4a47a8e6291a522d473148917a6a3985e8947f51cc51f4a39a8e628e251bd473146d285ea398a16940351cc5004c05a8e63cda4b4d47312d12256a39889492c351cc4b04959a8e625623a5d4730e951e7ea39879e80ab51cc02a4553a8e6154a2a3d4730a8d0f76a3983dc81bb51cc06e41e1a8e607820edd47303b520a614096868de7100c1ff802686b337946f98d9d279a3042155c2e910510a9e13180830de64f2415341c586b250d40e28c051bd10a9e3798fb1055644843798fb1295a478c74e859f01064ffca9182ed054e448e10e8f4ea2431bcc7d894ad23c6020c053824f055a0bb2379c0830d3651fc8f186fd278a4ffc0a986f3237a0a52326c2970c99447e07882f4a22f14cc0f693fd244a5eba508d4732ba628427add1e31eb5443ea398a5304a5442e04c8bca85770aec95a4baf802646d2584c03d10512796a3989e493bf51cc09d8054921f2c2448794730dfe0b942a98a1b0e5a51cc17280e1175e24c450d89df0e712c26a3982e501c22ebc09e910b1612445c88789ad2f12386c1aa96b903c1445e172813d22162c241d889ad24220a4a584d47316125e2496c510fa8e608e413e8a1aa21726b435051058d1a1a542c74abfa8e607d455f51038246006287ec0b7016a2ee489e96cca1f7126424d8fd0932307d44c850f9905e30a20f2d47303c943c613294fe8b6b16d44144ea58b323a9446150a38b320f3a7bed4731ef91dce21f826a84bb3e9c835825d21450b1616282d11f791d363b9874ca1df2e84bf1905082eb05d40dc865321de28ea0bac1b90f1a194c877836102ea05c40eb81d5003e02a4016829305022ae62058ab8a1df08e412096b8a1d7007c13180a906a14386354912ea1b313d4946407d83ae05bc03e50cf9f9e09647dd4e099c1241d2854c7b9075e09e454c50a1880e3baa27dc4df2d8508de2cc84fa80f709641a3807b046d2f96604836b17c9235646a86809fdf54a4222471f9fde1c7c251848b22b1409e676855e9ffb07aca574fd586760a523e5c7cb2a853bd613682189d3f43645f646858b2e1a1496d9252904f1d142cb85e1297623448dc88270c8e52f2184c3091a2538268db902697a73cf47048f648faf1eac3eb42e185c60b8418c93c08ee71dac3b94ae78afe56cc10e47978b1e257c2f487648a2b0c0c5ab41d983b21452012c0250f2d16363c9858c88e316142384999a8e62662498c93115cd267e1df8e9e921f17cc5e940038b36000a075d47301d5080e101899e8a5714ac4874ce583f23392266c10d1de907360e684cc876f51cc1db4baf8f262eba02dc05b29c918c60b88ffc877b0ef43184f7983e63de257cc1f515f132a60f88ca89da748049204b7d827a2df2531c20514c53876101937287370e6c7694adb8b4a387228ac1cb0a292a463aa8fd48f2f006c548458d8f2e2b6a238c58d08e14266a3991028b07160c9c944cd83ba1332844c01f24fd420e00f9232a01b167c80644ff8e2e149427f506d8a7e1f6a062c0930189313600f81f52811311e62684df188d40568858444a02301048d34fc7ad1e3f1c7e8848b211d3f1e24484a31f8d3c967929046961718544af8b0a9df71bec4d44e0d8732383477d8c7ca00b138460a4a5d8afe2972801c26325b13fbe38f8ffe9fcf4964bf385fa9f6f289c1928cde90ef0f3c43587f310ee003407d46ed8dda5e727b8c2791477018c13549e59476154c013442d8a8a10b4239d1f713ca4d7423947c380921f0ca3d41cf83ae073c0d54f3f83620e62258c4b12a893aee11396dc9d3f07fc74f4e939d2643c48824e939d2643e424690ee9d2745f424490ea90f321e4bc34e3d834e) (ReplayFast.packedGroup 6 0x123c1f4845d11221f1420643e98c22332c3e088612a920fa2333c2e92bad0fa60c983e9087e02347988ec10b3e1bdca0943e987d2064a308c611032610fc71846118326050c1f4c43f1cc90c8e1f488610f82223c66594932e7e0c8a1f4c54b0a9a0fa42328463000a159e2b383d087d322443e28ccb07d2524c191c323081b524c1f6840d028639a21f6c4070c9d0fa644887c5199602441918409080e38d21d4c44103250c8e717840b1e4d07060058567144a0f820ddc49b092639920c9c1c1087a109c0dd877d1c6e153c2a48ccd1b8a0c8c0c9818709363b620c9c1930efa38dc72e8e6b0b325d4a191c4ef0c21070671b877d0376064c1e4854f0a92301cbac8e53030e063473241bb8a9615242a78dcf1c4e064e1d4808d0cce390c19180f10efa0f242a785491b8a375c0c9876f088a359c2fe97f50376043460341bb83761dc43a841938a92153c6e28e43011a1ddc0e081bb0ee214fc60381930ade0fa468543a9811a199c32a92751c860c8c3be83c90e56250c29e81d5088a16843ac860f003e0ea42c783ed09de5cba333c0f10646390c333877d079202343bd94e70a2e11143c0878d2f9a3b2a3bdce4306464d7429f8ccd0327390c29e852101e2023433187770a9e07040dd87710a921dec0c987fb122e1d3c6eb477b8a9e15246b38e430a9214f42a783771bad199e9ae808d0cc61ddc0e081bb0ee215342a48ddb1aee1dec771853f0ccd1dee9ae85490a9a35dc04686630eee07040dd877129ce4c646ff866796ee305a1f4c2e92ed10c8e4ef85490a9e29a46a1854b1b9e109c214841f08422acc6e28611011a1dec3bb81c103761dc41f583e911b225ac6858c070ade375c333872b247e26746b38d8f20020c8c14c96431da5277e2a4854f0a96373c20f8421156618443be83c9011a13bca6880e30a264f9c1d4859f13be103a534c61114d247946ea814527d537562a785490a96373c3088a692b2a37542e1851323ca04f402d88949bab50b41fa91d696ef0ddcacf4a69884e38dc3be8037011a463496b85b505d2391c32b927528e213bc6fd842907920fdcb4483cf10ce22a409790b3040a1ddc2a781c103761dc42a497591a16107c6e98b7714d226746eb856f02163332534c5490a9e342c3be808d0cc61dec0e081bb0a9a1a6c6ea979f1b1e0ca449a810b10b652cc66687fb14d20dec9214e47a8aa390a2dac2e90cae16d2721c54f0a9615246e747898f120aaa71dd5cd09724e8a714d1d3291d33362a78549180d1df671b877d116b0fc4742477d8efa3a2a458cccb081638a23bece85084a1004201864f10e221f4ba08e8e8c9f524c6658e348b37158cbb688a488bb193c06d845c8a6f16541e844a3aa1e0f42048cccd25d502360468e370876024474241c7ae863b92048c0911dee3ac424f8ea081233bdc3be84a30066390c0e3842b01223ccc7808f0c81233ac42cd83d110ce22d40e3854b0a92024429b87471dbd1df677b808d038e3ac471d8ef311623bba251cef7011a071c758877d1c763bcc77784a3116322c42158ee489471df47148ef71dde3ac424a84a31dd6050c72b477d9dee3ac4723849f0efa45e48ba4e479dee3a840e38eab1d62166cba388b510ce0f2a048c59b0121390e758859b011a071c7238e4301230244ba34f038a9e15342a484e5114a22a43e0886722a93c06a9b97429def10fc0468e369dc7152c2a685491bfe14f46fb487f8a9e1534abc44e38a9a1524272408d811a138c1ff8e8489c7071c755808d0a9e1534271887f1d0a10042018f011c6a01241f0887110fa536c2128f1090ff0fc41fb8ef089c70234758854f0a9a152474d86d109c60fc4bac84951dde109c77294db1e0621fa271ceb1011a3a6c368854f0a9a15247948ee31e72138c452886d29b6109477b4f399d62125421b8efc9e533a6c368854d0a92524c4398f03915213a2046cf29011a3ac42cd9753006e071c79c8f131e063fd424f84271e653ce62cd9753006e428c43088670f8222d4a498ef7084e5d3477e4f29811a00dc0e38f29080e10247808f391c6a428c8f98cca9e533ac42cd97531e525d62046ceb10b365d4c01b81c707ee0fd48c29543011a219c79c8f11116a5d1c2138f30a30b3ac4794c49922ea109c784408d9d62166cba98037038e550c04688671e523c2445a9747084e3c8a0e3ceb108723a142cd85fd0a9e1524214843d038e5d4c786849f1b8945f60a18e28a2f3050c718517589325d528aace7307c102362a6854901193fd6aa18ccda3e6524a046c08d2a8514e60c685388efb127c2528e64838f1df42a781bb038e1dc42a48b77253a374a665c54f0a9a5cea664c883115611443ba8502853b0a7438993de998f01c4037896b156d33162cf86f70bb5040e7e091550205330e1ae8cf919d60dac68e45b3a64a3b42008c011003616ca65dc9352bb24a22651c1ef2dd1279e00f892d0476279a64cc33f183d0b3e99882ce9673537c0b58c5093d7007c0858131157d279e4aa81da93a70434090ced1024249440fa8ddf0351232609289d3243d19d6bde86748fb710ec2074675822e0a4a333c72d22f21d9227cd5b3275e19e4762420b8baa1f5c3bc8e2c822f332466589e713d62ce466387db06320cd419d8ca3193232ec35483950baa07c42a487ab0c4a252c8668a4f1e3646fc01788e111ce)) (q (ReplayFast.packedGroup 6 0x1684bd683cc87df14a41f7448384ca0a542f780532daa1872191c78106bd0b3eb6a82948033006402b864f260e4a0c1678aa105ee3a743dd8baa859f07e400c815103ba193c85892830afe2bfc2e0857303aa4c1c15a8e7b03060a2413c83230aa2194424182ce864715cc2bf8e7b03061db451383b506b62b7cb6f8e791861006602b832300321ba4333401980ae050c0a0813103f2007c00c8cc7034e1a72191c057007a050c0a0813103f2007c2618323198e263c03f81ae8987050409880570986134c187821689a7015c01e8143028207e400f84d304fe37a2269c03d0046044c0a084c3154207e4bd692130f064d6c5d892828987015c01e8143028204c40fc801f01c2130c584808914a6285c5508ae72f5a484c3c1878115e211ec0e284d310ea28ec63f90908dd3015c01e8141026207e402d827f0b82085c1d4807f0d3b294c51d828e8ccf00f400f872f12c22a844ca85448ca31364327946b250615fc13f81f92162194419d8ee912e519460fc8aff09b2193c17b8551056a465c167464f83f2048c79545b18b625ac2308c0410cae0aac17485432f71182eaf389dc878f2bfc1e345a9991a595c633459b9f0e566a2b4c74511aa5cc20d0c1a11331159e0e28f608acb07141f745639f92153e25290968a9b0294021454b923231022a4c8970c15138e50687d9291d133620f8aae899309543438e910947020c9ff44658d1e1a244b38c9e87bf08bc2fe8a82873f3934630430589924482125c27b0495080e32b82030d2a0c1415f816925ae07d451a4305969e195c1cf83053042133413d8292860b0e7c8c68b4f027a0c14444827b18ba0a4a1cfc16d169e080c34a857503ea537c8018a7122f50c4618685c1043a007451b42038a8602f4101941303610bce8d19446840702f432b869d0cae0b9c23241b388821d543ac81b303c2186c147828103ea1d742f49423087206c4082810b02520bca0d9c75d03660c449e341b38ca2168434e80bd8f6e1a4405e875504060f7c00f868f03662bbc70b92cc840702f4344868f002e186c147401784da005c4b341a384fa577205ec6fd0f6e1a2434786910946608427180bd03621d5c00f94df276e05ac0d9820304d60a5205ec4e30946007c344868f0f6e0e7c0d1810b017a1d5c0f08967051d02f60fa9821003e1edc3b28c87189a06bc3948e3f017a0a320d1c39f0946007c347878b0f261ba44c2933903460674082810b137e5fa42438e98873f138c251801f0d1e09ac0fa810502160e7c37489852672090c0ce89be873f128c0fa84e304d604241cf87b7241e1a2434786911cf604d4529820303c21d5c394939689cb02ac7d844e3894602ac96644a39f6202acbaf8fb1073e07d437587b7241e007c344868f12ce07843ab8729035e05ac9cb4487826604c409a802688cb04340fa9339251e0f149ec9291142e451c01d896d00ae0c5214ed3a51d0d0006000829c88c70004955445d800246fa20cc00128c9105e0008c3e881b000446641c9800207221f6c0010fa10fa600087fe87cf000446743e18002232a127c1f514a6093a1efc3dd1ef90ea626189568647042c55f41c7a60e39020e0cfb11ced06ee0918abe8327175444e4091800204741ca88bd1172227c3e895a10a750236099813d133101761ab89a8800b167c500858e80030004745800507ea3a6a004c1f928b1001600288b500023a2a002c0050012064c0469471007e01743c48091039606840fc9769032615240dd842b2636583473f41bb887e064a02ec193003e038c01f800100fe00b4bac805d092610fc77e40918326023432a9275003e51c401f84d9000202440ea899513320bac90f80591d1502460468655112a49d2004c1932eb210fc0dd4005800a15342a48ea71d2a12040048e23006613942a5854d114a22a444788670ace118a004c00107fa3a2a002c001000a0fe474540059c4616542a685490066128c0c98481092610fc78c40018002070400283d9011a153c2a68091038e3c74734865524ea4fac004887f07c20f7c75b80450b5208720e3d4930013071c0e08193075210fc21580088123071c00081c103260c8c793809109421032191c1c70a9e15342a4849b09ca166c78141c7800211947788323292500062328001038e21ec3e283e68003064c215843f0752070400080098f8221841f480091e110fa6438887d0a9e152cba78565082d00267898f0d0b32124c1e54001832610ac2a7854b0a9a332c1f083df001200042b183cf10c221b420c840b1c550c8e438887d038f064c220842b038e3bca0e0c1c110e221f41d48eab2e863a3c2158192838310241f64005832610ec00281c107d2395a0e0c1c12e7e22443e28323000a3bac85084090c9d0706002819307d20704245843f1ddd0fa619180051dd6114c1ec8193087e0fa422e88910f8a332c8be43e9811a152c2a685491d7a463496b942d28aa37da191c00503260234191847f090a07041f4845d08763bbc3338ebc864715342a483231122229c27244658876064a1f4c8910f8a00140c9843b07cf524c4588ef08647153c2a5854d08ca118c005856907ce21cc45484e28383064c21d8e56800b153c2a5854d064612041f4846508c600140e043e98a9e1534448886f0f8a219c1ef83e10ac639ca191c1930646121c1f4840d887e3c8a1f4c323090e) (q (ReplayFast.packedGroup 6 0x25840f28ac915c2608434d82c90aa219b208bc1a701b60114082810b021a07d4055826b0512066c8a2811704a5066e2be8219066a2e44bc840db81b628640d3806303ea04340858105008a036c0cd81af0156007c0d081d5026204d40918979233228a443841af83ae24b44b285831a25066e0d380630266069c06d8105021604349038a190341036e0d380db015628ea06dc0db034e041408581f5003e06bc49689e7047a07540cd816f131e099403780650bd62aba0d7c1a704c607d406d876d2229036e21e80da822f279c52981231a25036e0d3810d020a52040fa819d021609ac4f38292808b01140d78292808b0414085816d049e04cc0a08145034e4ed408681f5066a19ec11f8e1d0f0a42dc0d3810d049e0cd433d81f5021604140b693b5035e0a7c1aa823f0f0a14843ca86fd0e5a1a6c0998e1d028a1e2c26a873729f60794211873115ca011468983a102820d1412a817d0b8e036c08b90630d7a24541c68a272b3a1994339884d1a622d4469a8a2b145e503ca8441178b8e148434d85510f1e10dc4898699221a045c2c091590ce2189ca8484ea81b741140ff90970aa21e3c7d3906b205644fc80f907f210a12f403583bf01b6454a14fc335003e05040a2835f1ba215dcae983b11a1d093e0d781a702da1bf4082810b021a07d400f829324261e0c8c1832312d6015452f897d057a26b47a741af834e05b4082810b021a07d449694cd122229c439882b4834f04140858487034e28fc51e41a7890e07d4082810b034e28fc0ed41a7834e042c0fa801f131e0a7c14792130f0606bc108919a835f06bc086829f2f5a1a6c0d3816f033606744c08487020a042c9f682c9144e14a41b38ea30d0e0b7412e824f0da65e24519916c86cf30bc2a5429f82de06740d781a7021a0d9c16e81c1053e438a16ec16f033606740d781a71302121c086810502163a8c127858528fe1e242949064835f4b340d3c295076207d416e843506822604243810d034e07940468e990f2205acb35960915b64e5a0d3c295021a0ec40fa82dd068205040a28981020a042c0eb892d035e069c71e81df2cd6003c1238adb081d06be0eb8543035d0b76082810b05ba28fe496828e85bb0a541a0810d0d360ec419a81451302121c08281f503ca02344448e9902de4fb455b92f705ba3a8c140829f116a28fc4349165099e154255bc1e502de121c74c810d011a0a541a0869b13022adc751829f116a427255bc141090e042c00f8abf00ca0a5419a81e502d60ec41a08105049e4afc2c285f7156704b489049819ed60a54243810d003e5eb4b6a828f149626041e6806f004d2abe1f884448ef7007c3bd92c515492a56680836b19e12a0e0f981f116e5209e166882694d337ac6e2950b1b3529266cb8dc12a16377251bcd9b064235224f2c37b06f20e6227cc4f91d89232e1b788ca8c23024c308404d8eb20132188c783062127860868c9880fb072c03e412d825a3a32184c1d506111aee0eb89e483b3075c0ec402580260092238c6bb08e100d675a80348497021c12542038366080a32cc1d713c1073632c81cc9317262c14a4763803e1d8a51ac0f11bc128968c58af89423183c58547c387761f0a28fc1790a3d1af635e92a0941b0e847694a05a29e415a4f5c01f11b10b5625282d4861f048c18749e5839635f21a8c01f06a1249e1618926840308049d049e183962e224efcfbf1f9a088c7dc49dba28e0bd24dfc9e127fa06fc4ed88ba93634c24a2446c18bd2492227cc6c109f126761c581ed0a66181c8ab877525f1265620580268cf35844af190bb0d8219e24b9c7ab24190fee3dc97df27521d82178c01f12e50a7614a829d0f7206cc1788021251e0f141fd8286853b0a543dc93392cd606c41e2829d050d2646828849b1f7d25ce05580a1156e07d40cd8b9f137d25b6220843f0ec9212e117884a92cf17cc2fb855292b35f7c8c6927292af06e448bc23904d5245633a8b471a2e5e4c68c49138d3a3d640178f9891ab022446c45738ae615fc35a8e7a806b3e6401a8fc2846348a4421823088f7284423d48cfab321e7a466c0a700850dc638c829906e20d32465c15f27dd22d671295628c2303c429081891e7d16d630885b49163294c1354449afce1122453c4010e151016385840502a522967e09047058e40d244bc153003e4edc01d8ab68a37146c7a44129887204a4b6a404d94020132448c9e52f1121fe0fc864f175245ea43ec28904a628ea2f4c06f00e22a021fdc5e925b2294c1fd827d1cc6076a43dd1db052921d67bc81b717f521ce34d959d1fa106860d0826a90e31094207486f8072559a3ffd1b32e6d1f4624e8a948f2b098c801879480bb0b0c02e936e8f8b0ec43de47bb99da15823c4c2c313611df64ac85bb081d0a7e14f8a0518ed1d6e5a9875a8ef7434428c4777a676472c5304771a01a087216ecd1302de0b723b6c295047a0a4a3adcb7306422d623aac9eb1321138e01a818909c51d4613c828e8e9b56dc728472f83ee4f62374c6a307c117c60a289a8800b1b9c2f880048d3b00dc0198f3c812302dc0484667817a1d9a139c7570eb60782118c15f046209ca328c4df288d18d63d2865111f61d3436e89150ef218d2328c7a511c2244ca1844d383f20d047e98a488987072c997448389060994167448384ca0a5424185ef0c3a) (ReplayFast.packedGroup 6 0xcfc07a8026840b011467940fd86de316a07cc99b23ad002e3f980fd007252fc005848f20761fcc07e803901f2033c25294bf0016411424d903d09de525a0e6c59f1e91016617394b680171fcc02c80f101fa002c23592708017016423580590016153c01c87f301f2033c07e848f040a2d5c0e64205840a11ec1a44205860607367ae904f044e11ec84540598fe603f4247849b210e002c2a780390fe603e4067800d01fa5fac27a849b01e22bac284908100b20b9c0a940599ebe195ca6186c32129002e2a780390fe603e4067800b001a03f424d87e101e20f2437b870515da01640e693911f3d07368e38ecd0b421d748784059a92e016402b83f925710166a4b81cd00761424bf584f50cae08148409017212616bc1f293e700b25d2401689a1158a55d21f2c4ad0d6e132c73e9079212a1ffc1f241cd8b3e0ff438393eb27ce0b9c53786bf039a2ea404190ab033e4ffa382c46b0def1fcc07e848f09361024843454f8fe603f42a7848f094a11ac847454f8936153a361c8792e6d19ee02281f52546225a1abc3af06ad19b60228a308c7f011439745eb8f7207dc4d542dd83d241ec91282dc8b8308e49d745a9808a307a2adc533137d15460f58527298d15360228c328a97018c037813b0262236450b88b08a93057cbfc451d8c4a1ec49fb447b8b3e3b84459847a89f72b149ff44f1808a3b42269c5f7155112f66e18c2509b630621c0c0450701118e0af871908c511c61eb84712c75121e276870a88f71bdc74e8cc4801f05ec007447785263dc414a446b89de11e2027cb81009e2c6a1f7c0e1008a044a166c647059a1d145da43a78e320e9a1e0c2950782320463c83ef0732323426d8b2f2f5a324c353959b117a22e444f88ab08d614fc64484770a86325223bc45509b614bc47a446baf5a324c646804518f20f04640872f06ce31640b791b119110fbe23b8c95165e07a463c83c11902323429884db0ab622f447d83ef03f22a8461e8c5d076a5eb47ef831908d6324a1f7c3c11902323426d817d18ce16a41f797b288ef2cbc0f48c790782320429a8c8d09b64ff445e88bf113e23ec3f4847b19261a9c33795bb08ee3dcc0e1912a88f74ff4462885d25de5eb463344778782320463c8c8d0536322426d86a70cde131452884530a3e316221ac0670b350f0664683c118f210d41cc853108ee11ec633891b06323ec464984e12cde0ca48578c4b187a578c62c447b88f6134c649447b87822a8461e80f708ee14c44fd84e10cee22f444d84a908a64e2a23bc53107821a8c36186b71896324c4fd84e1117a23ecb378c67154230f418f846b8cee44ba21ac3c10a860f0414781f5008a0a54c1087b9066a0d541b3829d02d246644fb898c878332541e0852f18f10f0663c8c95086a0f041cc8b2f095a11ec64984e108d611da23dcc95086a134c6338ee726e111de61e8319139a272483d909b118a316442e959725de312c63384d3064a324a235c7a703e2158445d88db244622f444d838913e603dc33e8ed526521d4c93687130e2a226423585990a910f061cc8c9518f20f0463384d309de324c27095a320a20cec61e4435965e07c421a83191236319c1a083351926312c8038c78886b07d4022812509de0542211d3d7108213ea1f7cc6713ca30f45718ee707320fbc18c801f02f2322429385e9249213cc649806d18f10fbeac4832118950c06113822506010efe5348a492aba37c46cf85011b910eb6467847a871b0cb42ea892f075a1de4bb14367808a26e21aac1f702de01140d64323884e5d9a16ec53321360264bd7429f8eae1512132c0bd0f6e150c382825393e24a9a127c045268508fe11d8a17147508f64418fe2846f007c4a18aa50a3a5e6c74e857d067e273c92c41a7827a04cc84c41118222068605582948223068467f823702220b9c0d34111808a3cbc088927a846f01140d08cff05ee0114a6f81a119fe05ac0d8852103ea4b7c19882370296314211bc16f008a494426c84ef102506be0228f7e834f011485281a119fe537c0b5816f036214840fa92df18a213642778813066229ac63a92af00e201bc2e08ad0834301140d885431b360b0c02294df02de06c429081f5284e4b7c31f8fc1034249442018feb2fd6549c87b8ffa8343366c6dc867d0c7e0b0c6d68d5f008a13640d084f11026369423b92c908aa549c88e41a19b720b0c3918db70d364984486884323f60a5c4d440c5815e0314852419d8c4e2084471923d109659720cdd627152904860119160822f137ca148f4d09f5004600f8010821702bc0df9239050d019602281f52546019463640db9f9e3eec7e08fbd1f8a0d1c11b4065808a4fcc06d814b008a0ffc2a683f502720cec0fa92a3003e22240ed8abf02d201940558a3b10fa09e40cd4105911244f206dc04503ea4a8c00f93430812225a043c121008b069c03180450156069a02ac7b9241d01160ce917f0a7e01140ce81a701b609ac8c9858503ea007c08281d7010e0154bd697890bee15f4085892d03ba1e6489b8117251a3d3c00f8145066a0ec44a9914a833b069c06d8289021a069c0d781d50342007c08581af131e05bc0b5819d008a043406d811719ca4fb40d397ad04c6583c7ee938f0b0a5e249d5923f047a05140a083b11566289211ec2c907dd06be022810d01b6045c67293ed2f5a)))) (q (q (ReplayFast.packedGroup 6 0x3046ce81631a320dec19383a510b61fac2a740c1835e37cc5c181ad182207a46ce81631a320dec19383a510b6222c42983911bd6094c2938de50e564e5414e809902fe030463c83ed0c360b7425b8dc685bb06b46088b831bd6149c6f2829d0126058c68c8d9d064e4e5426c852103d20dec1d2885b111648146f8832908de377214ecb83035a30440f48d9d02c634641bd8327074a216c3f5851284a736746f581632a6a34620d7cd9d02c6346419381af123637aa0b1c3591bba094c6f8829d064a058c6f987a305862e0c0d68c1103d22b4c56b8deb0a66137c08b84232fe20b74331836d00c60a5c19d8d71233a24621acc4ef06b20cec0fc92130f0623221acc1ad1822058c6f98deb0a66094c6f8829d064a246c6ce429d9a96058c6f9829d06b209541b64359819a35c40fc833102c637cc1298df1058606b46088ad315ae31e414492131bd61e0c84d919b09b2137c9548ddc853b352c1298df102c637cc3d181ad182236740d7829d2cca0d644e38d70853b058c6f981af035a30446ce82531be20cb46a587a3170607a404c8c79053a35c47f293ae853b4bbc42a88db10a6210c42d87fb07061c644da83a7069e4b044a892270dae20b48f741af835a30442998dea82c7094c5508d9d1be206b4608832d1ffa216c4458b83003e37ac0d781631236379426c84df0a421cac6ee812527aa107c6e38421016e173414e83eb1561094e12997ad1b39094e6f581ad1822094c9af8df284a71a4400f847109e6094c9bc43ab835a0bf4608436d835a30441e08b830ab637aa194cdeb09be0db20d7cdeb240a06b42a88c1082c737c41d09395063228b419481631a3106b60d681af1be506b65c18deb03e206b429080450f4e157c45c88bb117e210c46d87e90996367403283c10a7e0eac6f28a4d1ae20dd4a2e934d04b6144ea248dc689972e0c6f581f1035a14843d3855f118a217402281f50742132c6f889e109e64eb468c893f28cd132e5c18deb03e206b429087a712e2157a1efc04516710eae6f581af1be61e9c0d685211706007c049932b033e02bc32141ad970637ac0f88045003e06b46ce80650e5e06bc1e08d711be60dd41d5809326565eb41b38df102de3794a258525117e144c3f48d19018e0cec033961c875737ac0d68d9d035e37cc022872f1ae201941e08375170607c4ad78de528961494a1588b910860f7c9a641ad835e37ac02281f5075637940b781ac875737cc5c181f12896231442e83ab11d231e2247c297223d11c60d78c1117060bf46ce8deb0f6a148429e8de502c225dc63c81e9003e157c462885d08e213cc2658d1913f20dec42f8d4a88e32e0c0d78c1103d20bf46ce8deb0f6a14842af88c510ba5e546f8446f883e108422242fd97062a8468c8deb08de14f42388de52daa0a24bd68319066a19d46f88d4b016a082430488bd117220ec914945f05fa09bc6b88297045e4ad2237c1f9076a35c42378aa11a322e0c2478093013231e430d96d52c521d9c18c83350e56198c51a8d4b108e3792247c1f9076a35c45c18dc7016e123c6f8815f072611bc6f581e9003e105c52c897f022a149c3f287e91bca488c45f872b031e566c9ea80f109b2137c0a780110ba637721dad79f1ed60ed20d7c543035d144e6f98719170607c43bf882f27c6352c26c864e88e30f045508d19070a37ac5c180990a7a379476e922311761fe43f481610a423914063860909b2019c6f88341004d11be1b4836f1b3a2a8468c446d8ab6398214ec29d170601c42788c110a66270c6f98c790c3602a422244219706371c05b92c5024a1044226939f07b219d44ae84d50f06108403884f108d91086a68846f0a26049426a878b0f06257421092c5003e2ac4496806f159211b62078c1108524b9429985bf1be5107e9628125003e0f5c1ea846d0e6630449ea8ab10a6611c41f58df3083e17321b6c9451bd50a763da8dea835f007c0fa804511d20a3c0d780a706ce4f1c0b4898f07824f646b88d1906da0f1414a829d30421ee4140821100ba14545838d4a8c131eb45c181f12b36157cbe484d90a42153460845d380e22ac22e6c53d258a250c0ea84d50f061e4c5089338896f1edc5c180b7096e114430f8c9f03c2352c35b811d1bb912de1ec84b712ba37722a7cb8324d2371a0b1caa1170636740f782950ea60a4c07a8df1295e216c42987fb10861e1427c8d71154236745c181ef003e018c0b1854f1821058e136825505861cec5698ad70ed60da487290e70b9a174c0b190b904f2320a0b1c5e10c12234446b91b9100e1fc4003954702c61ff23c2caa11b3a1d4c27c8d71021230441b490468ed705640af95891ae11d56022927a8ea71d4c6088319065a0c846f88d4b2f624b246b88297136a03d46f9475380ca367418c832d0b5237c2227cb691b3a171c6cd84011b12189405b8f1b12962774290809311ce222c227841103a21112398c045136d1c1e3b587750c791c16135828e8e030b9450d46f7808a40420d3c045034d1b0e38087c48d7f34f43578da4804306cc01046678e7621ca32bd24d117e1fa40f89269044e3c6a2d7d6d523bd046e00f811b30420a542a7c24f081219ea08dc54f023621ea2a7c5430ccd03760eb81cb01ba03a417a4509824a13c2265c0630f5d123e1a096d488f7011485a43e580de01c43aa434989e6) (q (ReplayFast.packedGroup 6 0x583487e8fe9134654241139052856b13cc2018fa882270ad402080450556044c27988a682270ad4070804500820cfc08942b5852e10dc00f84bf09e64eb4272840506323dac19f8341056a44f44ba91f70afe15dc37e97cd09121d7c06080f3202607149b88f79246e54545bf8d3a89cb4eb45868b5709c7100c0a944bf89e612fa265c6eb0dea16941398a0128fe5e6c2c744bf88064d2a25ec0230026298411d8294896f10fc3b7448fa35e47221a6c34d0ac641ba23bc4f31c0d11c671084fc88df330c96f901288cf06e47e040318062218c27344658c2e59b222fc6ff0dde259c76144238e720bd2210c0410b69107e7b585ae877f0bac34d43ab8bbe16b41dd8591100e01241dd886d0f7e117c5749736874f48b413f821686e3018c013436d80820fba146c083051901de0688076851b098c963828d1e960ec40f0433386263944199933929590d8e18183af0762454203bc077277a551a1acc40702a50d3e99193f524990d3687d8fc3093a41da1a5c545084e4642194cabd0b4238ea18bd3b31f290abe11c8de6853f338c23c82ee853b5a5c82c42479eae3d1c16b8f66839b0a241d78a4482eb1cacbb7400582ea001414e8aa1048d05d60028329003e167c0ba8107021e073414f85db052a0a4c2db854b125a08ec899429f8b3e56fc18b4175848e00161948045003e03bc203859f0bae1bc43738fb104aa10041fb840b12ba49247d48ce302ea00141ee85471e6e4d640ce92d726b65ef414482872e3e48b41618467053e07148389065055e44b20bad7bd01de101c2eb86e71f62102c9248329008a007c2cf828905ba18b44f68175069610fc2158aa5038a41921a5c29304fa28ea194c0ef080e381a16ec689002e151a077c59f0df203bc16e879c81df1be420389ad270e0bac19480ef08164d2a194c40b24a103be37c89ad270e0cec14a82930b3e3d24adf82870476262c20385db05d630cca9992c50b6e0c642e38ac3080203bc57f81e706521e3c18d83bf22be3e2482d43299e0e2bb41df8b1a863712f451040efa4a24d2c6bd801f2266255407742fd897e52d4a5742dd935a22cc34b429d8b3e3a742ed4253a19e3f02104c1ef03d62c7a0bfc62502fd06be05b862524364cfa0d5c86f1f850656570810702f505fe3d5863c8237034c271401d8b3a1d9c0ca801d15420a4a00ec59d0b46570c08d8577003a05fc149419584f21dca0bfc59d04f20426135805f887e1d9a00ec5b902120a2468d934524d644d400e805f075e4f4208dc59d0ece5f7c21f84768217067c3b340f5865e276a079c0f3023605fcbd68d9b170203d46b78def1126214c421885b0fd6215c41d87191ff203cc06087b303de0e4419f81f5008a06547858d491bb6047435784190c3e189c33a81ab0392042c1038a37288906ae449885b0fd607bc0df88010196024c033936282ff5eb46cd8b8101ea35bc6f7889310a6210c42d87eb1ff203cc0f78d1703ea01140bf81951a920dc49f881591bc614fc0d54195a592048c19c82970eaa513c033945682ff1394079c0f51ade5eb46cd80c1181e4cdc429884302fe345c07982091bdd03ce06097ad1b3603d46b78c0f24ba4cdc429884302fe345c079938118ee06546a48c0b181e2e0406097ad01ea35bc92e817f01e64e0463b861b0f6e007c6cd933710b6214c421885911c6345c0ca8d49012a222c0af8acb159e0d348fd87110eea1c743908de30b7e11946e2963526a61c1c2c8937c832b057c1b893f11bde378c30d853d04a503ce68b8d9b266e214c421885b0ff6057c5c081ef032a14841048def01e6352446582530eea17f4b5140f3a66e214c4218d1710b61fec0af81ef031e03cc3f58acb159e3ec49648255052e0d341a58721035d094e3db891d119508260af941d06e206b614b81ac82ff5eb46cd80c101ea35bc5c08c0f266e215446d88531086216c3f587fb02be49740f78acb159e05fc6f78719069e507414b8209031e03c406882f50cc61c943d485ff035d082660780f51ade5eb46cd80c117024cdc429884302fe37bca0e82970e3249740f782090f52198c4e04209a70231dc0498c0f01ea35bcbd68d9b01824cdc429884302fe37bc425834e835f1ecca319357018e02c4059823500d64ef20d6d2c91a9105febd68d9b018203d46b78c0f266e214c421885b0ff649747d8869102be186cb6c8ad90a421c44961848f0699058e14b836281eb1bf460784f301825eb46cd87b31702007c07a867502c60cfc360819d280631dc0bf89c2833b1cd492c4163af5a2e040b1817f816e37120b1cd9b03de030437e8c0f1a2e0dec99a885b11161fac42b883b1066032c0b18d49063629a46e2928907b2257411294451bb5058e0338d1706f613cc9648339052e054c078832705b103d637e8c0f1b362e040f7862701ea345c1bd9335128e216c42987eb245222bc112890681eb366c3d986fd181e2e0405a89c318ee0cfc07a8def1fe64bbc9ab885901260672060c0c12f5a03040b183ab06da37ca0b1cdf10182058c0d78df322b21a6c14481ad1822058c68c8389018207e4195817f066a43a20bfc675035a30440b18d19071205fc6a5882f041235c40bc8d13215906be1d580c082ff03040d68c1105fa379406081ad0a8a5eb40d68c111be614b40b18d190712456434d912481832e0c0d68c1103d2) (ReplayFast.packedGroup 6 0x2bec93a8e92809b018c7d8811b009a0f34072404d80c62af42d080e5065215443ac818d0099046e072840901ca101c08d40e580c603947b5899481cb04a47b5870b01ca0b248778a268253018c20f8a4a81cb04a407282bd2c0a0ae4031911b052a183e21e8ed681cb0394070860980c63dac0a882bf83f20a52094c1d100c63dac8fe812303f2054403880e1051e24b40ed85b50252446c15f421384260a4a2e7c5cf051d17f697994468bf334740608bcb1a2e4d845a345f3a2022ab48b786d522c517be29293328a1745c40df86428883012482d4265887e1104132849f0b7509961fb83f5127209941fc842b087e110404992d11b9a142c18c85bb0f161cb4b3c82dd011a02bcb3f90012be23d0c80c87b11df2328cb1b804f09b62d222ddc7b70ec9142e3db879685bb0fe41fa85ef02a64d2c1fb83f10a1624e41a0975f1dda1edc375868f05ba005c2dd898b097a2a42285c3f907ea17bc0a9834107ee2b1a0bdc17b0a1640522f7d19930064b421ebc3d71af517b60a98061081d0fa629f81b2872f0e5c05a83e88bd313845c342d19f96414c16890648bcf0a0414945db83de2c722e9c32f0512085a2bbd66b0aed06ae88881aa8b9b02f49d545bd96ba35849448d588b6f2f746158bd121f22fb200fc01f256d117e00f845e8997007c26542dd803e0b721a5c01f0695152e00f854a8b6b007c360419d803e06722d7c01f25f5048600f81208b3f007c8824265803e09922cec01f2265165600f88d48b27007c2f4458f803e2eea266c01f0999027e00f809e8aef007c38f41bb803e06ea2b9c01f157d15b600f91028acf007c9aa4563803e2a022a8c01f13fd153e00f8c868a8f007c77f4539803e4d62296c01f2251145600f8b028a27007c55d44fd803e37a2273c01f1549139600f89ce81bf007c06f44e3803e17b225fc01f132d127e00f8986892f007c4c24495803e25ea244c01f12dd120e00f895e805b007c016447fa3c617cc74344499f06323a212c0050e190076002801c853b3d3c002829d1ecd108655e84290a2d038e071866c849f007c127441d80f2523c0be84058bbe2184432886d11a610748e184f52a490eee33094c8850b0ee497094f0811709e43c38293065e0ebc1d882850b7a022a1dbc5c71e290eae2c8906884b30c640229290846f5054101876682373dac7a740fb838a151480c40d384b2209a04ec3ab0fb10126024843920d1012621b84031eae10ec200906707fe418c1f8905d044e411c02490650bfa0274438905f01a641ac1338767092a1d0c0308df481a73e5c03c84031eae00bc1ff906308420bac81a86f7076e418204ec4031eae417402483bb20ca10ec7cb83d5005e10041ff9063003e3f040d88de1013a125c438899320be49442ef80d320c203ec83586550b1e08dc962847481f717f433187430ece305204ecfc11f2e419403384d9013a03ec7b5815281f73a8c1358610813b41946f085ef0bf202742228067080259fa04ecfc11f2e00bc24b85f920be027413c8404813b01e412a8241013a046c55387dd20c20b0c3f7923101f6034481a44058afa019c76d8b011e290ede23f87c881a701e406993bb29490a3613c878705190dc6022929a8693048c71943098a8623a216ad2e72fa50b160228a42856b0ec419d83350ad90aae00f8954852301141db93fe84af0b0c45a4249807a0aaa045c3090116076a121c1eb0d9903fe38c80fe83670114ad7418d8502184a0c4cb4d1a8a0f020aacf6b06e1044e45282c51f7e0b2c81940d981b24104089840b1ea5044e06c904100c61674089861d2dae1e6c0338890822703648208005208a1cec06c90411ed640cc21c9037087a40fc24f84411f26250443388ed02261b54203903c82273dac164868081b311047c98f6b01b210f481f86150c36183c8199035031a05540d9839904ae044a0aac01f0b8e411417782c9229a39d206cc15504aa03648228593087210f42148441206e40fc81c8f93093e01e429c903482ab03648228439087a055481b849f207d05560c4911b01b241142c98439087a10a42208155206e40fc81c8f932042544c2f3886110da5294a4890d92075062606c90451ed640cc3698fbd087210f481b903f05aa1d1c81a41559ed6120a089c483204103662d08f6b206610e421e8429088240dc81f90391f26165401b806322360f3ca7f886110ce408443688a929225adc27a903b28e23ef40c484a1044e3d4c204903d0db2139cbdf841a80c3044c020806103ea036415592c9027604fc09e84010ae648b4891411380c207d406c85a5027604f40e5843706921004212877b0acd0366030813f027a229a030c437022601847b5833f068203640a2840102aa44ecb85804507e21bdc0a281410082007c69b8871245a3bfc0e29089037241920aac06101b201141f88401067e05140a08041086e169437a89691a6e055434f8283140105560aa8fb081b3036427980610682100c928814f023e10ec51d829307ae279a0aac6f51ed6007c49c80170fb63dc438f40d981b2018627984e3084a100415a80410b5213cc00f870b12d25eb420289ed0806007c0aa897b00c21f6c30c824304920a42202c4f30e1616a402082b512d25eb43458691003e496408984370afa4b14ac281c5080625ec924835f07e210ec2248619121208ec83291cd2bfa))) (q (ReplayFast.packedGroup 6 0x33dc5a180a11a01073e04f8bc719fe2d0c68093e119ed029667b8b431a02027c5e38cf919fe14c41a7841103d21ec42af88b90c4a02dca6e80a519f60a6c67e81e3039e074a0f1ccf9013e2f1c67d829b19fa14c45a18d0119ee07a43d8855f1172210c1a78411052e11e4a0e935d19cd074e04f8bc719f233fc2988b431a0207a43d8855f117a227c0528cfb0a76336c14d8cfd1176236c9648a2701fe5da467340a599fe2d0c6808cf7013e2f1c39d8cf90a6207a43d8855f117a23ec44d8625016e53741ec9205009a282c4ae84ef27ce2634513959d0d363cb43518453094e45ac05283e70db6180c2ff8fb50e26172414241cf88a612ec9ae841919cd06b62ea810bad0a56043bc8a9c814b34040498cf71686028605b8cff0f62027c5e381ad0c85027e050854d021601140fa80a1002233fc5a18d010f620a542908045013e02946ef811f0ae6019c062410b81420f7a053c045039e0f9423d40a199fe10c45a184d909e613bc5138cfb19f21eb43538561117a22e445f88fb11561fa40508319027256eca148d050cc6042c0e980a70a4633f2085c0932fba042a053c04503ea074c96f9606814302842048730814313cc51384d919fe2d0c04980a1014e10d40f142b781c2289a120c9b1251106b62988cf883231de40c840e1817a014c27185a309e6469205ec0052f5a13cc029824101c206b4344868f0d2202f43db87650e5a0b742bb87db04cb0a54504829284831a4405e8241068206b4029813d0dd63ec419c80e52cd601843db87652ebe12f4347854f0b8a09945484241835a014c3db876501c21a4405e80530d1e1cb424192591f62160c09f8f4f01cb48b410b8a0904fe3082070c4f30d2203940d6966b080600141208aef0282038424f863708d1090634880e5035a1a2434793391cf506b627981ac83a33f8483141ad8d121a3c0d680172ebe0014bf341ad8d1e1d5c3db81e1092e2bbc1ee875d084e3f9cbd6876c825304a45b640e18d1e1a4405e87b72f5a06b41bf839b01c210945fa90ff070a09041cf40e18af61a3c0d687b70736078434897ad0972074435a83dd15de27f41bf8689017a24fc070852102a6044c26482b71f21038635b893f20a2419c36380e124ea431c86f90cb21b60fe41db457baf5a06b40e885ba884b165c12089e487371a4402681ad0f6e3e14bd686890d1e005c0608675017a0e6c21282bd01e626ec3d8937f124910961cd97ad017a2c6c5fa92f1181d0e6e344868f0182005c33a97ad017a0e6c58d8bf503de1ecc9d38c0e87375eb4344868f002e030433a837f06f62da42bd80f286ff06b4bd686890d1e1a4405e87b7179633e4212837f06d230dc6758241009a1d9429085a0848327f40f0839b0482125a2d0cd17168e005c33a80c10af732a44924425af5a1a4467c8b47035a1edc0298d171f0a4bc20d6c691035a345cbd68691035a33e405e8bcb0e5a33ac1b4872b1a2a2d1c29392f0835b1cb4bd68691017a06b4121c59721fd06b6bd680bd057a06b442188531092481439580c101e64cd45b48ef9249906b6395872d2f5a1a4405e81ad0e561cb43888691017a10942bd8242884b43fc6ad8d99084a47ec6058d3a835b378c6b7900127e206b48fd457b874202f415e872b0e5a1c4434883190672030407987b12cbe216c4299205108615ec5e597c91a2915ee1d082bd0af6165e1b2837b17cd15ee3d8855f0f6215ec2128d470a4e2f622bdcbe72f9235b2212c8cb27e23032121c78b0f6e109426c8945118a217434880bd0f6a4e5419382428acf1edc2b345758f6e1cac2b3c53d0ec9090e5e5824319d5045e3d681168aa3012485e40ff86ee03fa085c05302150bc605382f089c7014c2bd44d18c1e5f7a266c5cd28fd0086010966a82431cb44824015802a048215dc57505750c463c9831088eb014ca6b4443808a03aa21ec0532f2d10e602294de8853014ca3b442180a648fa06cc0d9208508de0298236883f098c963405580a601521f5c25513c50f364ab865280031aac00040e181c21aca194c5f105910c1618281e084630dcc11842bf8b2e441a15dc57d0999078e022856683bb011417a833f06620a5414981a129be28ec13e86bb2e721f120d2c1a508160a5420389d2834b102c02281a5080e16ca0d2c4f3052a102c0434155808a078a097d24f0575014e029841f034a018c2768329079904360f681e91659014e20f8063034a043409781dd1ed6014c878861d0b9e009a029c06300a504363048063021a055415f909882ab107c0d2815507d61084026860913d63dac21483f90c311086031805321e1055620f806322360694086804d09a205540318609020e043c14a801f03f24a3484c828f125a294c012410d821a110c21084090aa110860268f6b26c504360d2804d021a13bc61942f385e625fa0d2c41f034a018c88d41a5883e018c0d2832909e60f32021c10f008506960d2841f00c60744b6f97ad2559069621081a508ea3dac031841f034a10f421c82770182138c2a8cf6b0589138e38581c50be6304c6fa8b8518f64d846f64421883e07442d097ad0d2d0af60db82bc834b3dac03182952daa018c21e8429034a446c0298550834b446c7b586ed08420f340d2958488435b7c88d84e302e6525c2104551adae561215ecf790bb621d20c6d7ad18c104a622a8b6a8237) (q (ReplayFast.packedGroup 6 0x20ec0f783cb06aa34b42ea8225144e0ce44ae83fd19bd10d64ad8d0a886334b45a5828906820cd464d85e319bd0d56218802306aa054c26c8fbf1a5a24f401684ef19be289c68f8d170f5617547ed890111ee228441c853b288a1244103829c8863008c1aa815309b234b45a5804d126a25340168a2687fb511468f4355969634b41fe804d126a21644718355144e433468543fd9a5a0d5451387ab004607e4b338d1f0d4e17541fe84d90dc623fc471817f1a150ff60118355144e34b45a591fd004e337c40e828919350d565a58045179e07a469683550b8e5eb402683cb89ae342a1aac35507875eb40264355804634b45a5893510b6222c27985ed04930f649448d0a83c7008c7aa41cf8a7e0d520cac2891669061e337825c82eb05340ca413b84a63824250876880e736ec6db8a830f6204ec6df817517fe4ff429988b91176210c91188db00e6358c7f887f50e323fdc9608a270c9a1d3a039c187027636fc5b98db702ea2ffc2ad8072830f36ec65c8b731b6e05d45ff940d1b3d05d609d8dbf16e636ec6db853f1b3e14bc92688bf11c6364c312936b18d205ce05581b2827736dc5418b731b7614f409d8bff2682364c20880b70a3a4c8c26c888d0fda0324934809300ce11ea09dcdb716e636ec0c3853d02ea073c0bc817316e636ec6db805302761d9c6cf8531281a32e400f8db716e636ec92688bf0fd207540e5805314ce101c80c8a0901260f0a09dcb731b7631a493c813b0d59073e6dd8db70f6201340e7815902f23fb46cf80f71b0d073e6dd8db716e6061e4a184111b260d3c09dc5311b3d04c60b7854106cd01cea758c68807b008c560840921de1c2c17b8a268047019c01e80231f2900f603381cf013600f47df805320ae024c039868701c700e42cc887680e73efc0c39046807b014c82b840900a604c4022809b20a2019c0e78599079600f4430888f07f2412c12490331bf2413c03980e282630114264403d8262019c0e7859901360f2c43288d310ce23b4430888f20b201bc01e840920a2470c306904d0ad616542c7867f07de413c5d0903328f212bc1fe904a826341643a290468137019c20481e3086201ce03381cf00a601bc0228595026204ec4f5854b0992285c5298073051e408c82b809b209910c6033840903c6073c828848101c6413a217d547102253c2212c0c10baa2e146a68c1303d24da216ec6c701c206e4bd682dc880b0f741c0869a87bb0a540fb8055084e1084394842b2df10f161e28d3487a70f6412043c98182372c6f78683170d0f165a88d310d0634421e1d4491b250ede5c380c11b42542c6e5439f82a6043c24a439b8b6a0674a01437f8676290a1bcc34529110d764f2839918d20dbc1c48c5b2fbe325a183d7df0f720cd4523402d89e6054a007c00f00590c162f082d485e3120c2fd90d285bb2fbc51342d58b32479c1e942b980725852158c5390a2a16143a6424384865a9a14dcf7b15850a1622090770e8a41d2133c5450ac9090e3a290be83fb1104830968b1f81078e4c881ce816702cc06540f59cb603d20efc3050b39074e56a91d6831704445fd4105885612da081caef1c91039e070865281bf26a416180df2462040cb0f40df93524dbc08283070672475c0c580e726de051c8f6848f01be0de41bd801f18fe4a8c18d418b820a475c9b783070672051c03391ed15820ac40748b0d015e062c24781d30872037c3c7809306ca10bc06087ab1ae5074e1618242831704148eb80e6820b4dbc16191f70686230407080e70586123c80986fd06b9040e14a94eb0525039e4d4936f0586039c08280e702064dbc19c906501c2014c0c58fc113520b0c21b815703a6416a0c5c9a90586062a0e9c17d0dfa106c06782b8820b038429081d3251e0f1419c81f50209074e29081c5067225d20c5c545084e11ca073c1030182014c8f681030316039c29087670a9a2872073d1ed0f1e014c8349065086e109c21f815720b63e5c07383df06361ab404a840520bd062e0818ddb1bda47b4830826707ee12bc82e40df9b36367c92a915c813709b47524073806e3e52011cf55004610241784023887e10ac7aa83f903a61024037802327fe026c13180728137073c1e48f551f1a037c4c840739eaa008c9ff8255039e0f24029968907962194469807321ea43cc7a28e1f21b901ce0e783c900a65a240118f5527fe095400f80cf00760aac03780731d7213f40a883ef015e077c8759047051249746ba83c321fd01ce0e783cb10c246e47aa81f902760a4c7df826d0136106c46182d1031642e2011c053039e3d5403980230146020c040807f12c23efc4c882d510c221b482b9055209641348118f452e6e07f414a8a5509ea13dc0fc8641112a11f20e9c40b1ea9073e82484031ea902f62038f4e814b40ac7ab40a1866a0a2470a409f817a1c2a026ccff009a33e45a1809f178e07a46808cf70c4a02dc3d884e10a62537426d8a2707b2257467d404d99f22d0c04f8bc703d233dc0268d010c4a02dc5058a0f19fe1ec4298834f29ba029468281cf0bbe0284200843708760ffc7d99163013216b42c891f10c8203846818766814333dc5a18d01013e2f1c67c8cff0a620d3c0e785df014a3414208862503d202dc3d894dd009a282c50780a1012602642228f1b0a7a16b42c88cfd23e21c6c22c97aa8143) (ReplayFast.packedGroup 6 0x29e0f780a70332148c29780e701aa014c0268237162a2f545e682ff0e56159c7b6423783320354029821516a214a40558241082214746884215808a0c220f7c1990a4614bc073816b0732310461c805505290656073816b033206542908523005607bc105839900aa30e2105c4210e5617ac5e641ef805606640ca852f01ce05ac5ea8c41039f41b429440a78332138451384d90a5e148407380e117aa02ac0538bd4832b09b414980e702d6065459280651629065606a81990f6207c49d340e7833214c40ca8a2701ce5eb40cc81ed01aa48dc0be804d26e203846548afc81cf06640f680d50a6248dc462885d01ce073c900804c839f065435240e7833207b406a8531246e231442e81cf03de082c0268215009a0654513819903da03542989237118a217445c88ab02fa05ac97892ef01ce0b741b4823929d6197469585452f9a348c49184550cae242c8614215a5de2d42105c28903320354298816b164a195c61a41ef832a0ada0e7c195144e03846508199032a289c9af83c2816701a4059419583de06640f680d50a6248dc45f88e3039e01b44b981950099073e0cc81ed01aa14c491b81cf0632066427088c510ba22fc47180d502d65e542ea937b0fae0134b8486230c4219bc3328673041647c4b6a8a2a84175b5451741ef833213840f680d50a6248dc45f88e302d62c944d989af0baa4dec3eb97090c4618843378bac839f066427081ed01aa14c491b88bf11c622f447d820a835b03540b58199035a2c920cdc6a9064a175471641898bba1c5c38d91f081ab066c026816b07822d341448c9d01aa34d4b6a833519c20624b8c8d0c831306640b583c1033601340e78a2700ca2f444119205031103560cc81cf144e2d340b583c1033601341448c9d016a01945e887ad03e2287c511853327fa398432188b9117e23146788097012a48a445587e9019601a40f794f31a4e058499e934f072e03543e68815042a34320f7cc9d045e4e7468641cf8786066e0cd8a27033225c4513894509c203020cdc19903364dc40f780e11a69066e1d080e11a6a0e0c0cd86fd17a105ae12a816b052906264fd80c082d705ac0cc8b4d03e2095468681cf2f5a289c3d684ef046e22fc3f492692892019c1028188846f06640b58b4d03e2014c2af85210a9a2f442ad97c91a6a231c69341cf82d609540cc97ad1a422d345138b052b3622e445f88ab0fd251240498189008a10e47bf8a4d02de030469a8cf12ee6349a0b5c2370332096426c816b04aa038451381f10baa073a12cc23702d60384513819900a6096412d859b00ce07c412a85d5004e0c64085425b8126471a12cc259046e05ac0708a2703321384885819902d6038451384e1046e341c2ea894a84b305ac2a1843d0cc6066411b80e1144e153426c8fa0846f05ac12a805304b22c5421e8543046e01147bf843b168e13347ad813a84b305ac0708a270332096c0708a270f622e3c45e88c511f62174a30804d2daa0cd418c8b3f0baa556a0e7c10b06320b3a0b5c16b16a2096417d819900a60d5492688bf0fd207d40228d11069e512454284110126090496f81ce878b1154260435582d62d4417d852107f909661aa852104b20f141fec36702de14a212cc43107fa18e4473920511c223ec02983550a421d9c002866301c2289c0cc87b12e12459c3708b8f0812096458a443186aa148426c854d0332038451384e1168e2f2c04c8d2e87fb03842ea8a2687cf09547d843c582d60bec5a8435583320d5492688bf11c605acc1486251a2203849bd8a2686ab05ac0cc8b5101c2289c12d819902d62d44070965b144d05ae1aa86070e7606640f882fb03ea01147ec81d502d205b40b7816b039e007c1ba84f108c233a21aac199133a1cec5a28b150c4a07d4022936b1fb2237c0b6816f11b62d04479870e848314fc0b7824103610bee0cc82fb17aa0d5429785f886ab2f540f891570c4a2f2217dc19926c202643d88d11016e190c2988d1c84b713845a342418a321bdc22241ef8a5e03020e7c199039e34442f78d08839f18940f788e7039e4dac69541ef83321ec40f892050a52157a0e7c0b70c4a06643d881f11092239c9b594370c7a28ac5178cf50c0a18041c981670e464d348fd83e704b619242d583c50482105c2b886cb096a0bec358419983de0a540e78c9b2f5a06620e7c3551a6207bc61d81cf063234b45a58627016a247c98a93d311ba33bc5e792291e3e05b491e87812731066651381ef187634b41aa8d310c0e073c18c8b4b1f6e4dec46e81f90246210c909878323364d6c13f8279052e076c0ac83fd19de28f4a798bcf033234921fec375289d0d560e7822186325b520f7cb4b044201340f78d2d0f66073c7b683cb232a216c3f58355044e49a46854355844201345a581ef1a5a1ecc0e78f6d0796465442c88e306a90f2e070901b0dfa29021aac63d0c4a342a110d7ad1a5a2d2c1aa81cf144e0a2464d8627016a25cc47388dd0fd648a41104355969607a40328bce849313cc1ef41cf9a5a2d2c1aa80530492095414a83b106820cd45138cdf0f5617541ca86a91a16189405b90cd08ba238446f871111f6236c36e86630ec234c430393d30e7e1cf49fd8bcf039e3492124cc3b049210c41aa42499a5a2d2c026893510b6222c1248b4b1a5a01343d98435169634b4026893510ae))))) (q (q (q (ReplayFast.packedGroup 6 0x228a0adc0531fde3a8a082c0ad02322a84026805302090466b6a80ac820b570c0a28103860e26a2056c0ad004213642798ced020604146158b9b0182361404c83730a91041620480ad09e6040c67684d9020a04645ce8b65170e27ec1b9815f117a4aec47d80f1127a066c5ad411989b2026417981bf016e0f246b483732ff1041601084d9164630b40f88fad1811040e01084d90206181c0828119163607c49b68c028233181c297811903e24f94238866f21d904662978b1716421c641ba866f0f9d0416303838b03da4d8445b8ebf16be19bc5b141038182040c83d88bb11b6156c5cc80ff16c1040e5f68c29163e1c641ba89a6815b040c05684f31c1d02b60568119020602b412a828f081204140ad804d067601f479283732f5a36020adc07d08120e14203967e820b041404c82550102014c03e8bd31d465a4412280052f5a0fec7094105972a03845cb4103820602b4277807d08120414026811901820cec337829c82330e2c303805320d104161c5832b0ce2041430385d50c6904161c580c11bfa2e4c29a80f700da02643fb8196820702b42778103018238445c98aa1013207a40268385065603dc33b82e3106e20d43fd881b031e50440cb825f02be3814290822f1e4235fa081c0ad09de008420484d90206013419d8409080e072a081c5d5070a0cac7ab81052702376c5c081e900d6040a082c0f70cee1b24370410386560e142ea86a71c5a240447c890311fe1fec45088191062203c471826104561814300810301ee05fc6e24103831e0b6417181bd02b6057432382a5098d02b612a84ef0042014c03e8409182e13cc6128c0f015a0c641958325009a2f6c550893d255e309c07582e9030d02b60108c230baa1eac26c8fdb120223dc4508839020602b4b6a8c26815b014c303866f015a0014884410386760cd40268bdb2bd24f5c0288beb052e5da460d408380a601f47058e6e8043020c010840906761cc2010c0830042014c12a8ea3023209ec13e80450b1204ec07a4083846e0884026811904aa020407581f700420414120827b04fa020c128805d0bee040a120c40900a601f420388a2846f095404080eb087605f402982c32e1e08dc0029789135a0bd40e7815723c60cbc70482530582522406791eb161d08de204805300fa228cb87811904aa0204075802104f609f40418251295a03d2110c25507620412010c255052a095403e81f7051e150c2148021008a1ca45888fd8843b0f742a181f387fe11120f7c33b00990756550882a839701f47a741b5870a01320cccb970c0e2e4a0a8c2ef0592013209dc081149902b6029807d1ed23dba03ec07d015a014c75140d194021a2c3de40ad84aa1d4203ec25502a20a5419d825502a20a3c13f8199052a0ebc1d88281140206d405681a7051a10ec00281cb23320d0403e95230306087203ec17d1ed6094c70496890762111c2078205147210fc03e813b0836034481d41cb84aa054419a8294836b0b9c774415184aa20ac0408ec70332054400280531d223aec756411385da044c026415184aa20ac04080eb0332015cbd6828f2daa07e4204827f02a2193c5d997c305da40220ccc255052a0a3c0758081050209fc07ac1cf07620ebc02e80f5009905b617a804c820b6084075979903dd03ae0d3804501d60a4401340818102110c0b681b5039e0204082843f051e0664a918409038a0b4402680cd2f5a3a740fc8a75054e08747d59212836b02040cc8407020a10fca91933b036a0714204833b009a21a48ad80fa836b06642c5416d887e1cba040c1b502da02049ff81cb03aa426492841b5836a0b140da8027094607e44de8360836b07cc27d933b067607e419a81a7009a06d44d4865f083e0ad20dac33b1f6206d2105c27b051d07ce21f863e83df1a6c0e7d36f03830bdc02641b58d36066639687b912d90656066804c81cf4ff445d88db244622e442185330e320ddc3fa941d2582495c326804c81ab08e479040a794fa23fa036c6a709ba56ea026c06d168e0134149806d01aa039cbd68a27014e5b5419a881d19b9029e053806d1a39039e026806d0ce9029e026806d0cea029c0328195016a035431381990f62039c41188e7120e482c3eb863d044a088c5e18a27066e078a0cac19903e203540b5c7b126fe4ff2073c199240a4ff40b5404d81ce01320b5c06d17950136026819502d61484053806d03822f2c07081b4838301b40cc805326be149c68e85751a290656026816b033207c4513819501aa066429087b100a61d9c331838c836b05cc2944195944e0354026816b033207c43d885d51eda161c1c68d6b0e8634420b5c0d503324934462885d01ce013449a8f6d0332039c02692f102d601b40ca86fd036906b692c8005142506560368cc282d7029c144806d009a444c0708f6c81cf0a24053c06d02d630da036c0d502d60664053806d164a4934462885d01ce01340e0893481cf05ac0368199164a07c406a97ad144e13842ea9709035a088445a406d8332039c5138195009a029c03640e781ce065402680a7033203840e78b5126e20dac37e8b40839f029c0cc80d5032a01340f99237118a217449a83190b52039e0738195009a066405380d5162a07cc91b88c510ba24d432b8bc8832b0654073806505122eda053c0e703321484297852303de029c10581cf17a9) (q (ReplayFast.packedGroup 6 0x5c42892291b4a1afc5559313083236b4a758d5e813703cc19f8b6f036e31946da80530b8e026c1ec928927964b2c4468067044a024c4128275196a03165048f4e8137171c19f8db516de13cc0db8c6512ba17b46d28067013649a411187e32452210c44188ab04ea4c8c9898cb51b5a4354a7592fe80030144279818b1056319406480c51a7a0c7400040c5819203140c583891b1e06dc4158c6516de014435c811d2336048c96880170b8e089c38592690cc61f9c41982e101ee03ca00bc6b92336081c9ad82971b6a1e9431281b716de014c0d788810822239c46e87eb2452210c9348275283a019c65a8d5f0bda06741598016823b1ae46d28db50f4a363c3128b6f004641448cd802d2492048c96885ed0b8e17642eb81af032e220420884af11ce0ac4428934f1b590326062818b0712363c0db8db516de014406491cf23ca0f6414b819725124f2c2e38227110e121c419866305b5032625680c500a22dbc6da8d8f0d8e34f418e81e30046414427488a912ba00b443383d9233201840cb95491e0903161618db50f4a363c0c581b7105631945b7805106320ce400097cd12ba114c8fb83d92512221414988ad269e36b415780f3102e357a000cd3d072a2dbc6da87a51b1e02dc31281b715162a1c6d286bf023a118c0008d5f018a032441f883d1076222c0e488e3081a05840ae94370c7a1c54301937c819304741ca8db50f4a363c3128a1527ae0c0465a829708ba0abc32540c5823a0e545b78d8f016e36d4312926926d21f9c3f18cb510760fb41f0823902c64f5a039c0e100a101b60708db880a301445b7806d03d2062a036c051031601446db960300da17546cd8b6f00a601cc26c92b11b1e433447088e711f6222c94483d927d65794abf86a30f061e2c36e86630cde1d846dc407380a201b46db8d9b105631940398da50d4e580c2ea8a8b150e2dbc6c780c5016e43340d7806b00d22384473889f11f61fac44584570db6032494486630cde19cc332809507b636e43e696d9100614f42098dac80e701446db8b6f00da13bc03988e111ce23ec445819b1a7a4fac7f18d8e80e701446db806d219a363a028c06d105604c40398a9715362dcc5418d9f1b62148c92688b9110606cc2e885cb00a204946d48d9302cb1154291924d117e1fa405988e3117222ac3d8926928920d3ca1b806b00f20624295850302ca1f1a092cb7309de4fac7f18d9280a301b40988d9f0f622dcc0398db10a4649340d985cb0ba222fc47188b9110622f444f8a9b152e20ac6a0839500a236a409284ef1b26189494483d909aa50dc0c486e883672dcc0398db10a463c6c6c9405189b60142098c1b316d2072c29785310a462dd458c813116d9072e0368b670c4a2da427085d50c1506ce03685d5105606cc0f98bf503ee368429981ca83ef01b42ea805303ee136426f8d97024a362405b8f1b243a14841ec933909a907de0f88fad1b1107ce0f885d509c2511c7d696852e1222fc31086230cde19cc33288e326f629dc53991f0836717540d984e1288e5a14b8488bf0c42188c331866f0ce61994471843d26f62a8c54f91f08367011463080ab061236840d981cb9e3636220d9c5210a4a06cc6cc41118b8e0f6403390b6803b00747a440c596de04446c782bd149d01b66dd96031b6a2dc4060806d17fa072c0f98dbd0a5e0114102812500ce01c403780c483e701b45fe882b042a0f02062c0c50ae5072e0368bfd1b6a2dc40f8882b0782072c1499405026202b20e5cdbb1b4e1a9c0368bfd018236d45b881f11b7a3a0c02281f5063229941a496e680db36d441583c11b76580c06081f300da29940e58b7109c2566c45f87e903e22dc49348d90839701b418c8da70d4e03040e5804d0a622dc40f882271ee6198c3378dbd0cf20884b6c406d9b4e1a9c06081cb009a14c45b884e12b3622f447d883b03e2045c03686631b7a5b640fb97a1288a34fc27c82218a7a02b20fbcb7109c2566c45e88fb00da36f444f81e3066234fc028853d1b5d07ce6da8dbb2c06072c026853116e21384acd88b91156220c421882b09de07cc18c8a652aea565c95491e527d6475c6b0826d052e36441ec84530dca02dc22684510eea435415141f389de36ec6da8b7109c2566c45f87e9117a23ec0f8805320a20cc469f8507200e43846de86630b4657946c89199016e60b406541cb8a622dc4270959b117a23ec44d81f1065603dc33b955909521b7c6d384530d464e2a0ded6e10225068e14a97cb0525065e31292892432220200bc5d909ca005c9b2418fa9d62d720c3d4eb1ab105fe331867d0e16056e19f804c815b36bc0608da71cda3582047c7bd1d11020e12a82950043014c12a84ef015a02040fc84f300423a8c34383b1051e0cec0a2833504f609f40268a3900ba134c8a140218632020c0ad815102fe008405696d509de27140e282550102014c2048ea305a60d4c0268ae1029a023c0f9417f815a13bc4e281f924261e0412a808100a6102494b836107fe3fba0adc0ad06325b54277802106461512041c0ad04aa02042048005010504661fa859c8107020c787410587620d5a056c0ad09de014c03e8255081213cc5508105000a046419a858d02b609cc0d188a282b702b45508105000a095408c833509e613bc2c687b900a601f4204923f0e4e1cac681815b08fe) (ReplayFast.packedGroup 6 0xb24235921501ca0a4c2c196d50a3e02562a28fee80ef0114916806d00c628242798e4a80db0514167806c80e70a048a1406d880e13cc0418143028a01142c488b500a6013482c832b06ba3c5201bc86b0fc200dc20e406b83220bf2034cd131e9d01460de81ce802f0f0411c95fc800320ac0288001002e1364039806b03e201b40348da1031a512c45f87e900ee2fd40f88d8924d2019c0434077800201ac028807300da07c40348da1289622e4455934f08a601dcbe68d9680ef00040358051002e01cc036807703e201a46d0944b117222ac9a78883095e4a246c44069800201ac028801700e601b403b81f1126620ac291924d26fe01a4291924d1176488c45c88ab1106136c0f8893309b202546318bf71b5632cc0b0809d0e2e15bc6ae804d067e0e6a04ad7cd12ba114c1ec92891b2a4d3c5f9407789ea07c449992090182136c6d397cd12ba114c1ec8d910abe02dc45c88bf19921fa40b0926917fa019c102406d800201ac0f880731266005c26c8051105601b45478a93078236f46d780c10a5e136c6d3895d07b236442af80b72c3222fc31587e9196e49a4033850917fa11b404a406d80a220ac036809b031a01dc6cc409b9056000400b807300da026c03581f11266014429784db0abe22e444180c900ee0a5204dcc6b00ee36ca036c00100d607c40398933002e01440368c011b4214c426d855f1b5622e44ae823d1b2901b6000806b00e624cc00b8051105601b445c88830136136c06480b117e602b45fb40b189b601b445d92231172220c04e80b9016103266c68da3015b02b494440b989b601b445f87e91172220c0f8893326fe136405c895d07b24a2465894eb18bd02e60f88d8b18c632cc93492892e6a044406a409d8a5e07c41bb809c816316f46ae80ad87b2257204ec719258212749f4409b80da22fc3f488b9110607c49bf84d917ea14cc6cc81f11b1249a499192891e36019c20890d507b2171c91d90b70ede356a036d24d27fa14bc5fa406b802e00040358b6b09b62da2035c051000201ac0398b75126620ac5b4895d16ce0f645b886250a5e2db45938077057a2c6491b94dd117202e44418b370896435491d818e80d701b40398b750e2e13d45b8800100a202b4bd5401780e602c4000893301360af400b893b0aba22e44418051105601ac6de8aa3153e30046d98da1013a36ac4ae83d92512365204ec8bf0fd202cc47188b9115614ac49183c50e0e1c6c2f285d10b9605941f1406b80d6005c04d8bf91b5e02c400089331276363479a80cb1e3501ae05880011266026c15e80171276157445f88e30fd222e4455888300a220ac0648bfd13122fd408e8bf328923cd4a1b8f1b25121054035809c823b13fc22984552f9a2fda064c0b1000224cc04d82bd002e24ec2ae88bf0fd222e4455888300a24cf49a784532f9a3d0408e931308b629fc0648d8a823b026c15e80011266005c49d855d016201442a288bf0fd20474279844f0196458a08ed2691b110326a248f351e364a2420a80970f8502c6000893301360af400b893b0aba22e4455805116ea2db458c934f015b114c0588b6881370a4c04d882b164e02ac0298051000224cc5ba801716da275c2ac88b911562da405692fd08a602c6be68128815b059c48b8b5c8137026c0009447117e1fa4028882b015a024c055944918bd02b605880af07ca02b2058c5fd00ce02b204ec09d291d02b627981548137005c000893300a22dc40f88d911e6a019c37e8205015901de29f8172805f14cc45b92c12476507403b9116802f005c017806d80d22c62017c001002e00bc0348bfd05e602dc5f940698702014200bc02f0002005c6de8b7505e602dc6ca4017852600040178017281614cc415817d1266317c04d8643037e4c9a00bc17d002e0a4a017c293000224cc058806d002e00bc27a882b00d22ff40648bf280d300044158069151e2a4c1e08dbd1cc20256a758d6080d302c400b809500da0af401784f5000224cc41580691b2a18949fb936d2d0a177c72c85d1235501a60008933057a158445f88e31176236c911806d002e01a402884f300ce20ac29980cb2d0a1c1c78d862314e629dc62f809b2eea04943109227023a0132092d4eb2eb644646ac411da65219ac95e40cb800214cc02884f300ce171c1139051067e0ce402683890196466453d40cba16e424200bc2bd000220ac5b88b2716322ad45b3862526da005ca8b40b1812602c2064c1f10c4a4fdc9b68e291cb102c6124805080db000449980b11e6a3644000806d0162032c0649446819724cc79a8bf2819322fc3f480c701260fa2058c06d163205bc4158b27015614fc9c2406d800201b45ba907b117e238c4158b2716e206dc1498b670c4a4db44ee801796d22dc42e58b750c0609b44a7818f2476294400b911680db00044998f351b2a06dc02880011266158445f87e9019602d479a882b196224cc79a8a770a66158445f87e9018e025c06580b1038606fc05988e3117a227c0be8d9114e6317c04d892b019259a498587070ef2188431186032eea54342628d8b09da0474036840b08023dda08ec4a51b1103262e3806c813753acb66406d9e6a3624279817f14a2061a00bc66924050006028806d031601444158001009a0cfc6da87a516de363c279862518ca03cc04d819711020f6447388dd12ba))) (q (ReplayFast.packedGroup 6 0x3cc7cb808100764ffc6bf80b5263e004c29087770f1a4f5207fc82b00ce03d404c81e9018e156c3f488bf07ce1eec813853104aa0a3c0be807103f203fc99d8add125a22542c040ff80fa102c7d1833b036a3e5a07ac82b01fe0954029817d0f725f7c08095c30ec203d40758ea30496134c4b040f584aa073c07a820b09f63a8a080c0ff00a65f7c04182552b86009c05c8ea301d64d2c07a40b9875e1ee43b095c30b465f7c12a824b09a6079405c40ff800a09540be80ff03aa0134080829509f65b52080c38500fa59fa07fc09904aa3e5c1c293c7009902d604c81e9016a4c7411887e281e738441c5809902fa12c48b48e0481cb0cc409187670d2a4b5c19940d789c2136c70040cd808a04ea05ecb8d09be2e72053c53303da19c40538d791a720c7c08b40a78ce220bc52884df1aa1006e828806d1f7d005619e804c80270a3c149806500260cec19a8015003605040a2922d014e085c7a140a785260a3c03280132ebe0cec02680150036050419a80530cea48b410b80bd2cfe0e240538cd309c2336205ecbbd09c22f02053c33b245a19d40a28141009a0cd418c81f906de02f44ac817109a25e7c0eb81791d2e198c0c194710a4242dc8a096a71252496c1ec818127161a8c05380cd09c2335459e8cbf174a4f7431994dc819b333c2ea8cd0814f03346678cd1197a1eac05386dc819b227466a9735197d006e149801306760134baf8319051e019402986750036198c2c580cd09b2039407b8fc106de02f4bcf84370526004c00d858b06325d7c19d804d0cea0a3c0328663019a136407280f71f820dbc05e872d029607e41d883351532035c1af8d7b03ae158cafb812d228502f665580bd1959035e14980130676006c0fc833501ad0336149801300360cd419d81f9019a035eb02959922f5033614980130762006c19d975f019a16942fa40cd851e0a4c03281f900260ec419a801b0b162a6419d975f275619d400a804d00a62b347fd8069019a3f0c0268ffb09261cec2348fb91f96269411284271e8e036c09b910e819b126c165903680d307447e0401b8cea0a4c009833b009a0cd400d8af3091d006e33a80150526004c19d804d07620cd4147806500a6006c4d4836323ee3f1c1f983d50ec610b200dc0130cea0a4c19d8335003500562038014803701344d491f723d500560028401002600540a0834d0ce90056009975f135a0014200829303f200549a58009078e19d200ac0150f161004009975f135a0a4c0fc83350676374402680050d321af41fb95e50cea49d47c0401580265d7c4d6829303f20cd419d8dd108020a3cbc483b100ca1df4b5c81e10d8a0fdca688015175e0eb48bb976910f9004e14981f9051e0194b6a80690802001406697ad135a484c3c1878101ae087c8cd80e7073e054c9108013003649d433a834b04ed035e2038068819b0a4c05f80692f5a001402689ad124d01a614981f9019a035c03480f328d6492468940f3809a5ef407980231e9d03ce195831d194901a6036829303f2102494b806881af0334147829301ae1024073c1f924263ae400f854b2306014206bc0d71e9d03965df8b13177a3e845e040d7852607e4bd680cd2daa51ac10c8d130afe492494b80910cea3a74b33927507fe035c08082270235033614981f900a6048c05f80cd24261e0c1898315055203948fe893d01220ba433a846b07fe086a072c28f268e15f4887826b0146007a05fd6d5017e24f407293472f5a40240e740e583f22f1205fc06d23fa0c3c1478065161102f60c98cae81635eb414980b104f2102c20380bf00020a542eb85d900a6492450481ad06c2001470c80e12f5a1004215843f02a2139c2fd95b704ee071405e40d5ac4a4734afe912d0196140432b9735064214bc5f040cba3822f92058c005080e386405f83f72f5a0a4c070840b00a602c47d48c8b131602b41e68f2481930a4c14a820d034502fe0228476817b39c407940b981ea0174bef91f908460132058c4bd052502b64f58152813b030415e965f10b6481426b8dc527fa300a048c43f013a28ec022806d052a024455085448123020c0a2804507320434147809d080e050c03684d90a7a53cc7a78f1504fe109c012813f021e13bc2798ae1091202b4287821106ee0242056c3c118ae316c7d68c5281230f046428c4f1666324464b8c710122194204ec145080e050c036809d049a3d3a04ec145008a027420381450286272c1498f4f00da02b406681790e6e3c5c1d98d12815b14f4203814502863d3c4e594a32eae081c14983171e2a08bc022852100da0b0c07884f3026a04fc88792130afa1e0c10c812b052e1e8404184d907fe0ef405680b90162207c914884511ba02f470889731c2502f605e862712e618ec6c08c250e820a8a05ecc231afe060486240b98cea334c6688cab21922ef2056cced0ab222e445d88bf2452236c47180ad016219d405c80bd219a2f04657818101cd02f65df89f50c5232b205cccbf177203fc65340b184de4e7413880b50c4e2de2056c8bf11c622e491480ad04de4e7405a8b7a815b336466b90cd1981027609a813f14a6050c036854515420a4c11c817481370a246894077848659fa036c06d0286051405e406d80da04fc022922d175e04d44cc827f017d01b60368145027e0ffc022922d00c601341358a0900ee) (q (ReplayFast.packedGroup 6 0x13bc036807d02920ffc0d589a9159a435c34d874b0e764ad4959807720d20c14812404980d201ec0248337010d012603d83b1000e012402b407b80d2022c03d408fa0d24094752905e81170ce4043d1990fb501ee149827f04da01a449b80070586393c046800100fa2b34928835b087606ac86b806b00ef0d941bd8e9e80d741a48128ea50856417a034c265068209941d8800700d2012608b91fd0586466420786f7099e012469983be8093012416191310fbe1d9c43481c5250e2fbc75985d509be16dc0538e0280d3099402bc00700830ebc03e82c324a2053c19a80111a2623f48fa828904f20d6c566804907820e642ea80fc801f0ce41ce4007809a001c0a5833b001d00a67a382251f71005e01989e90e8615ac150400f852a003c055804d000e003c014813902920a4c14a823f028a09ac4c1827d061205140a481a902de4b7ca1381dd067e0cc4361808f01a20f5c92281de801f013401496a7000e0cfc0a28331052a0a4c041800f04c610ec4a481ab2d02178400b873b23d1005eb3f800101f653ac92f80d4801f0134014967f2d4e001c277833f0292051414a82930106136418c826b047209ec51c801700ae198c3a580410b2201a4145806b044a3d1cb45800e80d7196c7dc8447001f122c007968080830af40008fcd2c7e422c6a792770916246a00bc2bd0002497c8e6960d2c92042c00b4029800e0524149804d052a13bc19f814504fe2824055804d0876000426c831901fe00a43a5843f256500a617a847923d5003e21b9018801b5a9cb408929085e2522005d067075607f2003c04d1faa013419d804d000e002c19f81410526051c2019689001a27bc131823904f62b0c01483e50082015c173800f00d211a43cf817a80d33ebc060405785ea1d9c29e96bc80830134003833f0282100cb44800b05260034131802904f62b0c11c89ef0082497c173800e805341cc8a4909300523f32020c0dd003d0036026968900020cfc1988067063209ac049803b0156003415e8a0d10ae216c40592050fd608b408482e70c5e003c0908287015e030c6ba93b10baa2e4c58f8531124100360269689001a0b9c00780b5120a18c4814400f88823f0481a80691fad0036b44804d05ea169c53180b5291207f2005c33f0662019c18c820700ae51ac13f82290ba6282440680010076216409b8573057a2832003c04d000e0b94175800b06e2022c7a196a712523cec03b90bf0c8e003cb40833b052609ec045800c801f1264342400d847608e44e9967f008200041758319027a2df408383d9001e04548e695fd1976032a005c04d000e0bac172800b2d4e59fc4a48f3b01a642fa005c04d001a0cc41ce4007809a0cec035804d000e098c04589292cfe5a9c149876d047209f403d968129e22184436800b01c2307457784f51cb23aa42868511036211a4896400b809a24a4b53968129e22194469886b04aa002c39d859f2386274c7548427010d002e026967f13a6497c8a4800b1f9901ee14982390eda022c131833f2cfe3d0c4e9807b0b3e10dc043cf430aaa4b1418d407ba5d2497c7e6908b090a44b2035c04d000e098c04596a722e6095403b90bf00d60d34b4087cb0ad647a2035c007009a022c19d8293047242fc17a82632cfe5a9c6ec917306620cfc043948924be45247e682bf2115001e12a804d04d6001c173800d2d1206ac080806b05120cbc70a96812d4e252479d83cf0bc221848f491b92f8e01ec2198ea880d7013400382e7001a5a24080826b015202ac051829305ce198c18c8331067e4d2c92889d906b6079c035862f073a262a035c00124be3fc403595fc8203110483185511f823f5c81a40078202001c7ab4101809a00340d582f504aa0404b40968d00ee58544a4400d887609aa003c04d05ea09547b28f631ebe3d1c7b38f510da212743a285e10ad21a042e588eb11de23c48dc85570fe2213c7ae800704da0a4c1d0832f06f20e3a003c5e104aa004c11a8233000e0a240068e55000104763d5838c82371a3423282f0822f0ec41818363050224c208ac53d0ecd044602980c4820348ac20740ff81820af4506894d24cd03d605889ac81e7075c0d140e7867e02c2063ca09190502de13d8659158502d600091cd2bfa032c92f971281330e94a838208810346ec3a4407f8512004a00ac40901ce152c327400982fa095403f933b002a03d40418053052a020407580992f5a5e244d691e3087e10ac3b481c524a2002493785188133095403f82950102020c00a80f5013201f402981e9087e1f6c1ec967f2f8e0dcc6b492cb1b0901fe00a8083013201f412a8053004e2f4c494807d00a6095414a8f8f051e3a8c13e820b0106471c1d883af04da171c20097ad000a0fdc4d691ad02ae3e6412e83cf0932218443387c1101223b47d28f971f360e1416687d3095e16c40268f93095a3e7417c8963055a49ba00ac09900fe00541c58f96802b03fc07a8dd7016e02d4312809900fe102c03380c70fd6239c07f882b01ea01f40be8f971f4643341c28015174501fe05a80ff1056019c07a809904aa07a40be808100764ffc56e807f01e6360c6eb839302be02dc20b811503f2076a079c099018e1fac473807d04aa07a40be929526d6004c30f8776816b019c04c80c70fca488c07f882b01ea01f412a81e902fa38446e9838b016e) (ReplayFast.packedGroup 6 0x95401d929907620fe421f842b2cd64ce406d81cd03b200e424d800f23760b5201bc9a901d2291201ac00d000e0b0c0a08029009600d44f78341006e4eac027820b0091013e1a093ab13de0a2443e8593053500de0068029000e012c19a834108120b0c0a0803500ce26a41a680b700264f6c2129148806b3a8c135839922920d0401a82c3006e03dc7e78fc31f76199cb0a4037a2720f02014c007058600340a0840900ce0c6414a80010526051c008807104da00a4049929901be100c01b8ecf08d2030421f842b1406151c027891b170100de4158001159a0d4486b805d01c210ac01b405d85861a6c03b873b1f8241a415c90248053003409b814705260a540a08409141208fc1358029003e09ec3cf8055880611a2025c403001901261288593158500de161835121ae2fc42338039011d00a60068137052a051c149823f003e10240a0800701be09b4135876d04f609f411c8ac3161a1e7c6028159159a100c01a90d70a6e2184404888f0052038460e4029959a10247fd8001072220ac1618319068601dc17c90351f2e3f04807906920c20264071820f28f212cc42d81eb00960722006c037000e0b0c036800d00920154a5b820300510156161806d00e5012600382c3006e01b402e843b03565a24041804907620ebc006893700f626a486b86fb14ba52dc02d956900aa076c0cf816913ee4acc1e8886110ca223c46980c10cc61b3cb448205066a01946398c45080a315463d8a57010e0d1c040405d800e0b0c01b806d00920ebc006805d214a293416189a9066a44f202ec08b296d00de00382c3001a01241d78037008a017402f8205066a0d04928801106ce162cafc858d04e5017e1f887da80bb0124006804507620ebc19a805c809301240d0800c8093001c161800d009201b404594b700be233403481f51cce11ac8f5846f2cfd022e184821c80d30a4c860827f042206ea02fc3ff0093003401b804503ea00446ef8294806f0f7c006400fa03a036483e8a07211900360248037000e1364007831909de13cc0068663057a0004506885b2cfe48141bd8945163a3094b178c16801b001c01b800d058601b421d800f135211ac8f5967f00be404a02cc0c1073231ec6398c77021a3b22006c00d009300dc00382c300da003c27784f3066a01240398059290e16346b280692f3d0126161806d0051003601b8007009213640078319001a0b0c0008293052a4e5411c90012cfd01a6139827d2bed0036149826d001901261ff803680830b0c809403780920d040248041001e022c2c5873b084e00dc14782552d4e3aa42ef84372d0210fc34e91e8806f0104045804900d2162c3ab80070586109c9d583350762003c14481a71e865a9c1f58ea9125231fc29685a52d0200dca78408b80920cd403483b1001e001c161808b17c61a84498836d0b0a5a94207408b866a0ec400382c30512022cae1830717c5022e0d3800705865a9c5f190bf12520fac49893ed06da555413e83452d02492c4a44073acfe3abc12390bf044a0b5c7dc406980920ec41d7800f000e0b0c9a5833500ba45ec014405d829e047c928934b000e0b0c4d4805d0cbe09f457a404985260104007800705860124070967f087e0f32024c04901e20a4c14a8001001e001c1618319068659fc1bd8057057a283442b883311f601a433182df052e02ecaca81210d460c6caf9900100ee4dda034c319000e003c02b804100020b0c29095c31236400439680c88093003c00382c300924d2c928967f00d60b72024c001001e001c161831906864d2c92882bd141a216c902967f00d60d941bd81d32be257cc80096370ca22fa2020c0410682012402083af001e001c1618335026601a4039923f076a1ca48878705007e34da039c00f000e0b0c34d82c317c625d407d4069866a0a24b3f81a720320fac53c8928809301041d7800f000e0b0c9a58ce5005225d48bd876701f500a6b3f8acd1e760b2c014404180820a4c000800f000e0b0cb3f837d06f6012407080612bde585c1e6840f0796302404983d280930a5414982c30632015c3b393392cd6198c05d804901e64b5a02bc00105860df41bd95f52bde585c2ea950b1811010614a8293001e001c161934b24a2010402b80e1067201aca43806880d70a54149823906c21e340d140698586244456340578cc6494414a8293000e0b0c34d80498632000415e8a0d10ae20cc16193391a5202ec14b82db2be20474af94041a696003c00382c30ece010425581a3158d0106b3f80012bea57bc2ea8eae801f001c1618049001e01b4020807b13520ec40a486fb0d361d5c19a86fb153213bc03940418586179c860830306160ca41398588801f001c161800f0082015c20791fd2331015e1d78335074e4502020c049087e0992007c049000e003c0208337233242da007c049000e0b0c2f3806900ae26a4265800e80d30994149827904da179c024807d000e0b0c727834313524944185843b06b609cc0d590d7037201aa02bd22b216d012600382c3009201b402b807b13521bec00382c3009201b402b807b00d226a2043d065206a4184a9d905e810340c48128081205901a6277806880f70d8c13f8281020901a619a83af0b1a162c52e90a9025e59ac68d877080af001c161804900da43041818efb0092001c16190c106060a4c13c827f0002)))) (q (q (ReplayFast.packedGroup 6 0x413424683bb209d000e005840b00065eb40018013001e0ebc03f8065002a00fc06440158016100403180ef001e000c1d7801300da26b419a80c700fe04cc032978904d6037cbef97690129004e0058407001e000c00580ef135226b41d78335018d003e0f780038016102c00780450016003c0318255002600540018263014600ac01f80ef0bb2175c200813d01aa022c0528699210601dc01981070aa6144c0474003805a005400580ef0026138c38186c7000200ac00783190802018c135891301d2243c03d8f5720d241ac220900f01323e5c81a906308be154caa6849903f6011c42d864720c21c4443088511eea267c03a8743000601e4282402d802a002c00985d7001e018c132805b011900560ad80138016000400780ef063210042e38063135a004c036813d1f1600540168263007e035406592750176397c2d1809d076d00b6031800b001e004c09e8f8b0056005417c806d080203bc18c826b121e029434c87df0176168c02b906b201e5534430880907ee16c482e401584ca16e402d803f0115004e015800f00260052014c033009d00560058133027a01cc02480ab01e60fdc2ce4013840e002c00083190b8e0af450696bf0455003e00581a5001603bc00984e30e06003c000840100c626a414b91ed069a06ac0ab86c706320ce404080c100824184a838f571f8241a483584410c8a215c0188f7510764f5c3a18b5525e213aa009c00f0016101c9a5925101de10044d4834d23da040c14b82bd00020c642e3806b141a2e9c42b880b1066165c11582db05b241843e883f720b9003e00780e70015003e0058407001603bc200834d135a018c0ab8001063201a49a5925102da030400781e7141a215c42d880b240a004c03582c1019e00548968d7524ba1d9c290924c802b3f0495284408027171c103822a801f071c035914680170054022800b2f5a003c009800b2daa008c014807f017e0cac18e8d5716b235545ef81e902d6354a014c01501f6003e00597ad00263d3c009800f002a01b400581f9249247f404d400f802a002c009800f006e198c0fc808500fe484c74e829d0f06024c77a400f80263d3c005807f2f9e002c00981f924261e04b338015010a03f400780911ec2071428f82bb1512145c215887c801f43bc0074015801600a4009802d007a008c2048015017e039405a89df058e402c1119040802b004c0168015001500b6005807f002607e494b96e7015e3d3a014c07f0015004e03180068017002c01a84f300c6001c38586630026004407d80370bda0a749649198802700d4005806100c600a2005c03509e6018c003809f2fce1c2c2d481ad005a130c011806f0056004408980a700ce002c52d948901da11e402e80ff002612fc2fd400b80160154896403580c600d200ac0150099039e073804c817f0b0c13680be815b02b4026406d858601b200dc2c30035004e07c8012820f0b0c16e41058026053402641038586146a080c2c3060d010e021804c81ff282400940fd853e013207dc54b00990236161808c81e708fc00940f186fe0132074c01305860f32072c2c310fd006600c801281c715b400940df84da443a06eca8d0099036e75c804c81b30b0c2c440d585860fba069c01304d20132068c201002502ee16180ba81970b0c74040c9858609b469b40c785863742062cb8b0099030e0099351009902de817804c816b09b4a3540af84da344a055c04d14da004a054ca6b0099029ea01801281431224026409384da04aa045c2c312d1021e1618e1a810b2a840264081858647da03dc27d002501de141801280e7041c026406986620132033c6930099017e11d801280bb09e40094049821e013201dc239002500e61088012806f0ba40264035800e00e4204824f006a00041498011009a053401b80f1026a04fc048810f020e3c541d1803b012601242e080e5009501265eb875b2afe28b4298850a80770a4c11f84091412046201bc03b0526001c01c8409006a0044026814d0002093c94b8113039e11ac00580671a5218bc01b898b062209cc959832d24ed00de01c8409006d00ee1ff80398076001c33d80350526004402682690092152c01e803900be098c0338185009220a401a8011009a001c2a5867b052600e4033803b00be098c089803d00de0fe421592b9023611e4109805c80cf004402680010096534c5eb83831c71017e008804d0a96044c51d8a090476007c09380ed00bb11a45164039809a152c089826d04aa11047e0800b007203b400f80c70476013e042808e809300d4008804d052600ec003867b02a64924207804905d2244401b826308563c54025868d08ca18bc17885c326a1012e2bc8000809300ec2078007006a004402682930cf643bc2d389cb1e9e3c5451d828125a647d42e1842b15ce17041788ff08077100c21d8037800e03141494035806a00a6149826d000e008c12a90570052412413190a720463a94215904c806b10ec014c0070526008c0884011864e0002007caf7216e3d82006c2c32b86040a003c007001a003c01483b1075e0b0c0a08409026e0cd4008806500e21534066828f0ae6150c141858b148e26a2014c00f001a102414a80ab07bd003e025800d081200d40148ac527fe0a2401d9299075e001c1618141026e0cd4008801f014200dc2c58d651ff6435c39d8ac527fe) (q (ReplayFast.packedGroup 5 0xe24033808908823e5c04b808e804b014c00b801f80ea1cec020800300da102406c893d00ae011c82c4003808207bc001401da00a309a00cd09520c61d1484b4017880e001a001c0730006020c013840b008201f40fc808301b6009c00f80d3010a008c02980750032201450284c30c9e03c444a8017003a181c06b80c0803b02f4004943c802f066400480588007000c00b840b004d005e2038003808202140208003004e01cc00e81f901b6034c03a801f00460064261864f112a009400b802a804b017c2ea8325009e424a00cc04101a6009c0228961003205dc13340178082009c01181f901b6193c00b804b00d6014200bc05f00c6195c00b401d8082000c013805f00e6034c03a800f0baa008c038806f064a004c0ca81bb0091000e0208085000500560cd8032800701dc02f807300ea102400a803d00563d3c2ea84ef005200fc001804b009a19bc35380651ee50056020807700ea102426c805f00e607c4a2388bd117222ec45f88fb1086488c3f481f9020a3d3c059805d00b600a40268f61087e00742a28043004a3eb40cd80a100720052014c0410eaa03440358045023e014200ec041006200a400e81f90096151421f84271226010c893802f03b605e4016407780820214020805f00ea003c2ea840920aa0c94009819501520126024906680eb5eb4020405980a6308c6138c250c0e1b6484f400180020162039c0012ea101ae00080cc80d30004075406780021d42032c0010219018e000844880c300040d3405f80020f0202dc0010de5015e000825680ab00047ff404f8002311a026c0011c19012e000839880930004384404780021f52013c001004d01060008294807f0004594403d80022cca01dc00118f900de0008b2c806b000464840338002313a018c001192d00b60008c5a8057000459840298002275200ec00113a1005e0008c6e802b0004621401380023122008c00118ad003e0008c8e8017000463b400396560006005840b001600140078003001603d4000807f017e249a007c003001603d42038001000607e4909800f009216bc8fe91830189003e00181ce8003002c20580030016003c1ac8003001600140a8840100c60954000801101ea00ac82b90472092021c1be90a7007647a42f09022801f002c203800300560414005800506b20124007805f00ba02b41558ab8801f000c0a8800b06b20124007824f0162100400980dd002a030c3c980b6802b018c135800b000602c412a801d061a00e402583a91eae00a42204013945a29bc72f400f8016000c200806304aa078c82490a7000a411c82b905902a207043a2801723d2414c2b585df0f96) (ReplayFast.packedGroup 4 0xdc00583b1000e01ccbd68005135a00ac0088013007a570c2d185bf2fbe005426f8b3b2b060032009c041002200040058053000e5eb40158005000601cc01b80190ce2137c8358b3b071200b4284804a8023014c00b800b8002000c005802700ea00ac007c32b0045002e0208001006e017c001801f007a6084025800b00560cac2ea889d007d002e000801f01c200f2000c04100a6003c03a800106320ec400385c7000a26b400580110026006c2d183f700a9006e0208053001e01d400083190762001c2e38005135a002c00880130062138401d401380be07c400191ed0fbe042c04384750061004602080530002001c0028003001e00d4ae197df0022003419a8101008a004c025829906de40d200ad1ed0e021f7a005c053002e00060208075001e000c000802700465b5419580308003010403a800f00be000c26c806d081213bc49e80470036002ca2388bd11f60054c10804b01ee000200ac05f002a00c2005c041006a002cc1080f70095003e020805300be000c03a802500520ebc00385c7080200144d6828502ae0ee419a802d018e02944d4804500960e24834906b206a239433586710e8607fc430940f2a12003a016c0530816001a014c04100e6000c0138023008e07e403780710c9e048c90980e300d21e0c02583150752))) (q (ReplayFast.packedGroup 3 0x248c0801d0023010400880012f5a00240078c288023010400180010016014c0039181000a5eb4004800f185a003600680b900c23a8a007c04100160cd402980072f5a26b40028003008a01aca4e89a880170104000802100160044195800280170104000802100220104000800b00fa000c03a831d19ca2d62005c04100020084001800f00820004004800b0042000c0398027004601bc03a831d2daa30b40718d568023008c013400b8082000401080030016003e0078026801701040058001001200840018073004e008c037831d002216a40718d54802301d4614400b8002014c8c080028003010400180530002) (q (ReplayFast.packedGroup 2 0xc00680410002014c0058021000e5eb44d6800500060cd435e8009173a17a45cb40098082004400a80130002014c0058007000a000c004800f001a30aa00ac00100a6002c003800500060e1cbd1401380820004029800b000e0014001800d00820004029800b0042001cbd689ad000a000c19a86bd001e) (ReplayFast.packedGroup 1 0xa0104004800100a65eb40019181002a2e62002c0410002014c0058007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37831 : (runProg 6 (evenMask 217) (s37831,get4 s37831 0) p37831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7166,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4368,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5147,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2757,(R Z5860 u120 120),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z225 65),Z3668,(R (R Z7267 u18 18) u82 82),(R u65 Z225 65)⟩,⟨(R u88 Z1162 88),Z4530,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2138,(R Z5405 u120 120),Z2138,Z2138⟩,⟨Z2988,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2988,Z2988⟩⟩,⟨⟨Z484,Z3863,Z7682,Z484⟩,⟨Z1366,(R Z4718 u112 112),Z1366,Z1366⟩,⟨Z2317,(R Z5539 u120 120),Z2317,Z2317⟩,⟨Z3116,Z6591,Z3116,Z3116⟩⟩,⟨⟨Z685,Z4138,Z685,Z685⟩,⟨Z1515,(R (R (R Z4885 u72 72) u106 106) u112 112),Z1515,Z1515⟩,⟨(R u113 Z2532 113),(R Z5703 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),Z6873,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R (R Z7189 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u20 Z978 20),(R Z4410 u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u102 Z1906 102),Z5186,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2808 63),(R (R Z5962 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3722,(R (R Z7291 u18 18) u82 82),(R u102 Z282 102)⟩,⟨Z1259,Z4550,Z1259,Z1259⟩,⟨Z2154,Z5430,Z2154,Z2154⟩,⟨(R Z3017 u106 106),(R (R Z6219 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3884,(R Z7724 u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u20 Z1399 20),(R Z4766 u72 72),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2348,(R Z5574 u120 120),Z2348,Z2348⟩,⟨(R u63 Z3139 63),Z6672,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z708,(R Z4176 u112 112),Z708,Z708⟩,⟨Z1606,Z5075,Z1606,Z1606⟩,⟨(R u113 Z2572 113),(R Z5737 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3264,(R (R Z6913 u18 18) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R (R Z7224 u18 18) u82 82),(R u65 Z70 65)⟩,⟨Z1058,Z4450,Z1058,Z1058⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5339,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2912,Z6084,Z2912,Z2912⟩⟩,⟨⟨Z354,Z3762,Z7449,Z354⟩,⟨Z1287,(R Z4649 u106 106),Z1287,Z1287⟩,⟨Z2210,(R Z5487 u103 103),Z2210,Z2210⟩,⟨(R u127 Z3062 127),Z6435,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z3994 u72 72),Z7765,(R u76 Z605 76)⟩,⟨(R u76 Z1439 76),(R Z4814 u72 72),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2384,Z5606,Z2384,Z2384⟩,⟨Z3186,(R Z6720 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z734 15),Z4292,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5100,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z5817 u103 103) u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R (R (R Z7242 u18 18) u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4496,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2102,(R Z5366 u106 106),Z2102,Z2102⟩,⟨(R u113 Z2958 113),Z6148,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3828,(R Z7638 u94 94),(R u65 Z440 65)⟩,⟨(R Z1313 u18 18),Z4676,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2254,(R Z5518 u120 120),Z2254,Z2254⟩,⟨Z3095,(R Z6528 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4034 u72 72) u112 112),Z7841,(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R (R Z4846 u72 72) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2479 u40 40),(R Z5660 u120 120),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3225 u94 94),(R (R Z6760 u18 18) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),Z4320,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5126,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),(R Z5842 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3380,(R Z7118 u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R (R Z7173 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u20 Z922 20),Z4376,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5171 u103 103),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2775,(R Z5865 u112 112),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R (R Z7279 u18 18) u82 82),(R u65 Z233 65)⟩,⟨(R u88 Z1210 88),(R Z4538 u112 112),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2142,(R Z5409 u120 120),Z2142,Z2142⟩,⟨Z2992,(R (R Z6198 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z491,Z3869,Z7687,Z491⟩,⟨Z1375,(R Z4726 u120 120),Z1375,Z1375⟩,⟨Z2326,(R Z5561 u103 103),Z2326,Z2326⟩,⟨Z3120,Z6611,Z3120,Z3120⟩⟩,⟨⟨Z689,Z4145,Z689,Z689⟩,⟨Z1519,(R (R Z4890 u72 72) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2536 113),(R (R Z5725 u103 103) u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3252 127),Z6891,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R (R Z7194 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z4416,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5190 u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2824 63),Z5991,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3729,(R Z7348 u94 94),(R u102 Z292 102)⟩,⟨Z1264,(R (R Z4624 u103 103) u106 106),Z1264,Z1264⟩,⟨Z2159,(R Z5447 u106 106),Z2159,Z2159⟩,⟨(R u63 Z3025 63),(R (R Z6224 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3914,Z7733,(R u79 Z551 79)⟩,⟨Z1407,(R (R Z4792 u72 72) u106 106),Z1407,Z1407⟩,⟨Z2354,Z5579,Z2354,Z2354⟩,⟨(R u127 Z3152 127),Z6683,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4184,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1629,(R Z5081 u106 106),Z1629,Z1629⟩,⟨Z2594,Z5741,Z2594,Z2594⟩,⟨(R u63 Z3268 63),Z6929,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z7228 u18 18) u82 82),(R u1 Z92 1)⟩,⟨Z1065,(R Z4458 u120 120),Z1065,Z1065⟩,⟨Z1990,(R Z5348 u112 112),Z1990,Z1990⟩,⟨(R u49 Z2927 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3769,Z7572,(R (R Z377 u24 24) u40 40)⟩,⟨Z1292,(R Z4656 u106 106),Z1292,Z1292⟩,⟨Z2223,(R (R Z5491 u106 106) u120 120),Z2223,Z2223⟩,⟨Z3073,Z6472,Z3073,Z3073⟩⟩,⟨⟨(R u76 Z610 76),(R Z4002 u72 72),Z7793,(R u76 Z610 76)⟩,⟨Z1456,(R Z4820 u72 72),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5634 u106 106) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3197,(R Z6737 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z741 15),(R Z4301 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R Z5107 u103 103),Z1712,Z1712⟩,⟨Z2652,(R (R Z5821 u103 103) u106 106),Z2652,Z2652⟩,⟨Z3323,(R (R Z7048 u18 18) u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3639,(R (R (R Z7246 u18 18) u82 82) u94 94),(R u20 Z147 20)⟩,⟨(R u88 Z1118 88),(R Z4504 u120 120),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2108,Z5371,Z2108,Z2108⟩,⟨Z2971,Z6159,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z449 65),Z3832,(R Z7642 u94 94),(R u65 Z449 65)⟩,⟨Z1324,Z4688,Z1324,Z1324⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5524 u103 103),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3100,Z6548,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z645 79),(R Z4042 u72 72),Z7847,(R u79 Z645 79)⟩,⟨Z1503,(R (R Z4852 u72 72) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R Z5686 u103 103),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3229 u94 94),Z6777,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4342 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),Z5132,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2727 113),(R Z5846 u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3395,(R Z7124 u94 94),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R (R Z7178 u18 18) u82 82),(R u65 Z19 65)⟩,⟨Z960,(R Z4390 u103 103),Z960,Z960⟩,⟨Z1871,(R (R Z5175 u106 106) u120 120),Z1871,Z1871⟩,⟨Z2788,(R (R Z5870 u112 112) u120 120),Z2788,Z2788⟩⟩,⟨⟨Z244,Z3699,(R (R Z7283 u18 18) u82 82),Z244⟩,⟨(R (R u88 (R Z1232 u72 72) 88) u120 120),(R Z4542 u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120)⟩,⟨Z2146,(R Z5414 u112 112),Z2146,Z2146⟩,⟨Z3004,(R (R Z6204 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z502,Z3875,(R Z7692 u94 94),Z502⟩,⟨Z1389,(R Z4752 u72 72),Z1389,Z1389⟩,⟨Z2338,(R Z5565 u103 103),Z2338,Z2338⟩,⟨Z3124,Z6619,Z3124,Z3124⟩⟩,⟨⟨Z693,(R Z4160 u103 103),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4897 u72 72),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z5729 u103 103) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),(R (R Z6902 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R (R Z7200 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z1025,Z4420,Z1025,Z1025⟩,⟨(R u102 Z1958 102),Z5328,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6015,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z302 15),Z3742,Z7361,(R u15 Z302 15)⟩,⟨Z1273,(R Z4632 u103 103),Z1273,Z1273⟩,⟨Z2192,(R Z5456 u103 103),Z2192,Z2192⟩,⟨Z3042,(R (R Z6231 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z593 76),Z3950,Z7754,(R u76 Z593 76)⟩,⟨(R u76 Z1423 76),(R Z4797 u72 72),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2361,(R Z5583 u112 112),Z2361,Z2361⟩,⟨(R u127 Z3163 127),Z6691,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4258,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u88 Z1650 88),(R Z5085 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2610 49),Z5745,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3272 63),Z7024,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R (R Z7233 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z1074,Z4466,Z1074,Z1074⟩,⟨(R Z2002 u40 40),Z5352,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),Z6120,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3810,Z7593,(R u1 Z414 1)⟩,⟨Z1300,(R (R Z4660 u106 106) u112 112),Z1300,Z1300⟩,⟨Z2237,(R Z5504 u112 112),Z2237,Z2237⟩,⟨Z3085,(R Z6495 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z614 76),(R Z4008 u72 72),Z7814,(R u76 Z614 76)⟩,⟨Z1473,(R Z4825 u72 72),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5640 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,(R (R Z6749 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),Z4305,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u36 36),(R Z5112 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u20 Z2660 20),(R Z5831 u103 103),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3327,(R (R Z7052 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3645,(R (R Z7253 u18 18) u82 82),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1151 u24 24),Z4512,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2125,(R Z5396 u103 103),Z2125,Z2125⟩,⟨Z2978,(R (R Z6172 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z459,Z3849,Z7651,Z459⟩,⟨(R Z1337 u94 94),(R Z4698 u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u76 Z2278 76),(R Z5529 u120 120),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3108,Z6559,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),Z4125,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,(R (R Z4856 u72 72) u120 120),Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R (R Z5690 u106 106) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3235 63),(R Z6834 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4352,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5137,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2738 113),(R (R Z5850 u106 106) u120 120),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3418,Z7133,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R (R Z7184 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R Z965 u84 84),Z4404,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1893 u38 38),Z5181,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),(R (R Z5886 u18 18) u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z261,Z3708,(R (R Z7287 u18 18) u82 82),Z261⟩,⟨Z1236,Z4546,Z1236,Z1236⟩,⟨Z2150,(R Z5424 u106 106),Z2150,Z2150⟩,⟨Z3013,(R (R Z6214 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z525 15),Z3879,(R Z7719 u94 94),(R u15 Z525 15)⟩,⟨Z1394,(R Z4757 u72 72),Z1394,Z1394⟩,⟨Z2343,(R (R Z5569 u106 106) u120 120),Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z6659,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,Z4168,Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4901 u72 72) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z5733 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),(R (R Z6907 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R (R Z7219 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z1051,(R Z4438 u103 103),Z1051,Z1051⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5335,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6036 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3758,(R Z7423 u94 94),(R u15 Z320 15)⟩,⟨Z1282,(R (R Z4640 u103 103) u120 120),Z1282,Z1282⟩,⟨Z2199,Z5462,Z2199,Z2199⟩,⟨(R u127 Z3051 127),Z6328,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z3978 u72 72),Z7758,(R u76 Z601 76)⟩,⟨(R u76 Z1430 76),(R (R Z4806 u72 72) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2370 u38 38),(R Z5595 u120 120),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3175,Z6703,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),Z4266,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5094 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R Z5749 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3294 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R (R Z7237 u18 18) u82 82),(R u65 Z118 65)⟩,⟨Z1085,(R Z4482 u103 103),Z1085,Z1085⟩,⟨Z2089,(R Z5360 u120 120),Z2089,Z2089⟩,⟨(R u113 Z2952 113),Z6132,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3817,Z7631,(R u1 Z424 1)⟩,⟨(R Z1309 u18 18),(R (R Z4664 u106 106) u120 120),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2242,Z5508,Z2242,Z2242⟩,⟨Z3091,(R Z6515 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z618,(R (R Z4024 u72 72) u106 106),Z7836,Z618⟩,⟨Z1493,(R Z4836 u72 72),Z1493,Z1493⟩,⟨(R Z2475 u40 40),(R Z5655 u103 103),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3214,(R (R Z6754 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z749 79),Z4310,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z5120 u106 106),Z1765,Z1765⟩,⟨(R u100 Z2687 100),(R Z5838 u106 106),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3372,Z7108,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3661,(R (R Z7260 u18 18) u82 82),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),(R Z4524 u103 103),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2133 u106 106),(R (R Z5400 u106 106) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2982,(R (R Z6186 u18 18) u82 82),Z2982,Z2982⟩⟩,⟨⟨(R Z480 u12 12),Z3859,Z7674,(R Z480 u12 12)⟩,⟨Z1341,(R (R Z4710 u112 112) u120 120),Z1341,Z1341⟩,⟨Z2303,(R Z5535 u106 106),Z2303,Z2303⟩,⟨Z3112,Z6572,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z660 79),Z4130,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1511,(R (R (R Z4880 u72 72) u103 103) u120 120),Z1511,Z1511⟩,⟨(R u113 Z2528 113),(R Z5695 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3241 63),Z6844,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4360 u120 120),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5143,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2745 113),(R Z5854 u120 120),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3455,Z7159,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,Z7167,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4370,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5165 u103 103) u106 106),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2764,(R Z5861 u120 120),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R (R Z7269 u18 18) u82 82),(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),Z4534,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2139,Z5406,Z2139,Z2139⟩,⟨Z2989,(R (R Z6194 u18 18) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R Z485 u12 12),Z3864,Z7683,(R Z485 u12 12)⟩,⟨Z1369,(R Z4720 u112 112),Z1369,Z1369⟩,⟨Z2318,Z5540,Z2318,Z2318⟩,⟨Z3117,Z6595,Z3117,Z3117⟩⟩,⟨⟨Z686,Z4140,Z686,Z686⟩,⟨Z1516,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2533 113),(R Z5704 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),Z6880,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R (R Z7190 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u20 Z979 20),(R Z4411 u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1923 u103 103),(R (R Z5187 u112 112) u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z2811 63),(R (R Z5963 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3724,(R (R Z7292 u18 18) u82 82),(R u102 Z283 102)⟩,⟨Z1260,Z4551,Z1260,Z1260⟩,⟨Z2155,(R Z5436 u106 106),Z2155,Z2155⟩,⟨Z3018,(R (R Z6220 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3885,(R Z7726 u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,(R Z4767 u72 72),Z1401,Z1401⟩,⟨Z2349,Z5576,Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6675,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z710,(R Z4178 u120 120),Z710,Z710⟩,⟨Z1619,Z5076,Z1619,Z1619⟩,⟨(R u113 Z2573 113),Z5738,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3265 63),(R (R Z6914 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3589,(R (R Z7225 u18 18) u82 82),(R Z87 u82 82)⟩,⟨Z1059,Z4452,Z1059,Z1059⟩,⟨(R u102 Z1970 102),(R Z5344 u103 103),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2914 49),Z6087,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3763,Z7475,(R Z374 u24 24)⟩,⟨Z1288,(R Z4652 u106 106),Z1288,Z1288⟩,⟨Z2211,(R Z5488 u106 106),Z2211,Z2211⟩,⟨(R u127 Z3063 127),(R Z6452 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z3996 u72 72),Z7767,(R u76 Z606 76)⟩,⟨(R Z1442 u84 84),(R Z4815 u72 72),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u102 Z2394 102),(R (R Z5628 u103 103) u112 112),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3194,Z6727,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z735 15),Z4296,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5102,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z5818 u103 103) u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,(R (R Z7043 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R (R (R Z7243 u18 18) u82 82) u94 94),(R u65 Z130 65)⟩,⟨(R u88 Z1105 88),(R Z4498 u112 112),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2104,Z5367,Z2104,Z2104⟩,⟨Z2965,Z6152,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R Z7639 u94 94),(R u65 Z441 65)⟩,⟨(R Z1314 u18 18),(R Z4680 u112 112),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2263 u36 36),Z5519,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3096,Z6535,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4036 u72 72) u112 112),Z7843,(R u15 Z630 15)⟩,⟨Z1499,(R Z4847 u72 72),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z5661,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3226 u94 94),(R (R Z6761 u18 18) u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z755 79),Z4322,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),Z5127,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2712 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3392,(R Z7119 u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R (R Z7175 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u20 Z925 20),Z4377,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5172 u106 106),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2776 u38 38),(R Z5867 u120 120),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R (R Z7280 u18 18) u82 82),(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z4539 u112 112),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2143,Z5411,Z2143,Z2143⟩,⟨Z2995,(R (R Z6199 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z496 76),Z3871,(R Z7688 u94 94),(R u76 Z496 76)⟩,⟨Z1376,(R Z4728 u120 120),Z1376,Z1376⟩,⟨Z2328,(R (R Z5562 u103 103) u112 112),Z2328,Z2328⟩,⟨Z3121,Z6612,Z3121,Z3121⟩⟩,⟨⟨Z690,Z4146,Z690,Z690⟩,⟨Z1520,(R Z4892 u72 72),Z1520,Z1520⟩,⟨(R u113 Z2537 113),(R Z5726 u103 103),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),Z6895,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R (R Z7197 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z4417,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5191 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2826 63),Z5999,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3733,(R Z7350 u94 94),(R u102 Z293 102)⟩,⟨Z1265,(R Z4626 u103 103),Z1265,Z1265⟩,⟨Z2162,(R Z5450 u112 112),Z2162,Z2162⟩,⟨(R u63 Z3031 63),(R (R Z6227 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3926,Z7735,(R u79 Z555 79)⟩,⟨(R u20 Z1409 20),(R Z4793 u72 72),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2355,Z5580,Z2355,Z2355⟩,⟨(R u127 Z3153 127),Z6684,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,Z4186,Z719,Z719⟩,⟨(R Z1630 u24 24),Z5082,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),Z5742,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3269 63),(R Z6982 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R (R Z7229 u18 18) u82 82),(R u1 Z100 1)⟩,⟨Z1070,(R Z4460 u120 120),Z1070,Z1070⟩,⟨(R Z1998 u40 40),(R Z5349 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2929 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3771,(R Z7578 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1294,(R (R Z4657 u106 106) u112 112),Z1294,Z1294⟩,⟨Z2229,(R Z5492 u106 106),Z2229,Z2229⟩,⟨Z3079,Z6474,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z611 76),(R Z4004 u72 72),Z7796,(R u76 Z611 76)⟩,⟨Z1468,(R (R Z4822 u72 72) u112 112),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5635 u106 106) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,Z6742,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),(R Z4302 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5108 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u20 Z2654 20),(R (R Z5822 u103 103) u106 106),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3324,(R (R Z7049 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3641,(R (R (R Z7247 u18 18) u82 82) u94 94),(R u20 Z153 20)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4506,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2109,Z5372,Z2109,Z2109⟩,⟨Z2972,Z6163,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z450 65),Z3842,Z7646,(R u65 Z450 65)⟩,⟨Z1330,Z4692,Z1330,Z1330⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5525 u106 106),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3101,Z6551,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z646 79),(R Z4044 u72 72),Z7848,(R u79 Z646 79)⟩,⟨Z1504,(R Z4853 u72 72),Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R Z5687 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3232 63),Z6778,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4343 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),(R Z5134 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2731 113),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3397,(R Z7127 u94 94),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R (R Z7180 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z961,(R Z4392 u103 103),Z961,Z961⟩,⟨Z1885,(R Z5176 u106 106),Z1885,Z1885⟩,⟨(R u102 Z2789 102),(R Z5871 u112 112),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z247,Z3701,(R (R Z7284 u18 18) u82 82),Z247⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z4543 u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨Z2147,(R Z5415 u120 120),Z2147,Z2147⟩,⟨Z3006,(R (R Z6210 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R Z510 u106 106),Z3876,(R Z7693 u94 94),(R Z510 u106 106)⟩,⟨Z1390,(R Z4753 u72 72),Z1390,Z1390⟩,⟨Z2339,(R Z5566 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3125 63),Z6623,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,(R Z4161 u106 106),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z5730 u103 103),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),(R (R Z6904 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R (R Z7215 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z1045,Z4422,Z1045,Z1045⟩,⟨(R u102 Z1959 102),Z5329,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2870,Z6016,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z305 15),Z3745,Z7387,(R u15 Z305 15)⟩,⟨Z1274,(R (R Z4634 u103 103) u112 112),Z1274,Z1274⟩,⟨Z2193,Z5458,Z2193,Z2193⟩,⟨(R u127 Z3045 127),(R (R Z6232 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z594 76),Z3954,Z7755,(R u76 Z594 76)⟩,⟨Z1424,(R Z4798 u72 72),Z1424,Z1424⟩,⟨Z2364,(R Z5584 u120 120),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6695,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4259,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u88 Z1652 88),Z5086,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2621 113),Z5746,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3273 63),Z7027,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R (R Z7234 u18 18) u82 82),(R u65 Z115 65)⟩,⟨Z1075,Z4468,Z1075,Z1075⟩,⟨Z2083,(R Z5355 u103 103),Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R Z6127 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3813,Z7599,(R u1 Z415 1)⟩,⟨Z1301,(R (R Z4661 u106 106) u120 120),Z1301,Z1301⟩,⟨Z2238,(R Z5505 u112 112),Z2238,Z2238⟩,⟨Z3086,(R Z6496 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4018 u72 72) u103 103),Z7817,(R u76 Z615 76)⟩,⟨Z1490,(R Z4827 u72 72),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5648 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,(R (R Z6751 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z746 79),Z4306,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1737 u38 38),Z5113,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u20 Z2662 20),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3352,Z7058,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z194,Z3647,(R (R Z7254 u18 18) u82 82),Z194⟩,⟨(R Z1153 u24 24),(R Z4521 u103 103),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2128,(R Z5397 u106 106),Z2128,Z2128⟩,⟨Z2979,(R (R Z6176 u18 18) u82 82),Z2979,Z2979⟩⟩,⟨⟨Z465,Z3854,Z7663,Z465⟩,⟨(R Z1338 u82 82),(R Z4700 u120 120),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5530,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3109,Z6563,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z657 79),Z4126,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1508,(R Z4857 u72 72),Z1508,Z1508⟩,⟨(R u113 Z2525 113),(R Z5691 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R Z6835 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4356 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1846 100),(R Z5140 u103 103),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2739 113),(R (R Z5851 u106 106) u120 120),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3420,Z7134,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R (R Z7185 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z4406 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5183 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),Z5918,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3710,(R (R Z7288 u18 18) u82 82),(R Z270 u38 38)⟩,⟨Z1238,Z4547,Z1238,Z1238⟩,⟨Z2151,(R Z5427 u112 112),Z2151,Z2151⟩,⟨(R Z3014 u106 106),(R (R Z6215 u18 18) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z530 15),Z3880,(R Z7720 u94 94),(R u15 Z530 15)⟩,⟨Z1395,(R (R Z4761 u72 72) u106 106),Z1395,Z1395⟩,⟨Z2344,(R Z5570 u106 106),Z2344,Z2344⟩,⟨(R u63 Z3136 63),Z6660,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z702,Z4170,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4902 u72 72) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z5734 u106 106) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3261 127),(R (R Z6908 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R (R Z7221 u18 18) u82 82),(R u65 Z62 65)⟩,⟨Z1052,(R Z4440 u103 103),Z1052,Z1052⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5336 u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6063,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,Z7426,(R u79 Z340 79)⟩,⟨Z1283,(R Z4642 u103 103),Z1283,Z1283⟩,⟨Z2203,(R (R Z5481 u103 103) u106 106),Z2203,Z2203⟩,⟨(R u127 Z3056 127),(R Z6406 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z3980 u72 72),Z7759,(R u76 Z602 76)⟩,⟨(R u76 Z1432 76),(R Z4807 u72 72),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2373 u38 38),(R Z5601 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3177,Z6713,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),(R Z4282 u103 103),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z5750 u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3297 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R (R (R Z7238 u18 18) u82 82) u94 94),(R u65 Z126 65)⟩,⟨Z1086,(R Z4484 u103 103),Z1086,Z1086⟩,⟨Z2090,Z5361,Z2090,Z2090⟩,⟨(R u113 Z2953 113),Z6136,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3823,(R Z7634 u94 94),(R u1 Z426 1)⟩,⟨(R Z1310 u18 18),(R Z4666 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2243,Z5510,Z2243,Z2243⟩,⟨Z3092,(R Z6519 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z619 15),(R Z4028 u72 72),Z7837,(R u15 Z619 15)⟩,⟨(R Z1494 u94 94),(R Z4837 u72 72),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2476 u40 40),(R Z5656 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3215,(R (R Z6756 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z750 79),Z4312,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1782,(R Z5123 u112 112),Z1782,Z1782⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z5839 u106 106) u112 112),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3375,Z7112,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3663,(R (R Z7261 u18 18) u82 82),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),(R Z4526 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),(R Z5401 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2983,(R (R Z6188 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨(R Z481 u12 12),Z3860,Z7677,(R Z481 u12 12)⟩,⟨Z1357,(R (R Z4712 u112 112) u120 120),Z1357,Z1357⟩,⟨Z2304,Z5536,Z2304,Z2304⟩,⟨Z3113,Z6584,Z3113,Z3113⟩⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,⟨Z1512,(R (R Z4882 u72 72) u103 103),Z1512,Z1512⟩,⟨(R u113 Z2529 113),(R Z5698 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3242 63),Z6847,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4362,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1853 100),(R Z5144 u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2750,Z5856,Z2750,Z2750⟩,⟨Z3456,Z7161,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z7169,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4372,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1860 100),(R Z5166 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2766,(R (R Z5863 u112 112) u120 120),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R (R Z7271 u18 18) u82 82),(R u65 Z227 65)⟩,⟨Z1167,Z4536,Z1167,Z1167⟩,⟨Z2140,Z5407,Z2140,Z2140⟩,⟨Z2990,(R (R Z6195 u18 18) u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z486 76),Z3866,Z7684,(R u76 Z486 76)⟩,⟨Z1370,(R Z4722 u120 120),Z1370,Z1370⟩,⟨Z2319,Z5541,Z2319,Z2319⟩,⟨Z3118,Z6596,Z3118,Z3118⟩⟩,⟨⟨Z687,Z4142,Z687,Z687⟩,⟨Z1517,(R (R Z4887 u72 72) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2534 113),(R Z5706 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),Z6881,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R (R (R Z7191 u18 18) u82 82) u94 94),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),(R Z4412 u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5188 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2814 63),(R (R Z5964 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z290,Z3725,Z7333,Z290⟩,⟨Z1261,Z4552,Z1261,Z1261⟩,⟨Z2156,Z5441,Z2156,Z2156⟩,⟨(R u63 Z3023 63),(R (R Z6222 u18 18) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3886,(R Z7729 u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u20 Z1403 20),(R Z4785 u72 72),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2351,(R Z5577 u112 112),Z2351,Z2351⟩,⟨Z3149,Z6676,Z3149,Z3149⟩⟩,⟨⟨Z712,(R Z4180 u120 120),Z712,Z712⟩,⟨(R Z1627 u24 24),Z5077,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),(R Z5739 u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),(R (R Z6915 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R (R Z7226 u18 18) u82 82),Z88⟩,⟨Z1063,(R Z4454 u112 112),Z1063,Z1063⟩,⟨(R u102 Z1975 102),(R Z5345 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2920 49),Z6088,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3764,Z7485,(R Z375 u40 40)⟩,⟨Z1289,(R Z4653 u106 106),Z1289,Z1289⟩,⟨Z2212,(R Z5489 u106 106),Z2212,Z2212⟩,⟨Z3068,Z6456,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z607 76),(R Z3998 u72 72),Z7783,(R u76 Z607 76)⟩,⟨Z1447,(R (R Z4818 u72 72) u103 103),Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5632 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3195,Z6728,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z736 15),(R Z4298 u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5103,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R (R Z5819 u103 103) u106 106) u112 112),Z2645,Z2645⟩,⟨Z3320,(R (R Z7045 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3635,(R (R (R Z7244 u18 18) u82 82) u94 94),Z139⟩,⟨(R u88 Z1106 88),(R Z4500 u112 112),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2105,(R Z5369 u112 112),Z2105,Z2105⟩,⟨Z2968,Z6155,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R Z7640 u94 94),(R u65 Z446 65)⟩,⟨Z1317,(R Z4682 u120 120),Z1317,Z1317⟩,⟨(R (R Z2264 u12 12) u36 36),Z5520,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3097,Z6539,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4038 u72 72) u120 120),Z7845,(R u15 Z631 15)⟩,⟨Z1501,(R Z4848 u72 72),Z1501,Z1501⟩,⟨(R u49 Z2510 49),Z5662,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3227 u94 94),(R (R Z6762 u18 18) u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4340 u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z5130 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2717 49),(R (R Z5844 u106 106) u120 120),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3393,(R Z7122 u94 94),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R (R Z7176 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),Z4378,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1864 100),(R Z5173 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2778 u38 38),Z5868,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3688,(R (R Z7281 u18 18) u82 82),(R u65 Z238 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R Z4540 u112 112),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2144,(R (R Z5412 u112 112) u120 120),Z2144,Z2144⟩,⟨Z2998,(R (R Z6200 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z497 76),Z3873,(R Z7689 u94 94),(R u76 Z497 76)⟩,⟨Z1382,Z4730,Z1382,Z1382⟩,⟨Z2329,(R (R Z5563 u103 103) u120 120),Z2329,Z2329⟩,⟨Z3122,Z6615,Z3122,Z3122⟩⟩,⟨⟨Z691,Z4148,Z691,Z691⟩,⟨Z1521,(R Z4893 u72 72),Z1521,Z1521⟩,⟨(R u113 Z2538 113),(R Z5727 u103 103),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),Z6896,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R (R Z7198 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z4418,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u102 Z1955 102),Z5192,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2847 127),Z6008,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u72 72),Z3735,(R Z7352 u94 94),(R Z294 u72 72)⟩,⟨Z1267,(R Z4628 u103 103),Z1267,Z1267⟩,⟨Z2189,(R Z5451 u120 120),Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R (R Z6228 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3943 u103 103),Z7742,(R u79 Z556 79)⟩,⟨(R u20 Z1412 20),(R (R Z4795 u72 72) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2358,(R (R Z5581 u112 112) u120 120),Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6685,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4188,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1631 u24 24),Z5083,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R Z5743 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3270 63),(R Z6987 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R (R Z7230 u18 18) u82 82),(R u1 Z101 1)⟩,⟨Z1071,Z4462,Z1071,Z1071⟩,⟨(R Z1999 u40 40),Z5350,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2930 49),Z6108,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3773,(R Z7582 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1295,(R (R Z4658 u106 106) u112 112),Z1295,Z1295⟩,⟨Z2231,(R Z5493 u106 106),Z2231,Z2231⟩,⟨Z3080,Z6476,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z612 76),(R Z4006 u72 72),Z7804,(R u76 Z612 76)⟩,⟨Z1470,(R (R Z4823 u72 72) u120 120),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,Z6744,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z743 79),(R Z4303 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5110,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u20 Z2656 20),(R (R Z5824 u103 103) u112 112),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3325,(R (R Z7050 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3642,(R (R Z7251 u18 18) u82 82),(R (R Z163 u12 12) u36 36)⟩,⟨Z1129,Z4508,Z1129,Z1129⟩,⟨Z2121,(R (R Z5390 u103 103) u106 106),Z2121,Z2121⟩,⟨Z2976,Z6164,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),Z3847,Z7647,(R u65 Z452 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4694 u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u100 Z2276 100),Z5526,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3105,Z6552,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z647 79),(R Z4046 u72 72),Z7849,(R u79 Z647 79)⟩,⟨Z1505,(R Z4854 u72 72),Z1505,Z1505⟩,⟨(R u49 Z2520 49),(R Z5688 u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3233 63),Z6819,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4344 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1801 100),(R Z5135 u120 120),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2732 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3399,Z7131,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R (R Z7182 u18 18) u82 82),(R u65 Z21 65)⟩,⟨Z962,(R Z4396 u106 106),Z962,Z962⟩,⟨Z1886,(R Z5177 u106 106),Z1886,Z1886⟩,⟨(R u102 Z2796 102),(R Z5872 u120 120),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z249,Z3703,(R (R Z7285 u18 18) u82 82),Z249⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R Z4544 u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨Z2148,(R Z5416 u120 120),Z2148,Z2148⟩,⟨Z3009,(R (R Z6211 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z512,Z3877,(R Z7696 u94 94),Z512⟩,⟨Z1392,(R Z4754 u72 72),Z1392,Z1392⟩,⟨Z2340,(R Z5567 u106 106),Z2340,Z2340⟩,⟨(R u63 Z3126 63),Z6628,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,(R Z4162 u106 106),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4899 u72 72) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z5731 u103 103),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),(R (R Z6905 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R (R (R Z7216 u18 18) u82 82) u94 94),(R u1 Z40 1)⟩,⟨Z1046,Z4424,Z1046,Z1046⟩,⟨(R u102 Z1960 102),(R Z5332 u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2880 u40 40),Z6019,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3746,Z7391,(R u15 Z308 15)⟩,⟨Z1277,(R (R Z4636 u103 103) u112 112),Z1277,Z1277⟩,⟨Z2197,(R Z5460 u112 112),Z2197,Z2197⟩,⟨(R u127 Z3049 127),Z6272,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z3958 u112 112),Z7756,(R u76 Z595 76)⟩,⟨(R u76 Z1426 76),(R Z4799 u72 72),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2367,(R Z5585 u120 120),Z2367,Z2367⟩,⟨(R u127 Z3165 127),Z6696,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4260,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),Z5087,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2622 113),(R (R Z5747 u112 112) u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3274 63),Z7030,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R (R Z7235 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z1076,Z4470,Z1076,Z1076⟩,⟨Z2084,(R Z5356 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R Z6128 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3814,Z7619,(R u1 Z421 1)⟩,⟨Z1304,(R (R Z4662 u106 106) u120 120),Z1304,Z1304⟩,⟨Z2240,(R Z5506 u120 120),Z2240,Z2240⟩,⟨Z3087,(R Z6504 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4020 u72 72) u103 103),Z7833,(R u76 Z616 76)⟩,⟨Z1491,(R (R Z4831 u72 72) u106 106),Z1491,Z1491⟩,⟨Z2467,(R Z5650 u120 120),Z2467,Z2467⟩,⟨Z3208,(R (R Z6752 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z747 79),Z4307,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5114,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u20 Z2665 20),(R (R Z5833 u103 103) u112 112),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3649,(R (R Z7255 u18 18) u82 82),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),(R Z4522 u103 103),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5398 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2980,(R (R Z6182 u18 18) u82 82),Z2980,Z2980⟩⟩,⟨⟨Z466,Z3855,Z7665,Z466⟩,⟨(R (R Z1339 u82 82) u94 94),Z4704,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2295,Z5531,Z2295,Z2295⟩,⟨Z3110,Z6568,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z658 79),Z4127,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1509,(R Z4858 u72 72),Z1509,Z1509⟩,⟨(R u113 Z2526 113),(R Z5692 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),Z6842,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4357 u120 120),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5141 u106 106),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2743 113),(R Z5852 u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3452,Z7136,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R (R Z7186 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z4408 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1896 u38 38),(R Z5184 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u120 120),Z5934,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3718,(R (R Z7289 u18 18) u82 82),(R Z272 u38 38)⟩,⟨Z1239,Z4548,Z1239,Z1239⟩,⟨Z2152,(R Z5428 u120 120),Z2152,Z2152⟩,⟨(R Z3015 u106 106),(R (R Z6216 u18 18) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3881,(R Z7722 u94 94),(R u15 Z531 15)⟩,⟨(R u20 Z1396 20),(R (R Z4764 u72 72) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2345,(R Z5571 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3137 63),Z6663,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z704,Z4172,Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4903 u72 72),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),(R (R Z5735 u106 106) u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3262 127),(R (R Z6911 u18 18) u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,(R (R Z7222 u18 18) u82 82),(R u65 Z63 65)⟩,⟨Z1053,(R Z4444 u106 106),Z1053,Z1053⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5337 u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6072,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R Z7434 u94 94),(R u79 Z343 79)⟩,⟨Z1285,(R Z4644 u103 103),Z1285,Z1285⟩,⟨Z2204,(R (R Z5484 u103 103) u112 112),Z2204,Z2204⟩,⟨(R u127 Z3057 127),Z6411,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z3986 u72 72),Z7762,(R u76 Z603 76)⟩,⟨Z1433,(R Z4811 u72 72),Z1433,Z1433⟩,⟨(R u102 Z2382 102),(R Z5604 u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3183,(R (R Z6714 u18 18) u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z731 15),(R Z4284 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5098 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z5751 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7040 u18 18) u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R (R (R Z7239 u18 18) u82 82) u94 94),(R u65 Z127 65)⟩,⟨Z1096,(R Z4488 u106 106),Z1096,Z1096⟩,⟨Z2096,Z5362,Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6139,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3826,(R Z7635 u94 94),(R u65 Z434 65)⟩,⟨Z1311,(R Z4668 u106 106),Z1311,Z1311⟩,⟨Z2245,(R Z5514 u106 106),Z2245,Z2245⟩,⟨Z3093,(R Z6520 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z620 15),(R Z4030 u72 72),Z7839,(R u15 Z620 15)⟩,⟨(R Z1495 u94 94),(R Z4838 u72 72),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2477,Z5657,Z2477,Z2477⟩,⟨Z3220,(R (R Z6758 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z751 79),Z4314,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,(R Z5124 u120 120),Z1783,Z1783⟩,⟨(R u49 Z2705 49),(R (R Z5840 u106 106) u120 120),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3376,Z7114,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z218,Z3665,(R (R Z7263 u18 18) u82 82),Z218⟩,⟨(R u88 Z1159 88),(R Z4528 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z5402 u106 106),Z2135,Z2135⟩,⟨Z2984,(R (R (R Z6190 u18 18) u82 82) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R Z482 u12 12),Z3861,Z7678,(R Z482 u12 12)⟩,⟨Z1363,(R Z4714 u112 112),Z1363,Z1363⟩,⟨Z2315,Z5537,Z2315,Z2315⟩,⟨Z3114,Z6587,Z3114,Z3114⟩⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,⟨Z1513,(R (R Z4883 u72 72) u106 106),Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z5700,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3244 63),Z6870,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4364,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1854 100),(R Z5145 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2753,(R (R Z5857 u112 112) u120 120),Z2753,Z2753⟩,⟨Z3458,Z7162,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,Z7171,(R u1 Z6 1)⟩,⟨Z917,Z4374,Z917,Z917⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5168 u103 103) u112 112),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2768,(R Z5864 u112 112),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R (R Z7278 u18 18) u82 82),(R u65 Z232 65)⟩,⟨Z1181,(R Z4537 u112 112),Z1181,Z1181⟩,⟨Z2141,(R Z5408 u112 112),Z2141,Z2141⟩,⟨Z2991,(R (R Z6196 u18 18) u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z488 76),Z3868,Z7685,(R u76 Z488 76)⟩,⟨Z1371,(R Z4724 u120 120),Z1371,Z1371⟩,⟨Z2321,(R (R Z5559 u103 103) u106 106),Z2321,Z2321⟩,⟨Z3119,Z6608,Z3119,Z3119⟩⟩,⟨⟨Z688,Z4144,Z688,Z688⟩,⟨Z1518,(R (R Z4888 u72 72) u106 106),Z1518,Z1518⟩,⟨(R u113 Z2535 113),Z5707,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3251 127),(R (R Z6884 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R (R Z7192 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u20 Z990 20),Z4414,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5189 u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2815 63),Z5984,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3726,Z7341,(R u102 Z291 102)⟩,⟨Z1262,(R (R Z4622 u103 103) u106 106),Z1262,Z1262⟩,⟨Z2157,(R Z5446 u103 103),Z2157,Z2157⟩,⟨(R u63 Z3024 63),(R (R Z6223 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3902,(R Z7731 u94 94),(R u79 Z550 79)⟩,⟨(R u20 Z1405 20),(R Z4788 u72 72),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2352,(R Z5578 u120 120),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6679,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z715,Z4182,Z715,Z715⟩,⟨(R Z1628 u24 24),(R Z5080 u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2593 u82 82),(R Z5740 u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3267 63),(R (R Z6916 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R (R (R Z7227 u18 18) u82 82) u94 94),(R u1 Z91 1)⟩,⟨Z1064,(R Z4456 u112 112),Z1064,Z1064⟩,⟨Z1989,Z5346,Z1989,Z1989⟩,⟨(R u49 Z2921 49),Z6095,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3765,(R Z7567 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1291,(R Z4654 u106 106),Z1291,Z1291⟩,⟨Z2214,(R (R Z5490 u106 106) u112 112),Z2214,Z2214⟩,⟨Z3071,Z6464,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z608 76),(R Z4000 u72 72),Z7786,(R u76 Z608 76)⟩,⟨Z1452,(R (R Z4819 u72 72) u106 106),Z1452,Z1452⟩,⟨Z2401,(R Z5633 u106 106),Z2401,Z2401⟩,⟨Z3196,(R (R Z6731 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z739 15),(R Z4300 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5104,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R (R Z5820 u103 103) u106 106) u120 120),Z2647,Z2647⟩,⟨Z3321,(R (R Z7047 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R (R (R Z7245 u18 18) u82 82) u94 94),Z141⟩,⟨Z1112,(R Z4502 u120 120),Z1112,Z1112⟩,⟨Z2107,(R Z5370 u120 120),Z2107,Z2107⟩,⟨Z2969,Z6156,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z447 65),Z3831,(R Z7641 u94 94),(R u65 Z447 65)⟩,⟨Z1318,(R Z4684 u120 120),Z1318,Z1318⟩,⟨(R (R Z2266 u12 12) u36 36),Z5521,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3099,Z6540,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4040 u72 72) u120 120),Z7846,(R u15 Z634 15)⟩,⟨Z1502,(R (R Z4851 u72 72) u103 103),Z1502,Z1502⟩,⟨(R u49 Z2511 49),(R (R Z5683 u103 103) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3228 u94 94),(R (R Z6763 u18 18) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z758,(R Z4341 u106 106),Z758,Z758⟩,⟨Z1791,(R Z5131 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2719 49),(R Z5845 u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3394,(R Z7123 u94 94),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3515,(R (R (R Z7177 u18 18) u82 82) u94 94),(R u1 Z18 1)⟩,⟨Z943,Z4379,Z943,Z943⟩,⟨(R u100 Z1868 100),(R (R Z5174 u106 106) u112 112),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u102 Z2787 102),(R (R Z5869 u112 112) u120 120),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R (R Z7282 u18 18) u82 82),(R u65 Z239 65)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z4541 u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨Z2145,(R Z5413 u112 112),Z2145,Z2145⟩,⟨Z3002,(R (R Z6203 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z499 76),Z3874,(R Z7691 u94 94),(R u76 Z499 76)⟩,⟨Z1388,Z4732,Z1388,Z1388⟩,⟨Z2331,(R Z5564 u103 103),Z2331,Z2331⟩,⟨Z3123,Z6616,Z3123,Z3123⟩⟩,⟨⟨Z692,(R Z4158 u103 103),Z692,Z692⟩,⟨Z1522,(R (R Z4894 u72 72) u112 112),Z1522,Z1522⟩,⟨(R u113 Z2540 113),(R (R Z5728 u103 103) u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),(R (R Z6901 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R (R Z7199 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z1023,Z4419,Z1023,Z1023⟩,⟨(R u102 Z1956 102),Z5327,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),Z6011,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3739,Z7356,Z300⟩,⟨Z1268,(R Z4630 u103 103),Z1268,Z1268⟩,⟨Z2191,Z5452,Z2191,Z2191⟩,⟨(R u63 Z3037 63),(R (R Z6230 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3946 u106 106),Z7744,(R u79 Z557 79)⟩,⟨Z1421,(R (R Z4796 u72 72) u120 120),Z1421,Z1421⟩,⟨Z2360,(R Z5582 u112 112),Z2360,Z2360⟩,⟨(R u127 Z3162 127),Z6688,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4257,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u88 Z1649 88),(R Z5084 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2598 49),(R Z5744 u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3271 63),Z6997,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3604,(R (R Z7232 u18 18) u82 82),(R u1 Z103 1)⟩,⟨Z1072,Z4464,Z1072,Z1072⟩,⟨(R Z2001 u40 40),Z5351,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),Z6112,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z3774,(R Z7585 u94 94),Z406⟩,⟨Z1298,(R (R Z4659 u106 106) u112 112),Z1298,Z1298⟩,⟨Z2236,(R (R Z5503 u112 112) u120 120),Z2236,Z2236⟩,⟨Z3082,Z6492,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z613 76),(R Z4007 u72 72),Z7807,(R u76 Z613 76)⟩,⟨Z1471,(R Z4824 u72 72),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5637 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R (R Z6748 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),(R Z4304 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5111 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2658,(R (R Z5828 u103 103) u112 112),Z2658,Z2658⟩,⟨Z3326,(R (R Z7051 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3644,(R (R Z7252 u18 18) u82 82),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1150 u24 24),Z4510,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2122,(R Z5395 u103 103),Z2122,Z2122⟩,⟨Z2977,Z6168,Z2977,Z2977⟩⟩,⟨⟨Z455,Z3848,Z7648,Z455⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4696 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5528 u112 112),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3106,Z6555,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z648 79),(R Z4048 u72 72),Z7850,(R u79 Z648 79)⟩,⟨Z1506,(R (R Z4855 u72 72) u112 112),Z1506,Z1506⟩,⟨(R u49 Z2522 49),(R (R Z5689 u106 106) u112 112),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3234 63),Z6827,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4348,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1817 u103 103),Z5136,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2733 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3417,Z7132,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R (R Z7183 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z4400,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1892 u38 38),(R Z5179 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2797,Z5882,Z2797,Z2797⟩⟩,⟨⟨Z258,Z3704,(R (R Z7286 u18 18) u82 82),Z258⟩,⟨Z1235,Z4545,Z1235,Z1235⟩,⟨Z2149,Z5417,Z2149,Z2149⟩,⟨(R Z3012 u106 106),(R (R Z6212 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z524 15),Z3878,(R Z7718 u94 94),(R u15 Z524 15)⟩,⟨Z1393,(R Z4756 u72 72),Z1393,Z1393⟩,⟨Z2342,(R (R Z5568 u106 106) u112 112),Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z6656,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R Z4164 u106 106),Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4900 u72 72) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z5732 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R (R Z7217 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z1048,Z4426,Z1048,Z1048⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5333 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2881 u24 24),(R (R Z6035 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,Z7395,(R u15 Z309 15)⟩,⟨Z1280,(R (R Z4638 u103 103) u120 120),Z1280,Z1280⟩,⟨Z2198,(R Z5461 u120 120),Z2198,Z2198⟩,⟨(R u127 Z3050 127),Z6283,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z599 76),Z3966,Z7757,(R u76 Z599 76)⟩,⟨Z1427,(R Z4802 u72 72),Z1427,Z1427⟩,⟨(R Z2369 u38 38),Z5586,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3166 127),Z6700,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4264,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,Z5088,Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R Z5748 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),Z7031,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R (R Z7236 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z1084,Z4472,Z1084,Z1084⟩,⟨Z2087,(R Z5359 u112 112),Z2087,Z2087⟩,⟨(R u113 Z2947 113),Z6131,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3816,Z7629,(R u1 Z423 1)⟩,⟨Z1307,(R (R Z4663 u106 106) u120 120),Z1307,Z1307⟩,⟨Z2241,(R Z5507 u120 120),Z2241,Z2241⟩,⟨Z3088,(R Z6512 u94 94),Z3088,Z3088⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4022 u72 72) u106 106),Z7834,(R u76 Z617 76)⟩,⟨Z1492,(R Z4832 u72 72),Z1492,Z1492⟩,⟨Z2470,Z5652,Z2470,Z2470⟩,⟨Z3209,(R (R (R Z6753 u18 18) u82 82) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),Z4308,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5116,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 Z2681 100),(R (R Z5834 u103 103) u112 112),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3366,Z7067,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3651,(R (R Z7256 u18 18) u82 82),(R u1 Z200 1)⟩,⟨Z1155,(R Z4523 u103 103),Z1155,Z1155⟩,⟨(R Z2131 u106 106),(R (R Z5399 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2981,(R (R Z6184 u18 18) u82 82),Z2981,Z2981⟩⟩,⟨⟨Z478,Z3858,Z7673,Z478⟩,⟨(R (R Z1340 u82 82) u94 94),Z4708,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2300,(R Z5534 u103 103),Z2300,Z2300⟩,⟨Z3111,Z6571,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z659 79),Z4128,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z5694 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),Z6843,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4358 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5142,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2744 113),(R Z5853 u112 112),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3454,Z7158,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,(R (R Z7187 u18 18) u82 82),(R u65 Z26 65)⟩,⟨Z969,(R Z4409 u120 120),Z969,Z969⟩,⟨(R u102 Z1905 102),Z5185,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,Z5960,Z2806,Z2806⟩⟩,⟨⟨Z281,Z3719,(R (R Z7290 u18 18) u82 82),Z281⟩,⟨Z1254,Z4549,Z1254,Z1254⟩,⟨Z2153,Z5429,Z2153,Z2153⟩,⟨(R Z3016 u106 106),(R (R Z6218 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3883,(R Z7723 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1398,(R (R Z4765 u72 72) u120 120),Z1398,Z1398⟩,⟨Z2347,(R Z5573 u112 112),Z2347,Z2347⟩,⟨(R u63 Z3138 63),Z6668,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z706,(R Z4174 u112 112),Z706,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5074,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z5736 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3263 127),(R (R Z6912 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R (R Z7223 u18 18) u82 82),(R u65 Z66 65)⟩,⟨Z1057,Z4448,Z1057,Z1057⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5338,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6080,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3761,(R Z7436 u94 94),(R (R Z349 u72 72) u103 103)⟩,⟨Z1286,(R Z4648 u103 103),Z1286,Z1286⟩,⟨Z2209,(R Z5486 u103 103),Z2209,Z2209⟩,⟨(R u127 Z3061 127),Z6432,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z3988 u72 72),Z7763,(R u76 Z604 76)⟩,⟨(R u76 Z1436 76),(R Z4813 u72 72),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u102 Z2383 102),(R Z5605 u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3184,Z6715,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z732 15),(R Z4288 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5099 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z5752,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R (R Z7041 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R (R (R Z7240 u18 18) u82 82) u94 94),(R u65 Z128 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4492,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2099,(R Z5365 u103 103),Z2099,Z2099⟩,⟨(R u113 Z2956 113),Z6140,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3827,(R Z7637 u94 94),(R u65 Z437 65)⟩,⟨(R Z1312 u18 18),(R Z4672 u106 106),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2248,(R Z5517 u112 112),Z2248,Z2248⟩,⟨Z3094,(R Z6527 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z621 15),(R Z4032 u72 72),Z7840,(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R (R Z4842 u72 72) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2478 u40 40),(R Z5659 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3224,(R (R Z6759 u18 18) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z752 79),Z4318,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z5125,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),(R Z5841 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3378,Z7117,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3666,(R (R Z7264 u18 18) u82 82),(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),Z4529,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2137,(R Z5404 u112 112),Z2137,Z2137⟩,⟨Z2986,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R Z483 u12 12),Z3862,Z7681,(R Z483 u12 12)⟩,⟨Z1364,(R Z4716 u112 112),Z1364,Z1364⟩,⟨Z2316,(R Z5538 u112 112),Z2316,Z2316⟩,⟨Z3115,Z6588,Z3115,Z3115⟩⟩,⟨⟨Z680,Z4136,Z680,Z680⟩,⟨Z1514,(R (R Z4884 u72 72) u106 106),Z1514,Z1514⟩,⟨(R u113 Z2531 113),(R (R Z5702 u112 112) u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),Z6871,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4366,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5146,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2755,(R Z5859 u112 112),Z2755,Z2755⟩,⟨Z3460,Z7163,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37831 ok37831)
