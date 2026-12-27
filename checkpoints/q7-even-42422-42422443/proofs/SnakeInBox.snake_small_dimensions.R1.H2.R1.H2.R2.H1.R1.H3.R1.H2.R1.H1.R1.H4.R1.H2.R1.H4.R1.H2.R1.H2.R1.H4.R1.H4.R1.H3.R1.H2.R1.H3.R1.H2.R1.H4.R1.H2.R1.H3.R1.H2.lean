import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s30929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 9002893904764476096550) (lf 57349)) (node (lf 1368227) (lf 9297843639466133225488) (lf 1368227) (lf 1368227)) (node (lf 1843345) (lf 1080977167783411756) (lf 1843345) (lf 1843345)) (node (lf 16443662547) (lf 122610312167506) (lf 16443662547) (lf 16443662547))) (node (node (lf 9740061028098481635332) (lf 1134996725959720976) (lf 129757136912440) (lf 9740061028098481635332)) (node (lf 11142328850567594852390) (lf 819738698689380376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410684874907) (lf 8265123241897275113548) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 1098953083654176776) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187983) (lf 113262784528424) (lf 1187983) (lf 1187983)) (node (lf 66524279021593) (lf 1080949679992406044) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 122610311593996) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 8707809035685718540300) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1008906383028650038) (lf 1269787) (lf 1269787)) (node (lf 99739700883462732043010058) (lf 131948911951912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722712109) (lf 1004418177033715754) (lf 62129722712109) (lf 62129722712109)) (node (lf 3277113) (lf 7231871364596804927524) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3424633) (lf 8707746001783609655338) (lf 1204363)) (node (lf 56628540153895) (lf 79168327221264) (lf 56628540153895) (lf 56628540153895)) (node (lf 1089990970752647314) (lf 918834384642424884) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028069) (lf 1099008059235991647) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624254603) (lf 963859940656201752) (lf 9003056050843736145988) (lf 13624254603)) (node (lf 32439284441139) (lf 927825091356950552) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103322218653) (lf 9150593984532266614870) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599029) (lf 8707529812508821061644) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161207443) (lf 102265520603180) (lf 14161207443) (lf 14161207443)) (node (lf 1126002723126591642) (lf 837755296490618908) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892455) (lf 882786897200971796) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 990882087907393556) (lf 3375389) (lf 3375389))) (node (node (lf 8043618171440365453450) (lf 927853686511222860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634058123378647646346) (lf 927853678659469352) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135039063399416036) (lf 107756703440952) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260743) (lf 7453286336677250744356) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 8560172053591711318066) (lf 4630814725)) (node (lf 57728185999399) (lf 9150404794865009737744) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839052823) (lf 1117005965339246644) (lf 5839052823) (lf 5839052823)) (node (lf 16712130743) (lf 6125057697579801018376) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017453136196747268) (lf 819744752848519196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 8855274908481676066840) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827023) (lf 1004400582565707784) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 765688906225369100) (lf 909407) (lf 909407))) (node (node (lf 83572884127876) (lf 138551552344108) (lf 83572884127876) (lf 83572884127876)) (node (lf 1663171) (lf 9298077833243826683932) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1004396186398179364) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 7453286327881157722132) (lf 3326245) (lf 3326245))) (node (node (lf 14832345237) (lf 1008923975214694486) (lf 14832345237) (lf 14832345237)) (node (lf 130305886871693) (lf 1080987063388209192) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943823) (lf 1004413780731969604) (lf 16040943823) (lf 16040943823)) (node (lf 3490127) (lf 7748515306650433257508) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 837759150552727568) (lf 9003074055346641010738) (lf 4765048839)) (node (lf 129204361715851) (lf 8264843990133075312664) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510272537) (lf 9150503894947532996662) (lf 6510272537) (lf 6510272537)) (node (lf 113643749955258445950943288) (lf 990883186613731336) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222795) (lf 1116999920441557020) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 9150548914451132366872) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 1099000913752653832) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 945832893065134092) (lf 3195139) (lf 3195139))) (node (node (lf 14429642887) (lf 123156241842228) (lf 14429642887) (lf 14429642887)) (node (lf 8486466157489704943750) (lf 119852807585832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 1004400584578973734) (lf 7315742795) (lf 7315742795)) (node (lf 3408175) (lf 990899680093700116) (lf 3408175) (lf 3408175))) (node (node (lf 1269903) (lf 1117024659922944112) (lf 1269903) (lf 1269903)) (node (lf 16040714443) (lf 918834384642424876) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 122610312069190) (lf 16175194345) (lf 16175194345)) (node (lf 3318163) (lf 765703199876530214) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3342701) (lf 8707908129171172032550) (lf 548869)) (node (lf 29140078370853) (lf 7526974222785304559632) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107619411) (lf 1117010363385823276) (lf 6107619411) (lf 6107619411)) (node (lf 16846315731) (lf 1062972121699680338) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268844169) (lf 89620398538776) (lf 1099008059235991608) (lf 10268844169)) (node (lf 11745452175) (lf 1008889885857513496) (lf 11745452175) (lf 11745452175)) (node (lf 8191345281055680184474) (lf 9150666036628746534988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 990907375869902856) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187977) (lf 123156241842216) (lf 1187977) (lf 1187977)) (node (lf 11511308765289616048152) (lf 85765396987932) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6778560549) (lf 1099000914021089292) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 1098999264753647628) (lf 3293453) (lf 3293453))) (node (node (lf 6107144219) (lf 1116992774085738550) (lf 6107144219) (lf 6107144219)) (node (lf 120410416455883) (lf 927841584031383592) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 1062972119015325738) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440955) (lf 8707610890496253411364) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3219847) (lf 8707908131370195288106) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1008885487811002384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 679957) (lf 1008908577555300404) (lf 679957) (lf 679957)) (node (lf 136355885498596) (lf 6124949611188743929864) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13624369291) (lf 1080953530968047640) (lf 9003074068540780544074) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 1080947480969248792) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1135030266232520860) (lf 9150666047623862812768) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549869) (lf 738667308461096972) (lf 16980549869) (lf 16980549869))) (node (node (lf 1220629) (lf 113260637044780) (lf 1220629) (lf 1220629)) (node (lf 2072733) (lf 1008892084880834588) (lf 2072733) (lf 2072733)) (node (lf 7449927719) (lf 909808494965243924) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 747678905762365460) (lf 3490077) (lf 3490077))) (node (node (lf 10477894764999764770828) (lf 1008918479804039244) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 42336231399437) (lf 1080976068271767592) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399366860) (lf 122608834625592) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3195211) (lf 8707664933691781955620) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 734170311808974864) (lf 990900781618610226) (lf 13221568645)) (node (lf 57727112224777) (lf 8043708236831480463376) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211661586583) (lf 1117010363385823284) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 7231862342004387381256) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 918823944650850332) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 8855355973274968883224) (lf 64324987297813) (lf 64324987297813)) (node (lf 843877) (lf 1004410478170505224) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 8560054939110678544396) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 963865988708352046) (lf 3691192343) (lf 3691192343)) (node (lf 13758931077) (lf 9150512887853136592924) (lf 13758931077) (lf 13758931077)) (node (lf 62129454227497) (lf 1004410480049553444) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375401) (lf 8707664924895688933396) (lf 3375401) (lf 3375401))) (node (node (lf 270359) (lf 1117010368419266646) (lf 270359) (lf 270359)) (node (lf 15906611405) (lf 1135039055815114792) (lf 15906611405) (lf 15906611405)) (node (lf 16040714415) (lf 122610312052804) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 9002893903664964468772) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355786375) (lf 927831143100301328) (lf 120959432949816) (lf 13355786375)) (node (lf 1053944578863022218) (lf 83566373699608) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 991257) (lf 9150503897146556252218) (lf 991257) (lf 991257)) (node (lf 16712122612) (lf 8707628889501600137224) (lf 16712122612) (lf 16712122612))) (node (node (lf 13892968591) (lf 10939105320) (lf 13892968591) (lf 13892968591)) (node (lf 135252212596886) (lf 8855446045267516456984) (lf 135252212596886) (lf 135252212596886)) (node (lf 1925315) (lf 1004392886252634124) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 1098955282677432332) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 136350381572148) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630345) (lf 138546786959400) (lf 1630345) (lf 1630345)) (node (lf 7181262891) (lf 909818390569893926) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 9002902902068126203924) (lf 3195187) (lf 3195187))) (node (node (lf 122056126677134) (lf 1135043458626453624) (lf 122056126677134) (lf 122056126677134)) (node (lf 8781650092016033906830) (lf 1135007169977434156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974509) (lf 1098987168514957382) (lf 1974509) (lf 1974509)) (node (lf 3473761) (lf 7231925408891845099558) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 9002812842170206535722) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 79168327188496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7718199315) (lf 1117015860944044076) (lf 7718199315) (lf 7718199315)) (node (lf 68727329415221) (lf 127558315901032) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033271307) (lf 107212584615960) (lf 9002920942854914785348) (lf 5033271307)) (node (lf 96218744414351) (lf 783709901536215064) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709890977997) (lf 8265105228598277226574) (lf 123709890977997) (lf 123709890977997)) (node (lf 70926889558125) (lf 6051198665889813790732) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5570256915) (lf 136352529055784) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 927827290380140572) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241445) (lf 765693306889125908) (lf 15638241445) (lf 15638241445)) (node (lf 3440913) (lf 6125057704176870785044) (lf 3440913) (lf 3440913))) (node (node (lf 10537361547) (lf 927848738104918074) (lf 10537361547) (lf 10537361547)) (node (lf 129206375243915) (lf 1116992771199516712) (lf 129206375243915) (lf 129206375243915)) (node (lf 68726792233005) (lf 882803388063408178) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178821) (lf 7231889378995314442276) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 120958224891954) (lf 1409359877)) (node (lf 1035927981531652258) (lf 918813493921480720) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 958533) (lf 927853678659469364) (lf 958533) (lf 958533)) (node (lf 8121147507) (lf 8559919828922833928200) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944059559941) (lf 1135014318682636312) (lf 1099005867192123496) (lf 15944059559941)) (node (lf 1089971177395601554) (lf 7600878297068635340824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826911) (lf 122605479125012) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 990882087370522636) (lf 1056891) (lf 1056891))) (node (node (lf 3556974613) (lf 119859854393388) (lf 3556974613) (lf 3556974613)) (node (lf 516143) (lf 7527091322972686172188) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 120956211945492) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 9002758786880050085908) (lf 3440927) (lf 3440927))) (node (node (lf 1279039888305586188) (lf 1135019267223158860) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1495254455082893324) (lf 1080977167783411752) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7584211023) (lf 14764728376) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 909817289648832548) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 89619861667856) (lf 9002920932959310135346) (lf 11074183301)) (node (lf 1400875) (lf 9150593946049359642640) (lf 1400875) (lf 1400875)) (node (lf 999917328870719638) (lf 1117012562409111604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147497) (lf 990882087102087176) (lf 8121147497) (lf 8121147497))) (node (node (lf 918820095555379338) (lf 927848736091652124) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772796967) (lf 8043708241229526974488) (lf 31339772796967) (lf 31339772796967)) (node (lf 942187) (lf 945830694914506760) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 7231925394598193938444) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 100066497314868) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504854511682) (lf 9298275991627431346204) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196222757368004648) (lf 945846088077295652) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244331) (lf 909808493555810324) (lf 3244331) (lf 3244331))) (node (node (lf 221207) (lf 1080983770423492698) (lf 221207) (lf 221207)) (node (lf 121509793800333) (lf 100059182432300) (lf 121509793800333) (lf 121509793800333)) (node (lf 70926084186217) (lf 1062972120760156228) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178841) (lf 8707809048879858073636) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13355901063) (lf 981874338628845584) (lf 120959567183928) (lf 13355901063)) (node (lf 59926403915789) (lf 927825091356852248) (lf 59926403915789) (lf 59926403915789)) (node (lf 12765696389844703002650) (lf 9298167921729048674362) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615707) (lf 7748434226463977652232) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143082815497) (lf 10939170856) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772813337) (lf 9298239960631389061144) (lf 31339772813337) (lf 31339772813337)) (node (lf 1597603) (lf 882782499154460684) (lf 1597603) (lf 1597603)) (node (lf 3416479) (lf 8560172032700990390284) (lf 3416479) (lf 3416479))) (node (node (lf 3825410057) (lf 138546787147828) (lf 3825410057) (lf 3825410057)) (node (lf 15637979273) (lf 1116988373152940072) (lf 15637979273) (lf 15637979273)) (node (lf 15906726059) (lf 1044926379995160614) (lf 15906726059) (lf 15906726059)) (node (lf 3424565) (lf 9002956945263654748180) (lf 3424565) (lf 3424565))) (node (node (lf 2214797329) (lf 684626311687372816) (lf 2214797329) (lf 2214797329)) (node (lf 1843407) (lf 981896874993221676) (lf 1843407) (lf 1843407)) (node (lf 7852679219) (lf 120959835824202) (lf 7852679219) (lf 7852679219)) (node (lf 3162467) (lf 945847186716295206) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1044928579018096682) (lf 1138823)) (node (lf 125355399856260) (lf 1008885487810969616) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410953375891) (lf 1135043453861691436) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131061) (lf 134155385667700) (lf 8121131061) (lf 8121131061))) (node (node (lf 5033517067) (lf 819744752580083736) (lf 9002956971651933814852) (lf 5033517067)) (node (lf 1974447) (lf 9297942723055982067736) (lf 1974447) (lf 1974447)) (node (lf 121510733389981) (lf 9150593980134220103758) (lf 121510733389981) (lf 121510733389981)) (node (lf 1711438235534573676) (lf 7231790286609372577804) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 10403094675) (lf 10939170860) (lf 10403094675) (lf 10403094675)) (node (lf 16845856947) (lf 1080949679992438812) (lf 16845856947) (lf 16845856947)) (node (lf 16443547845) (lf 1004400583371014164) (lf 16443547845) (lf 16443547845)) (node (lf 3391763) (lf 7231862348601457147924) (lf 3391763) (lf 3391763))) (node (node (lf 14698111123) (lf 1080971125435793466) (lf 14698111123) (lf 14698111123)) (node (lf 129207314768011) (lf 981886979388424232) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104127639757) (lf 1004411580500721714) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342661) (lf 9002776810074652622884) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 7305793456577180106802) (lf 2483134469)) (node (lf 31338833174565) (lf 1008885487811067920) (lf 31338833174565) (lf 31338833174565)) (node (lf 1531287650483863572) (lf 1117004865827602484) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 113038991888536552793096246) (lf 6567707497755597504520) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 42334217805837) (lf 107212853051420) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579221) (lf 9150404799263056248856) (lf 31339638579221) (lf 31339638579221)) (node (lf 778319) (lf 1004384089891045384) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 6272640659568023879692) (lf 1007735) (lf 1007735))) (node (node (lf 86321931657349) (lf 131954482479148) (lf 86321931657349) (lf 86321931657349)) (node (lf 614467) (lf 7896125283639350624284) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1062930883168428052) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 9002776801278559600660) (lf 3178789) (lf 3178789))) (node (node (lf 10537361549) (lf 1080977171206242382) (lf 10537361549) (lf 10537361549)) (node (lf 15906480331) (lf 1117010363385823272) (lf 15906480331) (lf 15906480331)) (node (lf 16175194347) (lf 134155384815672) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 1062939679261130788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 89619861766160) (lf 1044956071775240242) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 702645108243398680) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 794711) (lf 1135030259721961524) (lf 794711) (lf 794711)) (node (lf 66528306077753) (lf 6272640657369000624136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973575) (lf 1008913529384468508) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 9298086838244058185752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 1044909887320743944) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 8707664920497642422284) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429659287) (lf 113260637044788) (lf 14429659287) (lf 14429659287)) (node (lf 98531217821735768159698950) (lf 102258474057768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 1062939679261450276) (lf 16712016101) (lf 16712016101)) (node (lf 3391789) (lf 1062930883168108564) (lf 3391789) (lf 3391789))) (node (node (lf 516111) (lf 1117015863829921888) (lf 516111) (lf 516111)) (node (lf 43435743043599) (lf 123151745187884) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723052) (lf 1004413780866187334) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391835) (lf 1098999266364260388) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541129293829) (lf 1080953530431176720) (lf 1044950569250865208) (lf 22541129293829)) (node (lf 1351139264859242508) (lf 1116976278524985368) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 121510733439131) (lf 9150512914241415659596) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 882780298319167496) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784712) (lf 107214866432040) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136281) (lf 819740897712603164) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852597349) (lf 909804096918732812) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 7748542315054057996300) (lf 3178761) (lf 3178761))) (node (node (lf 84122707067016) (lf 927841589735833654) (lf 84122707067016) (lf 84122707067016)) (node (lf 50033081294923) (lf 113254932578344) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 122606955462698) (lf 16846250155) (lf 16846250155)) (node (lf 3473719) (lf 9003074038853966594068) (lf 3473719) (lf 3473719))) (node (node (lf 319523) (lf 8043465042451602014224) (lf 319523) (lf 319523)) (node (lf 1843405) (lf 1135019264605519916) (lf 1843405) (lf 1843405)) (node (lf 8255332403) (lf 1062972121162809418) (lf 8255332403) (lf 8255332403)) (node (lf 3342691) (lf 1098969576328593446) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 8560235097389424853030) (lf 90117)) (node (lf 1400995) (lf 702640709391581200) (lf 1400995) (lf 1400995)) (node (lf 1974417) (lf 1117005965339246636) (lf 1974417) (lf 1974417)) (node (lf 16443662515) (lf 1044950569250971730) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122371432583) (lf 1135014318145765392) (lf 134155183489080) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 918817891967926296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407855771) (lf 8855446073854818779212) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 990899679288393736) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940489) (lf 117660831105064) (lf 9731940489) (lf 9731940489)) (node (lf 11511025036863824265240) (lf 1116978477548240924) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7315693605) (lf 1044912086343999500) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 9002956940865608237068) (lf 3326217) (lf 3326217))) (node (node (lf 1946378259) (lf 1008913531129298998) (lf 1946378259) (lf 1946378259)) (node (lf 99740291179273090748661770) (lf 136347495333928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478765) (lf 122610311839786) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326265) (lf 7305658340891777351716) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335435) (lf 3449251) (lf 8707755008982864412714) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 918813493921415184) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8929206034056095482002) (lf 963870381587218484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 1099008066416705644) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476787339) (lf 963877532842246168) (lf 9003074065242245660740) (lf 11476787339)) (node (lf 63225610018867) (lf 963853888912785432) (lf 63225610018867) (lf 63225610018867)) (node (lf 139103053652125) (lf 9298167937122211463254) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599021) (lf 9002677717688710758412) (lf 16980599021) (lf 16980599021))) (node (node (lf 12013756563) (lf 107214866432044) (lf 12013756563) (lf 12013756563)) (node (lf 1532061) (lf 918820090991247388) (lf 1532061) (lf 1532061)) (node (lf 7986815079) (lf 1004410478975811604) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 8560027921910960783380) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 981896879892283468) (lf 1286173) (lf 1286173)) (node (lf 8634058124478159274122) (lf 963882476215304232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080994218402152652) (lf 107758515421240) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3293511) (lf 7748434241857140441124) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 89619861889040) (lf 9002893911361545863218) (lf 9463472261)) (node (lf 57727112241161) (lf 8265060158517142978576) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426780905495) (lf 1135020364117164084) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 6272631650169745866760) (lf 16577880279) (lf 16577880279))) (node (node (lf 112709673787531) (lf 878301993364799516) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638464533) (lf 7600977376260437671960) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843297) (lf 74773166489608) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 7231889365801174908940) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771907383428) (lf 95668450787374) (lf 85771907383428) (lf 85771907383428)) (node (lf 1728707) (lf 7896134290838605381660) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1004400584444756004) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 7748434233061047418900) (lf 3162407) (lf 3162407))) (node (node (lf 14832345229) (lf 1008923977362178134) (lf 14832345229) (lf 14832345229)) (node (lf 14832738501) (lf 1117015860944044072) (lf 14832738501) (lf 14832738501)) (node (lf 16040943791) (lf 945863680263340100) (lf 16040943791) (lf 16040943791)) (node (lf 3539279) (lf 990899681167441956) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 878304191582781456) (lf 891820483057057848) (lf 9597689991)) (node (lf 837765199679471754) (lf 8855139800492854706200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8120885273) (lf 8265069186607118663734) (lf 8120885273) (lf 8120885273)) (node (lf 136905775554793) (lf 8560036922513145774088) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706443) (lf 1134996726765027356) (lf 13892706443) (lf 13892706443)) (node (lf 135801968320663) (lf 9298122867041077215256) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 666609717040283660) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 120955674755084) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 123158389325876) (lf 14429905047) (lf 14429905047)) (node (lf 1630405) (lf 123151745122344) (lf 1630405) (lf 1630405)) (node (lf 7315742763) (lf 122606687027238) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 8560172037099036901396) (lf 3457327) (lf 3457327))) (node (node (lf 1826971) (lf 1135039058432458864) (lf 1826971) (lf 1826971)) (node (lf 13893197967) (lf 1008906378532012076) (lf 13893197967) (lf 13893197967)) (node (lf 1974511) (lf 1044943972181205062) (lf 1974511) (lf 1974511)) (node (lf 3375457) (lf 8560054953404329705510) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 7231925411090868355114) (lf 90119)) (node (lf 55528357437477) (lf 7600761199080276983824) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839151123) (lf 1008926169741606956) (lf 5839151123) (lf 5839151123)) (node (lf 16846315699) (lf 1098993765584724050) (lf 16846315699) (lf 16846315699))) (node (node (lf 684626317392527492) (lf 107212584583192) (lf 8560181070686570725444) (lf 684626317392527492)) (node (lf 16040452267) (lf 1080947480969183256) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 9298239989218691383372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 9002956938666584981512) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1204243) (lf 123158389325864) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 819740897712635932) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 738671709124853780) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 8707908114877520871436) (lf 3326221) (lf 3326221))) (node (node (lf 3959644179) (lf 1135007172595253302) (lf 3959644179) (lf 3959644179)) (node (lf 129206509478091) (lf 963870381587218472) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722466349) (lf 1098971775352168490) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 9002758795676143108132) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 9003056036550084984874) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 1080943082922672144) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852417093) (lf 1080966172666970164) (lf 7852417093) (lf 7852417093)) (node (lf 138554908754148) (lf 6272523563778688778248) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13624500363) (lf 1080971123154092056) (lf 1098999269451268178) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 1116976278525083672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9298167940976811278492) (lf 9298240000213807661152) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980549853) (lf 7231862344203410636812) (lf 16980549853) (lf 16980549853))) (node (node (lf 29139004465171) (lf 113262784528428) (lf 29139004465171) (lf 29139004465171)) (node (lf 16912957596) (lf 1080949679992504348) (lf 16912957596) (lf 16912957596)) (node (lf 7986798663) (lf 1004413777510744084) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 7231871355800711905300) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635348) (lf 1080976071694614604) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 59928551710733) (lf 1117004865827602472) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 111057050353720) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 9002812838871671652388) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 9002902918560800620594) (lf 10000375941)) (node (lf 57728185999369) (lf 8265069165716397735952) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804116164759) (lf 1135024762163740724) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 7305649318299359805448) (lf 16577650871) (lf 16577650871))) (node (node (lf 702640716170477700) (lf 918820090991370268) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11363716797751741530132) (lf 9150503878454858579992) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 876645) (lf 891787499385962504) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 8707628891700623392780) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 981880387217866798) (lf 5838675991) (lf 5838675991)) (node (lf 15369543813) (lf 8265105201110486532124) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642281) (lf 891802892548751396) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 9002812830075578630164) (lf 3424553) (lf 3424553))) (node (node (lf 270351) (lf 1008926174237950042) (lf 270351) (lf 270351)) (node (lf 14832738445) (lf 1135043453861691432) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 1044942872669577284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424597) (lf 8707755005684329529380) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208351879) (lf 927848735286345744) (lf 1044942872669356088) (lf 11208351879)) (node (lf 24741897609229) (lf 819738698689347608) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120967193) (lf 8265069188806141919290) (lf 8120967193) (lf 8120967193)) (node (lf 16712122600) (lf 801715504221143048) (lf 16712122600) (lf 16712122600))) (node (node (lf 7600842263877932630150) (lf 4496654376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135252212498582) (lf 9150593950447406153752) (lf 135252212498582) (lf 135252212498582)) (node (lf 1925283) (lf 1004393985764278284) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 7453367388276404027404) (lf 3318163) (lf 3318163))) (node (node (lf 31337759285257) (lf 136352529055796) (lf 31337759285257) (lf 31337759285257)) (node (lf 15637995657) (lf 95661001654312) (lf 15637995657) (lf 15637995657)) (node (lf 16040960235) (lf 1004418176765280294) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 8707773011286746021908) (lf 3227955) (lf 3227955))) (node (node (lf 2214830105) (lf 5756068777307456864272) (lf 2214830105) (lf 2214830105)) (node (lf 1695949) (lf 918836583665713196) (lf 1695949) (lf 1695949)) (node (lf 1974505) (lf 1099000917913403462) (lf 1974505) (lf 1974505)) (node (lf 3490145) (lf 8560090982201348735014) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 882798990016839722) (lf 1204357)) (node (lf 11074289796) (lf 819734300642836496) (lf 11074289796) (lf 11074289796)) (node (lf 63228026216531) (lf 1135030259721961516) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679221) (lf 129757136912479) (lf 7852679221) (lf 7852679221))) (node (node (lf 5033287691) (lf 783715955561054232) (lf 990907379896434756) (lf 5033287691)) (node (lf 131403384938639) (lf 7527055291976643887128) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103322218715) (lf 8265123242996786741326) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619436) (lf 6272559594774731063308) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5570453523) (lf 138549404860456) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957843482) (lf 963856087935975452) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443613413) (lf 1004396185324437524) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 6272631656766815633428) (lf 3457297) (lf 3457297))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 12550643867) (lf 12550643867)) (node (lf 129207314800843) (lf 1135007169977434152) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630988) (lf 882803389875388466) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195205) (lf 7305676355290286866468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 1044932977064607794) (lf 2483101701)) (node (lf 1035923583015338118) (lf 927820693310439440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565269) (lf 963882476215304244) (lf 565269) (lf 565269)) (node (lf 8121147479) (lf 8707493781512778776584) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740957921293) (lf 89620666974236) (lf 1099008066215379052) (lf 24740957921293)) (node (lf 1089973376418857106) (lf 7896026202248525037592) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 794719) (lf 14967078975) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 8560027917512914272268) (lf 1056879) (lf 1056879))) (node (node (lf 29139004465157) (lf 123156241842220) (lf 29139004465157) (lf 29139004465157)) (node (lf 1597507) (lf 8855256896282189807644) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 122610311659540) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 6567806583544469602324) (lf 3473695) (lf 3473695))) (node (node (lf 86322065875085) (lf 1135019269370642508) (lf 86322065875085) (lf 86322065875085)) (node (lf 1495254455082844172) (lf 1117005965339246632) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7584210991) (lf 14967078968) (lf 7584210991) (lf 7584210991)) (node (lf 3391821) (lf 945846087204667428) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 107212047712272) (lf 990907378688475186) (lf 13221666949)) (node (lf 32438747504683) (lf 702645107438092312) (lf 32438747504683) (lf 32438747504683)) (node (lf 1108007568553951382) (lf 1135026961187029044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621122665) (lf 8560027915313891016712) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 918820095555379332) (lf 963877533110681628) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 65424767508519) (lf 8265069170114444247064) (lf 65424767508519) (lf 65424767508519)) (node (lf 106994141370981130044981282) (lf 1004418174752014344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 7748434228663000907788) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893331) (lf 102265520603188) (lf 10268893331) (lf 10268893331)) (node (lf 12027664488512300269574) (lf 95660598984744) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803303) (lf 1004418176631062564) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 945837291111645204) (lf 3309867) (lf 3309867))) (node (node (lf 221199) (lf 1135026963804553306) (lf 221199) (lf 221199)) (node (lf 130306960629901) (lf 112155286732844) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577380161132323242088) (lf 1098986069003329604) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277145) (lf 9002956954059747770404) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13356032135) (lf 981891930814890000) (lf 120959835652152) (lf 13356032135)) (node (lf 1351104630041640972) (lf 963853888912687128) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12765696389844702937114) (lf 7896134317226884448332) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615675) (lf 990889783683596296) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 13086654504) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136309) (lf 9298275989428408090648) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 1004410478438940684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 8707745985290935238668) (lf 3449251) (lf 3449251))) (node (node (lf 84626873552489231146975240) (lf 138551552344116) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1908873) (lf 100059182432296) (lf 1908873) (lf 1908873)) (node (lf 16040943819) (lf 1062972118746890278) (lf 16040943819) (lf 16040943819)) (node (lf 3522869) (lf 1044956069761974292) (lf 3522869) (lf 3522869))) (node (node (lf 6509830169) (lf 7526956208386795044880) (lf 6509830169) (lf 6509830169)) (node (lf 1974479) (lf 1008918473160097836) (lf 1974479) (lf 1974479)) (node (lf 7986896979) (lf 122610312101962) (lf 7986896979) (lf 7986896979)) (node (lf 3195235) (lf 120957419585574) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1062942977796014122) (lf 1204359)) (node (lf 125355399856260) (lf 1080943082922639376) (lf 125355399856260) (lf 125355399856260)) (node (lf 1089990970954113218) (lf 1008901980485484590) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329300533) (lf 1062977062656868447) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9597722763) (lf 837759151089598488) (lf 1062970471492714564) (lf 9597722763)) (node (lf 1974417) (lf 819738698689445912) (lf 1974417) (lf 1974417)) (node (lf 139103053766813) (lf 9298167932724164952142) (lf 139103053766813) (lf 139103053766813)) (node (lf 1711436586065756268) (lf 7453151215494289850380) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013707411) (lf 13086654508) (lf 12013707411) (lf 12013707411)) (node (lf 12550758555) (lf 1116978477548273692) (lf 12550758555) (lf 12550758555)) (node (lf 16443547813) (lf 81368088772628) (lf 16443547813) (lf 16443547813)) (node (lf 3424531) (lf 7305649324896429572116) (lf 3424531) (lf 3424531))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 8634058124478226456770) (lf 1008908577555300392) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091597) (lf 122610311905330) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162439) (lf 801730897383931940) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 7453367409167124955186) (lf 4630618117)) (node (lf 22542605918217) (lf 1080943082922737680) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 1135019264605519924) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 666607515399782408) (lf 16712130803) (lf 16712130803))) (node (node (lf 80999653353768227677749252) (lf 783715955829489692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864371) (lf 9297978751853001097240) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843423) (lf 738665112055087112) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 747674507715854348) (lf 1007727) (lf 1007727))) (node (node (lf 702645114753925252) (lf 136350381572140) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 680003) (lf 8265060165114212745244) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1062972117538930708) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 801722101290909716) (lf 3195173) (lf 3195173))) (node (node (lf 14832345243) (lf 1080977173353726030) (lf 14832345243) (lf 14832345243)) (node (lf 13758980237) (lf 1135024762163740712) (lf 13758980237) (lf 13758980237)) (node (lf 16175194343) (lf 891820484734795844) (lf 16175194343) (lf 16175194343)) (node (lf 3408207) (lf 1098968476816965668) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764803079) (lf 107212047810576) (lf 1098999267303784498) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 6715317487938654404632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 991319) (lf 1117024657037197364) (lf 991319) (lf 991319)) (node (lf 8121131065) (lf 747672308692598792) (lf 8121131065) (lf 8121131065))) (node (node (lf 3154255887) (lf 1080953531236483100) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 8043744270026546003992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 1062924286098661384) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 9002812825677532119052) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282159251) (lf 113262784528436) (lf 12282159251) (lf 12282159251)) (node (lf 14430101703) (lf 112155286667304) (lf 14430101703) (lf 14430101703)) (node (lf 16712081641) (lf 1062972118612672548) (lf 16712081641) (lf 16712081641)) (node (lf 3457325) (lf 1098959680723943444) (lf 3457325) (lf 3457325))) (node (node (lf 778255) (lf 1117015865977405536) (lf 778255) (lf 778255)) (node (lf 12322920488879339945998) (lf 131948911951916) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723048) (lf 945864779774967878) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473755) (lf 8707908128071660404772) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541666230281) (lf 1080971122617221136) (lf 1062964968028782648) (lf 22541666230281)) (node (lf 1433647) (lf 1134990677302902808) (lf 1433647) (lf 1433647)) (node (lf 138003542139083) (lf 9298086866831360507980) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 120955406319624) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971768328) (lf 112161125400616) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638497305) (lf 918820090991149084) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047258181) (lf 945832893937762316) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 990902978091761676) (lf 3211529) (lf 3211529))) (node (node (lf 10268885140) (lf 927848737836482614) (lf 10268885140) (lf 10268885140)) (node (lf 50033081278475) (lf 117653515960360) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 882798991828877354) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 6272640672762163413028) (lf 3506487) (lf 3506487))) (node (node (lf 352291) (lf 8264825971336519286800) (lf 352291) (lf 352291)) (node (lf 1974477) (lf 963883575726948396) (lf 1974477) (lf 1974477)) (node (lf 7718199347) (lf 1098989367538212938) (lf 7718199347) (lf 7718199347)) (node (lf 3178857) (lf 7453367402570055188518) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 9002956955159259398182) (lf 155653)) (node (lf 1466531) (lf 702640709660016656) (lf 1466531) (lf 1466531)) (node (lf 1080987069697327248) (lf 1008923970718318636) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16577880275) (lf 1044957723190165586) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268778631) (lf 702645107102547992) (lf 1062977062656868408) (lf 10268778631)) (node (lf 11142328850567594819598) (lf 927825091356885016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407790235) (lf 9150593979034708475980) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 8560199052099731406856) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731940489) (lf 119857706909736) (lf 9731940489) (lf 9731940489)) (node (lf 94300641405253634983526424) (lf 1134992876326158364) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7852564549) (lf 1062926485121916940) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 1044956069225103372) (lf 3178765) (lf 3178765))) (node (node (lf 1946378251) (lf 1080963977066709046) (lf 1946378251) (lf 1946378251)) (node (lf 99740291233316286277107722) (lf 138546787024936) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722662957) (lf 1044928579018416170) (lf 62129722662957) (lf 62129722662957)) (node (lf 3359035) (lf 990883188492779556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3473785) (lf 1062970469747884074) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 927820693310373904) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680005) (lf 1008906378532012084) (lf 680005) (lf 680005)) (node (lf 1135043461982863588) (lf 5460866824533992112136) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624270987) (lf 1008895936929988632) (lf 1062970471895367754) (lf 13624270987)) (node (lf 32439150206995) (lf 981868287690702872) (lf 32439150206995) (lf 32439150206995)) (node (lf 1135030266232520908) (lf 8855446081551400173658) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980599005) (lf 6125057699778824273932) (lf 16980599005) (lf 16980599005))) (node (node (lf 14161240211) (lf 112161125400620) (lf 14161240211) (lf 14161240211)) (node (lf 2072763) (lf 927827290380206108) (lf 2072763) (lf 2072763)) (node (lf 7047274567) (lf 891794096455729172) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 8707601874500905631764) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 981896882039767116) (lf 18143888187405) (lf 18143888187405)) (node (lf 1679437) (lf 981896874993221672) (lf 1679437) (lf 1679437)) (node (lf 1135039063399416012) (lf 122608700391480) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342663) (lf 990889785562644516) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 13086588963) (lf 7453376416366379712562) (lf 10000343173)) (node (lf 31338833158153) (lf 9150503874056812068880) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038389123694614) (lf 1008923970718318644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880247) (lf 6567779555349635563528) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479093899) (lf 837759151358033948) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 7896125281440327368728) (lf 64325255864357) (lf 64325255864357)) (node (lf 1585337444088922144) (lf 122604673761288) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 7305676342096147333132) (lf 2056439) (lf 2056439))) (node (node (lf 85772108734596) (lf 819750800632234030) (lf 85772108734596) (lf 85772108734596)) (node (lf 1613893) (lf 8043708243428550230044) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 122606552809508) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 990889784488902676) (lf 3211559) (lf 3211559))) (node (node (lf 990878240020267148) (lf 1080981569252753494) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906480325) (lf 1135030259721961512) (lf 15906480325) (lf 15906480325)) (node (lf 16040911055) (lf 1004418178778546244) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 8560172045895129923620) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 918823943845543952) (lf 909834881834975288) (lf 10134560903)) (node (lf 1053944579064422562) (lf 9150287705672744402968) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 991329) (lf 9150666024534118629430) (lf 991329) (lf 991329)) (node (lf 136905708437736) (lf 8707610875103090622472) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11745222791) (lf 1135014318951071772) (lf 11745222791) (lf 11745222791)) (node (lf 100617260679318) (lf 8265123213309972791320) (lf 100617260679318) (lf 100617260679318)) (node (lf 1892515) (lf 1004384090159480844) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 1044912086343680012) (lf 3227907) (lf 3227907))) (node (node (lf 7896026202252887867526) (lf 131952334995508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13356277897) (lf 131948911886376) (lf 13356277897) (lf 13356277897)) (node (lf 7449960491) (lf 1004410480183771174) (lf 7449960491) (lf 7449960491)) (node (lf 3506479) (lf 8707745989688981749780) (lf 3506479) (lf 3506479))) (node (node (lf 1237135) (lf 1135039060579942512) (lf 1237135) (lf 1237135)) (node (lf 16040714439) (lf 1080963973643681836) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 1062958370959122502) (lf 16175177961) (lf 16175177961)) (node (lf 3408225) (lf 8707628905994274553894) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 990889785965297706) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 9150287701274697891856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7718264915) (lf 1080983764853276716) (lf 7718264915) (lf 7718264915)) (node (lf 16309182643) (lf 1099000918718709842) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 83565836787736) (lf 990902981849858116) (lf 1138699)) (node (lf 11745419407) (lf 1116976278525018136) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029609626) (lf 9298276018015710412876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1098999264485212168) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 131952334995496) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 837755296490553372) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443580645) (lf 1004392886789505044) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 9003056020057410568204) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 1135014320695902262) (lf 6107389979) (lf 6107389979)) (node (lf 129207314784459) (lf 1008906378532012072) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792429613) (lf 1099000916034355242) (lf 68726792429613) (lf 68726792429613)) (node (lf 3350935) (lf 6567806592340562624548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3391869) (lf 9003074050948594499626) (lf 1089541)) (node (lf 127005875364007) (lf 1116971880478507024) (lf 127005875364007) (lf 127005875364007)) (node (lf 5570600981) (lf 1116994970222805044) (lf 5570600981) (lf 5570600981)) (node (lf 138555110105316) (lf 630578718380752904) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 7453250302387237781643) (lf 1116982327987077144) (lf 9003056058540317540434) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 1134990677303001112) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1135028616763637916) (lf 9298276029010826690656) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980484317) (lf 7305649320498383061004) (lf 16980484317) (lf 16980484317))) (node (node (lf 29139004497941) (lf 117658683621420) (lf 29139004497941) (lf 29139004497941)) (node (lf 516155) (lf 1116978477548339228) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 945837291984273428) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 7748380189865518874644) (lf 3359007) (lf 3359007))) (node (node (lf 1279039888305635340) (lf 1080976073842098252) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 59928551661581) (lf 1135019264605519912) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211051) (lf 122609103093816) (lf 7584211051) (lf 7584211051)) (node (lf 3260747) (lf 882795691481956388) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 734172510832263184) (lf 7748542335944778924082) (lf 11074117765)) (node (lf 10920940896786378440712) (lf 8265105194513416765456) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804116066455) (lf 1008926169741606964) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 7453223270889304653832) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7526974222789667537028) (lf 918841536836894748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363716797751741415444) (lf 9298077831044803428376) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 876647) (lf 1004411577682149384) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 9002776796880513089548) (lf 1958111) (lf 1958111))) (node (node (lf 3691175955) (lf 1116988376039227438) (lf 3691175955) (lf 3691175955)) (node (lf 1026932878448541828) (lf 9150593952646429409308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196226605860044900) (lf 1004411579561197604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 882786895388934164) (lf 3162411) (lf 3162411))) (node (node (lf 516129) (lf 1008926176385433690) (lf 516129) (lf 516129)) (node (lf 15906480269) (lf 918829986595848236) (lf 15906480269) (lf 15906480269)) (node (lf 1974385) (lf 1044957722250641476) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 8707773020082839044132) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 963859940119330832) (lf 1062957271447273528) (lf 13355835527)) (node (lf 59926403964965) (lf 837753097467265048) (lf 59926403964965) (lf 59926403964965)) (node (lf 1549304248956272664) (lf 9150566947541339553850) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712106216) (lf 7231925392399170682888) (lf 16712106216) (lf 16712106216))) (node (node (lf 1187857) (lf 13086588968) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 9298167903037351002136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990851) (lf 76972189745164) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 7748515293456293724172) (lf 3326211) (lf 3326211))) (node (node (lf 1677893641) (lf 138546787024931) (lf 1677893641) (lf 1677893641)) (node (lf 1908933) (lf 918829986595848232) (lf 1908933) (lf 1908933)) (node (lf 16846266603) (lf 120957419905062) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 990907376675209236) (lf 3277107) (lf 3277107))) (node (node (lf 2214830097) (lf 684626310882066448) (lf 2214830097) (lf 2214830097)) (node (lf 15101190349) (lf 927853678659469356) (lf 15101190349) (lf 15101190349)) (node (lf 1990771) (lf 945866978798223434) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 9002812839971183280166) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 945849385739550762) (lf 1335429)) (node (lf 15302172834) (lf 918813493921382416) (lf 15302172834) (lf 15302172834)) (node (lf 63227757748243) (lf 1117024657037197356) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389599349) (lf 129757339156588) (lf 8389599349) (lf 8389599349))) (node (node (lf 2885902347) (lf 89620398637080) (lf 8560235113882099269700) (lf 2885902347)) (node (lf 1071952929991475342) (lf 7895990173451506008088) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709890977949) (lf 8855419053356566134862) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227619436) (lf 6567707499954620760076) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 82814444134824463330082835) (lf 138551552344104) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12550824107) (lf 981870486713892892) (lf 12550824107) (lf 12550824107)) (node (lf 15906676933) (lf 801722101760671764) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 6567779561946705330196) (lf 3490065) (lf 3490065))) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 14698127515) (lf 14698127515)) (node (lf 120410416439435) (lf 918836583665713192) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016382146554406048989228) (lf 1004410480989077554) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227973) (lf 990885387516067876) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 1062947375842525234) (lf 4630585349)) (node (lf 1035927981061849222) (lf 963849490866274320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 958485) (lf 1008918473160097844) (lf 958485) (lf 958485)) (node (lf 8121147447) (lf 6051198663690790535176) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143965709) (lf 107212853018652) (lf 9003074085033454960744) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 8264961083723387158552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 630578720997998600) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 8707601870102859120652) (lf 1056863) (lf 1056863))) (node (node (lf 3557007381) (lf 123158389325868) (lf 3557007381) (lf 3557007381)) (node (lf 565315) (lf 9150404801462079504412) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1044916484390510612) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 765693304271880212) (lf 3490079) (lf 3490079))) (node (node (lf 10537361557) (lf 1008919577168183374) (lf 10537361557) (lf 10537361557)) (node (lf 13758980293) (lf 1008923970718318632) (lf 13758980293) (lf 13758980293)) (node (lf 7449960495) (lf 129757338239032) (lf 7449960495) (lf 7449960495)) (node (lf 3457357) (lf 120957285367844) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 89619861700624) (lf 8560235103986494619698) (lf 13221798021)) (node (lf 58827831877675) (lf 702645107706527768) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108007568553853078) (lf 1080987063388209204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034805) (lf 8707601867903835865096) (lf 8658034805) (lf 8658034805))) (node (node (lf 1171471) (lf 981874339434151964) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 8855364980474223640600) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 120955406639112) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 990889783952031756) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268893319) (lf 112161125400628) (lf 10268893319) (lf 10268893319)) (node (lf 12027736546106338197510) (lf 3490021416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 120957285687332) (lf 16712016103) (lf 16712016103)) (node (lf 3326251) (lf 120956211626004) (lf 3326251) (lf 3326251))) (node (node (lf 778267) (lf 1080987066810892384) (lf 778267) (lf 778267)) (node (lf 8707854107422429315212) (lf 113254932578348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577380161132323242088) (lf 1099000917779185732) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342681) (lf 1044956070835716132) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 1008895936393117712) (lf 1062960569982206008) (lf 1122313)) (node (lf 1351139264859291684) (lf 1008889885857480728) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 121510733439179) (lf 8043708269816829296716) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 8707664918298619166728) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224988445433233416) (lf 107214597963816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772715033) (lf 85764860084252) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876069) (lf 891789698409218060) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 9002893890470824935436) (lf 3482023) (lf 3482023))) (node (node (lf 84122774184073) (lf 837769597188259894) (lf 84122774184073) (lf 84122774184073)) (node (lf 127556637982856) (lf 102258474123304) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943787) (lf 1098969576328912934) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 1098999265290518548) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 7600743184681767469072) (lf 6509830161) (lf 6509830161)) (node (lf 1695889) (lf 1080976068271767596) (lf 1695889) (lf 1695889)) (node (lf 7986896947) (lf 1044946171204460618) (lf 7986896947) (lf 7986896947)) (node (lf 3260771) (lf 1044926379994841126) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3277175) (lf 1098971775351849002) (lf 1335431)) (node (lf 1368103) (lf 1116971880478474256) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 1116988373152989230) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566517) (lf 1099005860212703327) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403029131) (lf 878304192119652376) (lf 1098999268511744068) (lf 10403029131)) (node (lf 16107552912) (lf 837753097467363352) (lf 16107552912) (lf 16107552912)) (node (lf 139103322218701) (lf 8265123247394833252438) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711438235534524524) (lf 990873291277369356) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 14161191059) (lf 100066497314860) (lf 14161191059) (lf 14161191059)) (node (lf 16845856939) (lf 1134992876326191132) (lf 16845856939) (lf 16845856939)) (node (lf 15369543845) (lf 81370236256276) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 7453223277486374420500) (lf 3424537) (lf 3424537))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 14698111115) (lf 14698111115)) (node (lf 8043708269824413548682) (lf 1080966172666970152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127590605) (lf 1062972119552196658) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211591) (lf 7231925407792333471780) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 7748515314347014651954) (lf 2483200005)) (node (lf 57727112241189) (lf 1116971880478572560) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839151175) (lf 1008919572671742004) (lf 5839151175) (lf 5839151175)) (node (lf 16712130791) (lf 8707529810309797806088) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 89620667072540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 29140480991253) (lf 7527109335172172431384) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827035) (lf 1004392885984198664) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 8560036924712169029644) (lf 1007711) (lf 1007711))) (node (node (lf 702645114753925252) (lf 136352529055788) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1614019) (lf 8855355975473992138780) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1099000914557960212) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 7231925398996240449556) (lf 3227941) (lf 3227941))) (node (node (lf 10537312397) (lf 1135020366734786638) (lf 10537312397) (lf 10537312397)) (node (lf 121509793849541) (lf 1008926169741606952) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 1004411581708681284) (lf 16175194319) (lf 16175194319)) (node (lf 3440975) (lf 7305793448880598712356) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764852231) (lf 819744752043212816) (lf 8707908135768241799218) (lf 4764852231)) (node (lf 102816082649227) (lf 7526974227183351070744) (lf 102816082649227) (lf 102816082649227)) (node (lf 712729) (lf 1135039055815114804) (lf 712729) (lf 712729)) (node (lf 8658034745) (lf 7231871349203642138632) (lf 8658034745) (lf 8658034745))) (node (node (lf 5301739535) (lf 1080971123422527516) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730988573316399126) (lf 8265105198911463276568) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876131) (lf 1062972116733624328) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 882782497342423052) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 117660831105076) (lf 14429642899) (lf 14429642899)) (node (lf 15503909063) (lf 113254932512808) (lf 15503909063) (lf 15503909063)) (node (lf 1117024664621465828) (lf 1098968476817285156) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522861) (lf 7453367392674450538516) (lf 3522861) (lf 3522861))) (node (node (lf 86441664369572614215221262) (lf 1135030262339436640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339913230) (lf 136347495333932) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200706664) (lf 1004418178912763974) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490139) (lf 9003056033251550101540) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9739988966106397196292) (lf 1116982327450206224) (lf 1098993765584617528) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 783709901133545496) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733373595) (lf 8265105227498765598796) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1044909887320424456) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956877) (lf 112163272884264) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119913) (lf 927827290380107804) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047258149) (lf 1004418175020449804) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 8707773006888699510796) (lf 3227913) (lf 3227913))) (node (node (lf 10268885128) (lf 963877534855512118) (lf 10268885128) (lf 10268885128)) (node (lf 58829174300683) (lf 119852807651368) (lf 58829174300683) (lf 58829174300683)) (node (lf 9224444023324234301610) (lf 1004410480452206634) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 6567788577942053109796) (lf 3522871) (lf 3522871))) (node (node (lf 417827) (lf 8855121781696298680336) (lf 417827) (lf 417827)) (node (lf 1679505) (lf 981897974504865836) (lf 1679505) (lf 1679505)) (node (lf 16577896691) (lf 1099000918181838922) (lf 16577896691) (lf 16577896691)) (node (lf 3211625) (lf 7748515307749944885286) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 1044956070969933862) (lf 286725)) (node (lf 1351717) (lf 702640710196887568) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 1080981565829988396) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1062964968028889170) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268778629) (lf 878287699444989976) (lf 1099005860212703288) (lf 10268778629)) (node (lf 11745452199) (lf 963853888912719896) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 9298167931624653324364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 9002920909869565952008) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187981) (lf 119859854393384) (lf 1187981) (lf 1187981)) (node (lf 11511308765289750265880) (lf 783712100156801052) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7852564517) (lf 1098955282677751820) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 1062970467734618124) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 1080971125167358006) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233317385788735498) (lf 918834384642424872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 1062942977796333610) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 8560036937906308562980) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1098999266766913578) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 963849490866208784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 958547) (lf 1116992771199516724) (lf 958547) (lf 958547)) (node (lf 138555110105330) (lf 6051162634893771505672) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11476885643) (lf 1008913529116033048) (lf 8707908148962381332554) (lf 11476885643)) (node (lf 63225878454323) (lf 1008889885857579032) (lf 63225878454323) (lf 63225878454323)) (node (lf 1008927827197264028) (lf 9150593986731289870426) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 139104664527069) (lf 6567779557548658819084) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161436819) (lf 112163272884268) (lf 14161436819) (lf 14161436819)) (node (lf 16980074653) (lf 981870486713958428) (lf 16980074653) (lf 16980074653)) (node (lf 7047274535) (lf 1004411578487455764) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 9002749779680795328532) (lf 3473693) (lf 3473693))) (node (node (lf 10477894764999764770828) (lf 1008918477656555596) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59928551710789) (lf 1008918473160097832) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598604) (lf 108858027065400) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162443) (lf 8560090981101837107236) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074084997) (lf 10939293740) (lf 7748524321546269409330) (lf 11074084997)) (node (lf 57728185999397) (lf 7896134284241535614992) (lf 57728185999397) (lf 57728185999397)) (node (lf 135804116164807) (lf 1080981565829988404) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 738665109437841416) (lf 16577781975) (lf 16577781975))) (node (node (lf 112709673787525) (lf 918820090991108124) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 8265060162915189489688) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101313244) (lf 882780300131205128) (lf 15101313244) (lf 15101313244)) (node (lf 2056431) (lf 990885385905455116) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 837765199141748782) (lf 1237015) (lf 1237015)) (node (lf 11953940561512599404548) (lf 8265069172313467502620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454243881) (lf 882795693293994020) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309863) (lf 8560090972305744085012) (lf 3309863) (lf 3309863))) (node (node (lf 270363) (lf 1117010366271782998) (lf 270363) (lf 270363)) (node (lf 13758931085) (lf 1117024657037197352) (lf 13758931085) (lf 13758931085)) (node (lf 16040911023) (lf 120959433171012) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 8707745998485074772004) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208302727) (lf 918841536031588368) (lf 945863679390810168) (lf 11208302727)) (node (lf 1053937981793255562) (lf 83565836828696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 794649) (lf 9298276005921082507318) (lf 794649) (lf 794649)) (node (lf 136905708437736) (lf 765686707202113544) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 13892706439) (lf 2953117731) (lf 13892706439) (lf 13892706439)) (node (lf 135252212596902) (lf 8855419023669752184856) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990891) (lf 738667311078342668) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 1062926485121597452) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 131954482479156) (lf 1253401) (lf 1253401)) (node (lf 1908935) (lf 136347495268392) (lf 1908935) (lf 1908935)) (node (lf 8255266891) (lf 1004411579695415334) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 9002893894868871446548) (lf 3162419) (lf 3162419))) (node (node (lf 1826967) (lf 1135043456478969976) (lf 1826967) (lf 1826967)) (node (lf 13893165199) (lf 1116992771199516716) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 1062972120894373958) (lf 16175177961) (lf 16175177961)) (node (lf 3440993) (lf 801731996895559718) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 8560090984400371990570) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 79167790317584) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107586579) (lf 1080987063388209196) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 127558113624159) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 89620398571544) (lf 8560199085085080240196) (lf 2885787659)) (node (lf 16040452263) (lf 1134990677302935576) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 8043744299713359953998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 9003074032256896827400) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570207763) (lf 131954482479144) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909034) (lf 918820090991181852) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15638241477) (lf 1004393986301149204) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 9003074034455920082956) (lf 3408145) (lf 3408145))) (node (node (lf 10537361555) (lf 927843788759089210) (lf 10537361555) (lf 10537361555)) (node (lf 120410282221707) (lf 1080963973643681832) (lf 120410282221707) (lf 120410282221707)) (node (lf 59930162339885) (lf 122607492333618) (lf 59930162339885) (lf 59930162339885)) (node (lf 3547567) (lf 765702100364902436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3416479) (lf 882803388063350834) (lf 872488965)) (node (lf 819750800901554310) (lf 837748699420852240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7852417045) (lf 1135009369000722484) (lf 7852417045) (lf 7852417045)) (node (lf 2023543) (lf 7231754255613330292744) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 1116999920173121560) (lf 9003074072938827055186) (lf 1155085)) (node (lf 1089973376620322978) (lf 7527091320773662916632) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1135030266232406172) (lf 9298276037806919712880) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1139548161054703836) (lf 7453223273088327909388) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1946361877) (lf 119857706909740) (lf 1946361877) (lf 1946361877)) (node (lf 516151) (lf 1134992876326256668) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1004418175557320724) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 8560036929110215540756) (lf 3408159) (lf 3408159))) (node (node (lf 1279038238836817932) (lf 1117004870861127756) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1495237412451287052) (lf 1008919572671741992) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211047) (lf 122609640030264) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 891802890870915108) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 878287698908119056) (lf 8560199075189475590194) (lf 13221601413)) (node (lf 10920940896786378424328) (lf 8265123208911926280208) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1108007568553951430) (lf 1080983764853276724) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 7748371176069194350600) (lf 2039929) (lf 2039929))) (node (node (lf 918813498284261508) (lf 927831143905607708) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 7896134288639582126104) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 909801897895477256) (lf 942183) (lf 942183)) (node (lf 137455464202462) (lf 801717703244398604) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 5838659603) (lf 1135002774548742190) (lf 5838659603) (lf 5838659603)) (node (lf 1630279) (lf 9150666010240467468316) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 909817291058266148) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195179) (lf 891794094777892884) (lf 3195179) (lf 3195179))) (node (node (lf 778273) (lf 1080983768276009050) (lf 778273) (lf 778273)) (node (lf 130306960629957) (lf 1008901980485435436) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 1062957271447494724) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 990907377748951076) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 963877532305375248) (lf 1098986069003108408) (lf 11208417415)) (node (lf 59926403964941) (lf 918817891967893528) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794139) (lf 8855446063959214129210) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 7453286321284087955464) (lf 8389615731) (lf 8389615731))) (node (node (lf 9346855575561) (lf 95668450738216) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813353) (lf 9150666008041444212760) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 122604942196748) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 990899679556829196) (lf 3350935) (lf 3350935))) (node (node (lf 3825410069) (lf 138549404860468) (lf 3825410069) (lf 3825410069)) (node (lf 1613961) (lf 1008901980485435432) (lf 1613961) (lf 1613961)) (node (lf 15906726091) (lf 122610311807014) (lf 15906726091) (lf 15906726091)) (node (lf 3309875) (lf 8707809040083765051412) (lf 3309875) (lf 3309875))) (node (node (lf 6509830173) (lf 684626311150501904) (lf 6509830173) (lf 6509830173)) (node (lf 16174932173) (lf 963882476215304236) (lf 16174932173) (lf 16174932173)) (node (lf 7852679251) (lf 1004418179181199434) (lf 7852679251) (lf 7852679251)) (node (lf 3539297) (lf 882796790993584166) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 120957688021034) (lf 1597573)) (node (lf 125355399856260) (lf 927820693310341136) (lf 125355399856260) (lf 125355399856260)) (node (lf 102158438020456222074355730) (lf 1135039055815114796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 134155183489119) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033385995) (lf 107212584681496) (lf 8707809066472044118084) (lf 5033385995)) (node (lf 1433745) (lf 9150368770466037219352) (lf 1433745) (lf 1433745)) (node (lf 139103053766861) (lf 9298140911126400680014) (lf 139103053766861) (lf 139103053766861)) (node (lf 1711438235534573684) (lf 666609714423037964) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 10134659219) (lf 95668450738220) (lf 10134659219) (lf 10134659219)) (node (lf 12550824091) (lf 1008892084880769052) (lf 12550824091) (lf 12550824091)) (node (lf 15906676901) (lf 801722103908155412) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 738671706507608084) (lf 3522833) (lf 3522833))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 12550627475) (lf 12550627475)) (node (lf 129206509461643) (lf 963872580610506792) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824868412175078228012) (lf 891810589130145842) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3293509) (lf 8560054952304818077732) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1098976173398360114) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 981863889644191760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852302357) (lf 1080976068271767604) (lf 7852302357) (lf 7852302357)) (node (lf 7986667575) (lf 6272559592575707807752) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217707533) (lf 89620667007004) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579237) (lf 8855256894083166552088) (lf 31339638579237) (lf 31339638579237)) (node (lf 778327) (lf 666607518017028104) (lf 778327) (lf 778327)) (node (lf 1056831) (lf 9002749775282748817420) (lf 1056831) (lf 1056831))) (node (node (lf 86321931657363) (lf 131952334995500) (lf 86321931657363) (lf 86321931657363)) (node (lf 581699) (lf 7600977378459460927516) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1044957719029415956) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 8707628896098669903892) (lf 3522847) (lf 3522847))) (node (node (lf 121506572230805) (lf 1008919579315667022) (lf 121506572230805) (lf 121506572230805)) (node (lf 14832738507) (lf 1080981565829988392) (lf 14832738507) (lf 14832738507)) (node (lf 7449731119) (lf 134148203995192) (lf 7449731119) (lf 7449731119)) (node (lf 3490125) (lf 1044925280483213348) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 107212047745040) (lf 9002956961756329164850) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 6420169582758764707864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 1117015860944044084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131113) (lf 9002749773083725561864) (lf 8121131113) (lf 8121131113))) (node (node (lf 1140973579) (lf 1008895937198424092) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258007) (lf 9150512885654113337368) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925349) (lf 122610311561224) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 8560090967907697573900) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282175639) (lf 112163272884276) (lf 12282175639) (lf 12282175639)) (node (lf 12027736550504384708614) (lf 100059182366760) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803301) (lf 122610311790628) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375405) (lf 1044916484390191124) (lf 3375405) (lf 3375405))) (node (node (lf 188431) (lf 1080987068958376032) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 117653515960364) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 909835982755938374) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359067) (lf 1062970469345230884) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13745036271621) (lf 1008913528579162128) (lf 120960372588600) (lf 13745036271621)) (node (lf 11068532857727317475340) (lf 1080947480969150488) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 138003542139091) (lf 8265069198701746569292) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 9002812823478508863496) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 102265520603176) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136297) (lf 85765396955164) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315726437) (lf 1004411577950584844) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 8707754992490189996044) (lf 3383707) (lf 3383707))) (node (node (lf 84122707067016) (lf 878304194132918326) (lf 84122707067016) (lf 84122707067016)) (node (lf 1663051) (lf 112155286732840) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 1099000915765919782) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 9003056024455457079316) (lf 3424567) (lf 3424567))) (node (node (lf 303139) (lf 7895891089861657165840) (lf 303139) (lf 303139)) (node (lf 16175079631) (lf 1117004865827602476) (lf 16175079631) (lf 16175079631)) (node (lf 8255332435) (lf 1062960569982378058) (lf 8255332435) (lf 8255332435)) (node (lf 3309923) (lf 1062940778772758566) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 8560172049193664806954) (lf 1597575)) (node (lf 30239724216359) (lf 1134986279256391696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089988771729391762) (lf 9150503890549486485550) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 1099005867393450088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476770955) (lf 927848735823216664) (lf 8707908145663846449220) (lf 11476770955)) (node (lf 1466419) (lf 918817891967991832) (lf 1466419) (lf 1466419)) (node (lf 123709890863261) (lf 8855446079352376918102) (lf 123709890863261) (lf 123709890863261)) (node (lf 139105067245789) (lf 8559955859918876213260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013723795) (lf 107214597963820) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 7527055294175667142684) (lf 138001260109979) (lf 138001260109979)) (node (lf 9003074085041038983332) (lf 122605479067668) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473689) (lf 7748371182666264117268) (lf 3473689) (lf 3473689))) (node (node (lf 14698373275) (lf 927853684363739212) (lf 14698373275) (lf 14698373275)) (node (lf 8634004080183119200394) (lf 1116994970222805032) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007368016167116) (lf 1099000916571226162) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227975) (lf 7305712384087305895972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 990899682106966066) (lf 4630683653)) (node (lf 31338833174537) (lf 1134986279256490000) (lf 31338833174537) (lf 31338833174537)) (node (lf 7986667591) (lf 1080977167783411764) (lf 7986667591) (lf 7986667591)) (node (lf 16712130775) (lf 9002677715489687502856) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000834017446539126980612) (lf 107212853116956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 8264979098121896673304) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827031) (lf 1004393985495842824) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 8707610877302113878028) (lf 974959) (lf 974959))) (node (node (lf 85772108734610) (lf 138549404860460) (lf 85772108734610) (lf 85772108734610)) (node (lf 1630403) (lf 9150503880653881835548) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1004393987374891044) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 7305712375291212873748) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 1135020368882270286) (lf 121506572181645) (lf 121506572181645)) (node (lf 121509793849485) (lf 1117012562409111592) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194287) (lf 909834883244310596) (lf 16175194287) (lf 16175194287)) (node (lf 3457359) (lf 7453367401470543560740) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764917767) (lf 878301992559493136) (lf 9003056040948131495986) (lf 4764917767)) (node (lf 129205167055019) (lf 7895909108658213191704) (lf 129205167055019) (lf 129205167055019)) (node (lf 8120967255) (lf 1135043453861691444) (lf 8120967255) (lf 8120967255)) (node (lf 8121032761) (lf 7453232278088559411208) (lf 8121032761) (lf 8121032761))) (node (node (lf 5301985295) (lf 1116982328255512604) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 8855401009271242670104) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 1098953083654496264) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 909804095509299212) (lf 3187075) (lf 3187075))) (node (node (lf 12282159239) (lf 119859854393396) (lf 12282159239) (lf 12282159239)) (node (lf 14430036103) (lf 117653515894824) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 1099000915631702052) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 7748515297854340235284) (lf 3359023) (lf 3359023))) (node (node (lf 1269911) (lf 1135030264486920288) (lf 1269911) (lf 1269911)) (node (lf 13893198023) (lf 138546787024940) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 120959567388742) (lf 16175194349) (lf 16175194349)) (node (lf 3539291) (lf 9003074047650059616292) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740061023700435124228) (lf 1116999919636250640) (lf 127558113624120) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 83566373732376) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003407855819) (lf 9150548943038434689100) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 1062924286098341896) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956873) (lf 113260637044776) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119897) (lf 1008892084880736284) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852630117) (lf 120955675074572) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 9002920912068589207564) (lf 3260681) (lf 3260681))) (node (node (lf 10268868744) (lf 981884785264377910) (lf 10268868744) (lf 10268868744)) (node (lf 99740291233317385855918146) (lf 123151745187880) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1941613) (lf 1004411579963850794) (lf 1941613) (lf 1941613)) (node (lf 3178809) (lf 747687701855387684) (lf 3178809) (lf 3178809))) (node (node (lf 1351843) (lf 9150269686876188377104) (lf 1351843) (lf 1351843)) (node (lf 1974497) (lf 1008919572671741996) (lf 1974497) (lf 1974497)) (node (lf 16846332147) (lf 120960372695122) (lf 16846332147) (lf 16846332147)) (node (lf 3309929) (lf 8560172046994641551398) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p30929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4755833d0a52037401680090006000437986f5869a0e941da83631d5e3ab42b083830a4a0d5403b87a88de714b40178033006a3aac28c8eb70a5213dc03c80dd075f0ebc36f86570de50ebe019802f006a3aac3cd8675075d1bce3fd85510a4a0eba378c0070006158c12b46ef82b207a2373c6ef0f0519d600480010cbb14941aa4631805a147410d458f8dc61ff2294c0d501da0014296830d034600d40198031005a034c06580190042008c04e83c71f02352478c8fc50a6e08d40f48157027510e6373876c80ef1b8c3ce40058346036c03c80dd01da00d4019802d0012001c000800500ee149c11387470dd61e8c1aa852d0a5200d4019802f087115962b083828a5b00b41114077806a00cc0168077061a14a606980cb013e0f1c7c843058f56206c3e44077806a00b418280d30196027c03b81a78a22086a03bc3c7203d001606d807903a6072c0178031000e000c000800500ee149c11387430e8a1b7c37187fb0e9e069c12b44cf867a0f1c1a6430d806a00cc0178eab06da3aca182c02f006600d418284ce860720a43a24077800a068c06d807901ba03b401a8033005a00240038003000201dc11387450e8e1b8c375874f0f46095c1aa85630ad20c3418180d301960284347430d806a0c34267c02d04350c36288851d0a2e427a03bc0070006133429782570ea61bac3d7807684b70cf41e381d98a320d3203bc035006600b4004800304460c34181400581b601e40e981cb005e00c40038001000a01dc29382270e861d1436f86e30ff61d3c3f981d9034f132c2b185650a9e154436b85d9101e1bc439181a683b3036c0ec81d3039600cc01780310012001c001825b034e1c8439386f70dea1e143ad831104f219d427b84d280ef00140d180db00f203740768035006600b400480070006000403b82270e8a1d1c37186eb0e9e1ea43f987a306aa133c18180d301960e94050868f0ad20e0a181c033005e0c0a267c0db03b2074c0e58033005e00c40168009000e000c0d387210e4e1bdc37a87850eb609e42b1825b062219d426984f504350c3606980cb074a02841c1868e86073acc1b38eac844707fc10940778a5e14a429084cd0992001410e81a301b6037407681d903a6072c01a8033005e00c40168009000e000c0d387210e461c9c37b86f10dea1e14407875b04f2088c18180d301960e940508076860700cc0178031005a3a9c74882cd8236050a12ac6eb0f5d088e0ff90db0436034c06584d909b6144428e80190042422c7b1904102764314158864b02b20baa03bc68f07061e9c3d786df0dd6200c3a9825b06221ac433985db0b25001606d807903b607640e981cb006600bc0188009000e000416680770a4e089c3a187450dbe1b8c3fd87f3000a0c3412a81a70e421c9c37b86f5106e1d6c13c84f709a6153c2a886310b9e174436140778346036c03c807701da00d4019802f005a001c0008223044e1d0c36f877f0606163a111c1a301b601e403b80ed03b607640e981cb006a00cc0178031005a14a429684cf061a069c39086f7106e1b0c2c7865d0445163e2c7830504363aa2002c7690e9e001c00280030556134412d430385a20c0a348c75b102a1c9a2c7c0d30196008c10983c71f590c167788eab0a1e3aca111c00700020b44182858f0445195641387428b1f1d0c413877e899f133c2668007000a000c155825b0ed60b5640d8750859b036c03c81d3039600cc0178031000e000c00081a70e4e1bd43ad82790ac60b5411187450dc61d3c12d830d054e000406d8079000e088c3a386eb0f461d1437187f30f5200cc017803103a6072c0d387270dea1d6c13c81a301ba03b401a802d0012000c16684d306aa13d42c783830d22086c21cceab075f0d8c756421b83fe086a166c00101b601e400382230e8a1b8c3d487430dbe200c3e8877f006600bc01881d30396069c39286f30ee21c8437b883700ee076c0ec84c90a5214b429786c3059a0ebc21390de875f00c4019802f03a6072c0d387250de61dc416687270dea1d6c13c87b50f961c8c37887e50e421bdc3eb87cd00ee076c0eb8035088a11b436a86db0872164c86c83ae859b197432a82cca1bf0c1c166469181a6032c01180a104361a3e1e38fbe85ab00cc017803103a6072c0d387270dea1d6c13c85630f6a1c9437987710e461bc440787e50e421bdc41b87d70f9a036c03c807703b6075c003800300020b5416882a1059a096c27f874d0e9e1d4c36f86e30dd61f4440187450f5e089c29385290a5e436486f868f0b26176c36b86db084e1114236468f83b60764348868f0d85437e01a802f075d437608e8142a1b7086c778c5110a3a3bc286cc07701ba076c0eb81d3039600240018387084e11c422286b1098a186423650d783e612cc03d84c521ab03ec869c7e90e27205438945a982ba058401545a58b52135c2d250d182be056c01550cf82aa054c01550cd80e608d2865c785107220aa864c11b056118b605980f28c4f18b426c8626852308041488262a18f109c7e74ae188ce119422c8ae0a18b0fac1b050c38236180c1585073a0d20ea483950c1959632142308c7ea17f055c0be5075a17e41d41d69064a17f0eac1d4906ca17b07dc10650bb8096050a7b6c4251ed942e685b90b9005e00cc74850b9a16e38d401c8e24a16f00c401b803d1c4d) (ReplayFast.packedGroup 6 0x3ff63208f5f82ae0ba2796c427086a10c47af441f8686107a795cf2b1e5a10dc7fe4f2b885e10ac795518382b2460a8c8c1ff008e45ac26a821aa12b10dc21790948fdf07bc3f781ab0e571e3c395518f831a19dc2048470a2c7458c7e1518d88ca116c5da518b88d2119422d8adc8b7316ec2dc84f2a313055c1724821904620828c3c5370ab93bfe1d383ad1dfd3a2628e8e88a1333d9c2149098a30b1b14357441f8c1a107a8c1c4bf0c8e0d7422a5005897e43348b5864708a940067989005085a40028c0cd3d1c1a10b46ea441f824e107a8bfc37507be0d828bec3410af613ca8bdcaeb178601ec528517989c6007c11a44c78976131a378c04f0de145de2b1808f09a6095c3fc87558f1a1d521a6c055069945d608e8420a2e7005c00f808aa2e3459c8b5516f808a04f48b6c01b011545ae0338234a2d312f425f841aa2cf14fc29d86ce855307f415451658686047420f51639e4210b47e751618686107a8afc52500b6154404087ff0e031f84380515d840214dc118515b81b60a128acc57b015609a28abc4fb0aa145562e385c309e5454e0fd808f04b145461ba83e506c143168628374a29f29440598b4ca29b29944ff80b31519452e0b8816d1d2d452662d8c512266317a77dcefb1dde0e9c78351479cce05b479a51458d8a19aa8a1c15908a545062ff86030641426e1d4909aa27f07ec04c82588f2f1f843cb513d83be05f289dc51b0c49084e02682129d1b1aac3134e8980aa086a741ce891d1a10ac741513989be138434550cd8a82433289bc135035544d62858537220d44ce36986710b0e1a64898c5d9225f20b4417880ea25b16cc2c485d8a25712cc36d84c4a253140c2b181fb011e1ff412b91278a521ce2892d1070d9d448e19f84c1097e0d82890c295014a03a41cf511f8132095a3b3c8270ecd304e60985890b16321a609cbf30b0e304a10cc1ff00a2086288ed11d048a08fc7c0511d9fde08ec7d6511ba236141c28190a2a2373f1c27f8fc8a233049c21142d9865e0b6288bc035068e01f488ac6fb0f25444e01a8346a2230cfc03680e906c108ce1008073051e08ca887c0a107391d7e41c875e835312cc26281a9221b1f94391c82f0e45442e0ac817ca1df18d487751098bb61dfe3bf87b8a20f19ec33c84f281a715cc2e540d181a200440695105840208ca881c0a1073d433610090cca20315dc1cf839b00461a0427950ff83a603da87ec18908e543ee2d985daa1f316cc10f8284a1ef02841d050f58d9e19e42bb84f2a1e7142c2b785a28fd71fb43f550f1809a086a877c32f043e16cc14281d705b51d160258744a1db19dc0c68310a1d712f434486cea1d3183409382b0900b134c4028596a1cf13f410750e58a5e01841ab50e380fe20a639d86fb90521bea870c04b037a050a86fc1670101436e08380cea1b303b414e50c380e60dd2845c3ff174d407e3a8873c9f7b092485e4f1d8ed21e4278dc5e90d5a1692402c803104e1fc23fec1f7007209c410847c98ac216523cec0430f391ebe2b1826f0b291e9e18d81e88f3b0414067479b868e165c3ca8751903620123a7c27b01da1d362e6829c8deb1bd43a64745800e00aa3a1c64b02c60ba2382c7a70deb209c3c8420d807607ec135850904191bce0ba81e88de30f441a646eb8a0e0b2410846e38c96058c22946df8f4e209c382468f8cc61b3a33ac67d091505162888214827f0514009813e8c63027c065456583fe080c72143af868215ec055839e861b13cc2e585ff0d9d01e604f828704cd00b609d80078232045c0f4400581da037403c8005000e0c3429683c7067a00b4069834d006600c428a81bd1e490c36003852d006a00cc018802d1e323f1c1e686f4842f1bcc3a14007806a00cc017802d000e0c347558eb5078a07641b18eb71d5a13e432b85250dd619d2003c63103fe00d4017802d1de6145c10b4005800a036c03c80dd01da03541d7852d0ffa001c34783c709ee00cc018802d019e027c0508f131e3a0d8c78d85250cea1e6c3ce86df0dc61fec3a787a90a9e1bc42c585648d1f14b43fe901f000d002626085c907d1001e01a8033006200b400480031a923c643d783a507761a3c2b083830f521b8c3a2879d000e19d47c08fbd04020cfc0398541218a1d440d980c50f911ff6296803300621ff4845836d1e45422e3fe901f805a0f1c37a4ef1840a430a3fec033006a14b43d780311e3206f41f58afc8f5f00d401980310f5e3c623e5c7fb0aa1159600480030ac91f262d481e88f6b1d1c3d1c7e10f451ebe01686f5837a034a1d7c07901ba00d4019802f005a002400180010a5a0c34755833d075e3adc28c86f4875f0c3427b8033005e00d41d78eaa8f071b0c2ed88370eff20e4406476d904e1e9a3b5c33d06991da636f879a800f001c0008527044d1c963cd86f3904e1fea002c0050de60f1c39241d9867a0762294c8270e990016379852d034603b401a8033005a00147e383cd01a50016019852d006a00147c086f30a52068c06e80ed01aa00240018725074a0eec347856107061ea4371879d0cea3ef419f80730a8243143a8c035006600c478c8d49005a032c010809d0dde04ea392c0ed03461bcc01680d28def00840a146f38a5a00d4019802f005a3aac19e86f31d6a0f1428a834c8dd71e8c2a886eb0ffd1bce019802f0a5a)) (q (ReplayFast.packedGroup 6 0x3da8e5c6dd0f2147260e98312a38f16c42ed51c5898a470e3f58816a3831c5c07c51bf8f721c328dec5b7050946ee29b916aa37303e48dbc7170bb546d60d680fb23671c4c39351b1a25e1a628cbc1e502f9463e34c917190161f928add1ad21a603e28a4cc5f22922cb2620c0dd188131263f584c492d71e5c39949698eaa1cd2316c051034d09d662f8b830c5a25a41918bdd044630b4023805104ea05fc555427598be43f462b81f30daa19cc13a84c5147a1f9403d880b21aa25ac34c4969965a2e0c5ee8223008e01448a48c5703de1b540bf8aab098a1fa4389881312d228f414b829b183a20bc62d496980f602cc07d462d8c5a463c87e896918ad25ae2c48c3907f6316a4b4cb8312d625a43139171010a021c8ad8fb51aae3f6422c8431086a431c6248fc31e4204748c18371036a465c8828fd504823e128adc1c122b543560fa80b721aa13128c7d18f0c590196031806503d14686374873284eb0a6c13a86d318b5463e55590fd08ce315a13ac673052e0a6c60e8c5b04a6162413a86990eba20d28bbc50b0ab943f626383f107f20ffc24a90fca2432f7405990ffa1fe06b2316d12118be2cb48a48c5722ee01d40448a3d0c5a04a48adc17b02b2456a8bfd0d5235918b60f78bdd016606c439387230e261f9431691ad01b6316c14c8c1ca2ef317c596914918ae45c6885915b88b231228a4c3f107f20ffc2008c411872316c51e80dd0b6202d42c386d303da44d607b85d90e2f1c5c40c5121a2422aac5968627027e04bc793843106de3c62896c043019644a600c808aa243317c5558b2d170604fc0978e351e2e08fc03d824b1e2228f4791829b230e316c5ee850b0b123c9288fc35b08a9445e33887e0a227037407c5101808e088a87ecc411872316c2d89148a1eb049c30682b2a1df003c00d8142a1cf0d0487a509b868245fa84cc1fb22ed1e6e19a879aa00b08048d048418402401241fc20122e106a60f781a8907b0cd488b483b8682448241cc2f721dd20de7969098905f1b4c896462d83da18b2416c4b5231d209e1d5909a90470cc48ad481d840244d240dc2712251205619a91128fdb15a488f47e1896a43f232ec3370cb91bae01e86ea8fbb07dc873478f8682440203cc20300f10a0e198828284b307ec12c425783f6095a1c3c339070d131625984c486a30cdc1a84357866e0d5a16dc32f05b508a60fc8228844b07e4112422783f2089a142c33105090e0e19c838285bb0cbc16e430f865a0c3a140c3310501083e0fb820e842307dc10842ab83fa0aaa1a3c335068d0d4e19b835286ab0cdc1aa4359866e0d6220bc33b082d11ce25a847287b712e41ed472d8f1e1cb23bec78f0ef91dce3c787728ebb1e3c3ae47178f1e1c5a0eec7ed03b91ca63f687288f6f1fb43db47c18fda1f023c6c7ed0fb91c563f68714801b1e3400647418f1a1d02385c78d0e151c0e3c687028dd31f8437447098fc21c22409c81510251efe40a87be8ec720543b1475b902a1d6a08ac82302291dc641187708f9f208c3e746ed905e1bb2405c82f10591f6641787d88f6720bc3d94787905e1e1a3acc82f0eb11fce41c87f28e3320e438c47d790721f5a3e6c8390f991ee641c87b88f0b20e43c2477590721dd231cc80b0c711f4e40587d28f03202c3c047ab90361eaa383c81b0e0d1cde41387368dbb209c36e47c5904e1f12361c83d0d851fe642086c28fef20ec36147f5907e1b0a3f9c8370d8518e640e863889a71fd426947f18fe6134a39bc7f109a51cd63fc84d28e671fdc26941dd8e6a0772398c73303b91cb639b81dc8e371cc40ee47198e5a077208ac71b02291bb638c8114801b1bb400646e98dd20032372c6e500191b86370800c8dbb1b7400651af80a61daa188c32d06210c4e196831288e312d42384445896e11121eec4b907b90e0619c8380870b0ce41c2437f86720dfa7b6c4331ed9466610191988ceb12f433a516b840245aa378c33d0de10d3619e834ca28712fc8a1517d840645f28bac34322e9084e0ff8212a35b07d4895513f8ad244fa887c341221d44663069118a1ef0d0487b47fd8a061ff2876c32d21d905160ff8144a2070d0488150e5866e43928d5c051044508560ff821487d313041f442638406098a133c20304cd09961018264890f12f424343a386820e8a1cec34107390e6e1a0839aa1930814864441b8686106a11ac201046908c61008230846f080411b4269840609a2148c0a305210ab610282ac8563081415844238686108a20ec343083908be100822e88af12fc22b4455897e1152229c4bf08a50ad610282b4855f081415742b3840a0aca1b0c33f06c10e7e1a0839e87430d041d0442186861082227c4bf089d114625f8450891f12f4247448b897a122a244c4bd0911123625e848ca32b0cfc8ca51798a2e43c28b4c34322d14566101915889e313c48bc51a98a360862371c4bf0dc543a610290e8a34f014c0ec51a58a1a18928d1c1c1027d1c76411871ca343433411a853706e9467e2188fac84671504119472f8e5e07728cec50d0aba466e27086248e97208c3a5500582b240140bc477790461dda800c06b03d13cae7959000a3330a240518266a187019c86142938d9e0a4c0f4519580e615041b040e581ca46528cbc175010a07a48cac0e10055464e00b84db0435007e271801f2209) (ReplayFast.packedGroup 6 0x4582964d2c9041d4b6e3d18732a5b3092c01a87990f261c0c2c7808105f2455a11bc265046e098a96bc70124fd1c6e3bb871aa5ab17342a752d38ade440a968c5130d4e188a93fc05b0101196632c808882d700f40b5824524fd18962738624a59f003c00d8140a59b1aa431552cb811e02fa964c73f0f2e0d1a963d1f70a9d4b162b18736a4db4b1463e926d15894b1621d90c108be118c56351f98d56188a3eec4fd23f21f72414c82921794b0e25c80df03b94b062fd8736846f137c00c8236a57f05c404052bd81221cfc38480c0a5770f7c1d752b98a4a0d4287bc47521ed4ade04880c0a56b179c2d252b3875a0d1a958c5190de14abe3008622a55b15bc2cf52ab809e1daa954c10507960332953c603055d4a9604780c0a5471c1c39e52a1837e42ea94fc65701114a76292805b06ad4a6e2929156a5330f2c0685297823a050294ac4d90026086a949c3c5234d4a461e191aea51f18048ba528d808e146c10d528b80ce08ba944c32d0ce61fca943d1e1217947f630591fc8d3319cc34c52338a8648cc1ba528581be47fa941c15902f14a060e980f8a48719c436a81ef248647aa93fc0811052083a93ec19f0d12122a93dc1f5241d49e631b815105b549de1e685a48fef1e1c3fb527594f6162453b5171a2e21a72939c5b10bb11d1604f82030e8949c673f816d1eb1304e9388c13181d49c66098cab0b22320a937d26f210a196c85a526f8cae197c84451c78a96471a852c5890d3942360b184569df719c48a448279df6209c84683ad214949b623590c0a4d7049409081e8a4d3162c2c38c18a4cf1b6c2c491c0a447488c1a352658f0a0c4a931c6030c5149860c49136a1ff07b438a872921fd497605a925ca4bf037492ec1ed24b747ac869d0d301ed483636d81f524191cc639880f6a4b3010c06552578a26189292ac0590451494e2bc8268a4a304b40f581aaa49f07bc8f551c18ce21a62417c0db238220ba926c7bf0fd1492e1728645056520d615090ec8ee71dcc41a524982360ab2923c16308a949160ac8454a48745c434b524185b21df43fc51498daa452291fd171098948f61a18341091148ee1c7819d091948e600d813aa46f1b4c0f68589016644d291ac72d0f8548ce03a80f8a46346fc07c4c6d8ce619c4636522f81f246cc0d5522d947a06b2915c7290f152f760c3867317ba06b2555c589155548a602580caa3eb47d41c241838256060a913c6bb0d3148963d586e4a4471544910c58f0f25487e022806500554876032808aa437055c0bd521989ae139c31452178a36085290ac223042a004426b8266a3e347c41ed52138a1a18a23ecc7d90fc948460f8807b01f1483e06e80f6a41b16c406e9134a417161c8f9418f831e064401552098c024592903c1e905be0a52398c7130e611eee3ec87baa40b1ee440685d8a407190c367520186f247fe2db83daa3fb181c36751fb8b6e0a0a8fcc55123ef163c39d51f584aa1cca8f9c0db0b6644d28f8d1bf01ed47be06d80f6a3db1b2414a51eb8daa13128f4c57104c91bbe25f86eea3cf04e409b802aa3cb094c18951e38f821fd28f0c7410f31477e3af870ca3bb19dc1bc8472a3b343441754c5f81be0f7262dc689091d060e0c181aa970707bc05991ad17061fa40e9871301ed315e2d891d89873012c0664c2d8fae1c8260ec7230e5d2f7634c8a3d8e5620d2044c08907f628f2596c18d0cee0c4a51ecc5f065230e462f8c5b18ae022459681ef064a0a6c14c8bdd185a28f460e80b923b7061c06d91d5835a473e8d980f6a393055c17551218a6e43e6033910498bf316c62b8c5f011243e451e81f522422cb41918bdd185a19cc8c783fb1871463e36a85912293463c262512198b6315c0fa86d5098a1f943f487230e26448287ec537220943e614d808898b70ffc04440f3a36603ca620c5170429309e0ca848c8bbb16c41ed42758ce211ca044c5dd06522cb462d85dd01120c945ee8c2d030e0fe462b8275147a02cc5c1c1ef23b509d65c1827518b602242ee8bdd064a30b41fc8c5703de1b6c0c384c50fca1fac39181ad04e209ac3b2878b102e0c4c35d82970baa307411e82808bbb316c0448c5f0bba0fe462b832317ba30b42c486b3183a0a5c51e8aab8da643f48d646b38ce620bc2d98253101a1d7c3c291c90505177662d8c5f0da62cb42ee8c5703de131487e858917b917761fc80888baf067c344848c839b177435985d6811330e462d8b831882315c36d808918be45240f784c50fca1c8c8ea40898db6161c87e84c5235a072c0e681f303de28f45558b2d01120c8c85f8c2d184e19cc34c882b0ebe43e414b8c1ca1fb1f943f4880b10261a42620cc3921fa31048a4c329165931062008a3d03da02d4620870f0e460c948e98c2ca1fb43f48a446918d321aec2ec427584ea0ca43484c51808e086a348cb2d18a2315c0f78275239e28f4192869117ba30b462d80b3030e476e8d6910d03591a46192829917ba30b460e80b3030e094c0d6869104e5473e1fe8b2d18a2315c0f7827518720c945ee8c2d0172061c0d687270eb609e42c591cea3b303741ed51d78e2603e28eac32517ba30b405c91d3830e06b28e8c1ad221a13128e7c29b18b531465968275080228f462884c6a39b19f42464c5183da12742498c3918a202d40c481ad0e4e1c4c620c3f11882))) (q (q (ReplayFast.packedGroup 6 0x4bd405e814d07561584048852d1a6e13dc99c8de721be4b841238db9084e36ba86fd1e300d2437c99c8d53084e357a8f1d2ff26a201a26f3c4bb097a1cfc39e87091bcd05369a89339097612f40e091e30299437e8d580689bf31e643ca870b1bcf1d44060859703464d82113c52700b2090c113452d807200bc01d852d1a920dbc65e4cdd8a3a4de205ec0bd007600e46e88e891ab502f69cc8cdd1bce37e404883391a6e02f43c887990e161d047de8d5b00a2437c0a181a301823a241d48dd0a1bf042c08d86dd03fa36727dec4fd1f7902f69cc8cdd1bf24ce469b80bd1ab6092486f40bd80a202f286fc4fd21be4c5a05ed1a904363a2427a80bd1ba1437e6f38091067207dc27e86dd217a042c39f870121be014c2c98dd0a1bf379c86f8140a73f13f485e539d8382050a9cdc65f01114e6699c8e0906de10946e85373808a4d026f3c4bf0982016c02c8d739bce46546b952f5a5e24bfc03492f5267212ec25e81c126a2478c7048e2308563742998c2c501114bd603492ff097612f497a806925fe09c48d59339097612f46a48d53038212a4355842b1abd4bd60e091e2a5e301a497f92d9897612f49984def8ae209a205ec593017a37ba8facd3f232a3532860c60325e9164e1d48346829b37bc6e080bd885637f2034d2ff1a5601a40a68d23007634dc27d83a9068e02f41e48d3b01221e543a884bb097a43040d184a90d1a164c97850c1879234ec691803b1a6e13ec1a387990e1603042c9c2711a1a44041a78374817b0534691803b1a6e13ec1d483470f2a1d443cc870b012212ec25e84c1094e129499581a30d1a34ec05e85612726164a0a6c3c31c3e05341d5932b1a7505360f3836f02f2053270fc4bb097a194e35584a4829b34dc25d84bf0d9634f43328657218101a6693806906c6348a034d2ff1a5601a426084bf1a4e465468781f9067234dc9cb84fb00760ea41a38797029a34ec2b087330bda45a42068d2e829b12ec25e86ad26e501a66938e1f1a4634dc0a68cb900d24e648918d3d09aa13842dac6ab0c5505361d4803b09f6130425f8d27232a343c0fc809106724e5c65884b10486016432983471a7a1e443c993370caa1db436e858f1a5e08a41c2814d022615442a792d90ace1b5c2da4e1f898212fc8ca8d0f03f2024419c8d37272e12ec25e8e1f078634bc252932b0d5634ec69e84f70ac20eac2f791f4a7330ea469b84c1097e349c8ca8d0f272e32c4258865306d232e28f1c3c3094d194e27c8059048600bc04883470f221e4c32a876d0b1e08a41138385070215442a7863501be16cc2b3865323c60f7297fd2ff1a654e5e25f84c10a4e149468791951a4d48d691a83daa72b12fc26085270a4a35948ca8dbca71f4ce46e24deb897e13046bb91951bd54cfe25f84bd267d4bfe97f938ea72703b42e68404a7230dbc66b538fa67238042138e18a71b4e341e28dc8a71b4ce49c5c42b1c014e2625f84c10a4e14949c3cd6f232a378297fd3371a664bfc70084251b914e1635485a0a7071db43c88346a7031aa498d537f848e36929bec03b01821c2c3cc8346a6db15c42d052ff9a6e469c1d283c506de0d8c97f8df2a69f118c2a852ff81220ce499b8e011c2a335c6f084f70ac2016c292843d06ae1e7c03b87ab070a380420687f103ee46a46ab4e1182360aca702c50925fd373625e84c126d934de7088d371b9a38149a5c4bb097a1aac1e184a49a6f381425d84bd269634dc9a78e10a6f701842978354a6f30f0c3b54e1f897e12f420e9169003613848914e059c3e381421a8d369c0b387c99c84271c094dde0349122a6eb12ec25e83d10386129a9b9c3c909494dc628a91aea6df12fc25e84c1073a0e6c01084e708454db61dd910ea6d712f426080ab0af60e8a9b4c11b26cf180c159536587724cb29adc3bd26b54d8e1da935aa6c31a34254535f8032032a9aec4bb097a12929adc4bd09820e741cd801109ae1daa9acc51b21e14d5e25f84bd26654d5608d8140a6a7180c31551fb81be47ea9a8c4bb097a4d3e0e086ab09514d360f79347a68e13129a5c437085a387c99b8e04a6931b6c8d69347a386176a9a2c6770fee20d299ed33d2687109499c8cfca6830424045533f823a108a99ec43319c94cee2318c44a67312fc25e9334a66f18048b45335823a1072999c34322314cc6356932f838212a267bccf7232a33aa10cc51704314cb625e84c10ade0e6a995c4bb097a1ab425253298942131a993d2210a9d4c9632f82410aa1490603082268b6b089c11485b50c6a4902734c26b1cd14c8e99182bf058238d2991ce3905923912990c31522b14c7e356931aa63b19f4243531b8ae2169a98cc5710b454c5e39c90bca62b15ec1d05313a3ee42f2988c28722094c3e04883ab017d4c3625284af2617065424753038122158498153098a4a016c1aa53078ac609bc8a952558a4e4952982c5250aa14c0e1d58382a11b192c846530180320e7a97fc041042138be01c80331c5d4bf630092fb88ea45d297cc021019d4bde08380d0a5874b0c3fa52f58d4e4bce289862aa5e30e9c2b08596a5df05b404043c18a260f042b785a6a1ef0efc87b52ed809606f486e52eb8caa089a974c5630b294b9e00c80cea5cb004c01080cca5c7161c89a52e184e242f280fd01f0b290b760a882dca5bf14942a752dd8c02) (ReplayFast.packedGroup 6 0xb2436585431a2519663fd865909f2358c32b85508cb3091c6954413853e1354628429f8d96150c9bb8d2b053e3534268928d1bd6199c1638658853f0a7c6b085430826366469d4413853e358469593770d96150c2098dbd1b5237ac33386589b531b2c28c866b24c5104e14f8d611a56091c27e9357199a150c020820f0e7e1cec3cb858f1b5233dc21684129b530104695824709fa358c6cec4bb09820d1c1d2810525aa101214fd3771ace019c0f386cb053e0ba411a4d99858634aa6b0c4bf098235826c6c249041d36266f59337199935ce1e391a69ac714942938d631bd64cdc6b98ccd084a4e526b1c5250a4e150c21384351ac633326b9c5250a4e150c99b8ccd085201a49c492b119ed35ae0df84a69ac74ce41124d619b3246546b04ccd897e13046b591951bb932fe25f84c1199a465465f4d3b844a046c03490e119ed34ae25f84c11b5246546b14d138cca4a7a67bc4bf098233da679c11b00960502672c5e9053932c628992cc9013040c04545f78e061e920a6c22500d217dc1c18cf3029a469a2fbc06907064cf22a2c54526762a9a2a2c45f08d62a8a112c06919ca089469d8383879a12ec26085e917f508960348ce50bee134468681f70a8a089469e88091a6e4e5c27e83390e661e5c3f8858f00d2339408383831a4601041d38346870734dc2688d0d09fa4e5c0348ce5097613041e384050cae17342a642258a8a34dc2688d0d09fa07dc9cb806919ca0e0c26a84d70a32348c19a804118da34ac1d383470f221e6429486550e6e1d046588d1300f2343c11e820f013e09a4133827b062a34641518224996313f40fb826d0fda42f47de827b047a32e487c8d0e98db12f426080a1074515162b085631a564dac68943838a8a1344686806919ca34dc1c18d230fef013c2674383870617de6e68d2a8707010419d84fd03ee4e5c65884b1074e0d1c3c887990f2a14a43b687370e821d442f685f70be617ec68c8d7318da3604689809904da44fc3f68383070a16540c683110b6e17443fb4d81813e436a6b9c01300860acc65c8fbd04da0c546894c6d879634ca5fdc1070809202625f84bd0bde17c469793331a311fe61e584a68f13046c9ce472b83ea45fa337c1fb09ee4b12268d1ab00d2084c672414da67a0f14679406980d24d940348d370cde1344395936b1a2613dc9ad8d2300760eb40a6472b89a234ca2a2d3371a5d1346337841300d234dc2688d5726d635042b1826f09ee4d6c6a4803b075a2fea268cd370cde13dc034936b097a13049b18789267213442a28d7d272a37140fd826f0ac60cec3f8909900ee09ec1db839d0736006426f91231b7a10f487291051ac91516034933926d615142128d808a8b34dc33784f700760eb403493630f120d1c3ca87510f321c2c3c88529066a134425886cb097a07ec047826f0ac646a42a29307017e1e6c95285950e6e1994196830b18da061c0f685cf0ba2148c0d5872b0ff1134699c84f726d613442f6880900760eb41a387910a5235cc2f785fb2352367c6c6811b260e0c2c1594d7389ee00ec1d6936b1b0209bc5fdc79b0d1a0edc9ae4809a67237142f793511ba905361a3856304de023c1d6803b0299201e91091568f134d8c99c8789271637223c4d1a91c3115162b181fb09ee0cd41a387910f2a1cdc3a885450b2919be2098d5b1d1234ec6ad8dd1267238248d4842b1c45104e0348d371bce437c2098d3b0f1219bc99c8e088f1312fc26085270a4a35ca337c4bd098207dc27e936b1b12201c337855f07360e9401c8789217a1cfc3cb8347076a3742403d36b1b1200e427e8739217a1e261238db48ee3008409d466f867614a439b91530bf617bc1858d9d26d2388a209d0df00d24dac6f38d891a6e19bc3b884c1097e0ddc65893971a5e104c68791951a4e023c01c84b10f12091c68f47898676158c27e81f7217a1ce439d85290ed21cdc2c782570bee17cc2a785cf0ba21b0c3b187bf050a4a1402e835488270cec2b1808f007213f40fb84bf096212f4260823d217a1ce439d85290e6e163c12b85f70be6153c13e827f0ba21b0c3df91ff17fa104c5fd47718cde437c0348d37068212fc25e911926de34641d28771076a348a3b8d397007213f419a83470ac607dc3c887990a521cdc3a09307054e1ff2337d0df0ac601a49b58de71b1200e469b84fd097612f4260866f26de0e741cd801909be135c8918789100e4b84123823d0ee246bc6d285950b9a10141a380ed0f321c2c96548078ac612ec260873f0e7a1c243a892cb272616523c4c3ad235e00e427e81f71b7a4e546e283370f121ce49bf92e08f13158c2948737260e17ec2f7830b1b2a4da46ea4771811e200c294825704f644146b1466f874a437c034936b1bce362401c8d3709fa19bc952870b0e121e6439f92e1048e0d1c1da8da48cdf01a46f390df074a158c9b58d89007234dc27e83b7076a201c2ca85970cde1cfc3cb83471b9119be2b1803909fa07dc97087fd048e151c6d28335068e1e442948737260e19bc1538611030e0c4416587710f11201e01c84fd100e20243cb874125c2091c1a38da4a1bf01a49b58d1326d6437c6c183b723c712ec25e84a6a1bf4dac0e08d829bf3019c9a04d8984e209ac6c44de7a6ca01a2296c11b0275053625d84bd1bf102f60f6922e80d3478c97f806925e2)) (q (ReplayFast.packedGroup 6 0xcbc9a247ef8fde1312978c05b253a17dc03f41c7838e4bc29bac32505651d1e3a39240a6cb0574210536181724d6a9afc37907614d760a482d8a6b707bc8e9534f891a121c0cc9160903f202c40f47dd8a4a1f729a1c35b0b953b7e83a8ee71dba0e9c76f43598a5e0d628b4c3bb22d14cfe0198e2f00b6438a991c16305d54bae28c83d4a59b4bac39c52cba69e4392943c041250d49062979240a4c7498c92352a382464b32943d2871bd548b601c92cb254642f271fc189245a47020e3c207264638fc15e8e76836304d47aa41af835e071c0d8533da49e44340d8533b80020d1a995c06f046948be04e922ea64f43d41764fcd9f8e3ad41d48fcca62f29dc2338bc0a6230c8c92c52e1892e1aba654d2e115de119c654407380e6441297fc5890b162eb297acfbf098d085e2938227042e153a978d3231cad4b86234846515d14b560cf819506554b3618b82b2a58b162c05c83791df94b062c580b91d4135fe7b18d7f1eed4aae2358c0ea54b003c9af529f9512117c543529585fe2d52931c46b08c6301292ac2c11ef9491e5468c1108c23022917c1b90195488e1d38814a3ff012c8ff47478e8e1e8c8725221863609a2900cbdf0b0e2f4a74fcf0d1d3e0b0476b4fbf83860342412cfbf104947fe0de813b23eb008406551dda4d6108a88ac03500fe445440a4fbf9026174a757ceaf1f7e0eac7554eaf875a0e9c75751cf813e033a8c5c61d0c323062854d0a321520ea4787517f823e0ac28b8c043019d2f265b28ba90b222f228b4c3e12205457e9938346a2a70064133512789f6488a84cc26f21311e6e280879a8b2700ec2c9512380764aca0b5c2c302d5429636990a495c3462c5704d8d89fa363288cc10324b1437e01c92e0841f00f410750018a264e127dec0df24013dce0c691dc9bd714246f54ddd84de3772717c0331f79387e12192549c13010471747ed83f61fb26fec12909a137ae02083469bcf13ec40a4ddd811e158c12b4dd988ea0e826e8c0070285373632592469b8b14c429986ce9b8314dc98842d98c6a0b621eec4c5249a0f726ded171249d36a60ca848a9b33077c0e24d8980da07a26bfc4371ee532868b3823502aa4002451d1fd0565228645088a309e5271e4e3846113b12b865708aeb15c2117465042cb85420b2a2e0c5c109e535f62c486d30bb135de06e85b107b935ae1db8d67815211f41d04d65813e09a26b0c5b1269134ae2148435086634ac6ea46eb83121baa69dc1ef0355344e0fa91ea8dd707bc0d6443981660d3606e91cf23a50a7e28e834c829b053499b829f2696380214fc29f087205346b18543087a344c375812900d20f0c68046eb8a861baa689c1e7097e078c70f91a7044a071469d8d1306de05e466b816d14bd34ee11281e7097e0dbc0bc8cd702da2b12689cd01006e02d49c8805b02da0d5c2fb807c901314649554439829a096e027825a829b150c154822500d2344c9a184390a860aa41129339053e05342688d1309f60cdc6b18dcd1a7607dc02088090f221e4c2c78d61048e36bc6d68d8f1b6a15849604d619ac612ec25f918d22ad202625d84bd068e0e946b586e7884a380221cc5430552089414f80691a2610e41a783752686202468985430552089499c86e7084a36ba373c5431a260aa4268822526723bc416786e71a7710946a946e78cbe358c123915710021b9c1834d2ba66e3712689c2a9053e150c26882251a924ce46e2843d097e1b2c2a1866b1b4a197c1238bb899ef0b0c5aa4ceb8bf619ba66ec513199b15c49c2420f8586083a404c1670edf010c03388088de306fc09f4439887233ac6b78543097612f41e584a7037e1bae15482248873150c154806886fb07dc37591270fd90aa621982a9266e1bc42148dc48553333401e84fd03ee1bc414f83371ac612fc25e84c10ede35946ea82c9085e37141a19119083a45a46ca810b0042006c27085ed09ce0e8c6e0837d199245ac1679105055210e426982870ad235f23b7cccd007a13f40fb86f102520a7c19b8d63097e12f42608437230238646bb8343223210748b48d9f0216008400d84e10bda139c15e83a31bfa1dbc15482cf04690df627e81f7066e016c6c687390ed21b7439b837d26111dbe3b784390f2e134c1a38561074a4cac7114ccd8de210a46668cdd1a9210dc6af4cdd825212fc25e8cf7086e33748c04cf7897e12f46e28cdd883a4a548b44ccd88521bc499b84331b891bc614f86f10a3a13648b48519199a4dd41b78cdc8de30dbc14f84bf097a3a2465f86f119ba1074009937899bb33742148cd299bb04a485c8cdd0852354a66ec05b1ac613f4124816d24fe457c37c876908b60d5a666ce19085e380265fccbf266e10d470c4cbf88523802636c05519b90a7e2a1829f0ff231b426847f9897e13048fa429f853e150c0348cf7044a12ec25f84bd098232fc8ca87f91bc132fe2a1822500d233dc25d84bd1ade1fe60df87f898db10d42148d88853f0a7c65f816d049204a40f38179097612fc32cca7508b229ca14fc36906de36f42198369053e150c11293511bc1104e0de9228853f0a7c2718deb0cb20da42094659897e12f42f785f1199a44646b04413882635340fb8d671bd613e414f84e109be358c2a186591a2601a41128cf7267e31b46668dd906761cdc2b480791afd344e6f584131a9a) (ReplayFast.packedGroup 6 0x12e425a9472a8fb0284015547b8ed20d4aa3cc24928d151de25c84b50ac20dfa95cc4b9096e4ae2a3ac247041d51ce0488380a8e3047401542598ed24a720c5c05b06a50256294809504b2062c36e546f88f2108420e946d8c864912041c08302f90e162b08384a8d700bc03f54678e72519aa34c7a50ed21d04a33c7fb1c5e162c96f54658b624d32a13c0df284d1fb60fd87eca8c7187c31085c0a8c31904367545f841216247dc531581564c52a2ec63f0ccd4be600992f8a8b7005401180cea8af515c16482bf1e793b5675882bf1da951663238454a4a70c7492954579e320b047ce53a1a3fa0aba3a3c43d0e8d27a630489e90c3225ca304c6152741181630486050d9d515629b8234a8a70a8491550cba1961a5aa28c5ff0bfa1b3a0d6c1ed016606b2a27c51b0c5551363388692a37b037c8de48238b6e087c411544b8c7a18ec2795449892a131aa23c1570c823ff40bd93690cd1441e2ad866a8cf31554a23435d8cfa19e436286650c424d941ae9106872b0e541f454478ab2441aa22c63f248a0da488554438d7e176aa20c61f0cc950fe1048278a7bb18fc22a50ad8a7a1b3a33dc4d709ce19ea84ac619287d064609c813701ca07a40c891e68cf719ec9ee4d7fa15a42546bf543f811218745e5543d84020a52a1dd1590529509e2db9285284e0a12a1cc4092155207e40f8694a86f1e5c6f546258a2618942d054358c02106a856d0ad214150ce26a84df0b4150c6104854b05fa3edaa17c1ed016638faa16c577073550ae2b685a0a64f058c6e686e300e64c9a2a9c5570aa6441aa14d1fb250a509e3e08764829b053469b534d8db64d32a09c1d307b54fa6087810d20794e4e1f083ae8b2713ec2c951238a02448a9aec50928254c8e0df93e8a23715fc88d529f85f24d7262fc5b718bd36360198d8ca1bf140c86f52638cfa4e4a2a0c64b264501ce2a08072a2d315cc8b45235897248d2862d3f9218945469fc9150a48f491c931929ea84b09c47c754238482091c7c254219fe641fc11e8fb4938f112421148ada052271c4565029a052229423189c0a05311ac22f88a09f2311642338a869d873b0c138826f1f213b0e761826d1d553dc62b9839a9e5b3f6c8148f0a906f20dc7968433084a3dc2a0fc06728214b262848041259142b6856842d1eed5026a048f26a8335064721541d802a1daa5ccc189030e2e624b4c53b04611fb62b489690fd9471636d91c50bb1506e22e8bb4a8333e3c1378ea89c6338c41208e28a03700ec3cd4e659cca3ee480d8e549ccb506480d82391cc9506673f823b1fed406e122823f1f11390e7dc8ee704d6406a715ce2b04de09c47214f8384de09c47c18f90818f087c0635417885242aaa0ac0612341478641b8f2d1feb10947e94f839f3210dc7894e7d80b2016c7c14e639e9a3d6c2158f529c0b381472dd1e11bd5394e7c38e5b1ca639041208e469cb7396c12382391cc5396e72d8e7c9f0f3fd4125823f048a3e1a7facff51efe090c7db4ff5849208ec7fa54138a0213ec7ed509f89fa140c284909ea82314ec882540f8a760a3c8824e5b847a396aa06d40d086e10b483e540da0de10bc833540b9fee09b47f05409885a3f4a9f4c04b27bd38ae715826d1c4d40a613590289cd338cc7348e54a15f433c0be4e8b884a10c474550a3a15e428c2139096a15f109421890ae8c1b18349f4511b8a02446aa03ce6704da391aa02d01304da3eb2926d24d2509500e84282711f6d4ffe9ff8c84a8032fdc2358a82a7ff11a456353fd88ce29729fdc3a9238714249434281a3860732063c2db0ef20a02061c0c3018e4342916c26b24594fe619f833d06e94d0e29c9342a45743b49159260a7ef131c2498310a7eb077c0f280ad219d0c462b983e10735074616c81d1062147460fa80b523a14fce0308228a7e3161c34c48499096212486847798ec61de29f7c3cb098d4fb62b5859ea7d7202c34953e9824e10821acc06106b14f9e36a83dc905320a404048058ac220129f2c015004603329d1c6c70d924e8a9f1d0851dca0eb483553e189ca13ac2e553df823a04f29eec6290d5d4f6e29c83609ecb0ea47b253d98b0e45229ebcf2505823ea29eac60305614ebe9da93aea2a3454429c8374a22b140488a53a58ae60e7a89dc60322751e9e04e809b03d11b3636693cb274a1e9a9e9c123062e0ab29e8c0a703d14cf60f7933ca79f298409a8aa6a79b004413353cb8aea09929e4c5890b1630ea9e3c11b25414f1627084e70b954f0e17482e702be44129d6d3ad151a119c60848258dae185c2c388250cc14f060c39136a77f15ac2d053bd8402081417353bb90561a5a9dcc5310ab9438e2b585a28b8b00cc8718e2e8b8317142e04f6f9ede10947b253b7809604f29dac343067e113a9d9c205068618342794891911e2244279493d927624f42794935926624d427953b1a6ee29fc09a8a54a75f16a422a53ad88d2119454453ab832a07129d4c0eb03d14e9e24b848ca6cb11549b2844ea74b028c1334fbd9ee61eec7de53a3891e077c22b4a3d8d2e28f40d553a18c3a0222187c673061d4e6630e869ca72f1b4430a869ca72b065424c848ca727126c6135391896a4d129c5c591035e28f434e5389a36606ba9c2c021003603aa176c16305d94dfe097813116554de61fc85a4a6ef04bc0988b08a68b)))) (q (q (q (ReplayFast.packedGroup 6 0x44ac3ec84708aa717842a9502189ae139c315501f84924cfa1e8c3d1235d3dce27384208fb712fc90147bf8da64b8a0e5c3790cee06347b984730fb6072c3df83da9edf11341b040fb808a51c207ac0f5039603ea396c32f02921cb2781c0dd246235da239c4c50fb211ca761c3fb01a1398e1c6934e9c331624a174e15a86645da700c6d327e137ce41888131af9378626a84e10c553726118822f09be454a3bec77d10310a0614091ac9b6709bc80e459f8792167a6cec5e90b49366e36d8c489b07098c05193d09adf19043354d57a81a398a699c4df09ce0acc9e14d018c2a2e1266bccd701120c045bb4cd785f60bfc5d5424d8a96093265fc56f0741169e27584dd0b4d26be26d84ed11fa26bc4d689b30a96185431190b09967081ca2b9043057a3d9a616c50909fa41aa5fdc42508623c0a40ad269182a16446574801900231fc22e8aca9003116c2348ac48f27137c26b855c8df7138c26d855c8dcf139426e855c8dc313ac26e859e8b8b13a426d859e8b2b080ca1e454f8dc64332283cdcd00e61502258c64105d10f0632091c886cb3b0c8108fc704d63bca0b5c503203e437a0a0c007008a37440a081b70de505a67b784330852425a087c5630b2d025e050879c80f301e46ab8097197e134204bc079028a355a049c1f9282901e604b91f71a6e05a403c8dc9021e024c25d84c1078e0dbc2028cd701da0f042e2416982d2140c27e8e150bce34da0b4c5cd00f237240b4938d00f237240498d630a9e1fec40087690e8242f47178001007a335c699836526723784700843d06ad05a68fb809782d201e608780930a1205ac66b80970b9a12c42838815250e1e5411d87511ade179c70a92e90b2a360c2af80788a0f12f426083a5221e37cc2f283a71c2912c604b85cd02d6335c28480931a6e47dc6b192c71c5d025e08784bb0982025c1d28bfa812f05ac04b8cd682d71424020810f01260dcc69b91f71ac642f439f873b0f2e163c6ce410f821e335c0b5836f1b9105ae0b58e19266e1b9a0b5c4370856525c699410f9a0200e404981f7097e12f41e0816b1c32141c845810f1be64dac6c1808f096242f439c86e11b920cd436e842b0216107470046e1812600e485e873903ee12f426083b507364dbc2af8e0106761cdc1b68d631a6d12c68fb843102d30db46e4410f82d638642838d011b66024419c83c10072024c0fb90bd09621ce46e486dd021e05a20b5c3c102d512c604993fa878312fc260805900b64e1a0b5cd01007207dc0b583a5078237cc19c8091075237248d38d33021e0db41b186e102da47dc6f086fb24fd0f061d2932d1c2a0eb49b18dc8870710f494e416b9a0205ac6f9936b1b06023c04b8dc90a324cdc700833b0706042c0878113078234ca0b5cd010672024404b8dc90706043c0b543c19b36014c9b4860302860c9c31543838072024c0fb86e90e7e38bc9c6416b9a0205a61b68068812f024c2848db3250d024e0fb935702d6372419a80410a121e4c66b83c11be64b340498d01270201a404883a9021e205461691ca81274b341e08df30f26335c0b58dc90a12010419a935703ee32cc25880af0706385491183a70f221e643818c2d020e4eec040911502ce07c48ff8d33021e05a436e809701261cc29ddc79319ae36ce1228db2985b015c02c814d1b8235ba1e0d35726d6360c136826b185a38541e08d008f271e4c1b48de08f274b349ab8373029a34dc11e8d6302d6372428493bb1bd61e443c986550b1e49042a7827b0b9a042414e53bba6d637cc1d283a91a02027c3ce5381a6ae1434138826b1c2a360c35485e526d905ae9ab851902d63404138826b1c2a360c1e2938082d74d5c1b683c71a6e0dbc8d384fd06c634cc6f08cd700b605ac6d95357a6ae4b366c1826d04d64b329c6c36d1a6d4d5e70c84351c324eec69b93570a1615c469985e7271a168aa4bd3391c014d5e6998e1504e24d5a9ddcd330a8601a49abcd01013e06f40839228a59b34041c18e14a4c3142c2f385a0985b09b43548e14821f043c0868c2ca3ef34dc1238db2a11717c42f78c2d9b364d5c7004c1d89fa092471791f726091f0e96690bc83a30bcc15086730da2185c9dd87750f0a074235bd261185a20b214dc29b17561b5c60e429ba1162eb43e18ba70db62ea414d8a15065207d435b8afa8f87422c3e18baca1171b4c60ecba907fe2e9c36a8bad183a0ca457d4c1d983a2ea436d86d30dae2e9c5d687c317553076a4b8a6f211607ac35bc6d5175a2ddc35b86b5028e0a6c50a832505322e545b681872782036c60e549782b20ffc3efcba308b22e9a3e1c147098e4ca42498afb174a062435b86b50d620ffc20083f1175228545d081ed01ba1cb43ef87c308e235dc2038409069e2e8ca4ac63f089d171e2e386ce833306740cc547d808651f2a49c5130b3d36a62ff86011b515246703842d1b9d523e31f911ea91b10d469a4199833200aa62dc431084e371c23a8dc28aa7154c367445783ca115a342c19f18b51a06340868509e5522e00a802702791dc60088770a913161c6e754878a66190c2794003897212d40015485886a32daa41c4351a614e0e03b92b88bbf00ec9c194728ad3177c3674099897212d404c8569070d520625c84b5096e12cc64e835b192551fe13d829c80071e7c3b487ab0f220e040018346a8e7) (ReplayFast.packedGroup 6 0x40ec26f807f1cda365408a806506d240e404a903d087a0e942f081e902220e74008814f1fd243943928148829f45ac0ab934082930eb402a807f1cda01f482083692072149427b810a822301541d683ab207615ec80584df00fe39b41b49039012a40f421e807d2082149427b8110822b01541d6807f1cda01f482084f706d240e404a903d087a149481f83ab20760e9423e80a91ad64c541ce84df201604461eb83510f4a1da43aa87fb1bba09ec87c8fe902174c948174095875a01546ca903f075640ec1d284750bc249ac04a8f731ad5025602a83ad075640ec81f8d95074a11d42f0926b00fe39b40f48065012a0e841cd801107ea022c0ac841c812b0eb402a8d95074a0eac81d903f08ea17840f4926b0622139c2bb842308961b3a03fc07d075a01546ca903f075640ec1d2807500fe40f423a85e124d60dd41ef839d073602a427389c703d101fe01783ad00aa01f482083ab2076101c19d80952086042c81c805b00fe3fa47388f9d23523cf49f480f1201607ec04786e5001a0b543d28e7281e30a1c133407f80aa0eb403e9041021640e41d5903b074a01fc80583af07ae099c13d822680ff0eb402a807d2082090c0fc80952086042c81c802f09ee36446c9808f00fe044437c946701e249fa088c05b06761da436e84152539042e02a83ad012a410c19d8407005e01f48208d911b260eac81d83a525760f7c80580bb03f609bc0478fe90486016403f810b08221b72085c6f90e72020471780f182da3e748d48f3c80ff016412185270ac6023c0fd833b005e13dc33790990fe21ccc37c87fb04fa0c0c374807f0102154470f811101e2052204ac33b080e0eb402a807d208213dc1d5903b074a17bc04a903925760f7c805865701763fa429382430cde1f2a05dc54f232902562f783ad00aa01f482083ab20760e9404a900b075e0f5c133827b050e089c7f4409580b6149419d802f09ee07ec04785630fe21ccc03b86e908164a7203ec3ad00aa40fc1d5903b074a01f42bd80ab1bb240f42138055075a0dcc736836720720eac81d903f00fa15ec1d280ab1bb240f42148f3d075e0f5c02d843d06a61e943a083f30e5e4e4c821850f23523fa40a78f9c80fb01541d6836720720cdc1b98e6d00b600bc6ca903f075640ec1d2900b03f6158c03e8fe90a5e025423a85e124d61f6482184ff205e3cfc37c87690e6e43942f68e6e812b01541d683672072402c03e8fe90a5e0dcc736805b005e40f421e83570f4a1c0c79f902e80fb0eb402a85eb011e07ec1b39039066e0dcc736805b005e365481f83ab20760e9403e87530f461c04374810b012a0a3c05d847508f640f4213850e817714dc2f5836720720dcc736805b017640149958019073a0e841eb84e70f260d4c9ee843d084640f205dcd950bd60254147828d0a6e08041b3903906e639b402d80bb05c640bc0b88081048a3e7428890e7022a00440d34115873a0fc425240bb83d235ac2588792812b14dc8ae9105003201bc035872f03d211f46b5831128c21e4a03ec07d01da17ac71c829c80fb158c047826f03f601541d6836720720cdc1b98e6d00b600bc6c8903f075640ec03e86f90dfa14a43b480950dba1c1c6ee810b017609ec08a8fe91a2e14dc8ae83531b9a4f0c21e86451e8240f208ad37b21ca09f413f9285088210f491a87bd034a045203ec3ad00aa0d9c81c83731cda016c017807d02e240ba7a0c4750845143e6ca90430a1e1a3c8c34f3f847e4afa739cd17261139c627b824928d2519c98485291a2d39be21d8422844f4c243da82269a2f0eac1d6805520760e941eb9427075e345a71cc055075a09ec1438d179bba402a68ac27b1bb91cbe2bb847b0741155e2ab944a84cf02ac2bd82668ddb181421045e1814a0f8c1ce414f8476437a077c47b2859015679f85e107560e941b6836f00aa3d048278e6f235e469c28e90511f42195c1388c1c80ab0dbc1b68f3f0bc20e947388f471c7213dc0778f43084e0e0c7a581d900aa51e478a40ef9e7e016c01784f70bc23d1468b8d15066e0e942038475053e4c5478a8f3303ee09c4124808f0ac6407ca3394690dba03c40778095253a053c376872e9ce30dbc1b68f3f069e0eac1d291a700a639c482d8e7320b2109c829811d053e1dac26c90969ce30e948d3836d235e13d426c851d25f639c4826842720bd39c61b78f3f1ce2109c7d58e77049251a41c14e719f4639c41388c1d0cae415a79fc5e107560e941b18f3f209241148d791a709b2412c21392fb208d41361b690548bc30eac1d2904d002600843b584d70a32178421a90511bb2416a2f0c5e1006e05b4214908aa22b1464315509789ee458421d90970e3644547d2509789ee425c7d0504da09a17841d2829f006e0eac0b684292116458421d91530e363e84281836d06c6413c84bd0972089454e1d2829f1f4a140c1b6836320b244568249097849251a494e508b874a0a7c7d1827106da0d8c82a90471c5e092496b873ea09b17841d2829f0756139c26c876b002210d42148363209a0db41d0908b20b211d482a504da09a1804828508b89ce0e941cf83a107ae422c300847520b5422e27b8fa3208e0924a3493088bc30e941d5836f1ce639bc2f081d9002610a473887d98c021c6e23a84208bc310d473b450f8a1a143c821414982921c6c94f447183de)) (q (ReplayFast.packedGroup 6 0x13a445f8973123645cc479807b0532070c19185a112ce09a613485891cd1072e16981cb05da0d344a084ed09b613a42718471016a249c7e68f41125603740f6833d067e493c3f48713053224e49198d6088e33d0449580dd128207b427684db09d2138c92f8935053224e42d887bf07f2249a1a6c29909b613a42d082ed0166068c0128017019607b47a083410686464c1a689bb01ba03dc3878723035a474c0c489990d0a27421a6c2ed016607b47a084f108e2151c4df834d1339151e05981ed0da616245ee87e1132113c648087e1122911c61a183410d0a0bb47a080b303da11c4278897312be1b4c2c48e3e89e30cf41a082091d6a3abc2c483f9136511c60598471170627444f28fa10dd511c64eb89df139a10e63698e1883970b4c14c84f105da3d0434683250872072c24b84048397072c49c89d1137602cc93d8333a3661baa0e5c4b303da0ccc36d8b83235a21144958931124623b43f180dd0b6235840c48677065a1fcc8e281cb0a92151c3dd84710be6201221cc1ed09da136c27484e3126a26dc21c899489e3068c1768f41004a005c14c849d019a124c24e84db09d20cf41a083430b4613c44958931124e0de405a8eea89e3124c24e833d06820d0c05984f113a226ec4d683791dd513c60598493093a07b4193858b134a26840c480dd23a90c9e19e834309e10bb67a084db004a13a400b834110d60bb443b829910f6215c193884f019617bc24e849310ce168c96288728bdf215c43d85b109b613a444185a10da616242f78867092221cc6f991c08bdf0cf41a180b909e317bc77943278b62127c250849510ce220c899887285db0bb414c887a85db0c9c42781ef0db613143f187e50fae1c8c40584f110fe215c176886306860d04342887324ce0c9444142ed8db607bc1a1818726b606ac05c88671092220c24b8873025e20b442582ed10dd21262c4869889e30c9c4278f4110d616c4429854b26990c9e14c84f110be214c42d82ef09b6005c10d8f4110d60d0443d85b10db62124251832724c6219c43181cb10e52126441887b09b613a442b85a128bd13c6276802909b60094274801710a613c443f864110b6086c14c8329064621ec42b85a111060acca2f82e91ebe0bec42444f1867e0d0c846845f10dd0b4e169829909e123d66b78373217d13c67a0886b10f613c4263887711ea212c1a182ed08b221ba47ac4c710ee1b6c2d8816703e645cc9fc8543268d166e6cd881689e313c4263887689e3119443f42d38b363c747a084ed0052136c274833d0686464c14c832906461a2c31582b31222057c27889a922c6355c79582391202243c4798915120e23d447c84b90b621b4c16993449353136c27485a1067a0d040de83d5104e131c4d689a913662aac493491189da0ca426d862b09d20c8c2d091931e3a0cf419f83430df627a44d781bd22c6355c6bf8fc7048e42344798915122223d40e888f89f8f0cf41a191631aae35fc12389072872240a4d7c33d06820f5441386fb135d166e01280170196166a7d0c1ed0e4e1c8c38987e5249e483c4db459b8532166c7d084db09d216822cdcfc71f423d048c9859b0afe13b401486a926ea3fa445c88b5117e08247d2cfd91f4a0aec7da4fe9a32607b47f480b320163b5676a8f08a017259c4ad920d07f2258a7f4c92b127216c449c84ed09b613a427191c51f9b0fe449a4fc79f42136c27482990b453e8619e834107aa209c47e88cd2326249c059895704123ac27cec37912bd1f8606e85b1246d1eee2ee87bb0fc13de631f93b49ee703741d483ad0bba1dfc9394f63867e0d0c7a2c15908a13bae77c84251dd53d062e4833f068203a41f44f3f84a63c0278ec19524793c0693d91df23f50026074800882bf190417482e703ce057ca0786ce9ce7156ca2e4e718b0e4712737ceaf1f9939b628985a29c73004c00881bb0341387e367847f0dd91fbe0f787ee8adb07bc8a44111a8ae04422b5c56b0ada1b3a6f3c7a7275136ce2898d918c0218aa6b5d37f14c604d455447bd8f7a29da68bd40117e5049e09386e28ceb125c33a4cb38c0210825dcc0a3014a15f24e3c6c90cd5201e84f935d1f8e13dc7e247cb8c3e188427947bd978e0bfc5c047a3832205ea383cba714de11ac5d546fd88ca11645dc46e5a0ce109c83746dd8d56513a306c43308623de22f7c4251e01153e29e863f06c114468d4866c8a1f3d8c21a90a08883024405f44159f6e195c7dd440b82c60d82203c6a725590e663539492860743d43a142ed82b218fc22942d583de131213fc537029d09f678e8dea844f1a4c0d2d12f0ba9053e0ab932a8293192c1764115900e379a088ccb31f91042e23a860c812b42246d98ee880ff05c493f407d80b23cfa02ac3ad00aa365481f83ab207601fc7368095207a01f4052842902823cf203ec10b00aa0eb403f8e6d06d240e404a903d087a01f48208525075640ec1d2839f07ae0d443b487fb022205247f4411180aa0eb403f8e6d06d240e403e90410a4a025481e843d075640ec1d2810b073e0f5c1a887a50eaa365481f872f1c72459c87c410b822a01541d6807f1cda025481e83ab20760d046ca84df09d604441cc810b1fd243e42148f3d243e0a34003410b875a015403f8e6d00fa410427b83692072025481e843d0a4a43943b487fb021504461d583ad00aa) (ReplayFast.packedGroup 6 0x2414370c2391c85128e27584dd0b46516c011839f10f226e449b80b709de009c0ff84dd040600543b5882706ca109424989cf08421efa221c1ff0402110c43c893713c602dc2c88ebf1d6a243411c8ee688871b8422185950f7621a444085b10da635f440b880f0f1a202c251884d0646212443044a38da6128c4248871033e21823ddc20503fe080410180b71d7e3b6475a8e43056e08e447844438dc2165427784dd09d6139442a8929127e037425c85b10da649cc40b880d0e2a1f046bb85dd069e0de4497819f12424a2431788e924222244a249245116e110c49646e18b16161c49f44a18802219409684a127ca232401381ff002a24940598955028623ec10481351d2112862ca899f09ba005426384950942268c4d8876b07fe26ac37085b10da607fc101945b124a16246be8365101e10c4405944c8d33070441b459581d217242ca4443830e0cb40f684b90ce61b4c34c883310561f040ee87f3088635da34dc3790f7504b648b88ef0d362514096886f128d1a6e34d8893040a08040a4894905ce118c4a6469b840a080434d918912891a6e34d894290e71b4c2c486948d3704b434d894690df250c344c2a10d1105ce0f8807b02e51a6e150891711de1a2610281ff05de08247cd43438da62122096c943064622ec0cf894b0312009c00a8325129e245c3388689112604ec928812d0e5220cc4a7894309de08140ff84dd040618ac30e83431e4e09b434d4689864a253c4a18323117613bc01384dd002a18ac0a181350c3a08147a582011e6246244a282d11eb5067e0cf868890d71374277862a90cf170c14a469d8d3a1ac434d4553802e154a431c12f02622c8a42fcaa90b122ab242dc1bf014230e242bc52709fa08f42a84853866e14bc0898092909f10c421390928d13081410186890641212e24784890cfa12ba422c1f523e520b630e84e2900b501c73f47d79c5639a23d8c64105d513a68398ee289c742a477f909107563bd2012c4b90049136e0f283e886873c4c79982bf1e710cf680682bf204d09d617d8301011100a63e0878d06f2504c13a40258b6e4b0a00fd3eb0fc9005e00f80171ec63de4274401f802e00942638f631ef2229c23489da802f007c01480170286009419e834308133db47b084292125007e27184db0812007c4be890312ba0bbc012833d0686171683b842520d1102601284c71e3a11644e689630812171400fc01f0781171648580250686260c177907689c7138c22c802508b6131c4ed44e3804a138c3d844db804a136c2e287b1898e270a2e2c025098e1712372c6e50862109483e44ed83be05ea274c4670f61138e23289c889b7130c27684db09d2138c2e2846711411efe1bc8ef88f63119445746fb8b0e428a2e2c45908ba229a2a3c1890fdd128e1bc9116882f3eec80e826b1dd10d361fc84ac804b00a419e8017068600949ce883683c7078c367402589da136c2da401f804a007a173c64105cd0d060e192a8867f12dc25a8416801b00343d88386864f140491142ed8a1242f2169c6c50cd109a62578826839714bc9f9411183ea434c2624025852e3d0416982ed039609a414c8111004a256c4b38327102e259c4ad85b1123635f42a38972864f03743f587c1235a17744b1849f092a3e744ab4025867e23b40128f41069a0094176890f122a2aac485402585da13b426d8025002e127c250862b019e128c2e2833d06820c9c4f289ad0c3a16448544327864e1bec2c589b2864f0c9c05b88fc867f13b426d8025067a005c1a0821b067e127c250862b0b8a033c25182091cde26b44d985890c3a3f7a251c5c5067a0d0c4a089390df6428a19fc2ed1e820cfc10484ed09b613a4271892b127224d406e85b103ea46b49a487e90492475a19fcf41080a13b425184db0c56005c10d833d068607048f04111853213b4167802905620bb47a084db004a0cf400b833f11a222fc46e80dd0b62086c45c80cb116a08243df811111b207d48d693490fd21c4c9194111917e13b401484db067a005c1a1849d11ca050c315861d281204423dfc4db09d20cf41a088cd0b4639ba37dc5890b0e249a2f9c6d708e1151e250834c88e303742d8854b237109a616981cb04d2151c23885f28d0b07d48e2447189b613a414c85a1002e086c7a084ed0052138c0dd81c106460acc23886851122227c458889d112e45cc44588ab041216243398e550da616c4a2f93d70496089a238c97b131a261c48f847112ed1a160ab8f5f23121b2c14681e88be7136c00b833f0686230c45f908d0532234c10d88b511ba239426d84e9067e0d0c45c85a1041216247e585ef887a3f422a3c26909b6005c2f785f30a8e22fc14c821b116a237437d9431117117ce2f7832911c117be27680290652221c46193751ff909a6176816704d245cc26d80170436059c0148329117e04ec45a807b05f638ec72382c90d563a022a3cf4109420a641a6c4a3080909a61a684db002e086c0b382ed22e609a44a0891509e3082403d82fb1c8d09a61a6816705da3d048b9826900f6240445a88ed05320c8c48788f908e31b4c2d88df3109109a626d8017043600942748471116a23b414c81c306461684134890e88e3136c00b821b05f611c426d8017043613b401488b91c8e07041918e3b05660af473544718412391a1a6c4db002e086c0b382ed004a))) (q (q (ReplayFast.packedGroup 6 0x66600b8198831f005c0c74679802e19e21aec01706b9230600b944a8323005c0c848bf802e476245ec01728c522e600b90ae8187005c06148b5802e4fd22e0c0170b8122be00b91e68e8b005c3a248ad802e4552454c017243d16e600b85b8903b005c40e4899802e4492186c0170619223e00b90d090ef005c86745a9802e16a2015c017005513ce00b84f28dc316c42c386d30ce200a441986928a8b151404444f1840a07fc10082c924a90b9e1d583ad1ff503ce17380f312320bbc27884ef040a137410088a91fce0a8415f89211ff20c9431546898c3a1a5a2b2cf57047a3c5a278c12d043e0b9e0798205040224740a4892d23120b9c4478463127504ee13682711d7103ce09d812d04f608140ff80230402080c00a84f12312159414e80f3043e1a243708323019621dc42c88bd01663a9475c826d1d7d21de10488a88dc3254c10488768d1304b410f820104060c2c129868911323f8417b855b011103ce09681ff0406254410480f312ea094c7c788ad05fa156c4c440f3825a217406d8023002a067c191897f0196230437081ed0166062403a80f30359159627881090ac922a609681ff0402087c1778f7e91373a9445c8f8889e304b413d84f119c9226609682010406087c43b820910de3f8c1238fe090ef04b410f81ff0402080c7bf8f7b05de21ba278c1090276009c0ff84eb0402005472992610652050c0bf413b825a13bc102802709ba13ac10084e5002a22bc27885e724c24004356855d06520c9433482e70276226431f88b1043e458443b8f2889e313c408484f10acb041c37044f1915e04b413d801d03fe008c00a808b053a179c45a86e101960c8c2b2825310de2184278889a8acb07fc10082030aca3dea370c1ff0402399445a82030dc222a411f88bb9d4a22e61378f7a913304b40ff820312a222644ba820905f6094c7c7456583fe080c7c7823f0ac922d60ff82010406399413688b504760914a0548b58402080c73382391cb122ce7f2826b1d7d22c6458889905f62542458c2f505de2252456c1ff0402080c45648af840200740ff80152682394a456cf7b115709047cb48a983fe080ca0c48a780763ac2450c55b113f18fc335489d9fc208f480c48979d7608f477248938da6482a1a0c0430681177e1d485de8d9b0a2c36642ed80820bb229ec53d1edd224633e93a6911713f4a3a408382aa020a443c3d31f7d220e31d944081cb005c13d812d01c921f605c938a8d9b15d4366487b8daa36f243bc435282d21be096895304a62462428c3792851212605b858b2269211636d8844900b07bc89547bf9c9a397c11e8e84834b1b4c0d244a189420e7a3a6c20504020b9a0d2c1a5238116561028201231111c6096844384f61d32096c443025a165423889b5052e21d406e8933121212e410282010f7e0ca419288d712c2264c059818703da0cb434487311302051c17247bf88e2110c0968595136a0a5c43a80dd1266242414c89d50b62081400e81ff09ba13ac100801513ba16842c492371cca235c04583232312264c4b08689130111c6096829708e11cb61028201029213bc26e84eb09ca462417388ac8dcf05649ee4471825a0a6423886e7025a0a642388937121a2144277820509ba080417389850e5a1efc40283730c5619b2402d10b10911cb649b890d003a07fc26e84eb0406005404588a900f60bd440287bf0b411b9e23289e088e321dc4378851025a165414c847112520ca445b85b101ba1b6c0fa84b303fe0804192892112320cb40c386e71f0e444c387872327811b9e277820509ba13ac10084e50a860dcc37385db05ce205c40c891d03ba1cb40a3817d112111c643b886f10a224fc0fa812d0b2a07fc100892908e2493c3f48d610e26150c7c3911288e31b6c0fa84b3025a16540ff8201125222dc2d88323124211c47298543269111c62d8807506e611c4889893b0e1a19ac317928890ef21bc0968443053221440ff84dd09d6080410188770b4221f405780b310f613bc10284dd09d6080427288e30646266c4b78689131605248c482e72052279a43ec4dd09d604b414c85a10b2a21f44de927b0e261fa48d6487d840a00740ff8201002a2e0c2c48e65241a022c4679189064621f243fc6db0b6246dc93d4877865221bc4288443064a2e0c43b487d931e2564344897890ef13bc10284dd09d6080427288c5117a1a24460814923120b9c81488de90df214443788e906522e0c459486f91d22aac4894851825a0a6443c885510a207fc26e84eb0402080c43788771102168443dc5891cca390c1b98f2d0482091c7c448778886214442a84ef040a1374275820109ca0c9443088590d1221740a4918905ce40a443e486f90aa04b44288023002a516c06583cd040a07fc19481bd11022164104829910f21624a2f886d9e4a0ae47d44865887e21b2424c45913891efe19289650d12265a3ddcff7210a08f47dc444387f2110a3c6cec904da3aca370c1ff04061f5a250c4910745110e09684a107fe110a251cebb1d5208ec7164443880213ac2ca8023073e1374a2d85a30886128c3dd93290f1a1efc45b80b70dc11efe2ca80b503da1b84494892f0b6203741bc91f08f1b215442680b90dc3162c2ca81ff0402080c77e8ebf1d6a1e341bc86e111fd1eee26e801509261dac413478d83fe3ad410182011d7e) (ReplayFast.packedGroup 6 0x3a3403c436b8c8621343219337105616341b587f9058612fc260886b232a34bc21e8d2686d7090411f82391a6e354c65e843d06d63532415c6430b1a0bbc17d81e7097e1b2c415821d05d621340bd8ab29057190c307858d05f601e40f384bb097e12f4260883502f61aac56e8adb159e2b8c33886d50d2e20cc41587eb0ebe344c8de89f7052e2a5241ac84d0c872184321811b106a011442a47f99aa610f43fc4855a73a01e241ac8610c86046c2c68079106a07040a1805310b120d6162824519c1163603c858d10c24ce4321811b106a354c6af81c10286014c42a48358b1a2184321811b058a20d2421c1e7097612fc42e483580f2070425d84bd25b24a8425381431c4634241d2805304e2470c6ea4643906a210c6cf458d8d96079c2c682e90c0621a435580788b1b16340a6933703ce12fc260884d02f621ac8ca91bb0c8634bc6938cb9087a05c453946438b1a0534426886b2376079c0bd9337097e0b0c6a987f90c8610f4539486b9a1e0b0c69f458d80f2163443086ab10d60b0c15b82251a3214349a9486b8b1a01e443086ab1a1a0ae46a1860310d31b2c31388ef0cd521864308d5f058e3432430c2c3058a34f242cd3391aa6357c42ac42b1a911636365884d0cd21b2c0f3821d05d6213441a807910aa21846af8d430cb6046c0e08b6710b21632432c0450285163642688351a86492418a8d4102360ac42738cf3064a33a4930858c90c301e40f384bb097e0b146cf811b038221765708859828601140be4855909a20d403c812900d221541628d09278e367a42ac12900d201e467493c71a8521369a88078908f430c11a4843858a350a41ac2bb056e357a416c53506c11e1e2f391768ec7137c87c4761887a4392361c1070539190e0b6816f198918ce0348cfc8c3716c436d920518ad184606e85b10b1244d22d3c085005516563348ae08b1b09bc6ad4583857e3512295c45908ce2b12278c4e709b2168a277c00f25cd13ae787826b205911ce2cc859d118111c6021921c86f70dec232846714f10dee53a846917850cce234846719310cc6321815d08a106b614186bb23c904ae059925a803b0074095419f9d523ba415f8ece82930b2479d41338cfa4b82095d47f0259037e7c6826f1f51024e1378fde803b0fcc00e40258db6176a011c0f311f5007623880df0292009400e812d004624cc4c988d70166067c0f691ef13961c3c0c480278e4606b2011c02501be052401181f5012622dc462819f064a23544718efb0b22009a049c1f5025a024c09580b323de1c3c38987230fd2493c099898f1e0221bc09a81ae8267067c19289d2825724840cf892e812707d4259812d01b60cc40c4812b124224a442383250b6e24fc48c924f0daa3bec33893e724861f8c23987ef0ac21fcc30d8092825707d409680b3066647ba06fc149004a00740968331109a21a4421887510c207bc25c80df0b6e067c438818910aa0c944408859249e1b5477d867127ce490c3f184730fde16342c187f301271844278837b026604ac295809282930524012801d025a2134434887510aa07bc0c3825323f61d943b087eb0f0e479435884c48293009400e812d029226d449988d704a607b405991fb23be47ba0a4c025004620b40a4830f81e623a20a4c12d04a63c0405980b7004f0fec464402580460074096832306520094440893f133626f44ee82531e0202dc1fd89b0804b0c8c011801d025a08141008025004e26d4499899312c2094c8fd87610f0e0c3c1508981029216543a689c1114a118c4ec40278646009c07988f6804f07d433980271252463c1fd899e804f19cc36a84b3025a0cc410282010b6e009c3b287f523f6094c275892d0292247441188e889d713bc26e84eb09ca18cc31b893d0e9a2472013c6d503ea3122012c12d06620814100886910ea21544308859097216dc36a867304a647ec3b287610ec61f043c386c318be0c3c150885d02922192011c01d0046236c09689b913aa0ca44f186d5064624dc4cb89650ce6094c8fd876110161a22011c879003a27544dc802313c604b41928937132e02cc79f4023a4be02cc49b401d804604b413d801d01d6169c1ff93e1137221ac4f1887911b607b425c812d01b612ec19884ef004e008c275896511e2265c339818711e602d44d588f9139e068434581e90d9e051c31781dd004a1e2c368883513c251844c248f98922131a479c1ed23b604b2478c1ed025a067c4e78937031202cc0d691b323dd21ae1ff88790b4e236c0f689b9025a24dc05991ef0e1a1d7c8fd8253064a265a416c0f311fd169e1fc882d004613ac1cf945b0652169c43588f101e623ec2a181ff1cde138c76f866d0cae4cc2478c4dd283920b601184eb07f20e7ca2d84dd002a0c8c19485a710d623c4492893f12321dac41648f191e623c443c48f383fe080c07985eb122623ec2c88f2c91e304b410189ab132e278c2c880b704a63b2a477c50d0c5523b628585a091cb3e44544845d180923860388d8891bf15642aa84f291bb02d487f40e781ce00aa239c18903de11ca46cc1f522b5190e2278dcd0c860ac2469d2db06a900a62d8802891a31b4c2c391c0919f014c94b47b580624bba29cc53921591e8e3da9240802f005c3d147cb802e1f2a2abc0170aad03ee00b80fa919b005ca3e4681802e1a02461c017290d)) (q (ReplayFast.packedGroup 6 0x98c0b2883e9313085411184d700220e7a4c3ce43130e09bca1249879d5209b4760498582b219324c1c5330c9926065668abd03a22aba4bfc771082525f649282e8926f24947af4931926e24c2053c0a7244125ee22384d091f315f4279468791f23852341c6870d06237a4bcc50b0b4523e647c917692ef2e6c3398bc492eb012c0bf49738db21b44655496f924e3dd2112c571199a0892470c8e109a1259e050857c92cb162477d49638d9219a2093c1270e8514d629a9458918715f446149618d060c8248cc919107d257e354851312bb15ac2d049598af225624adc11f11e12136021922f08e1059600c8164837306e43d3884d001e033a4acc31d04c9255e302916086070c0c371495581662caa4a9c02101d52546415862909aa19324a7c51d045d253635284d092974d3c20d49498d8a0c64174406b80d608d24a3cfbb1f360b0478b491f9f72247c7ac4915844608540078914928b18cc11a494383de07b450c494189a218cc4928234866343a419846478fb6191c279493fa2820caa49ec539222124ee32f8f04927305c40b78e3c926f452c0b78e24926b1814499c68f22c124c68a58e2c925f195c772492d9eca3daa495ce991d420e9c74d4929838618c2493c433086a4272492c6490c8a13ca491c27b025a097418d887703d112360cc848c924315dc268491f857a40d248ec57109e505960108164923716c49c84919863607a248bc6a309a1032e04e80ca922b135411a490f921e1682489c6c50ccd24462e692de921f23042c1490d8a2a0f142d1490b89f6457a0c7c18f03d1241e08d802a920b03f40f449038a323642480c90113e204d44f54901825e04c450348ff91fe3ad427b8eb291ff13f42818f0a91fb21dc0bd48fb8332122a47cc6a30db923de2d48450888300e422048f38152029437948f18d9e0ac2474c48511d1236e46d88f11dee09ac81148f184da09c476248e98aee0e8a241c48303c51a06340848c91c719f40d048e18d0212ea46dcead1f9609bc7c9419b9f2a3ac41378fd6832f066c0cb802a914b19a431d82b0819b012c0ba87a7114a03340d9806491af02a41d048d5a49a493a462c15703d122a618a90f4914b00743d3804b115e0332451c493098d226624e84c6910305640bd487981ca0a5228ec06f00d607a2267c51d099d21d63a281b303d100b6022802c90e3029c0f4486f8c82199a40ec50b103a50aa2b4c51325e640842fe85ff0ad21682435c5130d52179c930942b277e147c3c9486986d21152430c3251851217642e817102da3c5a42ece4702de38d2034c06911c12166034921c88e301a4238453980d214e22b4c0690ad1154e034855290ab01a49d0402d80d200b2426c0691bcd15ae034856a908701a470f46ed80d21bb200bc069002d20fe0348d828b8f01a42e3414180d2050241ac0691145064603481908f4f01a43d3460580d21812415c06928a11fe603494608e8b01a46e846f380d21bca37ec06919411b760348dc48d9f01a48fe46cb80d21d12347c06924d5196603488a88c8701a4903406580d20192149c069052518ce03491668b2b01a441f458380d2226228fc0690d1d0c36034830c800f01a400344d180d21b3a0f4c06903d112fe6cc817a897701a430291dc885f1964233941a88571ab41e485a4844b23043344079807200dc78b4069885610bc034834500f20f2c25d81bf1a56089225dd1e300f1129610f9426885f01a41a284a5084a34ac99b8632822b119c6224069822a0dbc0344115822a12920f3c3730cd5045608a81e7109a348a215c37300d1079e08a8d2a80d301a40f3842b1991079e0f3817d097612fc365859500d24cdc2128cd2885701e49a5842a80d310bc0b881e702fa01a2215c1e702fa10aa155c5fb05551306232845b188912f626c855c894b34ac2528dd51a7a109499c8e0c894b34ac2188427271e348a217c1e7085e04a40bb84a5097612fc36593370b2910be68f807903ce12ec25f86cb02fa2b849a88668885712ec25f86cb0b2901a603484bb097e0f46553836b88b22a8a1a5c4e10c51053613883ad238504569a5807880b300cc02c823b010101a608a8079029a36e40348d450592347c0e0836b1b1e046c3658669108501a60a28115097a12fc1b58d8f266636bc0a68db900d210ac6d24069822a0d2c0a68db900d20b247448d4480d301e468f806907a233ba1a5c14d022a36e41b58d8f00f21304356842f1a8a147c164834b0f12347a217c4bd097e4ccc6d7842f09a1130608a84c109a214746d28115029a10dc6dc44c1822a05346dc8079097612f46a282c9265e347a0a6c11506d6363c03c81e70d9612f426086030b0634dc0a6821d05d60abc15880210c8635143558315047a35e49a984d70a32144c1d18da51b6a36b41d3826d2385190e08a836b1b1e1b2c2c180790d5619ac89d4583822a0dac6c7850d0c0616d403c436b86d604541608db9266e12962148dae86d7045468f84a50b0618b41b5458d801e48e22c1c2bf00f24d4408a8db8894b01e49a881151bfa160c6dc436b822a3512154d18d0dfa2f0a08ac36b028a0dac69b84d105520dac26882b9058e37f425f84bd022a367c9998e89230104561b584d10572146c69b824100f212ec25e858d0c9e190c35584a5074a358c10d8e89008e365408a8cc08c8701e430186dc8b1b) (q (ReplayFast.packedGroup 6 0x18fc17782fb15b62ad216dc3fd0b4908b61b38dcc818f031c90b822d0ab6220a116c0c7070608b4553889515520b6c310832914b21164551889f0c7e150c2aa85830d07519445e8aa085b70e0c1168aa7018e485c55682db1a7e35bc729889f146a2a6c10e8aa303ea49e43bd85b38fd647aa16dc383045a217c06392170ab2198c2aa895d1cca0f4409387f0845b119c0639217070608b41948b29027e0454097885d113e049c71d85550fe208ec794422d98aa31642c4822d113e0452116d2170ab2198c2aa895d1cfe399403d8a39052e457487e93c30a3a180c95141278ab21cb42a085070e86049c371822d26ce170c341851e818f0e0c16989630cda150c0a2855b0cd21fe4317863f198a23b45538a9b154605442d9832914b2031c4f880b310fe2a8448182db043a128c4afc3eb01a1240e3bd877d8fd646b2063c297064a2a440638a9c8b671b6c42f85b315220a5c14089f0818f094c06345b38b66087c2ea877d05b523b6334863f02291fc6866932b27b90e0e1c185498ab619b490b8882870708246a98d5f242e391c0798903053a23b44e391451ca63edc6b7889f0cd620ac1438bdd219a3e3c00d90c31f5e07ec96e82b10a320cdc2928fb31f3623041c1843d0bf6157c03b8adf0a921fc2476c20901e615642aa8d410516170c45687cb11da18044c38fb3085247fc78b49039abe355c1048d5f242e03cc2ac86630aaa0a5c4af8d411af23c5c21484331f663ed47d686ab120535e609f8323037a4f2c4c34d418cc635026afc20905a6258c33681451f76134431d863f1abd358e0da851c9abf109c21a8fb322ca3c5a6a9c2091aa619b40a2885d12c60b4c268863b0c7e3eec8d19165218d356e1b6919e9aaf485c69f4d538412485c42e921723463ed26a6ca6d0646294a6a4c5ff0d3e23ba6a2c6e3219a113c228853f2655350e31f842e9a83160c41588ee9107394c8a28d6f0532220a69fce53228a35bc14b88829a7b16240e64d378b1221cc89781cc82c3141c117807304620584a2c4be397c609d454682fd14fd34be3fc8d27150334bc17d82ef150134be53382f116ad34ae69582f124e934ae5c785891725349e53f8b551a470bd45e84d1f82460aca5e4d2ff1791311613a82fd188925be21a892a924f25bc49349e989ce27a268cc427086a3c7a689c045036e2162687c19913812a5e56b91bd152d031e2d980c69a1b137c8b58866921f142c2aa890e9a1304d40988a5c99e733cc7e44cfd884e3bb2679c4271f8114ae2958c7d08ba2b1a677c5c927b533a60dd81e896e7066424742f981120c040448b7305f229a2672c2b3278a20d2670cbd908ce29fa669c63321f1333666b8a6e96fb39bc161892a86030c045be4cc99eae3edc15e9032925b0e7c76f492b925624b41d583ad1eb928d651c89f108c228d2662cc55155211846234cc18ae60e6a65ec4e7073532e66ec84e70e3532ae24189c499434f54091c123023e07a262fcbd708ba29fa624c89f085d31161778ab8972309d41788b9098131c5c9394c058a962b2a5f1cb67252a299a0d3c7992245011e02381a687471f6423a802120420e8a0d3c1a71243314428d866c8ae715cc490485790ae13f49894bdd8ff2251208ac45d02292f3e5e98b5b05f62a0a5bec2f715352b3e0208ace95bb4e9439784d08c93192487c410b8e86042c8464adb88b22aca01fc03b007d2b3e01c803d1d312b16545845d180d2a565fb8a8308c62fba25ec4e1097929ce004840493d313642d049e7967a152c59f48bf924a22fa4e1c01322d925ce36a868891334f24900435d8cf20d722bdc89927ed12862bd84a090b7182c4e1453d8dae25ca1dfc3bf10b501c6038853c93cb11d41de84d7074200844f1c4d90841278629f84d0801b0ce400642278da6089a4efc6d7238d05ae138816a8fdb0ce43f64125824a51ba4eec64b264d085e1218216845b1d0c11693b293b700448944927924e3d824ecc9d91e9a10a483348f98806007447c496f886225ba4ecc42508663d4a250c0ab0941275e1788b8692fb25f410082e493ab0e6c1ce84df13a7006488249d1a2ca123a45fd3bd117d273e23a93329303260456549cd96ee2eb45c38b9503a22eaa4e5ce79075a39fa4e4cb8d178a2dfc5e181d1173516a636886170cc1114e2d4845291f316e447c49c58d1e1bb200fc6d5003e1312323c64709a1270e18c82ae938302a41ce49bf8a3a44124decb6308ce299a461c6c5118526ee4dd8c1108b630124ddc46508b230224dcc8c5254646224dbd11d1cf1220e31982308aa719042a9866511061a8431085b90ff126465f98bcf16c62f8c5ff89911815223e7f782431cf102b60ef80ad111d26ce20f883682cb05940f449b19cf641fc1248fb4935f2eec53d8461178926b65bb8b7516f22dac7de8b7c807f00fc74849ab9fde3eb411e906a935309041238f80912f225c75449a5a0263b741358fac93470c8419549a180e205641b048b391663e22485c0410a4e242a4cfc26d04e23b22485c23d1215267626a919a92eb25d445c46238d42188a4cdc8770056001c0bd4999a0da3b741379012932f141c570496b930e1f5c122823f117639920fec1fd0be214bc4b54995932a399411d82711d7526567168e4704e239fa4c9c27120d926461bc84a4931f092c1228f2d131b3acc1378f969317) (ReplayFast.packedGroup 6 0x1c1c718824b047e3af2063c0c7130d22c628c83fb0ed522561ba83f306c122261dd80ce91070a1c6e4464d89a214e432646cf8032068428e42b58d9e0ad242fc23f223a10c47c5485d847209141388e2881273adc0498f98901b091411f8f848fe310c42198f5a8f63041c94c477f9eb23cd41378e968af3237c2bac5750af2147a3a6c20304491c1e7728e2d04863aea148c3cd25ed08de4ac823727960a4426882e312310ad63fc8123056917560de804b12fe04f407ec0fd000d160e2d294332189151603d81f10be5141e8428e7f04923ee2116c22d1ca50dae49c927086031b4c2c480b9035e1c9c39488131066489c2ea41a58b620692160d2730efe35da061c0c3275a0b0406187070b060a641b582fd0602141c2a2436b95c20dac28383d08b07030c2c18707011229e41778ab905820a644cb47078b060b0406183fb07e61d3423280c30582100c2c183fb07e61d3438385eb154e27ec56380b70f62084c90b87eb925e3ba23d8c40313f62b1c05b82091d5217a40688fb90b221dee1948aec8e0f27b453a870714e207d436c80b724f61c4c3f484c48e9b100c53c8aeb13fe2b2c56b80b724f61c343af85eb0e9a3a241118213042a004426b851712591d367298299043a2a5a2c1c2c101861dec23482c1018602242c182090e9a3a241118213042a004426b851707f60fcc1cf8edf0f611d36160840301861d323bdc27515c20dac1e882990a0d1d36723846722f50b0606182c1275917be732836d020e26dc1d684a28583030c16085ef154e189623280888bdf030c160846901110b0616080c319510b06061858305820bf413a82ef15722bac2f783290c4a0bf45328b8313fd19e68ca83748bdf030c2c182c104ea0bf457582ef157217bc312c297132d17be13a82fd15e62aac4ff42c18b06030c33c85ef1d12088c1099217042a05148d580110026135c28b874d0c4a0b041fe83f5125a2b2a160c4d90652453474b8ee905824dd4767474d8a9641ac84384371ead189674482150a2e485c0618af30b1241b421890888bdf160c10486790bde18943968f1708ca0ca409a8a608c4b160c10485ef0a963edc061919d0c323eea2f7c5830cf2030c2f786250652299410481351e2d189639685ef84122bcca2f86250bdd19e623486790e9a1dea3d8c46719091dee2c1820910ba3a2410a851709ae084c49882230022030c3bd829707fa0fd490a839f064a451c83a8c6904a6307a3bdc3290b06082442e82131262030c233914e8e9b19e4396c329027d1a0e3c989788cf3030c313846908ce160c10480c3195a162433c82152356145c9384679818632b42f7c61d1f75166e19292a68b07030c1bd43d187a229e41798a6a87a30bfc5c8436b81122dfc2358a68845b35bc866415ba28a271c33587f90c7a2304995825f10cd049e4f492f28187049c0618c48824f030c1e8836b0aaa156c2ac85430186056c194822d0cc610bc98b81270b3622242c18a748b370bc42338b8c8a93166c0e6415b86d6056c2ad8559028a150c06185490c1e198c4ae85ef14ea29dc53d85891a6e21ec3398d4c8bdf156c0b885ef1a5624e472a8ef1056e39d22f7c127085d152616989630cd21fe431f89af0a9229d453b8d3d102e203c3f5880b249e294c191834314d915261788b8d08c22e2a1b5c0c306d60f465bf846714d10dae2a4836b0cc615542ad85590a86030c2f7888914ee0f4419485838b06294c2d5934c87a3156c06185ef14ee22242a4836b02b629ec2178aab07a20a5c4f645ef88ce1526061890914ea0dac331815b0aaa15640a2854906521f2c2c1813f0ad615d4098885d228e09b47ac45498186156c5e08a7506d6198c0ad855912ba2f142c48e7f02da3d6421781271de22e3481a82a117360c8c09f436b818608b66a1866883632bd4a328b5c82b7030c4de41158c0622b2061c0c3022a227c47241158186056c08a8a811a4629fa0adc15b018608b41b5832919c204fc3558467036229521b5c0c306d6056a1e8c5550ab6156447790211a8218049a19494845b04540ad8555028a030c54488e50fe208b41949377027e2174794823b1c750e0e456829c82b7030c0ad436b91ca08b6477860106ce52520adc6690c7e239208ac0c3045a2392061c549018619b44e3914501e635bc3359217105618f472990cd128a08c41ba800f050e1464460862b0ed616641da857c818f263c3eb40c3818e150c2ac85550706198c06181151162056c5538aa906d60ca42c1868314b10dae06180c7028a15642aa83830cc604540ad8aa712ba217c73287f106d5056e17a8467184904560618383024e0f441c18127022a030e1c186630aaa15640a28543018e0bbc17d80c311622ad455b815b0c3e0ca42c185c114b65194558415b956e08244ae8abb0b123994866915d0fe20a347e5828f156623842f740c3818e0bec1c186630aaa15643a680c30c3e19e43e587f9115a057c19293750e5a056c3d840c38e9a198c2ac814512ba1dec363815f0c06237c45685c10aea2034578829d0e9a4a8c44187b11cca25ac2c880c31591220e28e90fc901b05142a1888315da2a6456c86db21f620343af91bd043a1b0c4b548838b12399487e92a30a391dee2ac874d0aaa3502396d0fd003634ca1c1c0c705a6258c33487f90c7e0e0c1e882f5184a118461143838ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50a0adc0230a2245144e3866d04fe030c8cb80f302fe04a489e829d217e442c0be86fd241219ac4158155052a18f40ad8b6316ca2bd436d854716c2123c8be85192135056e061801d004614444e39197227a42fc8a286fd052a0cf4336882b02fe001c885827f01e6056c19286ab22b227440a1892f00a6209c1ea8ba9142a2e0c57d415b818600740118511138e465c89e90bf228a1bf414a833d0cd618f40be81550cda442c079832b02b61464862909b095e209c3ef464d8b1247122f7c64d06e914c65c18a1c8437041c4af40519d12014410d837509aa268219ec09f12e909fe28880230cd618fc31e80c302fe19b40be815507f6469c44a422580a643720d8d0eb065506962018ec281a705646e694590469008e06185110bd6008c0d283f501a5069641e80230a1617ac28880c302fe18b48cb80f3227a034c85f808302fa51540ac81530e9a21ac21583fd05a6169487984f111c20c949ba89d1135a1b2c76a8fa504d60cf2069c50b232e007414e90bf02fa21ac112815512c6515414a4023834a17ac061802307ea465c14e85c902fa09fc14a4023818605f40ac80f30d9606c429880c307fa14442ac855502fe06940be85ef06da008c3c7815302b217ac07982970652034c5e489570a3e428a011c139116a008c0e08826836314c42f785110aaa15641fe836d018605f40ac81530a2206942f5817f0c5a150c0798297101a034c3c7851f12ae06c41b284310126428c1388bfa901b06c41b284310fbe209c27187218d5612ba2f7c1070a6306942f58511018605fc3168543232e03cc89e801d053a42fc885827b02fa0554a2a882d10ce0a5436389630a623bc43e588df0bde0c841958139038222d46d48f71074a20341b68720901b2d8c5b28a0f1ac22d72390c9870fae236c1b2803500fe1be438186550f3249046f58f848d972d8c22c8b5e8aeb162c85142518022050a0d2c7210186465c0bf8511101a17ac079913d0aaa15641fa83fd06da0ebc04186cb04a2080c2a1829712b215d4334863b13a2214448483290382209c5ad8ba917422e945d68bc9034921465b78ba7175e21445de4909875e129c413845917451c8606185eb02fa0554288829d05160a1c40682510406150c8cb80f302fe04a489e85550ab2242416986690c7623048be826104be2744457836707d224bc4878939173234ec3f787210d621b6c3c28313173924e65808d6115f924be5bf8bb515fe2e6c5de89430d6d243e50d8a1728ca280a484c5590aaa212e1018d40901b442c061479b8ac605aa2e5cb670b962d5a288c0c322161442343c95909a1172e1798b548a2303cc15444a396f6022422f8b7e884744f485f86fc861b24bc7164115822a258a173ce6f047209141738e2881e7030c0be815502fe172c079866d138e45148d48bdd1ca503ce1b685cb018605f40aa90bf28aa156c0bf862d01e6054c885913d061a21ac16989630cd2243c31d856f13a210ac21189090dc90c3606185cb01e61a1c2ac817d02aa42fca2a85550ab605fc316851102a6442c89e84a3094a0a741fa83fd0f36198c9048575061a15cc45a81391096129c4c8882708b22fba252c17d02a6442c85f817f227a12943cdc96312ae217c7458cf304723972252c0f31de2350436388ad05160c8430f832b0382203472882391cc1128e061817d02aa42fca2a817f0c5a39942e5855b0a2203cc4db8501107a128c1d6803b068e1e64385879b053a03b41fa83fd261e2f845f684a517991e6e28083ad00760d1c3c885290ab205f40aa81e502fe09ec6ee893912c619a414a88c104be157c130879b115e1a34195493982fe15542ac910b241235041458425202920f6061868782fa05fc2f7c1bd02a642ea288c5cb018605fc2f785110d0d17be1b685cb018605f40aa90bf28aa156c0bf862d01e6054c885913d0bde20f443582d312c619a4487863b0ade2744211842b1211217e122885e907b172c2ad80c30aaa15642f78939053a05f40aa90bf28aa05fc31680f302a6442c73290e112d60fd442e857512c620f22bac6630aea0c3249cc17d02aa42fca2a80f302a60794885817f127221ac1128963052924e6a2a862d01e63994870896b10ba0a2c6a0883d92ae217c7458e488bdf172c061817d0ab603cc0a9910b02fe44f42f7886b05a6258c334890f0c7615bc4e884230dc917be0bf862d02fa055485f9455136e156c0b38e650a0224e414e80ed06ce041c2f784a304e2391c73e883c927315642aa80f302fa054c885817f21c225ac14589571a821b92130c2610529172e061910b0b9626ea497cee504923aa2441c2fd05de2f9a2e5c0c302fe172c8d58687818605fc85f817d02aa1a1c079913d1ca6220c80290cd2656253c02984df052e22e448680c7078e02845394687853208bc8d58e528b97030c0be8155221642fc0bf892f080612f44c194550c5a100c3438793052e100c1fa810712d6256426886dd0b9524be061817d02aa42fca2a817f0c5a17ac343910b097a260c14e879302a644f48b290e112d60a2c2689253063a0044055892d0652050a496c68b065607042444909901a3a0a481c5c9001203a4a1d488f8a3a2512121d3e3047e223c4e583ad04863fda0d8cb6303622d92477ccab03d123b60e187b091c34c648718294917b02e405b8a028e0f17240748294847f) (ReplayFast.packedGroup 6 0x2a4a2488df022a2584195415594462a0c5ad8bf517da2fe403d81f10b62037436991b8827b008c00a840107f20fc41ff84bd053a131c128813d221644f40bf919702fa23140a2916502aa260ca2a81fd05ba228c4a683110dca0b6c173ce6f09c6196c99842dd80461b9416d82dd16d21bec5b242dd9cca205417b8be50b0e2fa216dcbf716b60bdc5f041fd8d56467209ec0150f26008c0fe850d042e2f8c2638edf073e0e6c0088021289211d409e427f80460a1c1d784e31dbe196c5b382e71cc9085e5118a8317ee2d6c5fa854517d907f600a84c7097a1e4c011855d230e4ee429986dd129a07f410b82951076079429a8be300463b7c54a4217898e0c74929844b227104f609e883683fb14cc4a691a48343085400a4023802a085401140c3820e06fc94c4023818600540fe866b0c7a19b420084c704a20fe490b83f107fe1aac14e8023179206848d391a306ea26840be41a18cda131c35583f90cd617f488a866d0d560ffc1f8866b0c7a227c4e38d6f08020dd403891110a9e433467481e9052a006400d84230bde0c6c0d0847d125610cc77941fd842e05fc31680c30aaa00540be814f098e465c89e85590ab6100400e829d038207f4433829509e6258c30f893e83fb10042ac855522160fc41fc817d06da465c0bf800704a2007413f90bf227a156c1d7828b03fa212c4ab866905a6123c31788c104be0b6c73784e3058a15d45c042db85362e845c38ba9174a2e5448d8b7684ff261c145884b12ae1b9210bc145002a030c2ad840106ce0db414e827b07f209442a1864f0986085c13f82db0fae0d9446d8171006a01fc53789ed14ee1be437f80b70b16073432a87810fa63ad4408924106120c1c2368777056e18dc16e42db802a030c2ad8401053a0db426385550ab20a2c144884b0cd218fc31d8933056b468c41b427f802a030c2ad8401053a085c1b68251098e00740fe87d712d60914147827f0d5620ac81088de84ff0d94218809283fb0d9c1b683f107f209442aa8559080200741d7828705160a2473282e71096446c42e866905a623042af825f056a217c7248e271cae39047258e45066a00ec0fe8346842f0db41f883f904a215542ac8987075e0a1c1458edf109619a431f8217132a29bc22e8ba2842f356c7dd41a787fe034499485a481e7100c97a40c3802a0854061817f235609fc10b8015232e05f40aa913d118a442c1ff8401053a131c0e080f3130e1f5c8028365052a25ac01a8cef22a24ee446d84bd0a1a01fc8b287032146069c5fd42178186465c00a817f098e070407980c3002a0ffc8cb8401053a0a2c0bf80072216131c4ab83f907e20ebc89e82db02fa0dd44d0807109be138429c894d042d0b6e061817f002a131c8cb913d118a442c2f58793097a260c8b2840107f20fc414e83af051625342688217863a24b2061c0150186085626380c78bd210aa061c27f018e3a2490b91ab042e1a2c2c182db002a0ffc20083f106ea0a7410a883706d608fc061860c86d70a341479195088e11244774215802a131c8d58e8906d620dc24a8223042a004c4f1468b8fe226621b5c36b229a196c937865f04de40aa1b5c36b02de05c41378e36842f005416d80c71d12485c8d5858304fe131c90a828905160fc41ba83af042e20044b784e2842f20dc4e2844708ee1342063c2db04fe005410b80c70fae261c0b88a790cbe3cb41fc8a6f0b16164453b8a7b08064ca445e878c8c5720ac28c91f88bdf10041f888bd0845085e16d827f002a151c2c185ef0c1a100414e862b04f60a1c05b88ff0186085c2c58ee68187030c2c587bc8c57287423489ec81873c2c0618e328c1b29bc2348baa8bdf151c16d827f002a008c200829c8b070fe400a454787fe0052288c633137d13c6a018ee488472e8457d8a15175a1f845d442179dca38b410b8eba85b7051400a85eb0802131c1b683f904fe0b6c1b2842326521aac09f860d086210cc7c18ea28847261c3eb8171097a46942188093048a29bc4f68bc9016e3c3a16dc5eb002a100414e82890516131c1b6842326521aac451813f05b5108e00a85eb07f20fc41d78401053a0a241458793014e131c1b684bd234a108c2689253063a1a2c225d44908ee1dc441b442383d21b1419e848f0d3212b219ec44b12650b6e4e2883684ff0054128d3ef098e056e0838fbe8187197c0b88a788047394c14380c6802b005401180c3065214442b4866c8187030c85f8015004605fc89e815b0806094433691450d523bc466e89a284a3030c0bf80150046465c12886a30e8a014c201817d02aa442c85f83fd09e245442f7425188060b6c00a415b818605f40aa910b217e0054011919702fe09fc0ad86a3064a251414e87450022014c6f791510529056e13f80c302fa055488580150046465c0bf858301e7014c3a24083971a2f0c1798b7e802b030c00a817d02aa05fc09c9197227a1bbc01180f30652020c0de829706460aa4335866d0c7618f4810862b04ca137428c909b1169020e00a8329018605fc8cb913d0dde09fc01180f3037a070419182a90cda271c8a2842310560a7414a862b22b2146441383d50fbd00560ad80c302fe008c288866d02fa05640a990bf1de2020c8a289c7227a0a5c335863d04a20c841958143002a014c3e5909b0af9094619e832504a2098a19ed021279a)) (q (ReplayFast.packedGroup 6 0x176637d892f162e0fe4587891b120e2c4450280dd0b561c3438a87b9102e0f6c2ec8587124a2c72498c91b08b62c4a497c82d1235247652a88ff123a1004502491d94aa23fc1f88b111236247458c892d8a8a2bd2492c37911462c5248eca5507fe23fa48dc909138e2c6a487c3f1162124261b98014920f16f42e490d90df6281247fc467162d23de2a58af4905b2bd458482fd0db21bec50281f5098a23dc58c854b0c3220b247bc6d903ea13143f4871305322c1c06d80f911df01d400a48e98d3a185c58448e38ade39b2470d329027d235e7d689931db902ee28f80ba90cf337443390008abb35148f6844e88e711cc2ae48d39d263a841368e90807f2b3c01f48919122230e2eb832a917b1a3c3ec4121a2c24594090817a913700e485e4829806620a2075c2872429018e03180ea912b4ca440643a197f60e8477a413d979204f2323c6a30b32191a441c815191a16246444681912250cc34042298a4e08a237dc1090029192618a868a85cb0b943248f5e872f0e5c1f443a197f633f20f1c6fb19e502a605483a103c521d6048838490e33cbc801842d1ffd21ae4c3883d0482091c44d485f8c12462c5ef485d864a47a2242c403052e47a41fe83250b490e8624283a0869713541a54607a312472430389b885cf0b9c76f485184723ffa427c4870d464b5223ec47d138112b625683ab211d1d8e8c4876312f920ee41d94209097002498a8706907b3cb44c6899f1e5920ee7ea8239200d20b63f387e91042204ca21866083fb07ac0fe482784da3b32331c289124515ae33180888663373419844c18ad61302406c3ff26f120065ad8b5316b22d747de8b608fe3312c2308c588fc312cc25b84b919211ef687c84a52515171e3e588c10b8d1e9e2128f1e8d271b4434947a3846225a489c89e08f270dcc0bf46118da6184229ec4c30a79098607082608f1f02a4474478d840a241a3c0c20312391dc619b88d28e9b1b244614745809621d238dc5d70cfa48ec6f740ad924a02b237ec0b3165102b605682e88df710c47fa46f9816a2d6a226c44d03d11bb60598bd28d9f02dc50345a7810e169a35bd0830cae41fa34cc8b502f91a2e09182ac8cff07b405a91348cf3119422d8c7c8cc730d422f8c328c6f0d8c6e6462d823a23da315c1b500c9114e3b893df08a5181635d91c48bb31b5c2ec4583a1de1d144a9814282ab18142c140fda76e03f40aa460d845e358c87745ef87e219e229ec53d0daa1b6c65740e781c6039a2e5d05107523b6a0dbc1b703d1160e8ba847712f615622bac5270f85157636e9176863f07a418f8d1e8ab318148b24555909e427421290aa8a8f152c0e64539832a122229ac6c50d92191a299c56f11ad141e09182b089c71c1c8668008898314e427944ad87520eb48534479846218cc33f8478894b135426f84e11c2224da23cc231045e253c31980190036238a225d0951a020222224ca1d14260bcc5084423945202d458b43d1948602cc59d436b8cb6197c786412b83ea04aa187d2dd091d0c3605188708613004c8fa43078b96220c04482f717a10be606480c510ed0b8e3d3922885bb046c41a42db89be4c02169c01b01d6048a15acb8d16fe0bc453a427f917a2bec0598a1484bf06fc61c42438f464dea119c3cb1f7d02b60f280ac845b41a477183ad210108ae1f983ae842f335c6668a9f05fa2b2a0fec1ed13f501c60388c4505f1071ea02906c83774ffc23384651595068605080ce82ab4b949db41158c0a106a05dc82b234901c61e882f880a313040444023811211942348aa6802b06840288115004619b428c8015138e20ac2da84c6804700541ff8051098e0fe420083f106c6008c0bf919700a607043a24023804605540118217053a2f8c08a80511d12394c146828f002a09442638023061e141c18683ab00e237341158ac50c56161c05d88a3064a25348d18c5f05c60b840e381e9199238e468782491f6101c626380711a8a2b142c380bb2652228c3528325128a006c36740bb902a11a454740718d1e1bb423c8477111d014600a811507e20fe420083750a8e008c14e84c704a202ec885913d02fe465c0be919500d2014403893db1ca619ac4a6829516b6189c13f40bb802a04542a3840104a2131c14e83f107f20dd401180bb0cda4514335889f242e468c49e8071045a33a45078a6716b60b6c57a40bb80462f8c0118015022a10042a383f907e2085c12884c7053a0dd476f80bb04860556533846916cd02ee119828d01761a3c302871a829f0f0c263413d96ca2da42c38b5a822b0db40118015061e04f4200855b0aaa156414e84c707f209440aa910b227a05fc8cb817d028a07040a781150cd20b4c4b1863b11820cf414a917d04be123c0b28edf09c639bc25282c516a905965118bef161e2fc45e98beb03da1ada08ac4c703820fe43558115241212b46a4848e82ab005409e84c7004607f4334863b0c7e0554451841b0569055609e8023002a07f44b182d31a5e008c2a18015027a10042ad83f907e205540fe86690c8218fc12884c71dbe0b7424a81bb0bc205941ce42dd802a04fc1fc84c7095a11d441b42db816a24c20fec4010ab60fc412883f9098e0a741878543242e468c3558155022a39bc4958edf02de0b0c53f4115898e1aac33183f107f215642aa878f09422b7466085730a3e) (ReplayFast.packedGroup 6 0x3a5479e827126f9199e5c289d90b1f08e412388708a17176416182b71e7a10947a142f98df6007402182f9239d133637d801d0cb222e2258cef1114912a64d489aa88e7077c48c444d889a1342220c12f02622bda18dcfcf08523c82176c6ab0ccd09762018a11016e2d5211dc34d0951083e33986d521962cb2106d145138e2f72076c1e502f501fe010801104ba21e2039c239041d01560398fed116e3eac02a823b047a01fc73b4055916e3eac106873f0f2e11cc82182ed08e6410c45b8fab099a4184281820d0e7e1c2438084b101da04240838e771db61104138805520960c6c91692bb202112c645b8fab08e6410c26690610962053476d44b19f7e416a239c47306c6412a239c0731fda0db482f8527116e3eac26690610a06083439d858f0e7e1c0439c876906de39dc965805885db0e946f5420d85da12c482f88b71f561d8c76d90df20c2142c2f583fd06da4c64821820d20210bb6258905f116e3eac23982ed118511ce00e84b120be22dc7d587631db6437c830850b0bd609ac808931926da1a8c36e8781097a11cc33447638962417c45b8fab020e0db4821850905da1d8c830826d2022027c2098f4b041e40da3b1c3cd0bcf0a4419492b4896312c476d81070466416a2e5c09b0de512c625888b71f5609c483084cd8bd22242258c8b71f560bb4717904306de39da220c05b28d50c6e76d88b71f5641442e5844080ff0dcc82f4073802a133476d807f20be01cc1439011116e3eac2588043063641841368371208620ec70244cd80fe417c0398287202209ec45b8fab11de39dc1b89043096241846ee8055286e1d4a258c07f20be46ec29b85e70f0e20740af407f80fe005218dd03700e60a3445b8fab058612c47a5407f916e3eac27e8073050e4044146827b206e091c03f831b05863d2c2588edb11d209ac44d87390e7614a42c78257099a197c2a844b18ede040c91786f2863740dc2a1866d273501fe81b88b71f56010c0228edb1e9609ac67b407380fe08040398e7721f24a2c26a84df126d01fe03f80731cee4a2c18d886f17c640da039c07f20be22dc7d5807320960c6c717901f0e7603b43b1431b89623b6c45b8fab04d62174808831b063a14423b1c58f0ec5217645b8fab04e209ac83091e920211d8e03f905f116e3eac12484fd00e6412c488829c8d871bec09b83088963005487c876f251613540ab876280ff01fc76d85eb0d8501fe87e806f224239dc29b823100fe015483084b10f0d01fe45b8fab00662174830888700e6412c81b824521be1cfc380807e910f22dc7d5885d20c2221c3a987971bd6230a443c27b050e221a474c091011e4144078901090bb22dc7d585e70a1621744748245206d23a645b8fab2386230e1b6904290bb22dc7d5826b20224db4143885c916f440400a48879bba40421e9c88707a61ab420185a4879f1ab41e785a4912310ac82d483b874a0e9c3ce80a120a120b61ef8374822f045c48246af92261aba3d3c039257a226a299c04502f5029e10a869d0bd21bec053859d080a142c28a84d50aba0dd43d3800901d24c542998cbf0e0e004400c8235118a4d023d3c69d0bd21bec053859d080a1724289891701d21ab428a84d90f4e1554240833d867a07a23d3c405001215761b4801489bb3b8c78482c51d61106ea1094231075029e00a841b0bd21bec28984d909ba145405385a507920ee42ae89c3118610842aa455d82b200541b48085010e21a47a286c5091a45d40bd441b8f4e17a42d283c90a2a144c26c8015010a021c2aa855d08351e9e2f485a50792144c37d8515002a13644e18190882b105432f865b1fb91a762f4863b8df60a722aec3b90792029c26e8199112106468b08554814f1bec2f4829d0a16144c2f482150652169493b83c9002a19b426e84d909ae064425f81c5138607840ca80a706d210842ae8ae0832318ac022808b02ea06422ecc5d908661e9a2eccfc108523c622bdcd1f05660084031435d8bca25e2160c35d162e0b042bd445d8c1e19b2160c35d162e0b042d8890e8583117452a835d162e1bec2ec80d1161e0b044168b1b098e085434e836d116e2c74192894d0d562c24a238b0d10aa18ec31f8b0b054204848518055074122de4168b1b0d3a150c2ec8b0f0b0e1b4c0e6880f10164e64584469d86ba2c5c2ec8b0f0cda12b43078b1d0b0e1b4c898869c905b23dc36b835d162e176458788ef0df628142ed8817101e1c543e0880b01ea0fc45888c5706f20eac58a88a311d22c722ecc35d07f22c5a256c4c70d5619b21aec45d14aa1bec50281f508ca116458d8b130dce0564a47834f162203741ae8b1d0daa4f9c26286bb0b621f9458c880b1ce6183c34b435d8c7e0b0445b835d09a1117647f84ad08ba2c4a256c2c1116e12b458d863f07fe2c6420083f1140a2c4406e84d106ba2c7436983f9161e2bd42c38c09242112b6256857b87fe2c62256c401140a0fc44968b1085831b241608b19095a441c58d44ad85822c641ff882d162d0b0648e86fb125e2c5c1fc8b0f098e246c36b89071622281436489251262124c2bd924502b2450c58a834f06ce0d8c1bc82c10bb221a4941857f1ee64a3c25686572121176648e89310df628142ec80f500ea442a492c91d125e2c5c1fc8b0f12361b5c4838b110df628143648b1d1262161c922834f0581))) (q (q (ReplayFast.packedGroup 6 0x357425b803903fe374c1b7836306da337c6f48e1d04924ae497887a50f3e1d043d58e2f016e51ca0ffc5090bbd076e25c84b307fe0fcc5ff4073809a388428b84b30bd245e43ba8d0700e60fc41fa83eb0b4a076c931883b009a388403983eb0a2e1dd46fd91791a0e0ea414f8dd283b71b0425a81cf03b61ad42598c811816293c4248ca480e7013471091791a0e145c3ba85e9097212d403983f9101a0ca40ff8bfd18ea02e45a241ff809a38842f485170eea45e46838073101a124c70b4073897212d42598c9317fe01cc63b85a50172498c5a34073897212cc5ff84b51926145c0ff83c907fa1a04525819501662d1a026c27d1bf601341db8e16809b013413e8dfb06c6374c0398d5d0f26341c1d683df09724aec6c5826f17d909f60398d5d04fa374c28085df0426341a13ec363009b37a40268cdf04fa1da43c8836f1ba60efc8918d06877f01cc1098d5c84fb4ae42b5404d80e6357425c84b700b60d4c3cf87ab04fa341c02681b90f2637ea026c0731aba09f4683804d099e374a13ec4b9096e016c1a987690f221e7c3d580731aba00bc9818dfb0466118c6e942338a024aca039c2330e76374c0398d07075a0efc6f4827d03150efe0398d070e76374c119814d04920d9c70e40738e76374c0398739020e1db40dc8dfb0776385c21083bf106d062e25c84b7031506e61d3947680e708cc019850300e642f41228db680e710b470e81070a0609b40dc8d8b001e012c6e087871aea01cc6db442d8e76374c1198d8d1c5e09b46c58107013e104c3c382bd085a01544548e0a8e7708cc0198503110e341c1b6804f1c3a092439d8739217a041c0dc473b86da387425c873a910f221c1b68e1c910f09c411984b91c5e1ce439dc76926120d8c6f4423399be08cc2b5c3731c3908ce66f82331a0e0dbc6e983ad1cb6437c1238db6846708cc1b78dd2846708cc6fd83c18086041439d4233897212d42b083a706fe1db43c88dea837309b46c589291c2d02361b9836f011a440443881c30835023647b8323220202343ce826310d62f4c17782fd17c20f045fb408d8c761bec1f9808d06de23dc88084a9100e0c8c0db81a304661a1c48288870372055c0ac856b05de0bf4630468784ca1a1c41f84df09ce055c4c24233a2020ca41b784a9100e0c8c336823320420992119c6fb011a44040d18905110e08cc20d4905815e21ac9be48ff810e021445788fc91ef0dbc37d89db11ee0c8c3ce8263179e440443548f78f3a4404438489991322f6c61b859118b910767d683ad1f7106de263841d027204dc47b81b701ca1bec1ff829c91ef1074461c17500291076a2488c302fe05ec440836f02a6107441b48e98f0e015421482bd1fa5230e1ff83290cce189a285c50b13b1063e37d801d027205d40c7487190e212a2452c3290c4d225e1a7814727b914ce0ac818f0a66442a20cc02b083223ea2cfc5130b3d210e268867d1981057631f85c9223e0d6c004815d10865252448c6a109a10afe469826f04e23c4a0a4c94702921e1c15e805482930afc0a44797910e225a254c9ab09521e5a444c8910472091c8044887911208e41238ebc90e3221c4388889075a22467ed82411f11222675982411d49221e3dd83ad112d21c611c82471d7a0eb48044867851e507a42ec36f002915e610185788ef30b143c342d399ca0084169465d80221bda2bac045059907ae0f881eb06522822297c4fd0ae90d5e4c08a9e866b0c344cd42a382ae005a0fcc1a3025e342454f41cb886210cc3c34151847a14bc030804103f2140419a8deb1216449c8e192c90f22160413687690caa1cdc32e83572482072c8fd82f3054605443bc82d890a3029c3ba483b87a22fca1cac287072920e658080b316c90ef6529813514d106fe1de81be8dbb1b7433545658aca3ca2414c3df220514f629e84c4903b145c3bac56f0bd20ee42d147718ac21dc21cac39512b2144238dc75f0eea20e2343d3cb0d0d182e6be85890da646c22dac6030b6906fe4f2876b0022004c65c4117837e4a8408c811725c911ce3648950872b0784239407d806a01f201fc345007d038e071839483fb07bc0fe45c38ae24662130c5c304c1114ea45845289cb125c38d431f8c160c7a252c4e509491ffe0e991d083a3272422f8b8b177607445cb46f984fe0b0437c8a0e8e2f029c98c417d80ea05f2012c0f90e2e00923cbc8511f8915f68a289c70af91a3e04482f71849108687b847509ce178434784208f270134083873a8f0f1e1c00a4463876a0a7a12cc24900b600cc41490bd183a1ce423182588f0f1e4c8808f2706e63ddc1a281091eb6091c336865f16ce28743c387ff0f2e37ac1d280b7124e3efc7514787a2023c9c1b98f771eb6091c32f929b0f0d1e4e1b78f668f0f0da47b441a1808606823c0c3cd0bd2169419482908ec70adc02a474787be4b4a22bd3a326160fa436284568e7702844444669823a4a8220fc331083d199e3c9921b06461bec00e817b02fe271c336914503ca05640a9808710ee0dbc1b4829d242e09ec4ad859510ce0a5413091591aca4b7419486fb003a05ec0bf808710ee02340d186670e7619a44ec473b93b205a42ec858f16aa16245c046678346276433486670bb119a640386690e760ae47be8fa31f3e3e9c12087468e773c7c2128f188cd30b0c15b8f491256) (ReplayFast.packedGroup 6 0x12d425b84b3193a1f8424c849b07e631f465185a52912327a1d1c0591b8d0cfe24a93aa854b00cc2148dc30c0211d427c8dcf0a264b442e084db27b901660518058853f1aac01941db8bd21aa42d24125a8e61b7c95b4059809a01641d283b5078604946f894730f5201dc0c583631bbd076625c84b307f20fac5a341c386c63492092c3c306de335202cc36d06c60dbc14f90b900b232dc6928d351a16062c02d824909fa14943d287690e061fec04084690aa101660268125053e0d8c0198519096e12cc02c8d4b0852062c0b68d510f4235543e986ab08da193c957405986da0d8c25b84b300b21e943ea818b1bc605b4236865f1b4d016601981d90026003c1b683630e06070c214816d1c0601647078cb325ba11dc6b886371289070e3a08703049210b40e18de502da49fa0e1c033078a049e3548126824b0a7c1b6836306de336465d8ccb25721e943a0888b1985028e019804d01460d8c1b48509198e04940e191a91a8e10b41358dcf1af617a466e41c380660d8c1b48cc70a1238bc1df412586c6070c0928d4683870d8c39c876d038636fc1ef8369198e142425c84b30492076c1fc8bae83b700cc1b187390eda070c6df83df048a1f1429492bb1af609ac1e382a5260e373c28981db080d0a96019830b26d2364c15382a5067e1aac1d18dc2878f0d8c6e34245897212cc61e840107f228cc61880b717a9028e01984b9096a12cc0518dbb234e0ed41e183f907d6324c3f085d71b9a4da46358c631b2e0a8461e40a38066028c1e3850d09fe1e943a082451b9e13d42f28dbf0772118a27fc18b0b45091605185a3014600cc8d48d4704e2140c44d82451b450f1e05184ff078e373a27fc0a31b964ae427a84c11b7d13d601985130f3e1eaca398099074a35ec98f8dc6898317a41dc88e30065118e35492ac878f372c95c87a50e8213dc0928d4704e2226c1238da2877f46a46a341c3806612e4a39809926060e946bd8dcf1b8e144c353931a814700cc94991a7074a0ed41b6836f01461e943cf87410f5651cc6fa8ccf1bee10b47448d4e81474ae40c58cd8809b00cc0268ce3014633c494991a71a0a0e941da836306da33e467a8d030ad651da051c0a3009a338c8d18cfe8147028c67f4125a35200ca051c0a319ea1bec00e81250fa21db40e1842519f5070e0268ce300664824300928f088e4bec23b8cf90372341428984c0824b04946818167096e12cc236865f19d90496051836719e9028e0b381c3196a028c3e8876925721cea051c04d19c6059c0e18cb519da01141a780330df6007425b84b308da1094327865f19f6340c9048601023a049428692450dde4bec96884cd01461d320e1c04d19c600cc01a818b0f4a1c0c93f8ced048a070a0ffc5fb02260cfa0e1d1a919cd013667f843319e20dbc1b68c6d06c632d485b8d0319ce33d412492b902da17dc93f40338386118c01981ff19ce01341b78cb483ff00cc0e1846318da33fa026c4630066070c1b68d030492118c01981c306da340c02681ff1a0a13fc1b1865719ea4c14392818a8067070c0ff804d0972013c1b683c7077e0dbc14f876b06c613d4a419485291a109c32b84351a7234b46858d25084207dc01982490fba149402d8d290c261dc21dfc107077e109c02643bf877e1da497681c306de0db425b8cd11c064a741b18dda877f070c1b6804d096e12cc3e892ed1c06195c236816723fd070e1df81c31b8d21466df8561070d09f6050809f04f9168e1b98cc68387168c0e187b10b4520ee65b8d391a52062c1d380028f27033499145a388c6168a39dc3731a05168e1df8cf08ad74e0c3d445179152364a28ac4b5096e12cc63e8ca3092e32721acc4b9096e0d6227cc3ab075a36fa231c3bf03fe01342318dcf06c60db41b78de51c36336c95c84f90cae1da43fd930504923a246ac4463877e013425c84b708c6142428a836d06de378c66c805b06a61e7c3d593031bea0ed4a468427235e380c4f28e0e8a2b24246e5450986c60d9c6e54463877e013425c84b70966195c2318363086a109c6908dc31b8e14246df93030f5a1f4c2368167234514261ef8c5b25f60edc65e4463809a0efc32b854308c636ec0268435084e34946ed8ddf023a0f0c0df9291053e375c26c8d4b07564584138945d17ed118e32b84ff097212dc25992b90a4a1e843cf87690fa61eac3fd846d2606154421a842702ce118c1b781091a42371c267cd1322dd118e2a183751d12118c1248cd1119e32da231cd4f1aaa06fc6a8442d84e238ba1dfc431009907fe02683bf086207fa1e9c0a70b450f1625c84b30806076c1f983ff18ee02dc52543bf8a2a01341e283d30eea0efa1e9c36d06c60f141e9843526e234921e9c36f097212dc1e992b906a6016c66c43d3878a1e7c3b487ab0ff602641e9842d1b090f4e29283d2885b17a438b43d389f2145432b854d086a17349b893191a210efe21a93711a5107fe3c084b9096e33c405381ff06e60d9c6638dbb00b60d4c3cf87ab077e0e941dc94731b7d0efe2f2931921e609f66bd80991b7d07fe3c08cf1009a12e46e5865703fe0fe41f888950cda300c5a480b918f107fe25c84b303fe19b464c8c1114a20fac05b8c8483ff12e425983f50fc2517464c407386520342026c04d1c4201cc4288dfa80e701cc683804d1c420f4c70b407380e6)) (q (ReplayFast.packedGroup 6 0x12440718059009a00cc0aa83a928e61db43c88593086610940ec8d2d0a1a17ac23b80bb27da0912113c0a3009a016425c84b5044e0a7c0aa83a907e231d20aac0e302aa016214fc0a3097212d41f6849f1689089e051803303461aac1a640a3844e028c1e483b700b210cc122c0e300b201346948d390a02177a051c22701461c840194227814601341138403048a0fcc25c84b3168e31dc05a8a4a848b0fec113c24507d6091411380a3009a12e42598b4701660ff45254245897212cc1228c770966089c122804d01460fd41e8424580660c44471833e844f1bec11384b909660fac5ff42278146013425981cf88462fca051c1cf07d6028a0ecc0e300b210cc69a40a381c612d425980a3024a0cfc9d58c80824b076c01940a3839e00cc05186a70355028e0198653039e0fcc0d18059009a00cc30786c10d7a12dc259849b03b2028c63e8c83190e0d6c0928df7044e13ec2ef4125809a016401d84b9096e140411985890bbe1e449be81251bad076624d81cf07e612cc23a8c13077d073e0718059068a013425c84b50966324c0e781d918ee0eb4122847509360a7ca488d38853f01341e28032848b12e425984b51926065407181c483b3038c0e783b703ab34c42198058839f12d425984b91926065402c83450066498c0e78499091236cc1ea41cf896612e40718059009a31dc1d48155886634a2071c059009a00cc071833302aa0e941d483ad062237dc353838e83570fcc2d2415581c601641a2803303b218048b281cf035607541ea91a31d1a1b9c1f2815483ab00cc12281d88357073c01981d901c601641a281d509660ccc25c835f093206ac5a341d5848a0f520e7c03303b218048b2835f0666038c25c84b318ee0a7c0e791cd03be075430091650d920f9422a41d583c212e42598c7707d2111c24141cf866612cc09480330c1e1af40ea81cf0d6a321c1c6803303b2180414f8333096612e463b916506be038c61386c707320e241f44399806607643009165066612e4259835b18ed0a7e199829f071f0704257438983ca0f9c9ee862683b30d7c19980e3025200cc1c481d9071e0e6434f848f03be12cc25c8c7706b611421ccc12901c60ccc1af81d909660e3c25c8c77071212bc1ad8456871f12cc019860f0d7a07540e786b5263a14e4643838d947a2cea0ecc0e306be01641a2803303b24c7424383d50bfe4bca0ecc35f093207640d5c35f092e0ccc09480330c1e1af425c81d5039e1ad425981ab0e5220cc34b83eb19350e26019860f0d7a07540e786b5096e12cc63e838d0a2a12641c4438d896612dc019860f0d7a07540e786b5263a14e46518389947a2d2a1afc4b509660ccc25c8c9301c60fac1f980a319010c1618281fe8667013425c84b5054a1bec0db83f1066629245a280b507f231d2199c3f1054a06dc07181290066183c35e84b903aa073c35a83ff07f2028c45183c68623016402683a91be1028e02c804d00660ea41d68df7014637c2152d1a3098d038e18884c7066612cc07184b9096a324c18884c1067e31dc1c789b5073201341af83fd14960a944578b4701662ffa152c4b901c612cc18882a518c62b4c61e82f11b610cce25980e3097212d4649831109820cfc63b838d071e26d41cc8059068a00cc1cf8601023a12041c48ad3066618fc46f93af008a0dd21c4d2450a6a143432c8374866712e419942a58622130419f8399054a1d0a071c3df07c60f8418884c1067e0e6402c8345006612cc1d1928f08fe120407183930712269c20f81bb0c7e147c9d780451059107e25989a7073200cc92286f30a6a143441643a387be0c44260833f07320e7e25a84b3089e52542288f450d8a077c2458ca708d22b921ccc4b5096e12cc3f08c7d07123272188c31107e20c4401992fd076e016402684b5096e12cc1cf8c7d193a0eb41c983f307320e8a1cfc31107be00cc97e841e862304a401992fd06220e7c20fd4951d190c461db839f01de11f4216841f0bc20c44226442d80660edc02c804d097212cc63b83ad077e1a9c1e2c56f078a167a20fc033076e0164026860f0d7a12e40ea81cf0d6a1254249880d077e0eb41e3cb37147a31ea1dfc3a300b10e7e02684b9096a12dc64787e1092a0f1a152c059009a00cc25b84b31de20a941db92fd21821e24008839f07be0fc48468c7d075a0e8e2128e06873f0e7c26b85b4854b00cc7789369054a107c1b38d6f00660c94313433f80b201341d68e12854b12d425b84b324fa0a941ef83f1211a3272152c4b9096a12dc3718c8e848b18046584125801651ea051c6a70b4901660268059014634841df8245067e10b41f583f507e60e8c092801d06b600cc1528652824b068c01b84b509663204641849b190e16946e784290b12370c09284751b7d10b619f804d0146016412284b9096a12cc64981950df610b463b8499038910b61d283c508090cfe02680a300b2091425c84b507e20fe41ff8329101a373c19f8c9518ea161c64b42459a4212e421683f107f210042318245166d118e25c8463080e282a231c4b9017202d4512442d897212cc2168b47048b04d4122442d80660fac3908dc6880f02dc16043bf809a12dc25983bf078e2d2c3f083eb07ea31f405a8a4c878f12e425b83f908020fc45a18c73016a291a1dfc059097212d425b83a3077e0fc424a8c8e877f) (q (ReplayFast.packedGroup 6 0x17a4242829d051615c448685c30406029c38b85a10eea0f2427286a90c8e12ec2aa4017802e05ec0f2921b108245ac27089330a7e13548dd8c510cd60d2c15480511376069c1048d18802f019c0ba86fb003a06e400b83230f7906e60ba80670aea06e4172822e8373019c02286fb003a06e4146899a8373011437b41ab864612920d3d21b251646448b584e1051a2104499921b00a2141c47441a1869e00220c7c7e30fd21e1438992810625062e5e58b9305e62e12079d4950c024d92045c441077900c62f5801501e60fec20180d125f213bc1b780430f3a0684045866d228a228404d818f00624b74986840881e70fec079416d8bc613420aaceab1d320af4768412587c6018a083c2c30ef1006e05188350042006c0914105813e4962080c9030539038e37d8a11036e29a40f880e317020a6412e8b6b16aa036c0808b790b6e47bc386875f0506094c1918b748203038c1fb8b8081c72d541948b850df628440db8a6903e202dc30883f116f101a630192a301c60414909834b0b3601a419480150aea4dd4009811f02f62162034c10906ea04041fa8069081607a2082c6fb0b3618843508603040a1fe42a9838281c71bec07140fd85c20a4a071c603064a0abc350851901c61fe431440e381c6180c1928519040a22b42e082d281c7180c19282b3002622c2061c6332209006e1448262801f003c00c801b099a4b3a05dc0690a9d028e14593ca800300043c1409980024a22040c0010e6101f600081dc80ef000438c406d80021fd202cc0010fe501363558d988067147411a40318d42188430f8403003a16e4268863d0bd200c447c83bb0806068400a403187f6027c3ce8014800706541874001800610cc000804d006600c412d8dba80630d8c001804d006612e425a83690a12331c214803102da370c02c84d70a26146c6e78d47049201b439c873f0eda1c040aa80811052002c428406d80ee36346bd82bd0a2d01661b1800306d2331c2148dc30a120134036815500b236fc1ef910f08ea371a03bc26d1c5d01b601980030852370c300816d096e12cc03687ac80b3055402c81251b9d016602c8033000610a46e1860102da12e425a84b7096615841c3800b0f6a1bfc036c7d308da193c3144059809a09248788d468007000400180590386348202cc00300b2013403686fb003a01dc03e81b300d222ba03ec00300da1bec00e804d009601dc43b82e280ef0134019809b0142027446286ef1de2482403b92b104fa370c1828d9280ef12d425b84b30912131c64e406d80b201b41b1804d00964a5c29680fd1b86364c182815480db06f40264059800201340198d731b75000e001805900ee013437d801d023a012c000809b005601b46ef83cb044d01de026807703be1d1203bc04d006618048b2804b067a1bbc0de845280b301340838003009a016465b807d07f2026469c807703b102661fc81a680fb016465b80011a4a013425c84b3290201f469c83cd0e8e05fc68e80d102e2498c0d58ad280fb000c02684b9096601f405183cb03b20e9c63b407d8002349425b84b307be0fac1ad8d29074e31f203bc3270e0a06e202cc00106d23492001c003084a34b2001c04d084a030c6ff4001869e00040718375000201641a78033097212dc03e80771c0634d430091651b9a000c1ac835306a235c402b85210469000e000804d00ee01f40828d3500b2380c00180cd2646383a03bd2b900fa01640268105000601dc69680cd0de237fa03bd2b90132000e03b804d074a0f2c1dd800281330134082807d017601340218033251a026468540bb809a041403b92b90ed21fec29280bb0cbe091c8ab40bb80fa01346d887931a390266066929680fb10cc03bc00101c601346e592b90f3e1eac13e807700fa0d04663407d81c601340008dcb25721e7c3d5815504fa01dc1138d210f4a1c0c019805b0f6a09249ac8d4680ef038c6e3400181c601f400081550f5201dc05d4001809a01f41dd83cb074a0004001cdf10f3e1eac25c84b50006132c1bf4001809a01f41dd83a5097212d425b818b06a60d44005800109920d1c3c8876d07020dcc667407d83aa01f41b981ff19b6013408380e31b9e062c3cf87ab009a4be41228df70132361c8e7804b086634e2122c0330fb2384a0ffc5e70099075603e805903a901f61b9807c83b3013469484211a6101f6019850d01c60164026807d1b86331c300818b0f3e1eac6e384211b7e02646bd85790c5101f602c81d903fe0764280857f00b2013403e8ded1bfe10cc0508d2d044f1bec12f407d80fa14dc10080330a1a013430084f30866089c21086691075089e0198601040201346f88d31014215dc0259165251e1064240851c80fb062c3d28703009a091403e8421044d01f60c587a50e0635a403e8daa848b01640268dff0866045c69642279ada01f46d841ff809a334466a8421199d076625c84b70a020e9c0dc80030eda0d4c3c8933a83ab01343c08e0682ab01341d283cd0776373ca3b8dbe81c700cc28c87f700990166212804d006610a402c80e303fe35cc6e393c71b25038e3e38077084a01340198d7301774ae427f8dca80b30134019825b1a4101360ea8033009a02ec0aa80e300b210cc69641d5884a01620aac3b708ea178445e40bb81c60752026c0e300b20134051c4331a61013605182270926) (ReplayFast.packedGroup 6 0x2efc84a820e830319cc5b3818123ca16cc3c5422384462d9c12c8b71052e2aac50e425996ce1acc1918b9e847f0a645b8422386522f2a0fcc3f9175503460329340802703445638013159a09645648a830df62aac4f9414583de162432686bb0ad9034620089f304b20fc40098acd159203440008ac30b62037491b8a8281a3004c56680d10c3a2a7a068c3f11586004c541825915922b34369858924e6203c0098acd04b22b2440588730ce60c8c55e401395060ca4000801301661bec4f9401386520c9454f8a8314de0964564825b052e03440fc9217028a44048d58223047e004c1478915106a21bc6028e9e83f3000454f8a6f041207e409f8e9084b718ec12cc40313e62a7c12c832506522af40008a8301660a645498a6f01b6094c10482030eae09ca12cc25907fe2b1a12cc259159a2a0c261840313e60fcc56180dd02560004191825b24da0d5c14c89dc84b72af45418a9f0ab629bc90b8d6f04122abc95382ef05423e6a12cc4c30a5639cc0dd424f93ae2dda126c4330015092608180d0848b0b1c1628f24818b031447e81b30d861332119d1c9044f46243228e1084433c1c1359024843f0aec75341bf8d4200de31085c6806b1b144a482dd05d100be01783b7043d00be1b7802f006a06fc7284035805e00dc01a83b5234d00d672784271cad00be01a8e091c9200bc755421f843e3bbc01c8fc2843f010445340798c7a19aa01fc00b00f200f47544037807e00dc1b790b8806f2b3c75580371e31082e1b2883d11b621ac2929126840b16fc2dd85bd13a64e92101c75f0f0a034a100c5bf0b7a4e120ffc5e9042a10120f5c1eb018e07fc135901683ff07fc0638fb4812b21740ff89a50016025421b8416812b0254093c5e9024d07fe6208094818f031c04a41eb812a17a42158ee2812b261c0f59217012907ae0ff81eb133107fe4c3843723561dfa0f5ce89130d079e14c832313b907962c386d30c2e079c41285d30d7207920f3c6170d7e1aec40f85a883cb44bc34a40a98ae6504406180a907de1e3a0eec10907e60a720ecc5e910e1033637d80cc83ab1bec100829d051e005403381d50b321674351894083ab1ab426384048393055c8bf41c3a43603b46504197810a021c0cb4199816a101a0b9c0010d9e0b020b1d3b1027e002a0adc6270c121e1a0a8c1b503d1052e15f88d31e4a09ac79b413b820611c2075c4d1063220d205fc2c50ec502f6184863110f101de4a781950f4500960fa802480bf036c07c91bf2509017609d88b28077140c13887a680173d540058f4d00763d642f483ce80773d540058f4d007631b478b403b80763d540058f4d078601740ad8e9680bb3d5c27b800b1e9a0dbc0a5403b80160db47a6400b80163d647aa842b001617a47ac400b9eaa002c4768e96801723bc71d800b22020662005ce3b021224241d6803b0a0215fc05e82330f221e542948751001606b479a80eb02c5002e01d89091eae38ec1b48f4f04661e6438587910ed214a429283ad0a02346c78b91c302a215940e183550016017402f937d017e07b407c870d00ee061c983817283873d547a883b707ae0ebc79a94271bb902f671d80bd06d23d3a05ec091075a00ec280823326fa1e443cc876d0e160e14981930f03120f6405e41999e2e09c40cc8f58835b1ebc2218ddc833309ac0288f3482c70da47a7836f1e9a44047ac8f291eae3c5c0a883ad02c505ce1ca8f3482c73a5c4768f54829738ec138836306da3d3c12c8f56822b22444ce410190b64f4c4474035807600d40208e2681a7061c12981ac8003000459c845b01a500060808a5d0002442a080c101167611ac06941018df6282406983f1166e0ffc59e81151662058c3258869217e040452e411581a60ffc59e86d707e22cdc327863515f6279c4ef82f710222c8c41086190cc104062a28afa81a7034c9fe80d3022a2cf437d8a0902022cdc06e801500ea2362080cb3f022a1bec464829d0df603a42e488f5002a021c042899b03ce1b144a2807f06d2040208ac11511de100c50480d303ea2cfc889870d0ebe2bec0a58b3102e623d452e41738806282406981f522261c343af8afb02962cc406e8299163e16dc142821d0a82118459c414b880628244118299163d04561f98b3681a72cec1ff8b3f16762cf457d811514ba034c5a0886316460bec0a58b390df628240f5807b07e22cdc88987110e1a1c743dc8173112e35da0a5c40101a62d0408a8a5d02962c8c17d8863141207ac03d81730e3e1c4c88981c2822b131c57d83ff167a51140cc8b41114612b43558b23028a0b0400a837112c6082408a81e28333034c59f83f1166e16c45918617058203566be912f2149034e16086d30b12034c407880b002a0dcc22e90a481a749cc0e14001a88a2cfc00083ff08ca2cea000c08500020da40694001967a511459f8afb00ea1504598800105ee2c7c38d821f0e920932000c0d5167a511459f8afb0df6282403a82f70002236459d4001865e2cf457d86fb1412231c465807502b210ec1f8944510d22cdc59f89e70c5e16c436b85f313be00040e48811102e0b043a587770f82093412782d91aee315c8728221041617e42b392da81ab1bec5048085010e007406a80dd0dde2cdc0cc835b1095070e1f88b36837319e463f84591909069e02285d50206104c91785ca80a3))))) (q (q (q (ReplayFast.packedGroup 6 0x16c40124169801e2192071c0e300ca228421740e387fe0192020c04110a9028e0718b7680cb019453b80a3171e2e041788467178204c4152800a8147028c09ac6410233242433540a380ca29dc23480d280cb019458081b7178211940c280d280cb028c5db806508b22f02051c0651782511423280d280ff003c25f406583461bec50d883903da2e0409a81af0e4e1c4c37d8a1b07e2483c5d84041855a08043454037810e021437d801d10ee03ec0bd402f898e0ffc0db817b01da05fc37d801d006e021c01788b5014601044a6832a808305ec0bf80ed07fe00dc37d802f003a021c45a80a309da01941b784c7036e1bbc362893516e608ec3558836806f131c1ff88b7042a03b4276817f24360dbc31d83f106e612840778d0d111e0e6c451847502d227642ec858f027900be37d801d010e18ec49188b4805700540438909002a23d4042802f003a45144e3866d105621e414a802103c203b447f90c9064200dc8108299095a00aa01bc037065500be8dd820c8057021c00e89c7017a4514142889f010a266c0748373138e0dbc14e801d080a0d840438185008221dc015817b023200ba020c26100fe06fc195402f874a451490b88f5003a193c03a8ef124121bcc0cb828906561a343e586a90cea157c2be819b04160d94020802e83370b040cd82730952406c3cb419b96ae2d645b08b551286514a0c2c00f0ccd04b613d812d066a0a520c0c25f251505e602282592681059e0498271104d054606981d10945050e0a191011fbd050e0a183732169050e8448543048e49bc33680d281e705442c6405581e6015456240f380aa301c07982c1036e059a079c0f30df628ac0a181a3030207b41f88c0101ba03dc3878723035e04d45ed416788b2303a0a1c3f901e7303c02a8459180d01560798a8b0286003c02a822506c63d120a1c05501e62a2c0ac836f02f101560798a8b288a03cc5458167181e2f6c60a8619098e06dc45b910b11023a341b98575008a015420a8143056e0474372416782ce119460a416781e6511454540f382ce305407992aa82cf242444f40f382ce0fc41fc944918022fd46068379033618fc66081a903561994079921716ca43341b481850f7d06ae0b38329182e066c5ed861d07f251241f8863f198230345fa8c0106f20d9c1b980f316ca061474341a99b9a0d9c6b7419b88d230520c2c07b080228aa0b3cbdb02ce0bec5b2416782ce058a0c0c19901662fd20b9c173030207e20a4c149043e0b1412d412b902a04aa0c1c8c10cd502c617f80d280b706ac1608b6303de1bec507805b092e1be40cd938901ee074c06d81a916a61b6c14c8b6480b71bec50781ab08de0b045b181ef11ce23ac5b486d5249e1f8c3f287e90f721c8c405871316aa060c0da8b5b0d12187409a91370d7621ec99e81d3030a02c407c805b07d62d7202dc3db07ba0e1402d9224836b1b543ff925c83570b045b0818916c606ac5b286db03361fba0d5c3fb094d066e09a8b548273008431641378cbe034a007c323001d037e05f819f01260aec06f400f8382089c4618137027206d40f480e5107e003c8d581bd0177066c110826d04e23b1a007c137118604e40da81e901ca0ca40d58287249206f40e0883f0df6007407382272356003c149828b0d9218fc05d85591dc6405c83890811f6a3fcc83b90310ac6023c28180390bf6214a149c62710be420a145c137118604e40da81e901ca1bec883829c801f04dc4618139036a07a407281ab050e1bec14e8307220e1bec09b8139118606d40f480e5053a06ac1438307288a070411391ab036e007436286c9001e22bc5dc855708361b2a143d24b239106ae0da860d035626fa113c1370272230c0da81e901ca1a72092c22705d500ee1d5803a81ff03fc09242858c7a1b7211bc287046d0a0e081912c8403100c100427d909e1222139c8890f7509ae11e852e84bf055c172425d82062132075c8f105c203aa12dc2bb058e3c5212cc62b0b19094e0058253048e090478842539e4608e4797421f8f0e015415c8148833f067c05f821f1d6d065e37d801d032e021c331832083f31bb45184181830205ca0f8c199145a02e45064181833202e4510412b91062fda069c0d3178607e45b380d3178606045b88299178e094c5e58297143a02dc12c8b03036e29e40f8812a84b3094c0698bc303022dc414c8297143a2f1c5b380b7179607b4095c6110255094e0698bc31146034c5e183f9175606045b88299178e0a5c50e832916ce162c5818bbf025616c406e869b0d6219fa0c0c0d3178606042008a1c8303034c5e1874f07fe2f1a095c3f11765034e5b3818101a62f2c5818253178e100c50e80278256493c0e980270fc9094e0698bcb03022c0c0a28b6681a7034c5b3423fa37e49ea069c0d3178e060458186fb0a61088e9b0910d1009080e0cb913c81a7100c50e820317562d9c0c08b0311ba1d943c5829916e2036c0698325173d080e2018a1d03022c0c5b380b307de2ecc93d870d01ba0c945cf8203047d06060c08bab16ce0c8c1948b9f179619cc10786fb1439083e0fa918e83032d9c1118bc70806287414c832316e22e7c1298181015e3c041f78bb28303088c5e3832906462e7c044829916e22d9c129820f080628740fa8bcb030219cc0e291ab0c4e42548a484dd04e23f62107cbcb0932) (ReplayFast.packedGroup 6 0x5ec043811b0c760fac07281e90c0e080c0ea89e9056505fe2f485a503b605fc0c28329052207c40b98333011107c62f481db085607c478484dd1dc60b1c10c8e9c86670dac3f541f1830a17a40ed817f0856057c35b865f0cb642c20c2c5e903b61a0c0bfc9090cd9057e0f8800117ee02cc0af4003830a003c001817e865f22747c743278bd21734836901309523eb43cd8edc86430dbc1ea431b9f1a09bc75343138b0e234489785468623085445b8251002a0dcc278401d803a169a031c6fb00c50a4e37d8292825b1bec096430f8df64c420cdc6fb0335060e00e818284070074101430d803a1a6209cc01d027100ae37d802a818b007406241f18df607c2184c6fb0c6107e637d81f882e71bec0b941ad8df606b205ec6fb01790c1637d84ce839f1bec0e742a3803a0a8a17bc01d0d0107f637d81fc815b007405640e7803a039a17ac6fb0b0509fe37d827e85d71bec18442e98df611220b2c6fb02c90b9637d92a485c71bec4e142e1803a22fa16ec01d13350b6600e88fc81971bec06542d38df6240207dc01d01f50b4600e88cc859b1bec97c42c5803a230215fc01d11710abe00e88b485531bec917429b8df627f214ac6fb145d099637d8a3e84c71bec51c425f8df627c211dc6fb141d089e37d8a10844b1bec50941ff8df628820f3c6fb145105b637d89ee82cf1bec4fa41638df628020afc6fb1489055637d8a3282a31bec51d41378df62862090c6fb13d9041637d8a2681db1bec51840e38df6281a06dc6fb13f5034637d89f6818f1bec4ff409f8df6287a04cc6fb13d5024e37d8a40811b1bec202407f8df628da03bc6fb13f1007637d801c809b247c1128226808304740228169252d00fe16880610451008e01192170532008c48483ff007e17a4201832500d21a84026815f13ba005412f89db04c60afc5f18cd3008101362f48023121201dc2fe8329053211e43508069064a1aac01f804d113e00541b783f3011a0fec44f807e811b04fc4c582a502c62a04068407f802a100c00e8121010a021c47d8583083626b437c8e9d08660552026c3f300ee008c23985e9007e0ca414c83250d5619ec132804d02b2005420182a902f501de01186a102d9008e2f5802280e7024c0b384ea80470ca414c8023002a011420181048083261c43581371079008e011866d0bd20c9400a82af065222dc01f8403003a486c0bd80410292022404388b500e646141b783b702e61fac152830680e700fc201801d116a178c1f983fb1085008e3968325080600541ff88b7138601cc0a4802280e7178c41a40238cda008a026c071130e058a023c283002900fe1fd840300e500c619180030806007403b829522020ca414c804d074a003c1ff85e906de0dcc90d8151251621c47df841a800701dc0428003009a0e9400785e90c9e156c1f9820d008e0dbc018803f03b23b7c11d807f043e4f8c1d780c710ad000e0268077001e100c00e85e9011a0c8c04282950ab60fcc10680ed11fe486c023866d228a0dbc018868b0042076414c83a5001e026400192dd075e0a942858b5481330e944d6880116fa0ebc152408d864601dc201808d0532060487c84e107e615ea046c299065201341d2807707fe17a42018075011a02640ab9189050e048c1f993848133034c20189c908921b6486a8306809b01dc2f4809f01b6038c026829906520c8c0c083fb011a2732026c077010a100c04f800f07fe17a42ad83f30646441c106817b0cda18bc1fd8031009a0a640468ba1142a2eb45b68ba7172a0a6c0fa91eb0b6e02643f140e38646010206dc077019f003c90d409f87f6217403b800f00160ffc201801d01b6010c067809f052a038c21982c481c72fcc5f7845f00622fda06dc2992202217403b800f0bd2036c12688d681b70ffc2018075179a2fcc51180db0806288c0fa80f90e261fa419491eb17f101de1fd840313b645c403b85e907e60dbc0718edf03fe0e74689847513b1038e1ff81bb06e60ffc44f852a80ef17ac19483fb07fe17a42e682990646079c0718d6f00ee02320f3c07103ce2b8214ac00f010a0a52162c5e920da26641099404857f261c9234063861a018c48c42af85321a1a155c31500350aa60228582854b0d94219814a836703340d9813a825b00742468c272549042602280d3268204244e3820d02ea00ac144812c8543003c0bc429f816a483a14ec47b09550a5e08d80ea852b03b429942939476255402a428b84120c6a142c3a50491072e0e5850e81a3349c0b140498092034200fc605003d09862c5854884b72d8c2c48bc483c7428c1d0827103c50176459805d1175044e08982aa837b06f49aa42598fe22ab2127c1cb1e3210d47e4423b9d763fdc1d68fee845b08b4274856f074a0d7437d81ff0bd220742d289b106521be477141ff821208b41d281ff074a08b4274856f07e60f4a113c86d1f71089616182b71e91088637d801d01d20cd438341ab827e06aa10fc41d1d51006600c8011268105c63eb8171130d04be9e7812f02622ca2105c013049e0bec17a8c20840316c488485dc832306442aa811d124d074e1bb861a83a301440f540298052205c93941bf827e35ac00541bd801e0b320dac8cf001e08920d5c44b01161e1a0adc68d02b506a655382f5184904161f985828207040c082419b83c203b442c402581ba)) (q (ReplayFast.packedGroup 6 0xdc00a836f00b20b042f5898906ee00e40118299014a01243cb81d9039e2fb45fc88d51799012614c803d21f2019c0b080490a7e02a410692470de6486a01bc01506de01d41ff85eb00ae262401e83770582008c14c8037014a017402d820521f2275429f81b080b700e402d81d91ade181c68b405d84762d7402f8b5280b700e43cb81d902e60bbc5f0405980722d6c02d822c80af00c400a404984620b6c117403f8bd6248201ec015045617a401c88b70bd620f40f58299006202941b483f306de236c32f803d00ce083406180d302be03bc1238eb0807b17342f48039107a1494403865f0a9a1fec32a8769054a01744358061007e43943b0822904fe034c21d82cf0cda48246508ed2807709340084039802a00c40d24011802a0dcc42e88b7002a004402b906500723b7400c906d02863eb4616906b034e0da40059063007a00ec7f784a900c24e7c135873d04f61d4431d85cd00620a143e4403b834e1dbc1ca90130076486c945403b801609ec1be81c320dd00e602b801110ba005445b801920da050c7d68c2d007241d401d839520260124033863b0062008c0618319065500ee02b801510ba22dc00c907520da41942b081431f5a30b47f784a9113600ec11d816b0e7207b42e686550eda18ec981827b24823c0a02bc01110ba005445b83c100ae404c02c80a5011e18ec19380672516030c16f831e811f01641e08edd02860e94116808f033208ec31d84a907fe008c033829d0185023e018863a80b30064836856307823b740478fad0072050c616906b03ee09ec12b85290eaa1ce486f84a9051a01241b49063066e149439a85ed00b20b041918d1e80b30f0411683691dba02d48318331020a10f44e790668093158c047827b04ae14a440187530e12030408781a30d1a0cac18c83170092040202bd3210023217400a88b7003241b47d6902f00b20f0476e8057008a002c15e87fd0e7219540938fad07823b7400c906d205e015c022800b057a1ff439e87510e7e1ce4294810d002200e41bb8143185a41ac0fb808f0ac6377413d809101f23fbc29380ab021503e613d821d284e07745ae409187823b7400c906d1bba09ec7d68c2d095206b487c83a5045a137c6b3872f0a21015e1e08edd205e006483681431f5a30b483580910e721cfc294814100ae12a40788df9202634540c04057832202ac32a852907823b7401c81f700ae002c08680f92026023c2b18ddd04f6042a07cc0f104ce03e47f740ab8ece0cec2fd81130cde0c2c8ac901280af1d9c1e08edd00ae09ec133901301560cec67540ab8082419a02bc0391036404c078915901563fbc18587c30226015c07d906682830f0476e80910e7219548358191205e00648368fad057a002c0209067067617ec3378127a02603c41338fef095203e613d924102fd0246817801920da3eb486f87fd09520af40338df900160604479828d05b9016642e902f002a22dc0a18fad185a41940488edd0282404c02c8127007a03e202cc85d1dba1ce402c87b120d1049e10882bd01f3069c005405990ba41ac00a88b7003241b40a1803100aa173c2e881910ac20ce47d68c2d03ee36842948737227e17e42fa82a700b21c3407a81fe8123217400a88b7003241b48328561067240bc0a18fad185a41ac0fb8da1007241d4048819d2026071c39c873f0e7a1db438487512606049c060930f0f92165c06e867103da03e42e885cf1e061c3402c85250bea1cda0e3cfad21be0e54254419d90ba22dc7d6902f002a00648368143185a41ac0ce90df0ffa12a415e806700164dcc02081810322419c13d85fb0fd9067639c873d0a521d440d6410ba0ce41a41b4847520c60cdc29286e90e6e01842f88fef20de4a2c0859434832314940bfc36920c5050e0a1878103a1050e46b81c70283010c6c083cb20d104e6164800a824f0eac43a411b803a19b2073c23f1aed01e6970801d802a049c48480230c42187c355889f0cd64514194811b003a04fc1b78408803b021c355861f0c4219ac03c914502720064162832901ce0c841c5839122fa00740a0802b05e9039e35584c70c4219ac03c82c50c8245ac1b4808d0286039c1cb801c828702140a982210c7505060a9817a82370b144a5943502360e4c263808c8273006431082c50652010c88c830912cd049e48489c6823f077c0f0817b028244f208dc63f1cc60b1207fc157050d00fe120803e81fb07b414f40c98daa4352062c0c90189039617c8102814f003c16c40a5814a03fa04ac1431d1d01c600c82e680a3046c258404985be03f201ac6c7006900de0f781ed03cd00b614780ea8033242434e801500a205fc1dc85e908562174093803702f200642709183032100662f4885d085600dc0228369003200b43a1884702f204e443c86c9248900de0938926805b08542f4817f079a029c21581270cda0064024827d05ee06740ef81e125aa065401b8599005a491c4be8071012901262f4842b10ba049c49385e90856217409393350aa9006600c804905620ab42f4832513d100ce8b5913d0065012608f811b02f60b8c00a401981ca05fc00a801903aa012427384d90c060b841e48349008a249a024c0e5002a0b8c1598325009224246b792568093039400a81d50a824a8c0bc804913650756072801505c6061643380ea81cb05fc2f490bf02ae) (ReplayFast.packedGroup 6 0x6dc23480a88083008c2638105004600fc02080b500b1010601188ed00a200dc020862701120ccc1b9845b22160292036c3f9002501661fc8058807f008c02880890156089c2a5802303fe00fc12f8275062100fe01181b701c600dc13280ab03fe16241fc801902e64bdc076802f1dce04a432f8300804701b40448091004600fca22845917ad00fe0118ce0801b0ce401f8387001a0954208873280e307dc0fd8276807f103c20691a08047024401f8023028a01c45c1826480e301f4038808d00fe03b2046c32500e20a54011803f0446024203fc0910032029c312407d80fa0c9404880230db600fc5c1829500fe0b543f287230dd64d841f581f880fb008c01f809100fa16c45c18227269a150c2a5811b011101f65c1815480e302440118b83007d010609f8070804700fc0d18023015602440f7801500ea009c07a808d0e1e0c9439191d3020100fe048803f020a0ca404680ab06460404339820f015e016201fc07d007e038c1948264807f01f40678329170a01f4067832901221b6c01f83eb187602dc02090d715590106194807d007e0fac61d80410122000c044854b04c1033e0488019015e05cc97b80010b163b9c57b828104961caa057c3eb007d01f60488aab008202442c480e306460a543399148808302440f981f504be02ac07183290646099414a8589044e0d0c41888130a8e000c044403f807e02ac0aa80e30b620ca41918265052a19cc305403f812207d401f8041020a2c9436d85b101ba2124000807d092e1934597407d812204142d881f50db603744248001003201f40538b2f065616240e985d6814f0074099407d811201b6232809080830244194804100fa010403680af0072037404886db032a0ca400c8499014e071406783770c3608042a1858901222ab412c846b113e0222067c489036a0f52036c041065202440fa920d24f621fc30893c90e1a1c542a187b9102e315c1bb9395170a45144ef8088808306541918329012207d408080f9011a19cc8c7805909321b5406e867303ea13140889149015e09bc053818f015201ec032403f812207d40678041065201b408080f9007e0234339818d01ba1b548f58efb0fc60444137926480db0244036807d9556310a036c5b100fa205c0368d7d18a501f63be809080db03742d880910db607d43c588171afa49cc2ed896d12e230bc2c28581065a063433b8b2d21da01b413785f50a46039c04084d30ca210fc16b8638808302440fa80cf00320cac0828b25164e2c8436d85b1031a19dc1968af700fa205c03685db13be18bc2a1808905da010203ec0dd03ea1c5403e92112226051c0be8a58819f0c8c1928105164e25945974091819a04740488b7f0d1e09d40678aa6812304745ec8091023231642c486d3019a098c594817f03da10e48f98611189a306c61e92d501d22dfc0f4868f04ea055c553411d97b2024408c8c59019a098c08f8c29064605fc5bf88ef0239047e08c8b7f06160cac0668003026a06a208ec0f50b121c3c38a8759102e09e41238d3c82332f641318329165205fc0f68861022f061c00a807523690336008801480e3050c0ad808c80a322dc02840538d8a0462028c051026a0fe426388ed003200dc00a802f10ba0dcc00882e3228a271c10588f10b2a21c4089804d014605cc53484411d41014626381c1026a00dc0288015007a0cac0bc802b063a065a01bc325098e047c08e849d092600541b480371e8a0dcc08d80cd22020dbc35583f100a60ca432e839d00e20592029c4c7093a3c6c263849d023a045c24986a50d5646ac02981e3266a45d43ed811f02b21b34039843106c9047e470811c80a7131c08e91a3023a0dbc19480530cba0afa08ec909098e1aac010801480830074357403b8c4e1824859402186de0084880824e80430044010836f0cbe072a010c011020e19b4044401180ea00441a2803b086200843729083023a05a4182402180ea00ec0228011084a0d148808019037a010483d85c51f6605e40b4811f0de605340108ee0829b053474686ab1ffa37840358ff1121208f483c41b18cbe00920d6cddd0dea448a0d2cf7b11560cba0cec9870586052a053c00f0389008601080a705d506460b18589021505fe37e826282d7003c0bd416187d62eba041c32901a60194179808305d22be45c18b568047008c1494151804606fa032c02300c904ae011812a80ab008c02a4143804635aa0a0c023110504f60118898824f008c29e4113804604f2087c023097904360118c128217008c14d410580462caa080c023185503ee0118ac081f3008c61f40ef80462b52061c02315dd03060118ae88157008c0a840a980462aa2052c023188d02460118c54811f008c531408d80463172031c02318dd01860118b3280bf008c573405d8046319202dc023169d01660118c3680af008c57840498046322a01fc023189d00f6011863a80730234011c3fb004500de99a946d22e900c608382451fbd008e00a8049007a00fc10b80490532008c1f98031242a0e54031815900ad00c6043829907e600c401b8039055e0bd40bd403f807a012403a836907fe06e40dd8f45008200ea01ec049007e0a641b9866b007a2284011805786e600c41ff84af08361f7a024c02306de00c41ff8037007217a4134403787e600da01ec53f21f100de01e805707fe))) (q (q (ReplayFast.packedGroup 6 0x8da027c009116e017c01b8569004622dc016839500ce052c15c89868013008c0048395003200b445b8987029605bc15c82c700e6013c484883d0cbe019c301806903864a8c00680590a3a08d46b78aeb15562bca033c19d06360132027c4d509be14dc29d853f03060452004c009008a0052004c39500120064016801300ae01ac1a58067009d01ae0168395003246ac4c38023037a037a033d2191d1a06f497580ac80af014c3198135009f08d48b5806b00de0c3407940098aba004c01c8009007900ce13682b705863cca016c04f005a24248618055007a0054106828f00861dbc41582a9243600cc44784d50c45013e0168809029e013c1548015002e015a016c213007a0154146802d00bf0524011402d824600b2009c8b700260ee407883bb076e02ea009c05f0026019c45292f680cf004c90b805f003203c474680ba80bf242400a80670419012e01182750161004e45b801301e2012c003c019007a0a3c146800700bd01b600c815f0256034c1238eb480bf261c01180eb01bd012e0788019130e01cc0a582c70045004e05082cd21b645a4025802301d60522002c0050025015602a85d480af04ec00a4055801e1b0c85d403b8076064c04e9119002900ee00a803b064a0c8c141830f013607a43798627004644040a48021021e072201dc323002a011c0818027805600f2006c00d00aa00ec0478059016607b4002801307da03bc06e80f70e1e1c8c0a181ae801b003402b80550076023c02c8027018100ee00f800d00ae008c01d8673064603ea01dc00d00ae030436a805903ea48fc4b9401f800a01b2006c005002600dc060800d08ca030a006c059006e03040fa8019003a029c02f8329064a023c07d8023027e05440a1922b05761e1a002c005003e015c194808f000a015402c800d0182007c02b81f5016e0c9408b80fa803f0164002800d0182015447780c8801b001402a803700ae014406186d1001a023c30a814310f9003600280510186015401b80570b22016405b803b00be19c430a869310661edc1f8935f01dd0016002807700b200340cc83a525ee007c00c812f027e3a82014c6d311ba205c4198690803f0014014801f001a01640288a6500e2237441986092149007e00f8a88805300a403bc0050b0e162c5448037151d00a602c800d03320e9497b80050052006403d8a7480530e9401b8d9d00b200340cc92f712123c2c32f8ee6801b01dc006858b00b202dc0148079006e29ec2a388190eba50fc0114079800a1dec014c077001a162c0028029007629d42a3880f10160c8c7008abe80770e943468d9d0c9e1254346803a805301dc006858b00f201f433880290c2a1a4c41888130a8e29c203ec07900ee1b5c006858b15a201fc9394079800a01e41f88ae480f301dc00283f1062629d203bc00d000a01dc03e807880531b4c2c5802880f3034c369858b00b202dc03c407d800a003403b86d30b16016405b805114ea01e6011820904f21d6c418939880ef01c4028877a80e32bcc01b8aea801b0014544800d003f0144546400d800a2a2401b8a8f0c9e299c2a5802317c60792002c059000a02dc0fa8077151e39c435d93d8800b00f426183a50072007c2c5800506b600241bb8059235a1f943d983b0800b007c002800d00ee2b8a006caab00b1001602c80050f9a1f8c8d6400580b2007c2c5920d03ea1b6c8d6826121aa044434287e503ae035c06c80050d7e16bc2d687590f6601c41d983b109f600341bb81a10889007e02c81f5111a01dc547858723d6224c3f387e514fa1f3c3d983b307620ddc03c83d700120d3c1ad8a8724b6007c73881d701ae036428286bf0b5e16b4222872b000a003203cc05903ea01dc54791eb0fd2204c2c386db24e62a1203bc32900b2066403b858b058220143f2872305824ec40d74077874a130c02c81990072211403b82c114fa20143f287b307620ddc004835b11c901de02c8b83074a130c01c8059108a295c44283d703ea1b6c8d6826121aa1a1408887e70fca1afc2d785ad03ae035c06c80050f9e1ecc1d983b109f60ddc0068009069e0d6c2228a5e80b305b4085807d01b61b6c02c809900f201dc16a87e50e4607f40c49137004501f601b81630322042c369807900ee4704418881300a2031c2a3812080f3042c0b68079006e058c0c8807d07da059c2d88051018e35f403fc80f10164e5a03ec079006e016404c801325ee05b40c88d9d0172042c02880c7024201ee484854b1e1501e603d81630cfa036c00c816d00b2026408582d3027e1194063807900264bdc960407b82da016404c80db028a042a02cc07b0652058c02c80db0046042c0b6803d0c3a035422c85b101a205740b3407b80b2036c23280c680b3014401b86270046058c063861702160fe46ce80130b0e42cc24a80770dc20fc40b3404185fa019201fc051006e189c0d5402380460144044803f006e010402c83f907e201ec5978c3b188603f438a881713be2e1203dc04100f6161c01180510c1200dc00c83f900b2189c0b992f71e1d01ee01183f107f20164020803f000230c406e85b1246e2f4a02cc023036e01040288089006e0fe400c83f1027a0164556861500262a84370803b092a2a9202cc023006e0fe409e83f1003201040288627011200fc051807b0a8a025430a8c428083008c02880890082) (ReplayFast.packedGroup 5 0x24240148021010a042401e4029921219b408d80530042000c01e832b0386065a010c00b003f008c01080cd048e0adc161801f020e24240e18f46803f007c010836f004603341238239056e021c01481bd056e24247f540298032219c1ca8373052e060480790411dae417413d81ac804305e4011802105860332010c02305c6081c0668247056e242412981851e8d007e12e8043003e09240d98d81036e486c01e809709c600e200fc043018a0c249f7801f06e6069c065819b0dde0064103801704e6013c13689ba803f010c0018309004d002e010837b004200b4032800b04b600a457f802b0da6007c48480231ade18740988b8d056a0c8c5cd897705961dcc34a402d88ce007a015c00b003e008c00a83730022012c1788d6f172500a600580290042027c00e8b6880530084014813700ca051411d40298042007c00e846716c50086028800b003e00fc02588a508960fe46ce81132111002e194800b1212046a005c08b027e007c025800a803f007c53a805900ca00845338329155629ea010c059003e294c533801d802a02cc0029101003a00ac01681a3043500760168075016603d438a8817004200740f681a304364404002801907d604340e68ebf1d6a08f4014402da20201d40598005003207b4023803b06d20dcc02a882f0b1218443cb802d1d7d0156010801d178a02cc01d8373220200143cb403b808e008403a801d016607b40d1803b00864464065809b00aa31c464d832d030e0374040814703d1015605980f50e2a205c00281a31afa00f42d580bc808f01d405980f50e1e1c8c010800503da011c01d91d300c5011e880802b86e600aa014c029178900ae3cb8064804301d400e80b303da03d438987e9024e00740d18021007a021c01586630655008648480750166440400281a305061e5c3958064803b007405981a3002a0c94010802322020154022819f05564924018852c803b485c0028909002a004405980470f2e1aac00e893b01a5011e0d18047002a008c0d182e505d61a84355801d00860b440d3921b002204b4659828b010500c601180052312055c07f812500d205dc17591010061013e19781a5048e08e47f1402186e60082018c01900e6052c16389868053162409b80b3005218440b08ba6805b090c77b401380323d2478a82711d29001e0188fb902724222002c015072a001430788b7005a0dcc0038020801300dc0288626800b013c1ca8019116e002401b802d002601cc4c38909107a0fe48d3865f000a0114150805700d9001645b8009005a17bc0b8910b0009013e45b802d009e017c00c80730c064a8c01e828f051a190c650405f862a)) (q (ReplayFast.packedGroup 4 0xd4032400d801e00ac00e8023001a00540328011010a0bbc00f80030076017200fc909003d00360078023001a005400582fb0021007e02d8d6f00c1003e346802b003200142c48029002a4404042801f001e0084012400f8032008c007816b064600ec0268153055900960158015010e004403a801d000a0cac01e80270072034c5a68b4904820092014c02b0b1200640028015001644044848272804300640108909005100ae016825100a200dc1fc801500222f8c18381b7005e055c015403585fa0042016c035005a008c00a8011060e00fc1928303137500fe60c82fd16d100d601680231212005408d8d6f00222da41778be8805b00b4346801500222f8c18380852436055c01d802b805600d401f832a805b1a3402188f50006014c1958015004e00fc0168648808724240118d6f002a2a0400840298cbe00a201ec66300790026004821e807f065c01e403b854600f201cc707007900ce070803c805b0a2401e402980123f6a010c0091f71007e0048f88802f002475a401380a22292004c015004601d4066801f0052004c0228021010a05d401e802b017e002400b802301a60bcc032822123122e2417481b1171900ae02281bc802700a401180cd05860adc00c8207020e008490d81c302f60c1c026801301ca00ca014c01f0c9e) (q (ReplayFast.packedGroup 3 0x3c02480410011003e015800d00a200dc1fc80010282001c011858b002a00d45d6400d80560074003800500460034327801500220bcc17e800b010a003c194832515f208cc90d400f8016062c01d8b04801b00ac00e8007000a008c00680150022021400180d305de003c1948325166a00c400d9188801f2d4401d8c668007005404389090006009c08d803d06550036015801d000e008c00a800b00220bbc17d800d15e60ca4532400d800e24246b7811b1575001e01580230d1a003402883f90002162400f8140800300ac12883f9098e22dc00c8023002e02cc05b800100260704003400d8046003c006801f802a) (ReplayFast.packedGroup 2 0x3019a00ac000800500460bfc17982fd00b2089400a921b2312181c04380850011000e066802b000200140118007000600540698087010a0bbc049921b2312181c004c0330f19001e000802300b20bec0054001805600640118007001a00dc02888b707f20004128885d0282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30929 : (runProg 6 (evenMask 217) (s30929,get4 s30929 0) p30929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h46 h84 h86 h88 h90 h94 h96 h100 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,Z7361,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4750,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5394 u86 86),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2946 113),(R Z6660 u46 46),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z165 u36 36),Z4046,(R (R Z7683 u46 46) u92 92),(R Z165 u36 36)⟩,⟨(R Z1151 u24 24),(R Z4939 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2339,Z5807,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z6828 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4224 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1414,(R Z5070 u84 84),Z1414,Z1414⟩,⟨(R u49 Z2547 49),(R Z6088 u46 46),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z7025,Z3357,Z3357⟩⟩,⟨⟨Z618,Z4454,Z618,Z618⟩,⟨Z1893,(R (R Z5232 u84 84) u90 90),Z1893,Z1893⟩,⟨Z2757,Z6328,Z2757,Z2757⟩,⟨Z3585,Z7178,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,Z7451,(R u65 Z28 65)⟩,⟨Z926,(R (R Z4785 u86 86) u90 90),Z926,Z926⟩,⟨(R Z2134 u106 106),(R Z5512 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3002,Z6711,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z227 65),Z4098,Z7767,(R u65 Z227 65)⟩,⟨Z1236,(R Z4971 u90 90),Z1236,Z1236⟩,⟨Z2390,Z5858,Z2390,Z2390⟩,⟨(R u94 Z3210 94),Z6899,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4266 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1499 u95 95),(R Z5103 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2594,Z6131,Z2594,Z2594⟩,⟨Z3451,(R Z7049 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z669,Z4592,Z669,Z669⟩,⟨Z1922,(R Z5277 u84 84),Z1922,Z1922⟩,⟨(R Z2801 u86 86),(R Z6453 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3647,Z7219,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,Z7594,(R u1 Z45 1)⟩,⟨Z979,Z4836,Z979,Z979⟩,⟨(R u44 Z2198 44),(R Z5564 u90 90),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3051 127),Z6748,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z272,Z4138,Z272,Z272⟩,⟨Z1298,Z4999,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5980,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6934 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4312 u86 86),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6176,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z7099,Z3496,Z3496⟩⟩,⟨⟨(R u94 Z716 94),Z4678,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1960,(R Z5307 u84 84),Z1960,Z1960⟩,⟨(R u127 Z2846 127),Z6540,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3686,Z7251,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,Z7632,(R u1 Z104 1)⟩,⟨Z1065,Z4917,Z1065,Z1065⟩,⟨(R u44 Z2249 44),Z5623,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3093,(R Z6775 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z340 79),Z4184,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,Z5045,Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z6028,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z6976 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z556 79),(R Z4406 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1817,(R (R Z5203 u84 84) u86 86),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6244,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3538,(R Z7133 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z748 79),Z4722,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2006 104),(R Z5343 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2891 104),(R Z6588 u46 46),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3756,(R Z7295 u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3817,Z7395,(R u1 Z7 1)⟩,⟨Z875,Z4759,Z875,Z875⟩,⟨(R u42 Z2084 42),(R Z5406 u86 86),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2955 113),Z6668,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4054 u84 84),(R Z7687 u92 92),(R u100 Z185 100)⟩,⟨(R u88 Z1158 88),(R Z4948 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2343,Z5814,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6870 u46 46),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4238 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1420 u32 32),(R (R Z5074 u86 86) u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u49 Z2551 49),Z6100,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,(R Z7033 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z622 15),Z4462,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1899,(R Z5239 u84 84),Z1899,Z1899⟩,⟨Z2768,Z6344,Z2768,Z2768⟩,⟨Z3593,Z7186,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7486,(R u65 Z32 65)⟩,⟨Z941,(R Z4795 u86 86),Z941,Z941⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5528 u90 90),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6715,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4110,Z7817,(R u65 Z238 65)⟩,⟨Z1259,(R Z4976 u90 90),Z1259,Z1259⟩,⟨(R Z2397 u106 106),Z5869,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3221 94),(R Z6905 u92 92),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z459,(R Z4282 u86 86),Z459,Z459⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5111 u90 90),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2607 49),Z6139,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,(R Z7056 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R Z693 u46 46),Z4608,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1931,(R Z5282 u84 84),Z1931,Z1931⟩,⟨(R Z2805 u86 86),(R Z6460 u92 92),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3663,Z7225,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R Z7601 u46 46),(R u65 Z65 65)⟩,⟨Z986,Z4878,Z986,Z986⟩,⟨Z2230,(R Z5575 u90 90),Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6754,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z291,Z4154,Z291,Z291⟩,⟨Z1308,Z5026,Z1308,Z1308⟩,⟨(R u49 Z2509 49),Z5992,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6943,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4346,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1751 100),Z5170,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2660,Z6196,Z2660,Z2660⟩,⟨Z3508,Z7105,Z3508,Z3508⟩⟩,⟨⟨(R u15 Z727 15),Z4688,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1964 104),(R Z5311 u84 84),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u127 Z2852 127),(R Z6556 u46 46),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,Z7256,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R (R Z7648 u46 46) u92 92),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R (R Z4923 u84 84) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5678,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z6791,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4190 u84 84) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5051,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2535 113),Z6036,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R Z6981 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z567,(R Z4414 u90 90),Z567,Z567⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5207 u84 84) u86 86),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2719 49),Z6263,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,Z7144,Z3555,Z3555⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4732,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2029,(R Z5351 u86 86),Z2029,Z2029⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6599,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3761,Z7322,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,Z7422,(R u65 Z20 65)⟩,⟨Z889,(R (R Z4770 u84 84) u90 90),Z889,Z889⟩,⟨(R u42 Z2093 42),(R Z5413 u86 86),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨Z2972,(R Z6692 u46 46),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z201 1),(R Z4060 u86 86),Z7747,(R u1 Z201 1)⟩,⟨Z1167,(R Z4952 u90 90),Z1167,Z1167⟩,⟨Z2376,Z5824,Z2376,Z2376⟩,⟨Z3188,Z6884,Z3188,Z3188⟩⟩,⟨⟨(R u1 Z424 1),(R Z4248 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1470 u30 30),(R Z5080 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2571 113),Z6111,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3394,Z7037,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z646 79),Z4484,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1907,(R Z5245 u84 84),Z1907,Z1907⟩,⟨Z2773,Z6409,Z2773,Z2773⟩,⟨Z3632,Z7192,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R (R Z7574 u46 46) u92 92),(R u1 Z37 1)⟩,⟨(R Z965 u84 84),(R Z4817 u90 90),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z5551 u90 90),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u63 Z3019 63),Z6728,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z258,Z4120,(R Z7850 u46 46),Z258⟩,⟨(R Z1285 u90 90),Z4983,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2401,Z5882,Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R Z6913 u46 46),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4296 u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5118,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6155 u46 46),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,Z7067,Z3463,Z3463⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4618,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5289 u84 84),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u63 Z2814 63),(R (R Z6479 u46 46) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7230 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u84 84),Z7611,(R u65 Z69 65)⟩,⟨Z1023,Z4899,Z1023,Z1023⟩,⟨(R Z2237 u108 108),(R Z5579 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3079 44),(R Z6760 u46 46),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z297 u86 86),Z4160,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1343,Z5031,Z1343,Z1343⟩,⟨(R u49 Z2518 49),Z6007,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z6961,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4370 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1786 u36 36),Z5192,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2671 u36 36),Z6211,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3521,(R Z7110 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z731 15),Z4700,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1968,(R (R Z5327 u86 86) u90 90),Z1968,Z1968⟩,⟨Z2870,Z6564,Z2870,Z2870⟩,⟨Z3725,Z7281,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R (R Z7656 u46 46) u92 92),(R u65 Z129 65)⟩,⟨Z1095,(R Z4929 u84 84),Z1095,Z1095⟩,⟨(R Z2318 u46 46),Z5704,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3127 63),Z6812,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z364,(R (R Z4198 u84 84) u90 90),Z364,Z364⟩,⟨Z1397,Z5055,Z1397,Z1397⟩,⟨(R u113 Z2539 113),Z6063,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3331,Z6998,Z3331,Z3331⟩⟩,⟨⟨(R u44 Z585 44),(R Z4419 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u100 Z1860 100),(R Z5220 u84 84),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2733 113),Z6283,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3566,Z7162,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z763 15),(R Z4737 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5385 u86 86),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2921 49),(R Z6615 u46 46),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3765,(R Z7337 u92 92),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R Z7431 u92 92),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4780 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2122,(R Z5417 u86 86),Z2122,Z2122⟩,⟨(R u42 Z2981 42),(R Z6700 u46 46),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u1 Z213 1),Z4070,Z7758,(R u1 Z213 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4965,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2383,Z5833,Z2383,Z2383⟩,⟨(R (R Z3201 u30 30) u46 46),Z6891,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4258 u86 86) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1480 94),(R Z5085 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2575 113),Z6120,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3403,Z7043,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z657 79),Z4504,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1917,(R Z5253 u84 84),Z1917,Z1917⟩,⟨Z2787,Z6416,Z2787,Z2787⟩,⟨Z3641,Z7201,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7588,(R u1 Z41 1)⟩,⟨Z972,(R Z4822 u90 90),Z972,Z972⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z5557 u90 90),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z3042,Z6735,Z3042,Z3042⟩⟩,⟨⟨Z267,(R Z4128 u86 86),Z267,Z267⟩,⟨Z1291,Z4989,Z1291,Z1291⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5960,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6917,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z496,(R Z4304 u86 86),Z496,Z496⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5159,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6163,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z7081,Z3488,Z3488⟩⟩,⟨⟨(R u94 Z705 94),Z4638,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 Z1953 104),(R Z5301 u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 Z2834 127),(R Z6492 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R Z7236 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3994 u90 90),(R Z7627 u46 46),(R u1 Z91 1)⟩,⟨Z1048,(R Z4907 u90 90),Z1048,Z1048⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z5583 u90 90),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3086,Z6764,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z305 15),Z4176,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,Z5035,Z1364,Z1364⟩,⟨(R u113 Z2527 113),Z6019,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z6969,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4390 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1791,(R (R Z5196 u84 84) u86 86),Z1791,Z1791⟩,⟨(R u100 Z2687 100),Z6227,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3528,(R Z7116 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z738 15),Z4714,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1990,(R (R Z5336 u86 86) u90 90),Z1990,Z1990⟩,⟨(R (R Z2883 u24 24) u40 40),Z6572,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3735,(R Z7289 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z153,Z4038,(R Z7675 u92 92),Z153⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4935 u84 84),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2328,Z5794,Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z6819 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4208 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1404,(R Z5060 u84 84),Z1404,Z1404⟩,⟨(R u49 Z2543 49),Z6071,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7010,Z3351,Z3351⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4438,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1873,(R (R Z5227 u84 84) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2744 113),(R Z6304 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3577,Z7172,Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4746,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5389 u86 86),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u49 Z2930 49),Z6624,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3774,(R Z7342 u92 92),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,Z7385,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4751 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5395 u86 86),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2947 113),Z6663,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z172,Z4048,(R (R Z7684 u46 46) u92 92),Z172⟩,⟨(R Z1153 u24 24),(R Z4943 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2340,Z5811,Z2340,Z2340⟩,⟨(R u127 Z3163 127),(R Z6844 u46 46),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4232 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1415 u32 32),(R Z5071 u84 84),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u49 Z2548 49),Z6091,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z619 15),Z4456,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1894,(R (R Z5233 u84 84) u90 90),Z1894,Z1894⟩,⟨Z2762,(R Z6336 u46 46),Z2762,Z2762⟩,⟨Z3587,Z7179,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,Z7459,(R u65 Z29 65)⟩,⟨Z938,(R Z4790 u86 86),Z938,Z938⟩,⟨Z2135,(R Z5515 u90 90),Z2135,Z2135⟩,⟨(R Z3012 u106 106),Z6712,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4100,Z7768,(R u65 Z232 65)⟩,⟨Z1239,(R Z4973 u90 90),Z1239,Z1239⟩,⟨Z2394,Z5859,Z2394,Z2394⟩,⟨(R u94 Z3212 94),Z6900,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4268 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5106 u90 90),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2596 49),Z6132,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,Z7050,Z3452,Z3452⟩⟩,⟨⟨Z671,Z4602,Z671,Z671⟩,⟨Z1923,(R Z5279 u84 84),Z1923,Z1923⟩,⟨(R Z2802 u86 86),(R Z6455 u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3649,Z7221,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3895,Z7596,(R u65 Z62 65)⟩,⟨Z980,Z4872,Z980,Z980⟩,⟨Z2209,(R Z5565 u90 90),Z2209,Z2209⟩,⟨(R u127 Z3056 127),Z6749,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z277,Z4140,Z277,Z277⟩,⟨Z1302,Z5021,Z1302,Z1302⟩,⟨Z2454,(R Z5983 u92 92),Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z6936,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4314 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5166,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6184,Z2647,Z2647⟩,⟨Z3498,Z7101,Z3498,Z3498⟩⟩,⟨⟨(R u94 Z717 94),Z4680,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 Z1961 104),(R Z5308 u84 84),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u127 Z2847 127),Z6547,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3688,(R Z7253 u46 46),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,(R Z7643 u92 92),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),Z4918,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2252 44),Z5628,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3099,Z6776,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z341 79),Z4186,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1387,Z5046,Z1387,Z1387⟩,⟨(R u113 Z2532 113),Z6031,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z6978 u46 46) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),(R Z4408 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5204 u84 84) u86 86),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2707 49),(R Z6248 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z7134,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z750 79),Z4726,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2007 104),(R Z5348 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6591,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3758,Z7304,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3823,Z7413,(R u1 Z8 1)⟩,⟨Z877,Z4760,Z877,Z877⟩,⟨(R u42 Z2087 42),(R Z5408 u86 86),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2956 113),Z6671,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4056 u84 84),Z7738,(R Z188 u84 84)⟩,⟨(R u88 Z1159 88),(R Z4949 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2344,Z5815,Z2344,Z2344⟩,⟨Z3175,Z6873,Z3175,Z3175⟩⟩,⟨⟨Z406,(R Z4240 u84 84),Z406,Z406⟩,⟨Z1447,(R Z5075 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2568 113),Z6103,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3380,Z7034,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z630 15),Z4466,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1900,(R Z5241 u84 84),Z1900,Z1900⟩,⟨Z2769,Z6347,Z2769,Z2769⟩,⟨Z3595,Z7187,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z7487,(R u65 Z34 65)⟩,⟨Z960,(R Z4796 u86 86),Z960,Z960⟩,⟨(R u42 Z2144 42),(R Z5529 u90 90),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6716,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4112,(R Z7839 u46 46),(R u65 Z239 65)⟩,⟨Z1260,(R Z4977 u90 90),Z1260,Z1260⟩,⟨Z2398,Z5870,Z2398,Z2398⟩,⟨(R u94 Z3222 94),Z6907,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z465,(R Z4284 u86 86),Z465,Z465⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5112 u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2608 49),Z6140,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,Z7058,Z3458,Z3458⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4610,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1934,(R Z5283 u84 84),Z1934,Z1934⟩,⟨Z2806,(R Z6463 u92 92),Z2806,Z2806⟩,⟨Z3665,Z7226,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,Z7604,(R u65 Z66 65)⟩,⟨Z990,Z4879,Z990,Z990⟩,⟨Z2231,(R Z5576 u90 90),Z2231,Z2231⟩,⟨(R u127 Z3063 127),Z6755,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4155,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1311 u30 30),Z5027,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2510 49),Z5995,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6944,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4350,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1754 100),Z5179,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2665,Z6199,Z2665,Z2665⟩,⟨Z3510,Z7106,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z728 15),Z4694,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1965 104),(R Z5312 u84 84),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2855,Z6559,Z2855,Z2855⟩,⟨Z3710,Z7263,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R Z7649 u92 92),(R u65 Z126 65)⟩,⟨Z1082,(R Z4924 u84 84),Z1082,Z1082⟩,⟨(R u44 Z2261 44),Z5683,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R Z6806 u92 92),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z349,(R (R Z4191 u84 84) u86 86),Z349,Z349⟩,⟨(R (R Z1392 u92 92) u95 95),Z5052,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2536 113),Z6040,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,Z6993,Z3326,Z3326⟩⟩,⟨⟨Z579,(R Z4416 u90 90),Z579,Z579⟩,⟨(R u100 Z1854 100),(R (R Z5208 u84 84) u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2727 113),Z6272,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3557,Z7150,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z759 15),Z4733,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5354 u86 86),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6600,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3762,Z7329,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7424 u92 92),(R u65 Z21 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4771 u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2095,(R Z5414 u86 86),Z2095,Z2095⟩,⟨(R u42 Z2975 42),(R Z6695 u46 46),(R u42 Z2975 42),(R u42 Z2975 42)⟩⟩,⟨⟨(R u1 Z207 1),Z4062,(R Z7755 u46 46),(R u1 Z207 1)⟩,⟨Z1174,Z4957,Z1174,Z1174⟩,⟨Z2377,Z5828,Z2377,Z2377⟩,⟨(R Z3198 u46 46),Z6886,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4250 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1471 u30 30),(R Z5082 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2572 113),Z6112,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z7038,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1911,(R Z5246 u84 84),Z1911,Z1911⟩,⟨Z2774,Z6411,Z2774,Z2774⟩,⟨Z3633,Z7193,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R Z7575 u92 92),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z4818 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5553 u90 90),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u63 Z3024 63),Z6729,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z261,(R Z4122 u84 84),(R Z7851 u46 46),Z261⟩,⟨(R Z1286 u90 90),Z4985,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5938 u46 46),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z6914,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z476,(R Z4298 u86 86),Z476,Z476⟩,⟨Z1659,Z5124,Z1659,Z1659⟩,⟨(R u113 Z2622 113),(R Z6156 u46 46),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,Z7069,Z3464,Z3464⟩⟩,⟨⟨Z702,Z4620,Z702,Z702⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5290 u84 84),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u63 Z2815 63),(R (R Z6480 u46 46) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3672,(R Z7232 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3984 u84 84),(R Z7619 u46 46),(R u65 Z70 65)⟩,⟨Z1025,(R Z4904 u84 84),Z1025,Z1025⟩,⟨(R Z2238 u108 108),(R Z5580 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3082,Z6761,Z3082,Z3082⟩⟩,⟨⟨(R Z299 u86 86),Z4168,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1350,Z5032,Z1350,Z1350⟩,⟨(R u49 Z2524 49),Z6008,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z6965,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4374 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1787 u36 36),(R (R Z5193 u84 84) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2678,Z6212,Z2678,Z2678⟩,⟨Z3524,(R Z7112 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z732 15),Z4706,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1970,(R (R Z5331 u86 86) u90 90),Z1970,Z1970⟩,⟨(R Z2880 u40 40),Z6567,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3729,Z7282,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R (R Z7663 u46 46) u92 92),(R u65 Z130 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4931 u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2319 u46 46),Z5790,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3128 63),(R Z6814 u46 46),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4200 u84 84) u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1398,Z5056,Z1398,Z1398⟩,⟨(R u113 Z2540 113),Z6064,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3333,Z6999,Z3333,Z3333⟩⟩,⟨⟨Z586,(R Z4420 u90 90),Z586,Z586⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5222 u84 84) u90 90),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2738 113),Z6288,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3570,(R Z7167 u46 46),Z3570,Z3570⟩⟩,⟨⟨(R u15 Z765 15),Z4742,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5386 u86 86),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2926 49),(R Z6616 u46 46),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3767,(R (R Z7339 u46 46) u92 92),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7432 u92 92),(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4781 u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2130 u106 106),(R Z5427 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2983,Z6703,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z221 65),Z4074,(R Z7764 u46 46),(R u65 Z221 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4966 u90 90),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2384,Z5834,Z2384,Z2384⟩,⟨(R (R Z3202 u30 30) u46 46),Z6893,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4260 u86 86) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1481 94),(R Z5086 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2576 113),(R Z6121 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3405,Z7044,Z3405,Z3405⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1918,(R Z5254 u84 84),Z1918,Z1918⟩,⟨Z2793,(R Z6436 u46 46),Z2793,Z2793⟩,⟨Z3642,(R Z7215 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z7589,(R u1 Z42 1)⟩,⟨Z973,(R Z4823 u90 90),Z973,Z973⟩,⟨Z2189,(R Z5558 u90 90),Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R Z6736 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z268,Z4130,Z268,Z268⟩,⟨Z1292,Z4990,Z1292,Z1292⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5963,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6920 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4306 u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5161,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6164,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R Z7095 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u94 Z707 94),Z4640,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 Z1954 104),(R Z5302 u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z2837 127),Z6535,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3682,(R Z7237 u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3996 u90 90),(R Z7629 u46 46),(R u1 Z92 1)⟩,⟨Z1049,Z4908,Z1049,Z1049⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z5584 u90 90),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u44 Z3087 44),(R Z6767 u92 92),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4178,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,Z5042,Z1366,Z1366⟩,⟨(R u113 Z2528 113),Z6023,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z6970,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4392 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1796 100),(R (R Z5199 u84 84) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2690 100),Z6228,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3531,(R Z7117 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z739 15),Z4716,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2001 u40 40),(R (R Z5337 u86 86) u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6579,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3738,Z7290,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z158,Z4040,(R Z7676 u92 92),Z158⟩,⟨Z1129,(R Z4936 u84 84),Z1129,Z1129⟩,⟨Z2329,Z5795,Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R (R Z6825 u46 46) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4218 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1408,(R Z5064 u84 84),Z1408,Z1408⟩,⟨(R u49 Z2544 49),Z6079,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7012 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4440,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1886,(R (R Z5229 u84 84) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2745 113),Z6311,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,Z7173,Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4747,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5391 u86 86),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u49 Z2932 49),Z6627,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3793,Z7354,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,Z7387,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4752 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2080 104),(R Z5404 u86 86),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u113 Z2952 113),Z6664,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 Z176 100),Z4049,(R Z7685 u92 92),(R u100 Z176 100)⟩,⟨(R Z1154 u24 24),(R Z4944 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2341,Z5812,Z2341,Z2341⟩,⟨(R u127 Z3164 127),Z6860,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4234 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1418,(R Z5072 u84 84),Z1418,Z1418⟩,⟨(R u49 Z2549 49),Z6095,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z7031 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z620 15),Z4458,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1896,(R (R Z5234 u84 84) u90 90),Z1896,Z1896⟩,⟨Z2766,Z6339,Z2766,Z2766⟩,⟨Z3589,(R Z7184 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R Z7484 u46 46),(R u65 Z30 65)⟩,⟨Z939,(R Z4791 u86 86),Z939,Z939⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z5517 u90 90),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R Z3013 u90 90),Z6713,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z233 65),Z4106,(R Z7813 u46 46),(R u65 Z233 65)⟩,⟨Z1241,(R Z4974 u90 90),Z1241,Z1241⟩,⟨(R Z2395 u106 106),Z5863,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u94 Z3213 94),Z6901,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4278 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5107 u90 90),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2597 49),Z6135,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,Z7051,Z3454,Z3454⟩⟩,⟨⟨Z682,Z4604,Z682,Z682⟩,⟨Z1924,(R Z5280 u84 84),Z1924,Z1924⟩,⟨(R Z2803 u86 86),(R Z6456 u92 92),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3651,(R Z7223 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3910 u86 86),Z7597,(R u65 Z63 65)⟩,⟨Z984,Z4874,Z984,Z984⟩,⟨Z2215,(R Z5573 u90 90),Z2215,Z2215⟩,⟨(R u127 Z3057 127),Z6751,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z282,Z4142,Z282,Z282⟩,⟨Z1303,Z5023,Z1303,Z1303⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5984 u92 92),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3253 127),Z6937,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4318,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1712,Z5167,Z1712,Z1712⟩,⟨Z2652,(R Z6188 u92 92),Z2652,Z2652⟩,⟨Z3500,(R Z7103 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R Z719 u80 80),Z4682,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u104 Z1962 104),(R Z5309 u84 84),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z2849 127),Z6548,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,Z7254,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R Z7644 u92 92),(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),Z4919,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5650,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R (R Z3118 u108 108) u128 128),Z6777,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),Z4188,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5047,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2533 113),Z6032,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R Z6979 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z562,(R Z4410 u90 90),Z562,Z562⟩,⟨(R u100 Z1848 100),(R (R Z5205 u84 84) u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2713 49),Z6256,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3542,Z7135,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z751 79),Z4728,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2009 104),(R Z5349 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),Z6595,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3759,Z7305,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R Z7419 u46 46),(R u1 Z18 1)⟩,⟨Z887,Z4766,Z887,Z887⟩,⟨(R u42 Z2089 42),(R Z5409 u86 86),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2958 113),Z6672,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,(R Z4057 u86 86),(R Z7744 u46 46),Z194⟩,⟨(R u88 Z1161 88),(R Z4950 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2345,Z5816,Z2345,Z2345⟩,⟨Z3177,(R Z6880 u46 46),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z414 1),(R Z4242 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,(R Z5076 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2569 113),Z6104,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,Z7035,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),Z4468,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1905,(R Z5243 u84 84),Z1905,Z1905⟩,⟨Z2771,Z6348,Z2771,Z2771⟩,⟨Z3613,Z7189,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z7488,Z35⟩,⟨Z961,(R Z4797 u86 86),Z961,Z961⟩,⟨(R u42 Z2145 42),(R Z5530 u90 90),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6719 u92 92),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z244,Z4114,Z7841,Z244⟩,⟨(R Z1282 u90 90),(R Z4978 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2399 u106 106),Z5871,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u94 Z3223 94),Z6908,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z471,(R Z4290 u86 86),Z471,Z471⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5113 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),Z6147,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,Z7062,Z3460,Z3460⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4612,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1943,(R Z5284 u84 84),Z1943,Z1943⟩,⟨(R u63 Z2808 63),(R Z6464 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3666,(R Z7228 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,Z7606,(R u65 Z67 65)⟩,⟨(R Z995 u24 24),Z4890,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2235,(R Z5577 u90 90),Z2235,Z2235⟩,⟨Z3068,Z6756,Z3068,Z3068⟩⟩,⟨⟨Z295,Z4156,Z295,Z295⟩,⟨(R Z1314 u30 30),Z5028,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u49 Z2514 49),Z5996,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z6945,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4362,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1763 u106 106),Z5188,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2668 u36 36),Z6200,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,(R Z7108 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z729 15),Z4696,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 Z1966 104),(R Z5318 u86 86),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2859,Z6560,Z2859,Z2859⟩,⟨Z3716,Z7270,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R Z7650 u92 92),(R u65 Z127 65)⟩,⟨Z1083,(R Z4925 u84 84),Z1083,Z1083⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5700,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),Z6808,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z353,(R (R Z4192 u84 84) u86 86),Z353,Z353⟩,⟨(R Z1393 u95 95),Z5053,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2537 113),(R Z6055 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z6995,Z3327,Z3327⟩⟩,⟨⟨(R u44 Z580 44),(R Z4417 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5213 u84 84),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2731 113),(R Z6279 u46 46),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,(R Z7159 u46 46),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z760 15),(R Z4734 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2058 104),(R Z5382 u86 86),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2912,Z6607,Z2912,Z2912⟩,⟨Z3763,Z7331,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z7428 u92 92),(R u65 Z22 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4775 u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2099,(R Z5415 u86 86),Z2099,Z2099⟩,⟨(R u42 Z2977 42),(R Z6696 u46 46),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4066 u90 90),Z7756,(R u1 Z211 1)⟩,⟨(R Z1181 u95 95),Z4960,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2378,Z5829,Z2378,Z2378⟩,⟨(R Z3199 u30 30),Z6888,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z429,(R Z4252 u84 84),Z429,Z429⟩,⟨(R u94 Z1478 94),(R Z5083 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2573 113),Z6117,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,Z7040,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z648 79),Z4500,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1912,(R Z5249 u84 84),Z1912,Z1912⟩,⟨Z2776,Z6412,Z2776,Z2776⟩,⟨Z3635,(R Z7198 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R Z7576 u92 92),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z4820 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z5555 u90 90),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u63 Z3025 63),Z6731,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z262,(R Z4124 u84 84),Z7852,Z262⟩,⟨Z1287,Z4987,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5955,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z6915,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4300 u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5125,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6159,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,(R Z7070 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z703 94),Z4634,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 Z1951 104),(R Z5299 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z2821 63),(R Z6488 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3675,(R (R Z7234 u46 46) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3986 u86 86),Z7620,(R u65 Z71 65)⟩,⟨Z1032,(R Z4905 u86 86),Z1032,Z1032⟩,⟨(R Z2240 u108 108),(R Z5581 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3083 44),Z6762,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z300,Z4170,Z300,Z300⟩,⟨Z1356,Z5033,Z1356,Z1356⟩,⟨(R u113 Z2525 113),(R Z6015 u46 46),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z6967 u46 46),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4386 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5194 u84 84) u86 86) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2681 100),(R Z6219 u46 46),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3525,(R (R Z7114 u46 46) u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z734 15),Z4710,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1975,(R (R Z5332 u86 86) u90 90),Z1975,Z1975⟩,⟨(R Z2881 u24 24),Z6568,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3732,(R Z7287 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,Z4034,(R Z7665 u92 92),Z141⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4933 u84 84),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2326,Z5791,Z2326,Z2326⟩,⟨(R u63 Z3137 63),Z6816,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4204 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1402,(R (R Z5057 u84 84) u86 86),Z1402,Z1402⟩,⟨Z2541,Z6067,Z2541,Z2541⟩,⟨Z3335,Z7000,Z3335,Z3335⟩⟩,⟨⟨Z593,Z4422,Z593,Z593⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5223 u84 84) u90 90),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2739 113),Z6291,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,(R Z7169 u46 46),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z767 15),Z4743,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5387 u86 86),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u49 Z2927 49),Z6619,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3771,(R Z7340 u92 92),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3855,(R Z7433 u92 92),(R u65 Z26 65)⟩,⟨Z917,(R Z4782 u84 84),Z917,Z917⟩,⟨(R Z2131 u106 106),(R Z5429 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u42 Z2984 42),Z6707,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z225 65),Z4076,(R Z7765 u46 46),(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4967 u90 90),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2388,Z5853,Z2388,Z2388⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6897 u46 46),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4262 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1482 94),(R Z5087 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2577 113),(R Z6123 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3434,Z7045,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z659 79),Z4512,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1919,(R Z5255 u84 84),Z1919,Z1919⟩,⟨Z2796,Z6444,Z2796,Z2796⟩,⟨Z3644,Z7217,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7591,(R u1 Z43 1)⟩,⟨Z974,(R Z4824 u90 90),Z974,Z974⟩,⟨(R u44 Z2191 44),(R Z5562 u90 90),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3049 127),Z6746,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z269,(R Z4134 u90 90),Z269,Z269⟩,⟨Z1296,Z4993,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5964,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z6929,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4308 u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6168,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,Z7097,Z3491,Z3491⟩⟩,⟨⟨(R u94 Z714 94),Z4646,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1955,(R Z5303 u84 84),Z1955,Z1955⟩,⟨(R u127 Z2840 127),Z6536,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3683,Z7248,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3998,Z7630,(R u1 Z101 1)⟩,⟨Z1063,Z4912,Z1063,Z1063⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z5585 u90 90),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u44 Z3090 44),Z6769,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4180,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1367,Z5043,Z1367,Z1367⟩,⟨(R u113 Z2529 113),Z6024,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z6972 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z551 79),(R Z4400 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1799 100),(R (R Z5200 u84 84) u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2695 u84 84),Z6231,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3534,Z7129,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z741 15),Z4718,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2002 u40 40),(R (R Z5338 u86 86) u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6580,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3739,Z7291,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4042,(R Z7677 u92 92),(R Z163 u36 36)⟩,⟨Z1141,(R Z4937 u86 86),Z1141,Z1141⟩,⟨Z2330,Z5803,Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z6826 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4220 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1409,(R Z5065 u84 84),Z1409,Z1409⟩,⟨(R u49 Z2545 49),Z6080,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,Z7014,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4448,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1887,(R (R Z5230 u84 84) u90 90),Z1887,Z1887⟩,⟨Z2750,Z6312,Z2750,Z2750⟩,⟨Z3579,Z7175,Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4748,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5392 u86 86),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u113 Z2940 113),Z6628,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3794,Z7356,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R Z7392 u46 46),(R u1 Z6 1)⟩,⟨Z864,(R Z4754 u90 90),Z864,Z864⟩,⟨Z2083,(R Z5405 u86 86),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6667,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4052,(R Z7686 u92 92),(R u100 Z182 100)⟩,⟨(R u88 Z1156 88),(R Z4946 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2342,Z5813,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6862,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4236 u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1419 u32 32),(R Z5073 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u49 Z2550 49),Z6099,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,(R Z7032 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),Z4460,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1897,(R Z5238 u84 84),Z1897,Z1897⟩,⟨Z2767,Z6343,Z2767,Z2767⟩,⟨Z3591,Z7185,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7485 u46 46),(R u65 Z31 65)⟩,⟨Z940,(R Z4793 u86 86),Z940,Z940⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5519 u90 90),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6714,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4108,Z7815,(R u65 Z237 65)⟩,⟨Z1242,(R Z4975 u90 90),Z1242,Z1242⟩,⟨(R Z2396 u106 106),Z5864,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3220,Z6904,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z452 65),(R Z4280 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1536 94),(R Z5110 u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2598 49),Z6136,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,Z7052,Z3455,Z3455⟩⟩,⟨⟨(R Z692 u30 30),Z4606,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1930,(R Z5281 u84 84),Z1930,Z1930⟩,⟨(R Z2804 u86 86),(R Z6459 u92 92),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3661,Z7224,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3911 u86 86),Z7599,(R u65 Z64 65)⟩,⟨Z985,Z4877,Z985,Z985⟩,⟨Z2229,(R Z5574 u90 90),Z2229,Z2229⟩,⟨(R u127 Z3061 127),(R Z6752 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z286,Z4153,Z286,Z286⟩,⟨Z1304,Z5025,Z1304,Z1304⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z5991,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨(R u127 Z3254 127),(R Z6942 u46 46),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨(R Z1735 u36 36),Z5168,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2654,Z6195,Z2654,Z2654⟩,⟨Z3505,Z7104,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z726 15),Z4686,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1963 104),(R Z5310 u84 84),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z2850 127),(R Z6555 u46 46),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,Z7255,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R Z7646 u92 92),(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R (R Z4921 u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5652,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6781 u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4189 u84 84) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5048,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2534 113),Z6035,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z6980 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z565,(R Z4412 u90 90),Z565,Z565⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5206 u84 84) u86 86),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2717 49),Z6260,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,Z7136,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z753 79),Z4730,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2010 104),(R Z5350 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2898 88),Z6596,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3760,(R Z7320 u92 92),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z7420,(R u65 Z19 65)⟩,⟨Z888,(R (R Z4768 u84 84) u86 86),Z888,Z888⟩,⟨(R u42 Z2090 42),(R Z5412 u86 86),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z2965,(R Z6691 u46 46),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),(R Z4058 u86 86),Z7745,(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R Z4951 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2347,Z5823,Z2347,Z2347⟩,⟨Z3182,Z6883,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z415 1),(R Z4244 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1469 u30 30),(R Z5079 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2570 113),Z6108,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3393,Z7036,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z645 79),Z4482,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1906,(R Z5244 u84 84),Z1906,Z1906⟩,⟨Z2772,(R Z6404 u92 92),Z2772,Z2772⟩,⟨Z3620,(R Z7190 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7568 u92 92),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z4814 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2146 42),(R Z5531 u90 90),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3018,Z6721,Z3018,Z3018⟩⟩,⟨⟨Z247,Z4116,Z7842,Z247⟩,⟨(R Z1283 u90 90),Z4982,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2400 u106 106),Z5872,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R Z3224 u128 128),Z6909,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4294 u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5114 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6148,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,Z7065,Z3462,Z3462⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4616,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5288 u84 84),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u63 Z2811 63),(R Z6472 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,(R Z7229 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,Z7609,(R u65 Z68 65)⟩,⟨(R Z996 u24 24),Z4894,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2236 u108 108),(R Z5578 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z6758,Z3071,Z3071⟩⟩,⟨⟨(R Z296 u86 86),Z4158,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1341,Z5030,Z1341,Z1341⟩,⟨(R u49 Z2515 49),Z5999,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z6959 u92 92),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u15 Z525 15),Z4366,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1765,Z5190,Z1765,Z1765⟩,⟨(R Z2670 u36 36),Z6203,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3519,(R Z7109 u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z730 15),Z4698,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1967,(R Z5323 u86 86),Z1967,Z1967⟩,⟨Z2860,Z6563,Z2860,Z2860⟩,⟨Z3719,(R Z7279 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R Z7651 u92 92),(R u65 Z128 65)⟩,⟨Z1086,(R Z4928 u84 84),Z1086,Z1086⟩,⟨Z2295,Z5702,Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6810,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z354,(R Z4194 u84 84),Z354,Z354⟩,⟨Z1396,Z5054,Z1396,Z1396⟩,⟨(R u113 Z2538 113),(R Z6056 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,(R Z6997 u46 46),Z3328,Z3328⟩⟩,⟨⟨(R u44 Z581 44),(R Z4418 u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5218 u84 84),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2732 113),(R Z6280 u46 46),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3560,Z7161,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z762 15),(R Z4735 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2059 104),(R Z5384 u86 86),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u49 Z2920 49),Z6608,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3764,(R Z7333 u92 92),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R (R Z7430 u46 46) u92 92),(R u65 Z23 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4776 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2109,(R Z5416 u86 86),Z2109,Z2109⟩,⟨Z2978,(R Z6699 u46 46),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z212 1),(R Z4068 u90 90),Z7757,(R u1 Z212 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4964,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2382,Z5831,Z2382,Z2382⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z6889 u92 92),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4254 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1479 94),(R Z5084 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2574 113),Z6119,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3399,(R Z7041 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z656 79),Z4502,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1913,(R Z5252 u84 84),Z1913,Z1913⟩,⟨Z2778,Z6415,Z2778,Z2778⟩,⟨Z3639,Z7199,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z7577 u92 92),(R u1 Z40 1)⟩,⟨Z969,(R Z4821 u90 90),Z969,Z969⟩,⟨(R u42 Z2156 42),(R Z5556 u90 90),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3037 63),Z6733,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z263,(R Z4126 u86 86),Z263,Z263⟩,⟨Z1290,Z4988,Z1290,Z1290⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5959,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3236 63),Z6916,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z486,(R Z4302 u86 86),Z486,Z486⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5157,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6160,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,Z7080,Z3467,Z3467⟩⟩,⟨⟨Z704,Z4636,Z704,Z704⟩,⟨(R u104 Z1952 104),(R Z5300 u84 84),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z2826 63),(R Z6491 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3677,(R Z7235 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,(R Z3988 u86 86),Z7622,Z88⟩,⟨Z1046,Z4906,Z1046,Z1046⟩,⟨Z2241,(R Z5582 u90 90),Z2241,Z2241⟩,⟨(R u44 Z3085 44),Z6763,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z302 15),Z4174,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1357,Z5034,Z1357,Z1357⟩,⟨(R u113 Z2526 113),(R Z6016 u46 46),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z6968,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4388 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1789 u36 36),(R (R Z5195 u84 84) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2684,(R Z6220 u46 46),Z2684,Z2684⟩,⟨Z3527,(R Z7115 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z735 15),Z4712,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R (R Z5334 u86 86) u90 90),Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),Z6571,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3733,(R Z7288 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z152,Z4036,(R (R Z7674 u46 46) u92 92),Z152⟩,⟨(R Z1099 u24 24),(R Z4934 u84 84),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2327,Z5792,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6817,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4206 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1403,(R (R Z5059 u84 84) u90 90),Z1403,Z1403⟩,⟨(R u49 Z2542 49),Z6068,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3341,Z7007,Z3341,Z3341⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4424,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1871,(R (R Z5226 u84 84) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6292,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,Z7171,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4745,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2064 104),(R Z5388 u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2929 49),Z6623,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3773,(R Z7341 u92 92),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,Z7450,(R u65 Z27 65)⟩,⟨Z922,(R Z4783 u84 84),Z922,Z922⟩,⟨(R Z2133 u106 106),Z5479,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,Z6708,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z226 65),Z4092,Z7766,(R u65 Z226 65)⟩,⟨Z1235,(R Z4970 u90 90),Z1235,Z1235⟩,⟨Z2389,Z5857,Z2389,Z2389⟩,⟨Z3209,Z6898,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z446 65),(R Z4264 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,Z5093,Z1492,Z1492⟩,⟨Z2593,(R Z6124 u92 92),Z2593,Z2593⟩,⟨Z3436,Z7047,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z660 79),Z4590,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1920,(R Z5256 u84 84),Z1920,Z1920⟩,⟨Z2800,Z6448,Z2800,Z2800⟩,⟨Z3645,Z7218,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7593 u46 46),(R u1 Z44 1)⟩,⟨Z978,(R Z4825 u90 90),Z978,Z978⟩,⟨(R u44 Z2197 44),(R Z5563 u90 90),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3050 127),Z6747,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z270,(R Z4136 u90 90),Z270,Z270⟩,⟨Z1297,Z4998,Z1297,Z1297⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5968,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z6930,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4310 u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5163,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6172,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,Z7098,Z3495,Z3495⟩⟩,⟨⟨Z715,Z4648,Z715,Z715⟩,⟨Z1959,(R Z5305 u84 84),Z1959,Z1959⟩,⟨(R u127 Z2841 127),Z6539,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3684,Z7249,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4000,Z7631,(R u1 Z103 1)⟩,⟨Z1064,Z4915,Z1064,Z1064⟩,⟨(R u44 Z2248 44),(R Z5586 u90 90),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3091 44),Z6771,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4182,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,Z5044,Z1381,Z1381⟩,⟨(R u113 Z2530 113),Z6027,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z6974 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z555 79),(R Z4404 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1800 100),(R (R Z5202 u84 84) u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,Z6232,Z2700,Z2700⟩,⟨Z3536,Z7131,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z747 79),Z4720,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2004 104),(R (R Z5339 u86 86) u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2889 88),(R Z6587 u46 46),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3741,Z7292,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4044,(R (R Z7682 u46 46) u92 92),(R Z164 u36 36)⟩,⟨Z1142,(R (R Z4938 u86 86) u90 90),Z1142,Z1142⟩,⟨Z2338,Z5805,Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z6827 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4222 u84 84),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1410,(R Z5069 u84 84),Z1410,Z1410⟩,⟨(R u49 Z2546 49),(R Z6087 u46 46),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,Z7015,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4450,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1892,(R (R Z5231 u84 84) u90 90),Z1892,Z1892⟩,⟨Z2753,Z6316,Z2753,Z2753⟩,⟨Z3581,(R Z7176 u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4749,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5393 u86 86),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2943 113),(R Z6659 u46 46),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3799,Z7359,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30929 ok30929)
