import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s39130 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 8560054939110678544396) (lf 90117)) (node (lf 100617059377319) (lf 11677491246) (lf 8707746009480191049784) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 105564659515436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 972882534281707562) (lf 6778560549) (lf 6778560549))) (node (node (lf 9195012228) (lf 3309875) (lf 7748434233061047418900) (lf 9195012228)) (node (lf 3020251149) (lf 117660831318102) (lf 8560262135479863541828) (lf 3020251149)) (node (lf 1941645) (lf 119859653066816) (lf 1941645) (lf 1941645)) (node (lf 139104127639725) (lf 909835982755938374) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 990885382684229668) (lf 7748434236364146507923)) (node (lf 7583834129) (lf 14630469648) (lf 7583834129) (lf 7583834129)) (node (lf 134705007206597) (lf 882780300131205128) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147479) (lf 6124985639985762959368) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 116561319460880) (lf 7748461264554416341030) (lf 88521223348365)) (node (lf 32439015923739) (lf 105560632983576) (lf 32439015923739) (lf 32439015923739)) (node (lf 1567320846287716436) (lf 945837291984273428) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 68727732084845) (lf 7305793433487435923464) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335431) (lf 3375377) (lf 7748479264659274694668) (lf 1335431)) (node (lf 22542605918217) (lf 1597552) (lf 8117540271112959230008) (lf 22542605918217)) (node (lf 14295801989) (lf 9150449846254446313516) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 1098976173398417458) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3178821) (lf 7969840197942238478356) (lf 11476770955)) (node (lf 59926403915789) (lf 196624) (lf 8707836089169320017990) (lf 59926403915789)) (node (lf 133605092925651) (lf 138553095848026) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211053) (lf 990902981514461258) (lf 7584211053) (lf 7584211053))) (node (node (lf 3691192343) (lf 3441009) (lf 990893079265738788) (lf 3691192343)) (node (lf 1089971177395601554) (lf 117653516173328) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748167) (lf 1098953083654496264) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 882780298319003656) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 778273) (lf 117660831105048) (lf 8707854085975643488294) (lf 778273)) (node (lf 9224227824150620029098) (lf 102265050841116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2072797) (lf 105015977410596) (lf 2072797) (lf 2072797)) (node (lf 139105067245757) (lf 8117477194329896861704) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 8117513225325939146764) (lf 2483200005)) (node (lf 57728185999369) (lf 864793393975787578) (lf 8117459208518689669180) (lf 57728185999369)) (node (lf 5973270537) (lf 11677859886) (lf 5973270537) (lf 5973270537)) (node (lf 136355080093924) (lf 1098983324787834936) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10537246859) (lf 3195211) (lf 9002902902068126203924) (lf 10537246859)) (node (lf 7449468967) (lf 783718697226534928) (lf 8707854113463434182744) (lf 7449468967)) (node (lf 48933972369429) (lf 954868681635692608) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 1098993765584724050) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252196339615170568) (lf 3187075) (lf 972885277557686308) (lf 84628054252196339615170568)) (node (lf 135801968418967) (lf 92366493253656) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901719) (lf 891817738975625228) (lf 8120901719) (lf 8120901719)) (node (lf 136905775325369) (lf 9002758780282980319240) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1564815) (lf 963877533110681628) (lf 8707908131370195288106) (lf 1564815)) (node (lf 11658900734477227884572) (lf 7822194198753371848744) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 942181) (lf 129755190755364) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 6789068428839538032652) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 945837291111481364) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 117658683621454) (lf 9003056046445689634876) (lf 90068884478223274941366282)) (node (lf 14698504331) (lf 105565330604086) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 891820484734795844) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957193) (lf 3359063) (lf 846767993437601828) (lf 1140957193)) (node (lf 7583686701) (lf 1116987273641295888) (lf 7583686701) (lf 7583686701)) (node (lf 64327135043605) (lf 105012756471820) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 1099005860212703295) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 8043618171440365453450) (lf 13086425104) (lf 1044950569250865188) (lf 8043618171440365453450)) (node (lf 66524816023577) (lf 95665028186136) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357895706) (lf 105013292859412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854496202495295672) (lf 7453313342881852227592) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368227) (lf 1135014319756378152) (lf 9002983983354093436978) (lf 1368227)) (node (lf 1135012671898615964) (lf 9150404808059149271080) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990891) (lf 990896932522786854) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 972854491231846412) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 6936804511016068513804) (lf 90119)) (node (lf 127005875314855) (lf 954870335063883822) (lf 8117459206319666413624) (lf 127005875314855)) (node (lf 1597507) (lf 11543642156) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 1062954526829281322) (lf 16443613413) (lf 16443613413))) (node (node (lf 11275411588) (lf 3277113) (lf 7305739396888977145876) (lf 11275411588)) (node (lf 59926403964965) (lf 119857707090010) (lf 8707854102468317904964) (lf 59926403964965)) (node (lf 15906611341) (lf 14362001486) (lf 15906611341) (lf 15906611341)) (node (lf 15906676909) (lf 972886377539240006) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981044251920580612) (lf 3260771) (lf 882803388063301668) (lf 10182981044251920580612)) (node (lf 1466419) (lf 864791188308672528) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 909801897895477256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130803) (lf 7305577260705321746440) (lf 16712130803) (lf 16712130803))) (node (node (lf 121508719763613) (lf 10939662352) (lf 9002839861568947552294) (lf 121508719763613)) (node (lf 94905178124558541550665754) (lf 117655261069336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853205) (lf 990873288258060308) (lf 14832853205) (lf 14832853205)) (node (lf 68727731888189) (lf 8117450172732132589576) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1597579) (lf 3277077) (lf 7305793435686459179020) (lf 1597579)) (node (lf 7046766631) (lf 837769597188259894) (lf 8560280143281303289912) (lf 7046766631)) (node (lf 5839118407) (lf 954857686519414828) (lf 5839118407) (lf 5839118407)) (node (lf 16040911015) (lf 882810542673657912) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3342661) (lf 9002857866071852417044) (lf 11476885643)) (node (lf 130303739125901) (lf 117653515730960) (lf 9003002008747719229510) (lf 130303739125901)) (node (lf 120410953375891) (lf 7084387493895012302902) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323242088) (lf 1062960575552520266) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429642899) (lf 3178869) (lf 882808885621522468) (lf 14429642899)) (node (lf 31339772796967) (lf 1117009263874179088) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 76972189581324) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 1044909887320260616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 188431) (lf 138551552344088) (lf 7231952432688632627242) (lf 188431)) (node (lf 1548349) (lf 136349911810076) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 108864469516324) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719069) (lf 8117513223126915891208) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 8560280119092047478796) (lf 10000343173)) (node (lf 128105521160329) (lf 954870335869190202) (lf 7969903270327254335548) (lf 128105521160329)) (node (lf 7046995977) (lf 9297996778346138517550) (lf 7046995977) (lf 7046995977)) (node (lf 136355080093864) (lf 909832140706365500) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11610988677) (lf 3342667) (lf 8560235087493820203028) (lf 11610988677)) (node (lf 96218744414351) (lf 92366493253648) (lf 9003056064037875679324) (lf 96218744414351)) (node (lf 64327135158341) (lf 1116998268758130752) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 1062968272133914712) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959660571) (lf 3416479) (lf 1098986069003108388) (lf 3959660571)) (node (lf 9076653869361651925142) (lf 819749693805658136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 945860934504169484) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238745) (lf 7969759126551875895304) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214830097) (lf 1135014318951071772) (lf 8560118010396182773810) (lf 2214830097)) (node (lf 103916399599773) (lf 95668786282536) (lf 103916399599773) (lf 103916399599773)) (node (lf 942187) (lf 860285396503117862) (lf 942187) (lf 942187)) (node (lf 1056863) (lf 8117234002149041668108) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3260715) (lf 1062930883167944724) (lf 13355835527)) (node (lf 129204361732267) (lf 13087146062) (lf 8117459212916736180292) (lf 129204361732267)) (node (lf 1941707) (lf 12214730806) (lf 1941707) (lf 1941707)) (node (lf 16846250155) (lf 945863680263340100) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 3539287) (lf 945847186716147748) (lf 3422724115)) (node (lf 4362461201) (lf 864786790262095888) (lf 4362461201) (lf 4362461201)) (node (lf 119311307530389) (lf 860264503768612872) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104933028069) (lf 1099008059235991647) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51129237020685) (lf 94568939094032) (lf 1062968266563715108) (lf 51129237020685)) (node (lf 106115288719529) (lf 639000) (lf 106115288719529) (lf 106115288719529)) (node (lf 120410684874907) (lf 860280997248581652) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 8560117987306438590472) (lf 8255135803) (lf 8255135803))) (node (node (lf 10773348923201055662114) (lf 864785697394393132) (lf 9003074055346641010738) (lf 10773348923201055662114)) (node (lf 516151) (lf 954855485617061928) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1062954526560845862) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 1098955282677268492) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 7748461250260765179916) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 13087801408) (lf 7969903268128231079992) (lf 6715398561535624495238)) (node (lf 680003) (lf 819749695416352812) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 882810542271004722) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3350935) (lf 8117396136133673811988) (lf 5033271307)) (node (lf 4094009381) (lf 136352529055856) (lf 9003074065242245660740) (lf 4094009381)) (node (lf 1728595) (lf 117661971955796) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 1044943972181205062) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108525670533) (lf 3260777) (lf 1062947375842476068) (lf 117108525670533)) (node (lf 11289920815357227327522) (lf 864793387331960848) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9003002017000365523092) (lf 972852292678778888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 8559955857719852957704) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719730829) (lf 107212852920344) (lf 7305793449980110340134) (lf 121508719730829)) (node (lf 103916399648923) (lf 756690506821730332) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 1062930883168428052) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366077) (lf 7453376393276635529224) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1089541) (lf 3408153) (lf 8117450174931155845132) (lf 1089541)) (node (lf 2751766537) (lf 954863187500105782) (lf 9003074058645175894072) (lf 2751766537)) (node (lf 126458200121538) (lf 1116987273641852972) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266164902) (lf 909832140437930040) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3260743) (lf 8117450179329202356244) (lf 1155085)) (node (lf 129753983303820) (lf 774704900767711248) (lf 9003056054142271029322) (lf 129753983303820)) (node (lf 8043744303020015894674) (lf 864793388271534138) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 972892981051457618) (lf 7852679219) (lf 7852679219))) (node (node (lf 963870385950048390) (lf 3252619) (lf 972880879511109668) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 138546787516432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 972895731106496662) (lf 860285394758287372) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 113643491687329514818043960) (lf 6936723444023752441864) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319063) (lf 837759151358033948) (lf 8707709972986590625834) (lf 1319063)) (node (lf 33539064438813) (lf 837755300114546716) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 115461539381284) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 8560262102494514708488) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 9003074034455920082956) (lf 13221666949)) (node (lf 1044936279962468488) (lf 107214866874426) (lf 8117540273311982485564) (lf 1044936279962468488)) (node (lf 1477237858288304136) (lf 9150449847353957941294) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 8255283307) (lf 990896933999181884) (lf 8255283307) (lf 8255283307))) (node (node (lf 3154255887) (lf 3490127) (lf 8707836061681529323540) (lf 3154255887)) (node (lf 855780147877691534) (lf 11543085072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672078421) (lf 116555749425230) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415253) (lf 1044956072647655516) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537361547) (lf 3383707) (lf 1044943972181000228) (lf 10537361547)) (node (lf 35737953558569) (lf 963864884028997656) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384981) (lf 990896930777956364) (lf 14564384981) (lf 14564384981)) (node (lf 141303956185273) (lf 6936777487219280986120) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4362346513) (lf 878304193193394216) (lf 7748515314347014651954) (lf 4362346513)) (node (lf 139101174472877) (lf 102265856147496) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 882796792805621798) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 747674506507878412) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7305658333200028598407) (lf 3178801) (lf 7453232284685629177876) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 963886881576763476) (lf 7969903274725300846660) (lf 6862972516324592599178)) (node (lf 15906611403) (lf 116560715481146) (lf 15906611403) (lf 15906611403)) (node (lf 68727060930661) (lf 990899676537126980) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403094675) (lf 3490139) (lf 1062940778772611108) (lf 10403094675)) (node (lf 3020234769) (lf 1116988373152940048) (lf 3020234769) (lf 3020234769)) (node (lf 117112149942421) (lf 105012487553032) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 6936606350433440595976) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663781805736280084) (lf 100066497314832) (lf 1098999263142838308) (lf 85837127663781805736280084)) (node (lf 105565532897448) (lf 917528) (lf 105565532897448) (lf 105565532897448)) (node (lf 1126020867820241050) (lf 846758100181942292) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980598971) (lf 7305757404690416893960) (lf 16980598971) (lf 16980598971))) (node (node (lf 1368103) (lf 963864889196724268) (lf 8560136028093227171896) (lf 1368103)) (node (lf 1564855) (lf 1134999473396514856) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 860288695306485802) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 7453232280287582666764) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 8707691942095406694412) (lf 1335429)) (node (lf 8486322024707295297670) (lf 14362894422) (lf 7969939296925250109496) (lf 8486322024707295297670)) (node (lf 1728707) (lf 7084387488397454164012) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 972882534818578482) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033385995) (lf 3473729) (lf 7231970434992514236436) (lf 5033385995)) (node (lf 7315365933) (lf 85763786211344) (lf 8117513257211776352326) (lf 7315365933)) (node (lf 102158438002440724053245970) (lf 14362214486) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 1098987168514957382) (lf 16040943791) (lf 16040943791))) (node (node (lf 116558232961156) (lf 3260781) (lf 891813885987192868) (lf 116558232961156)) (node (lf 133603213631667) (lf 105560632983568) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426780905495) (lf 1044909887320743944) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 765686706262540296) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414157133615939724) (lf 107215269134360) (lf 8707745999584586399782) (lf 8117414157133615939724)) (node (lf 102816351084699) (lf 95667980976156) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 105014769303588) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 8560181037701221892104) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 7969885229540465754124) (lf 4630585349)) (node (lf 57727112224777) (lf 100066497790006) (lf 8560172059089269456956) (lf 57727112224777)) (node (lf 5973270597) (lf 105564793733166) (lf 5973270597) (lf 5973270597)) (node (lf 8121032745) (lf 990896933730746424) (lf 8121032745) (lf 8121032745))) (node (node (lf 9887652997286160605194) (lf 3424585) (lf 7969885233938512265236) (lf 9887652997286160605194)) (node (lf 1433647) (lf 864776894657298448) (lf 9003002015344788996178) (lf 1433647)) (node (lf 1744981) (lf 954868679756595264) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1044950569250971730) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846089) (lf 3449251) (lf 1098981670956531748) (lf 48932092846089)) (node (lf 101717107859607) (lf 11274616856) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 860290892316508172) (lf 1777753) (lf 1777753)) (node (lf 136905775554777) (lf 7969741112153366380552) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269903) (lf 107212853329948) (lf 8560181056392919564330) (lf 1269903)) (node (lf 68723839311917) (lf 6420241649148895789096) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777825) (lf 120959097602084) (lf 1777825) (lf 1777825)) (node (lf 9445872513900345131228) (lf 9003001974662858768392) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 828743699055018004) (lf 4764803079)) (node (lf 32438747504683) (lf 963875884313002048) (lf 8560280145480326545468) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 963865985285799982) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 1062952873400983612) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3227987) (lf 9003056024455457079316) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 94563234840592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 9150548947436481200212) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936103172250681444) (lf 1098999268176199772) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14698111123) (lf 3506559) (lf 1044946171204288548) (lf 14698111123)) (node (lf 66524279136297) (lf 1135001672419213336) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354006221012) (lf 1062954524816015372) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445854497302812360888) (lf 9002812823478508863496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 963862690173468712) (lf 7969885250431186681906) (lf 303139)) (node (lf 1135012671898730668) (lf 136350717116456) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925351) (lf 945860936248999974) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 882782497342259212) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2751602697) (lf 3326257) (lf 8707628896098669903892) (lf 2751602697)) (node (lf 8633913991695749628042) (lf 1117009268907638868) (lf 8117513256112264724548) (lf 8633913991695749628042)) (node (lf 1941701) (lf 138550948364346) (lf 1941701) (lf 1941701)) (node (lf 13429788193594314407980) (lf 1062957271447494724) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161207443) (lf 3244381) (lf 882798990016725028) (lf 14161207443)) (node (lf 7583670289) (lf 12885426192) (lf 7583670289) (lf 7583670289)) (node (lf 121510599237781) (lf 860285394489851912) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980628) (lf 8559919828922833928200) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121506572230805) (lf 105564055535632) (lf 6936741474914936373286) (lf 121506572230805)) (node (lf 1116998273120780456) (lf 954863182198259736) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718605909) (lf 891794096455729172) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 8117414143935113560072) (lf 16846250171) (lf 16846250171))) (node (node (lf 88858040197222780681601030) (lf 94565516730412) (lf 7748515317645549535288) (lf 88858040197222780681601030)) (node (lf 96718788228421268288241696) (lf 783720900679024684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 891817740988891178) (lf 7315693637) (lf 7315693637)) (node (lf 2105593) (lf 6936741460621285212172) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 8707628891700623392780) (lf 155653)) (node (lf 96218610196615) (lf 13087653934) (lf 9002893914660080746552) (lf 96218610196615)) (node (lf 9445602264933595545760) (lf 11543363628) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906709733) (lf 990896932791222314) (lf 15906709733) (lf 15906709733))) (node (node (lf 92368171745412) (lf 3326259) (lf 9002812830075578630164) (lf 92368171745412)) (node (lf 7315234859) (lf 1117010368419266646) (lf 8707836088069808390212) (lf 7315234859)) (node (lf 15906611397) (lf 12885819456) (lf 15906611397) (lf 15906611397)) (node (lf 15906726061) (lf 945864786217418822) (lf 15906726061) (lf 15906726061))) (node (node (lf 1220629) (lf 3514795) (lf 1044928579017981988) (lf 1220629)) (node (lf 11215908652483279650832) (lf 917520) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 121510330671253) (lf 891817738707189768) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 6789068426640514777096) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638229) (lf 117658683621392) (lf 7969822193439333613606) (lf 103914654638229)) (node (lf 67623924949035) (lf 1116998268757737496) (lf 67623924949035) (lf 67623924949035)) (node (lf 1567303803656110108) (lf 972882532805312532) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 68727732084797) (lf 7453367386077380771848) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1597575) (lf 3440913) (lf 7969840193544191967244) (lf 1597575)) (node (lf 57727112241189) (lf 16912769148) (lf 8560262128882793775160) (lf 57727112241189)) (node (lf 15369543813) (lf 9298023798844391161900) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 1098983324385181746) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3227973) (lf 8117414150532183326740) (lf 13624254603)) (node (lf 59927477723149) (lf 100059182202896) (lf 9002983994349209714758) (lf 59927477723149)) (node (lf 118211795902611) (lf 16643981424) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926084186217) (lf 990902975072010314) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5838675991) (lf 3457393) (lf 1044936275599491108) (lf 5838675991)) (node (lf 1089973376418857106) (lf 119852807864336) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415315) (lf 860268902083624972) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077753) (lf 891787497707962376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221207) (lf 119859854393368) (lf 8707908129171172032550) (lf 221207)) (node (lf 9224227824150620029082) (lf 105563585773596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810589) (lf 103360468844580) (lf 1810589) (lf 1810589)) (node (lf 139105067180221) (lf 8560199052099731406856) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 9002956940865608237068) (lf 4630683653)) (node (lf 101716168335497) (lf 102265520767034) (lf 8560181066288524214332) (lf 101716168335497)) (node (lf 7047012361) (lf 138550143057966) (lf 7047012361) (lf 7047012361)) (node (lf 1117020816129425576) (lf 882810542942093372) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11610988683) (lf 3244363) (lf 9002920916466635718676) (lf 11610988683)) (node (lf 25841409253391) (lf 11274616848) (lf 9003002018643323879512) (lf 25841409253391)) (node (lf 51132995625029) (lf 9150539929242110165056) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 990910678095855704) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107210760) (lf 3219847) (lf 990899676335603748) (lf 84628054252200188107210760)) (node (lf 135801968320663) (lf 1116985074618007576) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 891789698409218060) (lf 5973401625) (lf 5973401625)) (node (lf 141303956283625) (lf 6789167505832317108232) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 855771900466610318) (lf 981874339434151964) (lf 7231952437086679138354) (lf 855771900466610318)) (node (lf 106115557187757) (lf 774711502401011752) (lf 106115557187757) (lf 106115557187757)) (node (lf 827459) (lf 129749620613156) (lf 827459) (lf 827459)) (node (lf 9445872510601273245884) (lf 6936642381429482881036) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 972858889278357524) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 117660831105102) (lf 7453376426261984362564) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 12214452278) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 909834889686761540) (lf 16040943819) (lf 16040943819))) (node (node (lf 2214731789) (lf 3408215) (lf 882796790993436708) (lf 2214731789)) (node (lf 4362461225) (lf 1135001672419213328) (lf 4362461225) (lf 4362461225)) (node (lf 121510599237843) (lf 12818571300) (lf 121510599237843) (lf 121510599237843)) (node (lf 139104933028083) (lf 1099005865245966440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1286173) (lf 89620666875920) (lf 1062964968028782628) (lf 1286173)) (node (lf 66524279021593) (lf 12214255640) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733439179) (lf 81370236092436) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 7748461248061741924360) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 11544059948) (lf 9003001997752602951730) (lf 1400995)) (node (lf 1564735) (lf 7822284270745919422504) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 990883183862710310) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 990868890009763852) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 7231952416195958210572) (lf 155655)) (node (lf 100617059360903) (lf 107214061568046) (lf 8560181064089500958776) (lf 100617059360903)) (node (lf 565315) (lf 136350985551916) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1062942977796333610) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3359035) (lf 7453313349478921994260) (lf 1138699)) (node (lf 33538124898317) (lf 119859854573658) (lf 9003002007648207601732) (lf 33538124898317)) (node (lf 1062970471896088716) (lf 14630469710) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484269) (lf 990900782491205702) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182981046450943836164) (lf 3309923) (lf 891810587452260388) (lf 10182981046450943836164)) (node (lf 32439284424723) (lf 954863182198259728) (lf 32439284424723) (lf 32439284424723)) (node (lf 8117540287063797563540) (lf 945860934235734024) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130791) (lf 7748299118475156291592) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386137229) (lf 13087146000) (lf 7231970444888118886438) (lf 103914386137229)) (node (lf 94905178124558541550600218) (lf 1117010363385823256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810651) (lf 1044940126843371540) (lf 1810651) (lf 1810651)) (node (lf 70926889558125) (lf 8560172030501967134728) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335443) (lf 3293461) (lf 7453367388276404027404) (lf 1335443)) (node (lf 57728185999399) (lf 878307492667850806) (lf 8707854095871248138296) (lf 57728185999399)) (node (lf 6912860231) (lf 9150539918246993887276) (lf 6912860231) (lf 6912860231)) (node (lf 16577781959) (lf 882806688410271800) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624369291) (lf 3162439) (lf 7305793440084505690132) (lf 13624369291)) (node (lf 130304812884109) (lf 7516389392) (lf 8707908146763358076998) (lf 130304812884109)) (node (lf 133605092909203) (lf 7822284278442500816950) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 1062960569982378058) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 3277173) (lf 891816085010481188) (lf 12282159239)) (node (lf 30239992635415) (lf 117655261069328) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 747674510333100044) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950943320) (lf 1062924286098178056) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 778263) (lf 10940022812) (lf 7453313361573549899818) (lf 778263)) (node (lf 35738222026797) (lf 138548935098396) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 108858027065380) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 8560235080896750436360) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 8707854071681992327180) (lf 13221568645)) (node (lf 101166412513416) (lf 963872585778118714) (lf 8560199080687033729084) (lf 101166412513416)) (node (lf 7047159817) (lf 7822284274044454305838) (lf 7047159817) (lf 7047159817)) (node (lf 136355080077480) (lf 909830485197799484) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 11611119757) (lf 3359055) (lf 9002956945263654748180) (lf 11611119757)) (node (lf 131403384971431) (lf 1116985074618007568) (lf 9003074078436385194076) (lf 131403384971431)) (node (lf 46734814781461) (lf 1135012667536048192) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1062968266563772504) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107144219) (lf 3506557) (lf 945864778902454308) (lf 6107144219)) (node (lf 9076653869361651826838) (lf 864785690750451736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865689) (lf 945832893937762316) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905641238713) (lf 8560054936911655288840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4362346525) (lf 878296496611885096) (lf 9002839868166017318962) (lf 4362346525)) (node (lf 139100906021037) (lf 7084333443002902364200) (lf 139100906021037) (lf 139100906021037)) (node (lf 876611) (lf 860288695038050342) (lf 876611) (lf 876611)) (node (lf 1007735) (lf 8559955859918876213260) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 1098959680723779604) (lf 11208417415)) (node (lf 129205167038635) (lf 136352529055822) (lf 8560181070686570725444) (lf 129205167038635)) (node (lf 1663117) (lf 136351656640566) (lf 1663117) (lf 1663117)) (node (lf 15772246187) (lf 972885284470063172) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570207763) (lf 3293529) (lf 972868784883023908) (lf 5570207763)) (node (lf 7583834159) (lf 954858784151683088) (lf 7583834159) (lf 7583834159)) (node (lf 134705007206611) (lf 630578720997998600) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 5460866824533992112136) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 51131384569877) (lf 107213926793232) (lf 1098997064119549988) (lf 51131384569877)) (node (lf 136902151184567) (lf 14227767320) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003407855771) (lf 860285395295158292) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 8707691939896383438856) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274378863047984037892) (lf 94568939372588) (lf 7231970454783723536440) (lf 88255274378863047984037892)) (node (lf 516143) (lf 954855487496159272) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1062940778773078054) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 6789149493632830849036) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 7969822179145682452492) (lf 1106053)) (node (lf 8486322024707362447522) (lf 1597518) (lf 8117477220718175928376) (lf 8486322024707362447522)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 882803389875388466) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3375425) (lf 8560117993903508357140) (lf 2885804043)) (node (lf 3020201997) (lf 138549404860528) (lf 8117477228414757322822) (lf 3020201997)) (node (lf 50033618231379) (lf 14227996756) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 1062958376529264710) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771907383428) (lf 3178861) (lf 1098976173398310948) (lf 85771907383428)) (node (lf 11289920813158002606098) (lf 105558351282192) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9003002018649834291348) (lf 990896930509520904) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880247) (lf 8707529810309797806088) (lf 16577880247) (lf 16577880247))) (node (node (lf 6936696433977169445004) (lf 1597464) (lf 7453367402570055188518) (lf 6936696433977169445004)) (node (lf 138001394393267) (lf 94568469331996) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733455517) (lf 1098983322371915796) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329235005) (lf 7748524298456525225992) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 872488965) (lf 3424537) (lf 8560172032700990390284) (lf 872488965)) (node (lf 7046766629) (lf 954870335600754742) (lf 7305793462074738245692) (lf 7046766629)) (node (lf 117661100425350) (lf 1135001672419770412) (lf 117661100425350) (lf 117661100425350)) (node (lf 1908841) (lf 909828286174543928) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3293511) (lf 8560172037099036901396) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 783712100156669968) (lf 8117540285406610391122) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 7896071256936496496698) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896947) (lf 990907379560972370) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 3375481) (lf 990895278289027108) (lf 31337759285257)) (node (lf 101717107957927) (lf 864776894657298456) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270019068054) (lf 801717705861644300) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643749955258445145505848) (lf 7231871349203642138632) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319055) (lf 878304192388087836) (lf 7305793452179133595690) (lf 1319055)) (node (lf 68723570860077) (lf 7822284264148849655836) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810649) (lf 115455096930340) (lf 1810649) (lf 1810649)) (node (lf 139104664527037) (lf 8707836055084459556872) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 882786900221427845) (lf 3309861) (lf 747678904554389524) (lf 882786900221427845)) (node (lf 1044936279962468488) (lf 1116999922454822970) (lf 8560262131081817030716) (lf 1044936279962468488)) (node (lf 1663051) (lf 9298023799943902789678) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 990895278490615868) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3539279) (lf 9002983966861419020308) (lf 5301739535)) (node (lf 1071961176664260774) (lf 819749693805658128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076821) (lf 981902372551442510) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867093) (lf 1044956066809110620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550643867) (lf 3408255) (lf 1062958370958917668) (lf 12550643867)) (node (lf 35737953558553) (lf 981879282806915096) (lf 35737953558553) (lf 35737953558553)) (node (lf 136903762043093) (lf 990868890211549196) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956054201) (lf 7231925392399170682888) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12953329821) (lf 92369916117032) (lf 8117450195821876772914) (lf 12953329821)) (node (lf 139101174472861) (lf 105564391079976) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 891817740720455718) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 765688905285795852) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122313) (lf 3211569) (lf 8707610881700160389140) (lf 1122313)) (node (lf 8633913991695816810658) (lf 981901280086278228) (lf 8117477227315245695044) (lf 8633913991695816810658)) (node (lf 14832722061) (lf 117660227125306) (lf 14832722061) (lf 14832722061)) (node (lf 68727060930605) (lf 1044942878508122180) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3539291) (lf 1098969576328445988) (lf 12013707411)) (node (lf 7583670313) (lf 1135002771930857488) (lf 7583670313) (lf 7583670313)) (node (lf 134704470319253) (lf 74773166325768) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982863588) (lf 7231754255613330292744) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127663781805736280076) (lf 107214597963792) (lf 1062977062656868388) (lf 85837127663781805736280076)) (node (lf 1116998273120780456) (lf 16643981336) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1126020867820175514) (lf 882810540257738772) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16846315739) (lf 7453331357280361742344) (lf 16846315739) (lf 16846315739))) (node (node (lf 30239724216359) (lf 981879287706239020) (lf 9002857885863061717048) (lf 30239724216359)) (node (lf 1564847) (lf 95669054717996) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 860290894329774122) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 8560036924712169029644) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 9002839847275296391180) (lf 1597573)) (node (lf 1384489) (lf 917539) (lf 8117513249515194957880) (lf 1384489)) (node (lf 1613893) (lf 837764096207568940) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 990896933328093234) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033517067) (lf 3506497) (lf 7305757411287486660628) (lf 5033517067)) (node (lf 7315234829) (lf 92361661284368) (lf 8560235114981610897478) (lf 7315234829)) (node (lf 102158438020455122562727954) (lf 138552827412566) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911023) (lf 945866978798223434) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848892909928580) (lf 3309933) (lf 909828284765110308) (lf 954848892909928580)) (node (lf 133603213598867) (lf 1116998268757737488) (lf 133603213598867) (lf 133603213598867)) (node (lf 103366625961301253300994070) (lf 1062954524547579912) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150697582724241866934) (lf 801715503818375176) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414155484147122316) (lf 13086867480) (lf 7969885243834116915238) (lf 8117414155484147122316)) (node (lf 138001260109979) (lf 7084333436405832597532) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810645) (lf 105015306240036) (lf 1810645) (lf 1810645)) (node (lf 114852675792889672121417788) (lf 8707754990291166740488) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 8560181039900245147660) (lf 1409392645)) (node (lf 3825541129) (lf 107214598438966) (lf 8707746011679214305340) (lf 3825541129)) (node (lf 7047012421) (lf 11677581358) (lf 7047012421) (lf 7047012421)) (node (lf 108807751488355205487820840) (lf 990893079467360312) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887652997285959254020) (lf 3457353) (lf 8117459186528457113620) (lf 9887652997285959254020)) (node (lf 3154468903) (lf 954848888546885648) (lf 8707908153360427843666) (lf 3154468903)) (node (lf 51133264076883) (lf 963875879145553984) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 1062964973599031378) (lf 16846332147) (lf 16846332147))) (node (node (lf 84626873552489231146975240) (lf 3473785) (lf 891820483057057828) (lf 84626873552489231146975240)) (node (lf 135802102669479) (lf 819747494782369816) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 846753702135431180) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554745) (lf 8117315064743311228936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1564827) (lf 954852741669879836) (lf 8707755008982864412714) (lf 1564827)) (node (lf 68723839311901) (lf 94569274638376) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752254075040) (lf 120952655151140) (lf 140752254075040) (lf 140752254075040)) (node (lf 9445872513900345131196) (lf 8707908112678497615880) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 846758097832935444) (lf 2617368583)) (node (lf 32438747488267) (lf 1135012670153392192) (lf 8707854098070271393852) (lf 32438747488267)) (node (lf 12175328513094792527882) (lf 1116988373153480750) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 1098983325056270396) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 3277139) (lf 9003074038853966594068) (lf 95667109314694)) (node (lf 3154485289) (lf 954857684640038928) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045637) (lf 981901274516242516) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681428) (lf 1098999263142862940) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12550627467) (lf 3539327) (lf 1062960569982205988) (lf 12550627467)) (node (lf 66524279136281) (lf 11677319192) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 1062926485121916940) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 6936804508817045258248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 319523) (lf 981891932425502760) (lf 9002902918560800620594) (lf 319523)) (node (lf 1135012671898730652) (lf 138549740404776) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 945847187588923430) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 891789696731217932) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2751668233) (lf 3162419) (lf 9002776801278559600660) (lf 2751668233)) (node (lf 1417261) (lf 981902377450422358) (lf 8560235113882099269700) (lf 1417261)) (node (lf 1613965) (lf 12885540928) (lf 1613965) (lf 1613965)) (node (lf 13429788191944845590572) (lf 1098986074036666436) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013756563) (lf 3277149) (lf 891806189405683748) (lf 12013756563)) (node (lf 4362412049) (lf 638992) (lf 4362412049) (lf 4362412049)) (node (lf 134704738771141) (lf 860288693024784392) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982748884) (lf 8707493781512778776584) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 103914386186381) (lf 107215269134352) (lf 7231889380094826070054) (lf 103914386186381)) (node (lf 136352328261800) (lf 1116992771199516696) (lf 136352328261800) (lf 136352328261800)) (node (lf 51133398294557) (lf 909832138022010900) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 8560136001704948105224) (lf 16846119099) (lf 16846119099))) (node (node (lf 88859811120685952419553314) (lf 1135001675037114412) (lf 7969876246530466807864) (lf 88859811120685952419553314)) (node (lf 106115557171361) (lf 9150368781461153497132) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693605) (lf 891806191083634730) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 7231889365801174908940) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 7231925394598193938444) (lf 286725)) (node (lf 127005338443943) (lf 864786790463569966) (lf 7748524324844804292664) (lf 127005338443943)) (node (lf 1153027620231151776) (lf 116559775957036) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443580645) (lf 990885382885965866) (lf 16443580645) (lf 16443580645))) (node (node (lf 92368171745412) (lf 3359031) (lf 6936804515414115024916) (lf 92368171745412)) (node (lf 33538124898341) (lf 1135024764781297750) (lf 9002983993249698086980) (lf 33538124898341)) (node (lf 14832672909) (lf 136352327729216) (lf 14832672909) (lf 14832672909)) (node (lf 16980484325) (lf 945864779774967878) (lf 16980484325) (lf 16980484325))) (node (node (lf 46731190542357) (lf 3162467) (lf 1062942977795899428) (lf 46731190542357)) (node (lf 11216124835161132335144) (lf 16643981328) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 134705007206549) (lf 891787499385962504) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986798647) (lf 6936642379230459625480) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506840682645) (lf 117660831105040) (lf 8117396146029278461990) (lf 121506840682645)) (node (lf 94902964506261946789871642) (lf 963886874261880856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1567320846287716380) (lf 972858889748545556) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727732019293) (lf 7748515291257270468616) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1204363) (lf 3490065) (lf 8560136003903971360780) (lf 1204363)) (node (lf 3825541159) (lf 16912449603) (lf 8707836081472738623544) (lf 3825541159)) (node (lf 1026937276495052932) (lf 7896161321232462676012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 1098976173398679602) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3260741) (lf 8560136008302017871892) (lf 11476787339)) (node (lf 103915460059277) (lf 105557411430416) (lf 8560280150977884684358) (lf 103915460059277)) (node (lf 133605361361107) (lf 16912449648) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194665) (lf 1044946177043005514) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838921751) (lf 3482023) (lf 1062950674377408548) (lf 5838921751)) (node (lf 8929061901273685835922) (lf 981901273039798288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 666609717040283660) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305946681) (lf 972852292208590856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221199) (lf 13087146008) (lf 9003074048749571244070) (lf 221199)) (node (lf 9224227824150619963546) (lf 116558702215196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 107764957872164) (lf 16980353181) (lf 16980353181)) (node (lf 139105067049149) (lf 8707773004689676255240) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8560262104693537964044) (lf 4630814725)) (node (lf 128105521160359) (lf 107214866595898) (lf 8707755018878469062716) (lf 128105521160359)) (node (lf 7047159877) (lf 7084369475098456277038) (lf 7047159877) (lf 7047159877)) (node (lf 128108541542568) (lf 882808887433527356) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95118293049477) (lf 3260747) (lf 7969939277134040809492) (lf 95118293049477)) (node (lf 61026049810471) (lf 864783491727163408) (lf 9003056061838852423768) (lf 61026049810471)) (node (lf 64327672045651) (lf 963875880890449984) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 990910671653404760) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107194376) (lf 3375485) (lf 1044942872669356068) (lf 84628054252200188107194376)) (node (lf 7010591510958326464662) (lf 783720896249823256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 909832137485139980) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283609) (lf 7231889363602151653384) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1318945) (lf 1116999920441557020) (lf 7748461271151486107698) (lf 1318945)) (node (lf 106115557187741) (lf 9150359772062875484200) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 134153237332004) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 7231790286609372577804) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 990873288056274964) (lf 13355786375)) (node (lf 102816082665643) (lf 119857706909774) (lf 7748524331441874059332) (lf 102816082665643)) (node (lf 1663173) (lf 116560447045686) (lf 1663173) (lf 1663173)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035172900632860393480) (lf 3424599) (lf 891803990382395428) (lf 10035172900632860393480)) (node (lf 3154452497) (lf 11677319184) (lf 3154452497) (lf 3154452497)) (node (lf 119311307530437) (lf 107764958093380) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641320661) (lf 1099005860212703327) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 33537319477269) (lf 107212852920336) (lf 1098993765584617508) (lf 33537319477269)) (node (lf 11511308769138242404392) (lf 12482723864) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 121510733439131) (lf 860278798225293332) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 7969822176946659196936) (lf 8389615707) (lf 8389615707))) (node (node (lf 1466531) (lf 13087637548) (lf 8707908135768241799218) (lf 1466531)) (node (lf 532543) (lf 864783494948585512) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 1044940128051331110) (lf 1925283) (lf 1925283)) (node (lf 1153058960071049406) (lf 1044912086343516172) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7305739392490930634764) (lf 155659)) (node (lf 127005875364007) (lf 13087719478) (lf 8707755016679445807160) (lf 127005875364007)) (node (lf 581699) (lf 138550008840236) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1098983323848310826) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3506491) (lf 7748461254658811691028) (lf 1006739467)) (node (lf 59927477723179) (lf 1117012567442522202) (lf 8707908145663846449220) (lf 59927477723179)) (node (lf 12322920488879339945998) (lf 917582) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135037413930598572) (lf 990900776048754758) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981046451145187332) (lf 3342691) (lf 990889780730806308) (lf 10182981046451145187332)) (node (lf 63225878470707) (lf 963870381587218448) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002018649834406036) (lf 945830694914506760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130775) (lf 7969660047360073564168) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572181645) (lf 136352529055760) (lf 7305757421183091310630) (lf 121506572181645)) (node (lf 94905178124557991190806554) (lf 6346436651858344083484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 1044916484390510612) (lf 16980353243) (lf 16980353243)) (node (lf 70926889492573) (lf 8707745983091911983112) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597587) (lf 3326229) (lf 7748515293456293724172) (lf 1597587)) (node (lf 57727112241161) (lf 100066497511478) (lf 9003002001051137835064) (lf 57727112241161)) (node (lf 5302181895) (lf 9298113870836938735660) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 891817741928415288) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3211591) (lf 7748515297854340235284) (lf 13624500363)) (node (lf 103365704237196) (lf 136347495104528) (lf 9003056051943247773766) (lf 103365704237196)) (node (lf 133605361344659) (lf 864791191529979958) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255348851) (lf 1098989372571549770) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429642887) (lf 3309941) (lf 909830483788398628) (lf 14429642887)) (node (lf 65424633258023) (lf 1117010363385823248) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 860280996711710732) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 1098953083654012936) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614215221262) (lf 13087506460) (lf 7969822195638356869162) (lf 86441664369572614215221262)) (node (lf 35738222026781) (lf 7084369465202851627036) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 111063492804644) (lf 778331) (lf 778331)) (node (lf 141304224653501) (lf 9002956938666584981512) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 9003001976861882023948) (lf 10000375941)) (node (lf 127555698237606) (lf 981886984287633466) (lf 7969939299124273365052) (lf 127555698237606)) (node (lf 1477229060987322376) (lf 7896071250339426730030) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1925227) (lf 945860937725395004) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 3440975) (lf 8117540251321749930004) (lf 774704907278172292)) (node (lf 131403384971407) (lf 1134999473395925008) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 963886874261880910) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 1098997069152944216) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 3539325) (lf 972886377069330468) (lf 6107389979)) (node (lf 9076653868811560468630) (lf 94563234840600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 972882532268441612) (lf 8120901657) (lf 8120901657)) (node (lf 136905641107641) (lf 8707628889501600137224) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214797329) (lf 13087604776) (lf 8560136024794692288562) (lf 2214797329)) (node (lf 139100906021021) (lf 783718701655769128) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 860290894061338662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974959) (lf 8707529812508821061644) (lf 974959) (lf 974959)))) (node (node (node (lf 13355901063) (lf 3326251) (lf 6789149498030877360148) (lf 13355901063)) (node (lf 102816082649227) (lf 138551552344142) (lf 8707755023276515573828) (lf 102816082649227)) (node (lf 14832722117) (lf 138550679928886) (lf 14832722117) (lf 14832722117)) (node (lf 9224444023324234301610) (lf 972885278027612228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570453523) (lf 3391835) (lf 990883183660941348) (lf 5570453523)) (node (lf 7583686673) (lf 963865983540641808) (lf 7583686673) (lf 7583686673)) (node (lf 121510330785941) (lf 860268901815189512) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641205973) (lf 630578717038575624) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 51131384569869) (lf 1335312) (lf 1044956066809085988) (lf 51131384569869)) (node (lf 136901614297257) (lf 14362001432) (lf 136901614297257) (lf 136901614297257)) (node (lf 1126020867820241098) (lf 860288693830090772) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16980599019) (lf 9002839845076273135624) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348921001831055364) (lf 954857689941966892) (lf 7969840217733447778360) (lf 10773348921001831055364)) (node (lf 1581247) (lf 981877085260431400) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 1098983323579875366) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 6936723446222775697420) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 8117396131735627300876) (lf 1138821)) (node (lf 8486285992611741450374) (lf 14228676692) (lf 8707773031077955321912) (lf 8486285992611741450374)) (node (lf 1630403) (lf 7896026213243641315372) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 891810589130145842) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033287691) (lf 3408193) (lf 8707691946493453205524) (lf 5033287691)) (node (lf 7315234853) (lf 138551552344176) (lf 8560199086184591867974) (lf 7315234853)) (node (lf 102158438020456222141603906) (lf 136353669906516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584210991) (lf 1062958370959122502) (lf 7584210991) (lf 7584210991))) (node (node (lf 954848892909928580) (lf 3195245) (lf 846777889042399268) (lf 954848892909928580)) (node (lf 11289920815357025861650) (lf 954868679756480528) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761367) (lf 990866691188293640) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 9002677715489687502856) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117288054694580748428) (lf 107214597963800) (lf 7969876236634862157862) (lf 8117288054694580748428)) (node (lf 103916399583387) (lf 774704905331245084) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 105014500835364) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 7969885227341442498568) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3473689) (lf 8707745985290935238668) (lf 1409359877)) (node (lf 31338833158153) (lf 981884785264377910) (lf 7969876248729490063420) (lf 31338833158153)) (node (lf 126457193447558) (lf 100067235512366) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121098345) (lf 945860937456959544) (lf 8121098345) (lf 8121098345))) (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 9002893894868871446548) (lf 80999653353768227677749252)) (node (lf 1062952877763674252) (lf 10469212176) (lf 9002984000946279481426) (lf 1062952877763674252)) (node (lf 8929206032956583854226) (lf 864793390553235514) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 990907373118521426) (lf 8255332403) (lf 8255332403))) (node (node (lf 48929945329673) (lf 3408249) (lf 1044938474622779428) (lf 48929945329673)) (node (lf 101717107957911) (lf 774711497837576216) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270018969750) (lf 860288693293219852) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113643749955257345633878072) (lf 7305658325498614562824) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1564833) (lf 864780749122306076) (lf 8560172049193664806954) (lf 1564833)) (node (lf 68723570860061) (lf 864776897878818844) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810593) (lf 118760074313764) (lf 1810593) (lf 1810593)) (node (lf 139104664395965) (lf 8560280116893024223240) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3326245) (lf 765693303332306964) (lf 1105927)) (node (lf 127555698237576) (lf 1135009371618508858) (lf 8707836083671761879100) (lf 127555698237576)) (node (lf 58829979639883) (lf 8043735274921919152174) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 1044940129527726140) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3162451) (lf 8560280123490093989908) (lf 5301985295)) (node (lf 1071961176664260750) (lf 837764092583575568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 117655261069390) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 1062970471157170268) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14698127515) (lf 3441023) (lf 1098987168514752548) (lf 14698127515)) (node (lf 66524816023607) (lf 94565516541976) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885015) (lf 1044940126306500620) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 7305712368694143107080) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319069) (lf 107213658636328) (lf 8560172053591711318066) (lf 1319069)) (node (lf 139100905906333) (lf 116559507521576) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876163) (lf 891803992060379174) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 828739301008506892) (lf 2105583) (lf 2105583)))) (node (node (node (lf 22541666230281) (lf 3244337) (lf 9002758786880050085908) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 116559172206676) (lf 8560199085085080240196) (lf 8633859947400709554314)) (node (lf 15906463885) (lf 12483166266) (lf 15906463885) (lf 15906463885)) (node (lf 110016824881924623630630956) (lf 1044942872669577284) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161191059) (lf 3178845) (lf 828755793682972708) (lf 14161191059)) (node (lf 4362444817) (lf 12214255632) (lf 4362444817) (lf 4362444817)) (node (lf 121510599237829) (lf 860278797419986952) (lf 121510599237829) (lf 121510599237829)) (node (lf 1135043461982863572) (lf 7305541231908302716936) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 86322065875085) (lf 102265520603152) (lf 1099005860212703268) (lf 86322065875085)) (node (lf 136352328261814) (lf 16912449560) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126020317460381850) (lf 882786897200971796) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846315707) (lf 7748479262460251439112) (lf 16846315707) (lf 16846315707))) (node (node (lf 30239724199943) (lf 981891932693938220) (lf 7305793459875714990136) (lf 30239724199943)) (node (lf 1581121) (lf 6715398563727063498796) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 882810541734133802) (lf 7047258149) (lf 7047258149)) (node (lf 2105597) (lf 8707610877302113878028) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 7231970430594467725324) (lf 1138823)) (node (lf 2751782949) (lf 1335408) (lf 8707809059874974351416) (lf 2751782949)) (node (lf 11953940565910645915652) (lf 7822284272944942678060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 1044940128856637490) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3522881) (lf 7453331363877431509012) (lf 9597722763)) (node (lf 33538124849165) (lf 94560952975376) (lf 8117540278809540624454) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 14630649946) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 131407344877742) (lf 972888583004946506) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 116558702747780) (lf 3342701) (lf 945857082320945188) (lf 116558702747780)) (node (lf 837769598262853778) (lf 1135012667535654928) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 1062924286098661384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 828737101985251336) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615890572) (lf 116561319460888) (lf 8117477210822571278374) (lf 8117414157133615890572)) (node (lf 138001260044443) (lf 783712104586002460) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353237) (lf 105015708942372) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245805) (lf 9002902895471056437256) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 8707754992490189996044) (lf 2483134469)) (node (lf 7046897705) (lf 1116999922186387510) (lf 9002893916859104002108) (lf 7046897705)) (node (lf 4765294601) (lf 116559910174766) (lf 4765294601) (lf 4765294601)) (node (lf 136904835915945) (lf 1044936275599810616) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652997286160605188) (lf 3490121) (lf 8560181044298291658772) (lf 9887652997286160605188)) (node (lf 7449468971) (lf 85769423388688) (lf 9003056058540317540434) (lf 7449468971)) (node (lf 48933972369477) (lf 981890277923471424) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 1062964968028889170) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054144109948558278664) (lf 3506553) (lf 909834881834975268) (lf 84628054144109948558278664)) (node (lf 100617327796375) (lf 864783491727163416) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 882810539720867852) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 8560036922513145774088) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237135) (lf 954870333855924252) (lf 8707773023381373927466) (lf 1237135)) (node (lf 68723570745373) (lf 6862963506918730334248) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 127556167467044) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 9003056017858387312648) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 882786895388770324) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 116559171977294) (lf 9003002003250161090620) (lf 90067113590792198824411146)) (node (lf 12175328519691862294538) (lf 1135002771931398190) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 1098981670956818492) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973581) (lf 3293523) (lf 765703198936973348) (lf 1140973581)) (node (lf 4362461229) (lf 981879282806915088) (lf 4362461229) (lf 4362461229)) (node (lf 51132995510293) (lf 1117009263874408532) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 1062977068226936936) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14698111115) (lf 13086515224) (lf 1098989367538040868) (lf 14698111115)) (node (lf 35737953443865) (lf 819750793317302296) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398278219) (lf 1098983321835044876) (lf 51133398278219) (lf 51133398278219)) (node (lf 9187586568371679461560) (lf 7231952413996934955016) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 352291) (lf 107213658914856) (lf 9002920932959310135346) (lf 352291)) (node (lf 9298023808194401632412) (lf 7084369471799921393704) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892547) (lf 972882534013272102) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 909804095509135372) (lf 2056383) (lf 2056383)))) (node (node (node (lf 79790579942186610048679940) (lf 3195187) (lf 6936777493816350752788) (lf 79790579942186610048679940)) (node (lf 3020251173) (lf 981902379597906006) (lf 9002956971651933814852) (lf 3020251173)) (node (lf 1941725) (lf 116561118134336) (lf 1941725) (lf 1941725)) (node (lf 13429788193594314358828) (lf 1098986069003329604) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161240211) (lf 3293533) (lf 909820588183601188) (lf 14161240211)) (node (lf 7583834153) (lf 14227767312) (lf 7583834153) (lf 7583834153)) (node (lf 119311307415701) (lf 828737104602660872) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 9002641686692668473352) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230797) (lf 10939383824) (lf 9002812839971183280166) (lf 121506572230797)) (node (lf 1531963) (lf 864793387331960856) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 909808494965243924) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 8707709954294892953608) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88859811084653856798556166) (lf 1135014320024813612) (lf 8117450199120411656248) (lf 88859811084653856798556166)) (node (lf 141300197728441) (lf 100067101294636) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 909832139498405930) (lf 7852564549) (lf 7852564549)) (node (lf 2105537) (lf 7305676342096147333132) (lf 2105537) (lf 2105537)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 9002812825677532119052) (lf 548869)) (node (lf 100616656707719) (lf 107214061289518) (lf 7969885253729721565240) (lf 100616656707719)) (node (lf 1153027620231119008) (lf 117659287601196) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 1044940128319766570) (lf 15638241477) (lf 15638241477))) (node (node (lf 11275411590) (lf 3506487) (lf 7231952420594004721684) (lf 11275411590)) (node (lf 24741897609229) (lf 1135024766928781398) (lf 8560280149878373056580) (lf 24741897609229)) (node (lf 15906414733) (lf 138551351017536) (lf 15906414733) (lf 15906414733)) (node (lf 139104127590573) (lf 972886383981690950) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981046451145187346) (lf 3228003) (lf 1098971775351734308) (lf 10182981046451145187346)) (node (lf 11216124825265393434640) (lf 16912449552) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134704470204565) (lf 909832137216704520) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 7231790284410349322248) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914654638221) (lf 119859854393360) (lf 8560118003799113007142) (lf 103914654638221)) (node (lf 94905178124558541550665770) (lf 1117009263874179096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567320846287667228) (lf 990896931314827284) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 68727732019261) (lf 7969876220142187741192) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1335435) (lf 3178773) (lf 8707709956493916209164) (lf 1335435)) (node (lf 2751782921) (lf 16913031292) (lf 9002983986652628320312) (lf 2751782921)) (node (lf 1630279) (lf 8043735273822407524396) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 860290895269298232) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3293509) (lf 8707709960891962720276) (lf 13624270987)) (node (lf 130304812884139) (lf 116553869885456) (lf 8707854103567829532742) (lf 130304812884139)) (node (lf 133605361377491) (lf 138555109113976) (lf 133605361377491) (lf 133605361377491)) (node (lf 8657969261) (lf 1044946171204460618) (lf 8657969261) (lf 8657969261))) (node (node (lf 12282159251) (lf 3506545) (lf 1098979471933243428) (lf 12282159251)) (node (lf 1499191) (lf 116555749425168) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 105012755988492) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926621024313) (lf 990866690986508296) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 516123) (lf 136352529055768) (lf 9002812842170206535722) (lf 516123)) (node (lf 9224227823600260169882) (lf 10469900316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 107758515421220) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719085) (lf 7969939270536971042824) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 8707836057283482812428) (lf 9463472261)) (node (lf 128104447402121) (lf 954865386523361338) (lf 9002902924058358759484) (lf 128104447402121)) (node (lf 5973254153) (lf 819750797209681966) (lf 5973254153) (lf 5973254153)) (node (lf 1117020816129425576) (lf 891816086688284732) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10537246853) (lf 3293515) (lf 8117513229723985657876) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 954855485616750608) (lf 9003074076237361938520) (lf 91277957943849737030778894)) (node (lf 51132995624981) (lf 9150548936441364922432) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 1044953867785855064) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 3391869) (lf 1062957271447273508) (lf 1269787)) (node (lf 9076653869361651925158) (lf 11543085080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 909804096918732812) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283577) (lf 7305676339897124077576) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214830105) (lf 1134996726765027356) (lf 7969822200036403380274) (lf 2214830105)) (node (lf 139101174472891) (lf 9297933724652820332584) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 134148203995172) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 7748299120674179547148) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 1044916484390027284) (lf 11208351879)) (node (lf 96218878664843) (lf 119859854393422) (lf 7969885260326791331908) (lf 96218878664843)) (node (lf 1810635) (lf 117659958689846) (lf 1810635) (lf 1810635)) (node (lf 16846250187) (lf 945863686705791044) (lf 16846250187) (lf 16846250187))) (node (node (lf 1204243) (lf 3490135) (lf 909818389160312868) (lf 1204243)) (node (lf 7583686697) (lf 819750793317302288) (lf 7583686697) (lf 7583686697)) (node (lf 134704738771155) (lf 118760074371160) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 1099008064269221996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 33537050976269) (lf 107213658325008) (lf 1044953867785797668) (lf 33537050976269)) (node (lf 11511308765289750265880) (lf 12885426200) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138003407855819) (lf 747678908379611156) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 8117396129536604045320) (lf 8389615675) (lf 8389615675))) (node (node (lf 10773096719422698307588) (lf 819749701120606252) (lf 9003056040948131495986) (lf 10773096719422698307588)) (node (lf 516155) (lf 9150449844055423057960) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1044926379995160614) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 1062926485121433612) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 286739) (lf 3326211) (lf 7453313345080875483148) (lf 286739)) (node (lf 127005338427527) (lf 13087752250) (lf 9002902921859335503928) (lf 127005338427527)) (node (lf 614467) (lf 7084369473998944649260) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 1098971775352168490) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 2885787659) (lf 3277117) (lf 7969822183543728963604) (lf 2885787659)) (node (lf 59926403964941) (lf 1135026965952036954) (lf 9003056050843736145988) (lf 59926403964941)) (node (lf 12322920488879339913230) (lf 16643981390) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 1044943978019749958) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 3211625) (lf 1044932977064558628) (lf 117108525670547)) (node (lf 11289668611578869858322) (lf 100063074762768) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9002984002601856041108) (lf 972882532000006152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 8117233999950018412552) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730837) (lf 138551552344080) (lf 8707709970787567370278) (lf 121508719730837)) (node (lf 103916399648939) (lf 92369446043676) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 1062954525352886292) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 9002893888271801679880) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 7969876222341210996748) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 107214598160438) (lf 9003056044246666379320) (lf 3825541157)) (node (lf 98531217821735768159698950) (lf 9150548925446248644652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 891813887665029176) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 7969876226739257507860) (lf 7453250302387237781643)) (node (lf 129754989961386) (lf 756690501989793808) (lf 8560280153176907939914) (lf 129754989961386)) (node (lf 8929206034056162730178) (lf 9150449851752004452406) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 1098989367538212938) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905047) (lf 3342709) (lf 945859281344233508) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 136347495825424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068102) (lf 765688908842614796) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 113643749955258445950812216) (lf 6789149491433807593480) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319067) (lf 819744752848519196) (lf 8707691958588081111082) (lf 1319067)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 111057050353700) (lf 778327) (lf 778327)) (node (lf 141304224522429) (lf 8117540244724680163336) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 8707908114877520871436) (lf 13221601413)) (node (lf 127554691580040) (lf 102265521045562) (lf 8560235109484052758588) (lf 127554691580040)) (node (lf 1477237858288320520) (lf 864786793483468846) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 7449976939) (lf 972882535489667132) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3457359) (lf 8560262109091584475156) (lf 1171471)) (node (lf 131403384938639) (lf 783720896249823248) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076869) (lf 981901273039798350) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306159701) (lf 1098997064119607384) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537361555) (lf 3359103) (lf 990900775847247908) (lf 10537361555)) (node (lf 1515577) (lf 954857684640038936) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495457816) (lf 972854491702034444) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 141303956185305) (lf 6789203534629336137736) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4362346521) (lf 819747502097350696) (lf 9002857882564526833714) (lf 4362346521)) (node (lf 106115557073053) (lf 100066832859176) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892581) (lf 882810541465698342) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 9002677717688710758412) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 6936723450620822208532) (lf 13356032135)) (node (lf 129205167055019) (lf 963886879429279828) (lf 9002902928456405270596) (lf 129205167055019)) (node (lf 15906463941) (lf 105565599039546) (lf 15906463941) (lf 15906463941)) (node (lf 1941613) (lf 990899682979577924) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3440987) (lf 1044926379994693668) (lf 10134659219)) (node (lf 4362444841) (lf 95665028186128) (lf 4362444841) (lf 4362444841)) (node (lf 134704470319301) (lf 666607518017028104) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 6789032397843495747592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85835946946058649289785356) (lf 1597456) (lf 1062970465587003428) (lf 85835946946058649289785356)) (node (lf 136902151184553) (lf 14630469656) (lf 136902151184553) (lf 136902151184553)) (node (lf 990912328639266970) (lf 860290892853379092) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980599003) (lf 7231970428395444469768) (lf 16980599003) (lf 16980599003))) (node (node (lf 10773348923200854310916) (lf 954870334929666092) (lf 8117414170323392626744) (lf 10773348923200854310916)) (node (lf 1564859) (lf 1116985074618597416) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 1098969576328912934) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 7231871351402665394188) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 8560117989505461846028) (lf 1204357)) (node (lf 8486322021408760414342) (lf 14362632278) (lf 9002920936257845018680) (lf 8486322021408760414342)) (node (lf 1663171) (lf 9150404810258172526636) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 945860937054306354) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885902347) (lf 3440961) (lf 9002839851673342902292) (lf 2885902347)) (node (lf 4094009357) (lf 1135043458626453624) (lf 7969939304621831503942) (lf 4094009357)) (node (lf 102157552558725185994768402) (lf 138552693194836) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7449731119) (lf 1098987173548294214) (lf 7449731119) (lf 7449731119))) (node (node (lf 116558702747794) (lf 3244397) (lf 882806686598234148) (lf 116558702747794)) (node (lf 102816619585683) (lf 963875879145439248) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 1044940126038065160) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 747672307484622856) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939732) (lf 107214866432024) (lf 8117450189224807006246) (lf 8117414157133615939732)) (node (lf 138001394393259) (lf 9297933718055750565916) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 91265840758820) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 8117459179931387346952) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 9002893890470824935436) (lf 2483101701)) (node (lf 57728185999397) (lf 981891933365026870) (lf 8117450201319434911804) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 102266258800686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161833) (lf 972882535221231672) (lf 7584161833) (lf 7584161833))) (node (node (lf 9887652990688889487364) (lf 3375433) (lf 7748524305053594992660) (lf 9887652990688889487364)) (node (lf 129754989961356) (lf 837755296490422288) (lf 8560280157574954451026) (lf 129754989961356)) (node (lf 8929206034056095482002) (lf 8043735281518988918842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 1044950575089516626) (lf 7718199347) (lf 7718199347))) (node (node (lf 48932092846101) (lf 3424633) (lf 1062952873400696868) (lf 48932092846101)) (node (lf 135802102669491) (lf 783718697226534936) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108003719927611542) (lf 828739303625916428) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775554793) (lf 7453232278088559411208) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269911) (lf 89620667285532) (lf 8707746001783609655338) (lf 1269911)) (node (lf 35738221912093) (lf 954848890426392604) (lf 35738221912093) (lf 35738221912093)) (node (lf 2105561) (lf 118753631862820) (lf 2105561) (lf 2105561)) (node (lf 139104127525053) (lf 8707854069482969071624) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 801722100888141844) (lf 2617319431)) (node (lf 1400875) (lf 1135014320964337722) (lf 9002983988851651575868) (lf 1400875)) (node (lf 12175328519692063694914) (lf 954858786031042606) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266891) (lf 1062954528037240892) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222795) (lf 3195219) (lf 9003001981259928535060) (lf 11745222795)) (node (lf 1071961176664227982) (lf 864785690750451728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 119854284357710) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582389332) (lf 1062970465587028060) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550627475) (lf 3473791) (lf 990902974870536228) (lf 12550627475)) (node (lf 31339772715033) (lf 1116987273641295896) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885013) (lf 1044912086343999500) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 7969795155348894924808) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1581217) (lf 954870334661230632) (lf 9002893911361545863218) (lf 1581217)) (node (lf 864795044787617948) (lf 11275206696) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876131) (lf 909818390569893926) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 846753699786424332) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1677860873) (lf 3309873) (lf 6789167512429386874900) (lf 1677860873)) (node (lf 8633913990596238000266) (lf 116561319690324) (lf 7969939303522319876164) (lf 8633913990596238000266)) (node (lf 1810629) (lf 136351925076026) (lf 1810629) (lf 1810629)) (node (lf 13429734148749317144620) (lf 1062957277017636932) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013723795) (lf 3195229) (lf 846770192460890148) (lf 12013723795)) (node (lf 7583834157) (lf 12482723856) (lf 7583834157) (lf 7583834157)) (node (lf 134705007239381) (lf 747672311309844488) (lf 134705007239381) (lf 134705007239381)) (node (lf 1117027414004498644) (lf 7969624018563054534664) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 103914386186389) (lf 107214866432016) (lf 1099008059235991588) (lf 103914386186389)) (node (lf 136351858475176) (lf 864791188308672536) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810525) (lf 891817739512496148) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 7969840191345168711688) (lf 16846250203) (lf 16846250203))) (node (node (lf 56628540203047) (lf 94565516541987) (lf 7453367412465659838520) (lf 56628540203047)) (node (lf 4362575929) (lf 7084333445201925619756) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 882798991828877354) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 6789167508031340363788) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 7305757406889440149516) (lf 1204359)) (node (lf 31338833174565) (lf 917571) (lf 9002956965054864048184) (lf 31338833174565)) (node (lf 15369674949) (lf 864785693971841068) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 1044932977064927282) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3547567) (lf 7748479269057321205780) (lf 10403029131)) (node (lf 59927477723173) (lf 95660598820880) (lf 8560262136579375169606) (lf 59927477723173)) (node (lf 120410953392339) (lf 136354072559706) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946281) (lf 972888576562495562) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 3285391) (lf 972878680487821348) (lf 1237015)) (node (lf 1089973376620322978) (lf 116553870327824) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215052822) (lf 1098983321566609416) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295481) (lf 846751500763168776) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 270359) (lf 117658683621400) (lf 8707809049979369701414) (lf 270359)) (node (lf 7010609527555859234970) (lf 100066027552796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832803997) (lf 103358321360932) (lf 14832803997) (lf 14832803997)) (node (lf 139105067245789) (lf 7969903241739952013320) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 8560199054298754662412) (lf 4630618117)) (node (lf 7046766601) (lf 1135014320695902262) (lf 7969885255928744820796) (lf 7046766601)) (node (lf 7047159879) (lf 117659421818926) (lf 7047159879) (lf 7047159879)) (node (lf 136904835899561) (lf 1062954527768805432) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95118293049483) (lf 3162443) (lf 8707754996888236507156) (lf 95118293049483)) (node (lf 3154436111) (lf 774711497837576208) (lf 8560280160873489334360) (lf 3154436111)) (node (lf 64327403610195) (lf 8043735284817523802176) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 1098993770618060882) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107210772) (lf 3539321) (lf 945863679390810148) (lf 84628054252200188107210772)) (node (lf 135801968418983) (lf 954855485616750616) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603545) (lf 882782499154460684) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775456441) (lf 8707610875103090622472) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1564823) (lf 963859940924637212) (lf 8707836073776157229098) (lf 1564823)) (node (lf 11658900736126696767532) (lf 7084324435803647606824) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 876645) (lf 127550328922148) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 666609713080860684) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 909808493555646484) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 116561319460942) (lf 8707908141265799938108) (lf 90068884532267570048622626)) (node (lf 99740291233317385788735498) (lf 102266795671606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 891820491177246788) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973577) (lf 3342675) (lf 828753594659684388) (lf 1140973577)) (node (lf 3154485265) (lf 94565516541968) (lf 3154485265) (lf 3154485265)) (node (lf 64327672045589) (lf 1117010363386036310) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 1062977062656868447) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14698373275) (lf 117658683621443) (lf 990907372917112868) (lf 14698373275)) (node (lf 66524816023593) (lf 864786790262095896) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357961242) (lf 1098955282677751820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302006923448) (lf 7305739390291907379208) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 417827) (lf 1116999921246863400) (lf 9002956961756329164850) (lf 417827)) (node (lf 1135011022429847708) (lf 7896026211044618059816) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 972868785353195558) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 945832893064970252) (lf 2023663) (lf 2023663)))) (node (node (node (lf 92368171745412) (lf 3227955) (lf 7231925398996240449556) (lf 92368171745412)) (node (lf 4094009387) (lf 117658683834454) (lf 8117540277710028996676) (lf 4094009387)) (node (lf 1810573) (lf 117660629778496) (lf 1810573) (lf 1810573)) (node (lf 16980484331) (lf 909835989198389318) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161436819) (lf 3342685) (lf 972870983906312228) (lf 14161436819)) (node (lf 7583637521) (lf 14362001424) (lf 7583637521) (lf 7583637521)) (node (lf 134704738771093) (lf 882810539452432392) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147507) (lf 666607514057605128) (lf 8121147507) (lf 8121147507))) (node (node (lf 121508719730843) (lf 13086867472) (lf 7453313359374526644262) (lf 121508719730843)) (node (lf 33539064487979) (lf 963875879145439256) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 945860935041040404) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 9002857859474782650376) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120682653817520134) (lf 11678277678) (lf 8560172056890246201400) (lf 88859811120682653817520134)) (node (lf 869299194305118368) (lf 102266124582956) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564517) (lf 945860936517435434) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 7969759128750899150860) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p39130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc25b432f87d20cba9c7c41500d210da41dc94910754e363b6876b0bd508560f08214a5cb0784972538b87da1fec1b58406a7130fb420353638c0a1d2c32153618ede16643df535f809a4c54017535d8ed205341c4534b8b3e16ea9a2c6c901fe0c820cec6b90bd61c2c37b419b833606bc0ce53138b9a4d2c33d491789c203a408548078bea07b2400c5ed1002488c303911f23f60764022880703de2004911911f0c064d8a45fc1d9101b0a7c0f7480790a620344538807117e47b2403c853101a229c4278807122e2004911860723f6102c88f80450c0a489c30192250bda1e4414f841d0cf64d143299210917f2004911860723f618143019225117e404c205911f008a489c2f6933f083a423c25c804d03164c4c08d480190023d9488f823927124d7490885ed26be182c9128653052a07ac4278807122e4d849bbc6a50ce94d869af860b244a4d849bb92268ec3062c089475d8ec21f4c3ae5389806e447a9aed35d270f11948fd5385a6da213a9c1c16302254e064708951105d4d1627084db0992423c910921901ea4d129bfc44923f54d5e11c81eaa6ab1e3c33d53458baa174c25c84c926ad20069a292250c1647ec9aa8800a6fb08cc13e81eaa68b4d1488f53498baa173c21a53458cde20049b086330c1e4d149a4537b8b9a4d2e489894112094d2640092110146404c05691ad0caa4d240ec85ed26964d3e9a7884ea6cb1e3c26f86de900320049b291fb26f3012c040535b83b200f49ad53778f1e11dc91053738ca619da9b2d11f008a102c0ec9361244e17b49b98049211e4d9499f5373a23e01140ec880126c2489c2f685d70baa00bc9899365914e2034429823303d94c4e205933f083a423c26480f524314bfe32a828f0ced2006400936523da175c2e88e37223e00f480992ff235a0a949b98276a5ff200488f80632306088c9bb922503b60194903861300aa0aec97f9312a6ef182c88f804523f54d9640080632306076c2f6911f044601148fd860b244a4d9414f81e890af03340ba81810385200603191831002215a9bac43b23f54dce030805f00264da49b8c39503854dbe451936d9262245a9b4c1870199215e0ed85ed223e088c0f64801a23e015403292071096200442b80632306076c309822303fa4da49b5c2bb23594da603292070c26018c8c1884b1002215c02a81db044607f415c85d70ba209d49b2868924494d9603292070c26018c8c1884b1002215c02a81db044607fc1938905081a4d8431985ed0cde183c9b285cd0ca6119490853678f221b7a9b2c01f244e175c2e986b10642471a9a8c1630229218e9a88862a6c70a5491253618c1a4d7e8fd935d8baa173c21d8449240e3d9403284349013202449586de917f447c150803d244e07642f681ef081617b42ea85d31096214c400880d117e229c20e933f0972136c264908f2442486407a84b50ab6158c90880910ca611729adc2a103dd4d6638c812f06914d569aa9207087a4d047b25357a432158c25a53558b9e00a400e8434a6a722fc9a8c94111414d3e4038917268d4d360708f64a697447c01e81eea6930a2415091ad0142404a9a2c60b244a194c207911f0c1a489c2f685d3011600a40129345211e11ec80982a1269211dc910878f262e244c40088bf08ba156c2ae84b524314d2630592250ca6103c30692270bda140c278922124321e3c2ae9317260611729a2d34508f6404a9a3c6a50ced4d16020860b244a1834913808b03b20a8499c884f08ee201c910881902d202ea9a1c8bf1282212a9a0c01d002a020299fc5fd0086138420e533d8d8e1dec191533b899a03ac08553398bfe07ba99bc719025e14ca99ac10b26672144414c91f10514cc645f8941102d4cbe39b87430fc94cb60b480bca657048c380814326531ccc993c837120624f2992c4ff022d4c8e0d981b105ae1f7c1a5532187d2048438183310e6622144a88932823b1dbc2b84117823a005c08b531fa63e0a541498efaa63f3bb414d8f2a8113028406640878112004c043531d8c824c6e39e874f0fc919f63128245067201ac10b46798cfa16fc33c5319a62a044a98bc6530cf54c5607880ef03854c4e141930ca5b3181c30591728f870fcc16a47c18f821f443e1486183ca4b62408c81110c122ce48088b2a6034c044315311928222fa455c80111554c3e4a08862a61b0014000865504c14c2e3c8867a921f0334012811291b7202446d4805900a243a456c805115921f6461893111b1216642c894310f94c2622d9307918e21aa982c67b260722fc980c94112254bfe97c81fca5fb250c42c52fb8c0a181c8a442d187e60b42463c80d118d4be642c894310c94bde27e92f0a5eb3f643038fe4a5e7250442b52f188261092433c93110cd4bbe07a84e902354bb6094812d005d4bae0958127005d10161f68404a5d31dbc973c1550ae14b960378216a5c70f140e98404a5c303cc19046fb8fae1f5413382d48deb1bec2e986f4a0070a54149827d20054b7e8b4829b1fc14b768bb829b1fd14b6e96d84bb099e47e296dd1fb0986486296cc0f30d7e0c8296bc1b30372066296ac4db0986487a969c43b089211147ca41eb83b207aa968c06700d6070a578c2eb06022bc2967c04d02354b3625e84cf218d3bae9668eeb006600dc7df4eeba59a3bfc01e8eeaa59b00d401d80411dd9) (ReplayFast.packedGroup 6 0x250615093a09273010c9db49318cb24e52492c1b52645245e0209338900f07644034903808e4da2480c043122d23c60238082913f17d49be430f83be0c3a0f3c1d903cd097e0ee825e84c70774131426183ba098222fc40f08bd0cc61f4833083ff076c0ff41fb83b607ea0fec1db03f907e60ed81f888b7103c22d438787ce0e1a163c3eb058d07b60ec81ec83d307640f441ef83b207ba18ac1df06290c460ef831087f30f941fc441d8816107224cc411093110be206842e892b104424a449d8822127224bc411092d15862d68560891b16c42464845913e211244ec89f113906b648181ac907f240c41f48d19206234245ec90311e1209648188249123240c45e4837920620da008c891002121e6448887890ab224442a481f9122207a441c8911105202e480880a91fb240447e48eb920223aa40ec9011039237648088dc9247249449148cf924a233a45dc925117521be492886e91cb24e447248b9927222e2495c949128d23b64a488ec92132544484480f92a2203a470c95111c1232e4a888ca91172544445488592a2221248fc91f125523ee48f88fa911f247c4474889923e222247cc93111f1230e49888c290eb24c443a481992622062439c94310e524164a089048fff25043ff48d5928223523e7c9570f9d254e4ad87ce929f254c3e7490d92b21f3a485c9550f9d24264a787ce8b9b24242e64907920e1732482c9050b99212648685cc908f242c2e641ad908e06b2422c8490359210e42281ac901f210c0d64011901e0042405c80b0021200e40180108fff1ffc008480d83b217dc406438d87ce0e321c2c3e707090e261f3838887170f9c1c5455f8b5a157a28ec5af0a39146e2d7851a8a3f16bc28f448f8b62123a22cc40f08b11176207845c88af103c22b449b8822126a966c4d725994f861f793e0884b104c212440783ae101a9f6c1e127d92e0e0f18b82a7cb0fbc9f253c188324fd29cec60727394e4632c93c0a6bb1b249c8533f88164cfa9adc5fb26b54d2e0ea934aa69301949a4533d83ca4cf297bc3e726b94ba630392f68b33166497442d387e60b4a16cc3f305b109c60f1827084eb078c13a427383c609ca231c41708c54b860f292e0868f0fc41a3434b87e20d2a1a6c3f1069912be20c84ae874f0fbc1d343a187de0e821cfc3ef073d085e0f082168433078410c427783c609da18ec1e506390c860f28320896f106425b44b1883212c2108c1e104210d161f8834486930fc41a446fb81ae1bea971c3ef25c50c960f28324863f079418f432383ca0c8a13cc1e304f110de20a8436886b105421a4431882a10c2219c415086512d620c84b488030fb4200440387da100a1ffc3ed07fd502e20a940aa7af078c9eb53a583a64e929a2c1e526894d661f893588cfb078433e54198c0a1bca419c93910650b5610882170c520b52a0bc0f50235190e3028643282b176c3794887910e239e48188e6a827074c2025411905624b2a07c62d0c4a1d62a06c7e5059e070aa05c06f0c5e10daa04c0d901ae00baa03c2f105e62c62a02d405097e136426a90aca80b501426684c9215d501686284e124ed12ce20c84b2a807133493c54018c06191a420c89f10814ffe9ff8abf05ee2b229ffc2f506022f0a9fec14d0ed2124c2af53e18ee20e825eed3e1227e41742639142884b012c2124937927224da1acc35917ba2cf41aa8b3a97bb0d841ad8bdc86b30d8c1ac835f16ed4fee3128642a7f342d494284c124f94fde86b928b09964ae25bdc7d30fb21ee2259c6c909652d0e5bd8b42a0431064209850e995f054405f8192896703fc2594be1a0423f0c265901c9707105c33585ea87470fbc1d1407f80c601fa436c89110d92dee5bd835d06a62f825bdcbe706ae32ba5a1cb7b16860d445c153f581ea12d29f9c01b004601fa9f8d3eb27d94fbe00f807ea7db018c10b53eb8c5a18a43f253e984ca0e82189c1df062531461768c50a7cf106407a84b2a7cb1dc41d153e3a7c63ea42608faea7c7134c2638fa6a7c34f8483084c320c94f8626e84cb22bd4f7e20c84b2902b240440a53dd882a188c21a421383c2189410943a587de0e929edc3ef0ee20e929ecc15303314f5e33580ad04ed0b5e1f982d6a7ab0fb40e983fe84bb0774047825ca7a70b4c9e8c69b0d3217aa94fc1dd011e098a940d29f2502110c933529f889210f494f44078ffa101a9e7d30f102d4f369e693cf18c20d8463553cf86a60d6c64253cd96e62d8c1aa8b66a7971f643e8875ea79308fc1138ff2a78f1fa43cc53c587de1aec35f83a6a613103c32c930927814f0e01f93bca783077404d8262a77f1bd435e850aa77b17e420e48a79202229a415c90110550f4e3a684ff022e1bd41e9837aa77718243d986f2a7731ed427b86f4a76f102c0b4933f122e22a4416c89110594ed67d48fb909923e229d9d3b309be131c7d653b39f5213347dc53b18bb2176c3be53af8ba2174c3be52e58c5e4b929d6c6030c4a4e329d5c3ed0ffa075c20153a98fee1efa9d3c7fd03ae10129d2c3d30fee10129d1c7eb07f122fe2fb8037117d4c2e2fb930aa74317ec32a81dd011e4d6c130939fa61e212a9cec603228d4e6e9c687f30fc94e6639f87510fc94e5e09a84d902114e5604d826090f7250443d539385ce0bf45745291a72617fc2fd9290a727451c2fb9148a723)) (q (ReplayFast.packedGroup 6 0x132407a8dd8aa57092ca8b552987e20fb49e695172a32372435885ff0e3a086c02081ed10a2247c36e84e109be373c6f0c4771bc15466a8b821b07de0fc41f6831f268a525435f8dd91aca37b426680410bfe07b4428891f2a321c741ba93cd1b95549e0f795258dba548648f8850aa2f0fc4a8b83ed18c22f3c1f99520aa470144978552185c630d2a8bc3f107da0dc4a8b551f8c1a1092a8ec6b10db9546e3d983d8aa330fbc1f8831f0d561afc36e8deca9c70fbc1f880e701d20c746e448878e0e0494a7188870a3d545e1f695111b9554563038424aa271af49e05511aa220d441ab8b66aa232ce41a98bd2aa1f0fc41f68370aa1b1bac1ed550b8e9637b2a84c3f107e6018c10854dd8a8a5372a83c3e70ece2422a82c885112512ae2ed84350955540e0f181e105a512ae2558536a8a71b1ca29479b8ece1e6aa3cc02f281251e2a80c04103cd53fe37386ef27a153f63e182d704d208142f554fb82be1dec2b854f98fe61bac3ad54f78ff21d6aa7ac59f29e71fe4a7554f182921d9c1c454ef8b421fd434583cb0f7d53b638b834ca9d707542dd54e98ff2539e2cd85baa9cb0f3c20254e38e0e049419854db86de536aa70c2d727ea1f5497154df877a0ed460d54dd82461c0428e54db8ff64e224a6c3b512995366a6c823f0462448aa6ccf6904663c729afc0a103c64d7aa6bc70306b61cb2a6ac5452641534e1ad81210e060cc2a68c29b052a3f92a67c29b052a3f52a66d01905264492a65d1730526413a96fd2df052a0a4c82354c9825e14daa63c7010e5d531607e80f90385530e0258084a9830a6c8b754bf8afa1172a4dc3ef02a6070aa2ec07728b950ce2d49433293600baa5ec183262952ee050866104e952e61ea868b01960adaa5bc15327c9210e35f86f68c9716940ea93d88c9319242e7864a907b036410582d682df011c066413b893e14ca06fc14907ce072406f816f01ba038442188330275037e41e88391066203c06f813aa94f529c0ac831ca96b182437954b380ae07faa58c2d1037a0d32a57c0770285529e9a294a7063d52b63348276a9570c8c99e86c90ae152a63ec87130e324f9c2b854a78d8e15c2a52c0490101528e0938344a9434e5c040549f81960f249ec549d8b52053c087949b032e032c1ec549b829e043c0ca549982ee4e5aa4bc00901755256079831ca92704bc29a5491896e1442a2dc8cb11c2516c247548f85ae080c1058376a91b502416b548b8832105c2b741a58d1e0692a44c0490102521e00f8112a90b51fc0a1483b907605ba605cc0b1199234e42288d2a9070da49c487d30faa51d2a40c84102e525360a48767129a05caa3fc833108551f64208798a8f70134066547984ce1f0aa3bc0b1056151ce10082d305a21f7ca39544f891e1234309944f08b951d610082d728e706f41a5543f878650faa38c81f115151be3ee87bea8db01249cb802ea8d7141c978546982aa163c0cc546781e60462a32c5a325ad518e2e885e10ded518641f889aa87f51141328405035e06cca1f542f8fb650baa1ec1492879517e0a78151005d50f61da943ca8bb04840a1545b8f9a147aa2cc14f021e065a651c7d30fb21efa642c81f12392c1613c82b491e72c1447993a7190a0c0465154578fea1dc43df54558e221f92a29c6c30fc9514634582b6a89f231c423544d807e02eaa25c065010151263b7858d0f7d511e3ff884b03dd4f6e132942f03724f6aa22c2650fa21f541d281b9285d510e2d087bea8830994157543fa85e1f6c1d2543d8ece0e2aa1dc66104e550e630692f0912b24ac44a543791a22432605c8e50a3d23ce5828ca311e60be41808c0b079e32120d2c0cf034a5072a1ac103027950ce063811103295036229848ca7eb0b4416b869904ed23ce6518b0511e60be46054ca790aa22a264ac2690cd9323e1fc93f5028531de975834a97b3035424748f3994623cc1e88bd898d71dec2ba4ba988521c1c092851e8e0b08049e6469190f6241418987050d222422479cca311e6302c17c8b0491e7329c5d488f317b332141808b0496e71a4ca0648f397b20ea43fe81d727120f0c1a7836918ee2dcc63583e70292048458281c7191e01dc2d880d3108606b4422880f1066252c47988390286325429c85baa863005c190431b8eea055c18d83a6a85f09943e1542d82be15ca4a6c79b108321044a6542b829a1da41c54fff9ffe0a848df542984f20ac2a13c06304294f1e3128214993f1a4c2464c958aee162c2cd8c9f192a052c3b2855f02e213349e3542585424d6c9d6d3850cf52f6665193ad17b1508e0af877b0ae550860828170a83f1f7c29a541d8716095c3e1541b88a6122aa06c0d30919501e3028646a7fb1dbc2b953f98d2610a4247483b907620c29fac83711354fc6214844ea7d3011c9cb8082a7a7052c3b284930abd4ef646d88a4a76f1d942af53ad85fe2c129d1c86d10914e8627c8116a72f017c03081c2a72b06b4486440787da101a9c9c0ff0d920c8a9bec013003e046a9b4c3f32819215e026885685ab078416a536587e64f4a9aac1e127e14cae2a2932aa67350149fc532d806a4e5a991c03b26594c861ad9320a61317dc9b24b438bee4d524adc2ef280d25662d693fc92af026c984495587e64fa21acc3591685254617f9392929307849d6494787ca4e8a4a1c40b2779) (q (ReplayFast.packedGroup 6 0xfcc10982450fae1f841f68e172b831d6c9e64e178c0e0fc428083f30c4a086400f801307de14e497886410e3a1b7435583251c2d4ba6743850107e20fcc31282190026084c10d824719da01040f6884b10a6214446a882b114e247c99f8cff0c0e577c97884b909ca13d46858d130d5e03ac99d86df0afa126a743c3f10a020fcc109821b048e559c74395c10bfe4ba4ae68cff1a06574c0f68853114e107421c84db1a1e16cc68955cd9d0e57042ff83f10a020fcc109821b006e07b4ae0803725d23a1c2ff850107e20fcc3128219003e004c42988a72bc6573420e55e3909e4db4429881d006e17fc28095c92bc634f407095b9016d578e240846b08fe39dc7318e6f2bc31e3c98b52e99d0e14041f883f30c4a086400992e92bbf1f5c3f083f10a020fcc10982450d9a1d6c30395dd8c4a1902ae0c50107e20fcc31282190026084c12395671b5233c4ae08da525d211046da4e978f2a5582743c3f10a020fcc10982470c4a08640098e8725d2559caee8d1f1d2e110476655dd803e004c2838118abb30fbc1f995b09d0f3a1c28083f107e6189410c801f0026084c10d8245048e369467f80372b92079c429881d1c5233fc1f6811302c6576469e818b0196390caedc3f71801576607095b90171575e3a495cf8c0a1902743c3f10a020fcc10982472ace3a1cae78d1eaba3194c73f4e879d0e57442804e878c0a14043129567087a111cad58e86abab3664abc8dacaba7011401c8cf0aba30fc41f98213048e1814ab38d030c4a10e4ad58d0eab9f10f474b55cd89720462ae5c5e104f1572613d827d04e237d2ae3c605088256ac73555c587de0fc4aa383250d7e3afaadfc3f107da343cadf8d1eab870fc41f98213048e559c6d495c1887a33c2adfc749279956f607480eb1b36551c6d855bb8e3a1b72adcc08f012256de6fa95791cc556d60708d26ab67180c38e8640ab630adc156866104f156be03e843d2b5b03846a055ab8e921902ad4c3f107e6084c122824719f6559c21e8e2cab4f1c749e655a5a61e098aad1c35b06c2303aad0cad117e60ba4600556388761124681427187de0fc41f982732ac609c2acfce5f088633faaced59d0bea17cc6d2559d9ce618046de559b900a18eaaccc0ed0ffd565e1f783f101e60c92acad327027d312e18082ed18955446a888bceab27178437955919b7a10ec6d4558f8d7a03d427993deab1b004c00f8118ab17090ca84557faafe1954abc8df8ab130fbc1f883f3063e0c742ed801f0431561e1f783f11cf64cb4708558584f20abaac1c0a104f1560604780b6aaff559c21d8e7eaafb559c1f883f30c22184c10c80631a054d3e3298045269e07baabdc5d9043155e61f783f32aef19ac0568278aaeb00dc4034e178d621abc70c84e51c2d55ce42581e8aae3196422d556f806e00d46b0556d8ffe212c0f6556b8b6203540d6556991ba214a405c80b10a5559e1f883f32acb18bc0378218aac7176400e8218aac317ec0f79385262d557e04894bf017555760489550aab714840328436aab3026c32c845caaaf024405d5555914e1072aa9c1630efe0f72aa8c853103a02eaaa7c851123e1b62aa6c193090a065aaa5c6bd0de155263f39320aa8f0fbc1f8953981fe1b24192553580a24ba2a92c1e7103202daa8cc3ef07e654e260bcc2106a6305aa8bc3ef07e650ea6cac35506a60424a0886dc8a0314046ca550d83160f5aa85cc8329c70ba4620546b8bde4d1a996c6bf063d4a7e1d68c789bdb023c05d4de9804a04626eec77f0df137661bf8655253d206640c884e9b9f0fbc1f6950d022d3726028946a9acb0fc41f68cf58e9a0dd2280c3f107da14046ec95350a02545c6ec824919ea00dca8c8dc9043635946e7871d0e9637b42ff86b12a4a07b26e7c50107e20fb41ba4dcd8c0e4bc26b2d5471b9e1404a8b8dd9049233d401b821b0972359442981ed03ce17fc2fd82911bda37a46e6874b0f661bd26b2c4b90c0e20aca918ddd2a2e092467a83f107da3594a71932d2a160dd2aa3c5012a2e37641248cf52a8e111c6ee554787e20fb4a9ac75506e9379630286f69bb31404a8c8dc92a2e086c1f883ed1bca17d4a9a8dcf008a201c428891f088a11246ee8cf506ea1c743a68ded0d621b7427084b9099235946ec9545809254c2aa1c18d259d550635e87b10df154fe0c981672a7b2e8c5d083af175554ee3db83daaa73028413855359bca17d4280951704360fc41f683750e3a11e4a9a552f909a2014427936d0bea0a54352952eaa6f1c741ba55359bd20a5435281e9109e21349b688052a5f19dc2e2863aaa570104084933303d954a629093e69bc314846e9c623086d372e35b80ed093114066e59517043606fc1f887e107da4f34a94952b2a5e1d2431e8ddd0a02373c3008447087207b467a8dd310a6019421b882b0a6637846b280492a6713cca98c0f502313786a71813709ae0422280c3f107da4f343a48ddd0c0a1404a8a92f119ea014409c8d6516d6134c6f045018fae06d428085baaa5f0934a8b552d8c1a13ec212552b806201140208dcf1aca51ae306946aaa530fc41f68dcb279a1f5c3f08ded0eb61d64a948d652a5600c402292e91b9d54ae6e58ded07e20fb49e687d70fc21d64a948d652a2e54646e486b10bfe1c7410d81ed10a2247c36e84b92a5654540248dcf0232) (ReplayFast.packedGroup 6 0x5644352952f0caa194c33c871d1a8a110c21f877f04e214041f883f308ca11dc6818e9d1d42018c3c782191d5a173c2ed84fb0de1340e427936d10a62074425931104e211dc2328cf919d2001400385f51a26341c98b86532abd33ee67d8d590a0233e41388ce9000a001c2fa823303d6214c40e846508ee3aa476a8091016e02ec07081691a3656a46c74cfb88f209c267cc271083633ec0024271800a14046818cf904f609c4685827d1a59342e149800499f3001c280956719f201cc685959e99f333a400280070bea1404ab38cf903d6086ca84956319fd33e66818ce9000a001c2fa85012ace0fc41f98853109e229c9b68cf9083a558c21d80630432176c68b8e932b224d3cabf4d1789721404ab387dd037611a423e85731d16130c26e8e83278235da67cc84f26da214c40e85011a7a33fcadc8063017633e423e8e6f02d252946b94d0399d2001400385f50a02340c68b8d5519fe542410d81eb109e4db42408cf89aab001c28095671c59345e6818ce9000a001c2fa8d171aaa381e11981ea9aab001400385f50a02559c427936d087611acae893469a2f001c2809567087612047494d03800a001c280956704f609c4681827d087637e2681c5012b920012674cce9000a011467dc29519f533a66748005007a011423c84811a7933a62808007000a17d467495090436340c0f44ce9800a00dc01e8045000e55bc6744d03800a00f40228007109e4db467c847b2b6a356267cc005000e17d473b93470caa194cadb40079a2e33e46aa8edd000e00142fd85011a06542410d81e9109e4db433d877f07e20fcc03182190c220764ab38e8f081a212c48285db0b9e562c3eb87e12b12387435886b71dc63adc37986f909ce1d7a6aace07000a33e4022803d1ce6121c6aa4e079a2e14046819509043633e400281e71c0e12046aa4e0799f23954703808f000a00f468b884b10a64c4440e88a7017611e4234847d2b3a39cc7528ed1083a19642bd845c9cab345c28083f107e6340c03182190bb233e4a84821b000a0fbc13882a704f20aa472a808b1aaa00f40f38853103a02ec0b6847d1da1345e67c8501000a09ec13e8e869a0733e468b92e908f6340a743c2711c0d340e67c8d031dba345c67c8d0b08f239ca681ccf91aaa001468b80370bf60a840038d031d4a0244743884b10a6213c988881d26da117405d867b0afa3b4423b92e99a1639ca743d35b0009340e67c80051aaa0a842fd8d17006e55e47038d031c2f08c40f54d03811e214c40e850781c202da003c6550ca6381cabc8ea4800b33e46de92e9000a195432995d4800b140474383f107e6018c10c85db1c2e340c693803b1ac2565c6cd803f1b4a173c97480732afa17bc00380052b22244c48286b1084a141c6e255b5ab2219543298d44aadf1404ab3847b2b3d3a1e67c85012ace3a1a974ccf90a02559c6de8da925d210ecab752e99c2e3704693803f25d156bead78039006634f2ad7ccff007e33a2ab7cda5090e370270bd56f1a07385c68155ad85be0bd46274d459a5a55e46a255918bde1404352867704f60a0c14d82711a5955beab78cf907e60fb46de8d271b8217bcad68d990caa0a3c15886a517f2307c33b82e92b22246aad6ccf91b7a1a9470b8da519f236f428095671b5209c413d95791b5a194c23b8db9012217bc33b891b103a02ec0b484431ac233c4ad4c0632949564640e9580aadf385c974c4791b493a1e6de8da9088633c2716c4431cbd385e67c85012ace56425afc2ed06022d7a685ccf90a02559c224843d1d1d33e6280956707e20fcc1098625048e091410d8219002601547438cf91b5233c46ce8d612ade04ccade8d0b102620a40848e172b86369270bc4b91b99342e03e843d2b6a340e23d8da499f33a1c28083f107e6189410c80550026084c10d8245048e559c6858d030c0217fc2fd8cfb03ce214c67c8d7319da56a46b64cfb8a0209ec138829304fa572469684871c1133e62808e8707e20fcc1098d030bfe33ec2fd86010b86091c68581d90c4a086400f80550026086cab3884b10a656b467c8cff1a361ffc243846f19d202446834cfb87e20fcc1098245048e38b467d4d0387e214041f98213048e3a1c685821b1a0607b2685c0412ade33b2681ce171d0e14041f883f30c4a08640098213048a091cab38853105656bc6818ced0082342a687c6bd27bd33e607480eb2b8a33e2685cd1f0c0a33b467d95bf19fe4bc425c84fb09de343c685813725d156fe67d84392b7d56be42988a7102a385c743850107e20fcc312821900aa084c10d95672ade38b4ae3841d087a35dc09984dd2b5e11fc74555c78a023a1c70b88531c5a0fc41f982132ade189410c80550026086cab395adab5239ecae38e5eab532054415860725e256a409c844108f656b403e55a9ab5212e47668d8309de04cc9748eb0ab5312e427d84e51b263afc09992e981d60422716c3f107e6084c312821900260914ab38e2d1c821814ad48e2908824bc427d8e369c2f3a1c1f8850107e6084c10d92e92ade07b474392e910a6229cae98851123e0fc428083f304260914ae68e290c0e0fc428083f304260914ab38e2d0c4a0864009844125e238dc25c8e16aba71404ab3933f087a35daae6c851123e5734af192e8ab9b14041f883f30c4a0864009860725e212e436683f10a02)))) (q (q (ReplayFast.packedGroup 6 0x17e43dc841d114e338202dcd9b071236740088db10d6e349c44083ef07da0f746b0805b01960f6a02dc0431a4e0aac6e085f90efe16646e2805b0dbd166644188a7196d0f76155888107de0fc41f6804d03160f6c1ee8dcf06e90f763bf8dc10bf2366c6d886b70fba1f5c3f086cb0f724e846e2840b037e1f5c1f887e107da14cc1b8811306ea00b4015801f0e3a1d5c36b863d0c7e247c2cc85ea8023349c3ee83ef0fae0fb40088d61009a062c07a83d707b6046c15584f309da1ee2008cd27110203a4436892d19c23714358801107b9338648d83ef07da220ca8c83d91b321dfc3d98dc10bf21954141867a9107246c1f783ed04f60aac1528dc11b3217e432a80cb07b61dfc33d486d8086349c1f783ed1056229c4368dc5196e0f641558882996f1ecc441c9431b8121b61f783ed120200440b183d687bb17f402183ef07da1b7c3bf83dd02c6042c41488a50839004635885fd00860ea42058d2719c6001413d82ab054a37046cc86550576016c984801111521072008c0e9000a0f8c416886d11060044085810904be0c4c0a481c7024232da02dc04300b532de407883902e5016eaaa892c8023076c049805b0021220665b8db109720fbc1f688811b7206441ed87b51b8a13846b080f5259d32de25e84c91b6a35946e243899a4e0fbc1f68389196e33846d48db1099635840c583da9b53338465b83ef07da22041ed81911b7133866708d9a996f366c65b8ce19b42001419483f107da0fdc6304cb79b3632dc6d8800506520fbc1f883f307da22046dc819107ae0a9461a82bb1b31220626e84cf1ac236d40268880996f13242618dc50f6a36e262ac5d1184f17843784b778c9a19ea59dc3ef07e20fb462f8c61075a2e7a440c18b25dd0e266cd80050652349c1c485f90bfa37046e28cfb1b320fbc1f6888106fe3684494c7b305560f62440c3ef07e2317a1c4cd9b000a0ca41f88c651b360e246b08b3b069e1f5c1f887e107da22046e289291b6213a4ae049298d62001419483f107da03b4189887b1252569c36e4881800a0ca427984ff1b6236d435b80ed0626220446e8b5d8a86126259dc00506522cea1c4c3891b35204640888a8900f188caad43899a4e00141948389008e2d744038b3a96bb0e240028225008601540328da90c3a07fcaaa885e96770fc41f983ed16ee2d741748aa287130014112834f03e20fc4678824b02662cea12cc1fb0b8e0c4a04ac0950712096469348078266020467845ab80860fbc1f6841d1152228c416936d021619ec1dd83b518dd166600281db0c9a17642e684370c3a36a2244c48908ea36e46d6809b0cb2157424d887d08b90966aa38da507de0fc41f983ed063a525418f80251ac2178435f82791b8a36642d5825907b60f640c882ab100e36e43c78dc084b337146d88da51ac2132c3ee83ef0fae0fcc1f6877f100e0f5c0c885991b7214443dc84751b5a157465b8c5504b2309a403c27b0556370432a8e8b123619ea2d5c3ef0bc20fcc13c8d991b6236946b084cb000a368415d83ef07e60fb461e8c37187214441d783ad188616ac5cc46ad9142158697981fc871302541c485fd1b490e2604a83ef07e24cb46e240958612025430085ff2b0d025670e85610d5a3a3c2b08e1d100e1ab469195471a92132c0758ce1008a0fbc1f883ed0d5e3a4c0f6809510a62144415891f0212042c36e86df038e0e22356cea50d593aa620e88a910aa37e2752d5471d42132c2708e2d1d7d3a867498d45808a3512749c21d00091ab61f783f10d5a0c7a654d3bd09311ab6aa38d7f1c5a364c26485e11aaa35a40228005043a09f4743438986b60d841c483b519510e26366954706120fbc1f883ed06b60d846548cab029214442bb81731072222c1c494f10d5a1b7a747ce2d1ab93a2e453933e9d0f342c0f54095812a07b21bcc24907e20fb43aa83789cab180c3204e2d87de0fc499645619c3a34f47168d72812b1abc26680eb082200140ed83e31096214c42888d51056247c24c849b2676042436e86df0a8a1c0409187650afa052c0e387e70e664cac49e8057117a06b43ff80950ac138b60208005043a38b413d81eb109e4db472a8df5054a33ec6aa8e431cee1934741c67b0f2a11fc7374e7f899a1abc9b34e55800a087402095471cce38b413d81eb10a2247c429882b1096235498780eb03b60aec4988e631caa1334357933b0dbe126c2be84731cdd395618495869c5b00141f983ed2a3237d413e82bb159e2fdc1808bf89c3b0fbc1f894949bf308740f64d5587de0fccac14d459a1607b268dc00503e2092a683c4c91c69201e1f783f1292a201a676c0652949201e68388071a46346c2248cec9a370fbc1f8831d003e345e0238080900f341c02280050446201c42988a7267e01140028223100e551c1f783f11a2e4cb475f4d1790a6229c689c4cb0839342eaaa88529a0f551c73384111a7a001430a822303b60fbc1f883f3063a525418f80251ae61aac2f0804104f2201c6fa884b120a195432c8e7708ea398a681c2bb1be933ee1f783f30cc2560a67cc2a103d533a632a8b428a0302442ae845c84e307a4003d3850ced0016138847b19f233a400280070bea1404ab38cfb1a0e07ac681884f26da564432a86531bf255e473f4d07800e08cc0024d03800e33ec67c8ce9000a17d40f5884f26da) (q (ReplayFast.packedGroup 6 0x76c1f783e307e20fcc1f68329065a38a468584731cf61d345008c3718721bd41b988f307060c343d9821b0fde39dc39785fb0caa24cc0f689091096185c4824473800a33846fa81db09be39bc0c88d1f04f6245c425930f126211cc7314d1f87de0fb41eb4d0b800a34f4681cce11a05338e69e8ce307e630f2424cd3d07e6212461e8ce399c22de66fa82bb00092cee02085ff1a1607b2424cd7309b2134c73d8b3b1cdd096e0b28011012a00141f880450c0221246988d2301d2096c6968ce31a6a0ca410f81ed10964bcc43d83130b8e1aac35b81ff1a92015402e8d411a3e353426b813716f1347e1f783f30a4210dc9ef85d9004a09e2671cce309ba135c2708d511a9a35743da888099c7180475048839d52001212dc0e9110600141f783f107e63194638825b1879220e0748601008a132c26e84d709c235246a88d4d1aba220c69a874d2771220e0028329043e07b442592f310f60c4c2e381ff00aa01746a085210865212644188491ad613742708e1b1676388a424c88319c6212468f84dd09b6130c2678d8b1b2635fc6ac8d829a3f220c67188491a72132c26b84e11a3e3b647688eb31d86356630286bd1aab1d2437b4d1f89c2135c0748ce30c020114205800503b63a4c0f6884b16763b8c7668d5506f2347c02b87ff013611cc7564d55800a0fc41f98e4106520aec61a4d39800a361c59d8d93043a13546c184c91afe001469c86110c3a35dc693c5210861212600282230c2a21246938d871a722cec6c94d398c020114205800503b61ac40f6884b120a19642398d7a9a4f001430a82230c02011426d84cf1b26360c6b28d6d065207b442592f31a4d212600282230c0201141f883ed09ba135c27081ed10964bcc42481911db23b0c67a80050c2a38e41948d27857607ea424c0050446180402281ed109e4db442592f3261e215420583ef07da0f5c002861503b609ec1558d271dce195415d884904be0c340fd4d2787de0fb459d83db1daa1dfc32a937699c733846b484dd09c2380c59d8e0c9107220c6714d0b87de0fb442988511056247c08595530dbd338e1f983ed18fa30f416e8c0491071804022888299c30a94a8c4cb786260c54194838102e651844a3425b84b61804022840b03b607cc0fa956c861f03b41874ba585122dde300886d808a21b259dc3ef07da06441c4c7b507b50c3e35b849a82cb00440b28e431a7201143008c5f10a6229c1c48e5712860e2472b80450c0235bc62f884f26da132c2708e4d1cb61af41878df32af254646aa8e4904f617446ee9316861f35bc1c48e57008a180462f884b261e00140ed8289061e392415d89308d6755ac48644758c121be21c4c0450c02317c4258cfb1be64c3c00281db04fa0aec49884751c910c3e26e84731ca105960088095036a06ec0b28d3d1a62348c0c980450c020c3c0f7884b10a621544158388877f00140ed83ef07e60efa1c4c0e90816001459d83291a6a0d9c1c48b7706fe1acc6964b77881600140ed83ef07e630dc0fa87ff01165762359c00503b60fbc1f983ed061a0eb461c83bf83ee07d442487ff0c9a022c13c438987e20fb45d2890109ae357467a8d4c86cf0fbc1f68bff18020eb45c9430f84f60a1414f8d2d2a2e35620b2c011012a0e240b28d72858709ec14295191be9059604a8e11000a0fbc1f981650b3237d20b2c0e9008255e467d8d551cc639dc32685d10bc2103c2fd8c5f1096215443d82c30efe0592162c32906cd0b0e00281db07e61be473d86b10f22212418981f7188505960208ce50bf60a7c62f884b10a2213c987887b111e4db40b28df516ee35520b2c0e9000a0f8c1bf865504be098c18a83bf07820c3c33a82c50586025c35986b50fe20594195939498bf37e4002488384f621b668581ee87130e241f783ed18e231f41d583ad180a032c5d24389871235ac26e847f1c35122632a867a871300141f783f107da0e2424484cb09c2137426b886d0652317c6308b3b0756032c5fe486d99c218040228cb711060a7c0f7884f26da21b2670ccfb1c1a37fc70186092a81220e7738e3f1d763b2470486bd0e9a220c6aa486d8ca621b265bccb72af235547568e9d1c6217442f0874d0ded32de70184731bf9220e2e886f690db19ec3bf886d1c1a37c470088818e9a1bd2436c67b0efe35542ec85d10bc21be47208ecd268e3b8c2d5c7550c81122630080451ad2546467d8d5504f6363c32685d10bc207bc427936d261619ec6ee8d92871300141f783f30b31016e44e893e802302541f883ed1b36369469383891b3a00442448d6100b6138426b8dc519ea36d202dcda11b4a00141f783f300b636642ccc37f0b31016e6d080e900b512261f780111b4202546cd8da51a4e0e246ce84891b320dfc00283f30b330aec61b4489809a546467d8d5504f619342e885e109121f5c35886b71b8a36c427980f527821be49b0811a891337042fc8da1081600140ed83f107da12246e283750e9636f430a937b268d122600281db0fba1f5c1f883f30d9a1e443dd8c43262607dc63643dd923e2462160c0472895016ea8c827b00b50afe00283e3057e0b049ca405b99f635546e0864d0bf216aa008c0951b3636941c48d9d002236c407686b71a4e22041f783ed00b654641ec83d71b32062c0c88d6107ba12246e043dd808622043ee87d70cde) (ReplayFast.packedGroup 6 0x43843528229178501fe3ed87d508fe1efc2e985d10b9e01fc60d8e6b87420ccc735890098372e5431b952f178e2ef41da8b8c80ff44dc3528bc3047e3c7c023807e8dff18ec37f8445121224cc3974b959866306c5ca83af2826307aab1c2cb042a557e00e827487431f6c1d083a3059602a413a5555859609caaa9d413172a0bfca6fcab115aa0ed45714b95972a537c61955418ba6173c1998901003e0c92a97d3ff28262f9456282f9177d09c62fd827086e71adc1b94d0b807a342aa74c55729d151e6a819478a9fb4f44a7e548f81b2523a145c08f0515386e2fb8e1a9a27010c6894a05807a2812a84c2332a5d532ea6894caa8bb0734a2e5355aa124d52974c0fb25d133e601e8cf8aa4301040f64d2d83b234b2a8dc03f083937662fc9316851b0a346ec53d38af64f4aa64c28f2991518612394609be700dc6f94883845a220a6a4c60d1a9121260228848aa2713a4a9454ef8ee253baa34c1d528d14f0e20593c292630774498491783b2245aa5dc2a9297553d62799512a9e3155ca7a486d8c0213744364d77899a35daa72d4d9045e08f479454c9811e195413054c3a62a046aa49c049023151c638c9492a8c318143a493faa86f187c31087e4858b087c162541183a653922c9c59328210cbe381832e9aa30f241328d50a83b028404e87c2a823127c97353c1837e06c40db939726f14ee62ee85d50c814e0e0368432a6f706dc0d881948957007c09484aaa6ef198c23153678492021a9aec5a90b2e12d29abc62708694d3e3f187df025a14d49a3c06903854cd608c8194a667136c27090d4a61303a474753058c2a07f297ed26d24de1e3c93452e983763b9ea2983229dc7073c09f49a183c21054317938c933f267c4d085ea9533072c0e881cf15313b7647c88d89db32e8c63e810516cd3b56249857b218d3b460698693091d3afe0eb87fd0b753aee05082769d6f1f543ed87b89d671fcc3ab440383a6100a0a3c147037250726bbc0411aed3ab635883129d53062c05082a528f53a9603180809d431afc3794e8f80824cd40f64e8b871e0d22691c55d1a461402743c1d9122e4e7c49848b39166214a084d333021139ee0c5947a9cdf133436e4e6b803e0c82733d52103d9396e37583e0821301040844e57847255d2728c0a104e9393603194c29c930ccc18f4e3f831e045a718c0cb259d0a2e1458e1d82da02ea70dc78f0dad3836012811a9c131abc36e4e0782c602ea701c0f3022537fe01e85f50526381a6fec723184137e620e9471017537ce2fa93569be317d40f54ddd8cc209da469d437091d211e469848c801f15742078501118a231c46d8847001e126a6e7c60b25e13716330868c9b8315741874dbd8d7e36e6079832292531afc4944db1802a00949c1472b8e5636b649b890a9aef1abc6bb933a9b530d8c9954da1a6a6250a6cec65311b2236c46188a508ba00044a14d9b8c1a13eca91480990122292674c28f19d136662f084b69b2702b46c7c66b08c5362e35f83229b0f22543cb4d7f808a3a1a6bdc34d06e935dea0886de9adf0aec0fe4d6d81ea12c26b5c8a902d620b40854d6988324d726b2c065086535863fa85a529d5357628f84430e6535463bd815f0749352627784249a83531427393de9a7320ac46e81090a8a126269ac05d03f934c631289009a5b0a8448b4d238b92126a502c29d140920a6414881a9a3f03ac0b4855d1bda126c46a88169a174cd49ad4d0391b223e42c14cfb91fa161a671c29d03dd32de3b7856c96bb212c0f54b3b8bb6085a502c167266a07ba500c091016d15d60aa857492530e3c191445b8122194c22d49018666085a441c6152965200e97e880290ff1c64a6448598122194c982845a8c970f343254849807a00dc779437381da0c541b981ee8d2307f4183887510b511ce9de841c870308740f5432da5fa2132186c3ef07da063c1c442c390a6229c15fc0450c02107212cc31512020ed436f416584b205940088601008a12e4441425b8c02011462f425982ca12e40088095000a0fbc1f883ed1c2234f46b9804101d20964194832b065a38a412d8ce11bea0b0c1868e77051207bc429882b0216058c15f8e7b07b61bac1ba42bf8082025470880e91a7a33846fa828903de214c415810b0212071c427887510a2247c425887b0caa0ea4672800503b60f8c1f983ed0d620c5436f930907020e0c3c58cb702e60afc5028839043a1a44182430d81d20014155830d1cf61ac410e8b3a861b0fbc1f6951a85870fbc1f685ff0bf639ec4948e7684b738440028d7304b20ca471480e90082390c12d8c5f0b7e17042fd8e7719f637d4142837f2a020c540f9887f10ce097a12dce431c2235cc074804109720fc41f6884b10a6214446a882b123e042c084816b1cde096c73d83750bfe1ac4add425b81d212e427584f71cce39ac35b8b5c84b3001410e80e900820de473d82591c86096c16181e684b703a425c884b10a621ec415831302161adc0b58e6709d639ba12cc04101d2001468181fa82cb004404a800502ca096c7088d3d1ae6338402080e91bea2124735830d04b20aec0fd43798bfe1ac40f6831306e721ec4254259800a087c11182211c5239cc1bc8cfe83f7096442581ed0b8216f4189885903f50966979887b04b10c360088ce31cd634f46708df5012a38440208ce5000a))) (q (ReplayFast.packedGroup 6 0x4f3c1464b5588fe02e456f8605226a0a64558c7db0faa1efc5ca4aaf81722b7c302913505321f6c3ea8aaf0f7e1ba4377837b282611fc08b8fe520ce059c5c682ff15612b7e56f8605226a18348a28b55269245443ca916d185b10e42d9916696ab181430691450ba2173c794824f087a1a748a8820308692b7e30291350f2a45b43bf82990faa2f1c2029413035e11fc7f28adf010e3ca256fd1350fb6038455f94df044e0e945f690ee81731f6c3ea87bb185a0a6456f80b918661e543c8917122ea4bec1248b551e5902e69d380b8a86310f48aa40b98fb61f543dd8c2d28621e4405c40bd8e061cca05cc2990fb61f543dd8b94800302f400080b8a8630a645ca8adf22ea092479692fb0f2a45c45aac4470b6645aa56fc299286230cc5e1879116aa2b7c03a80871e5950c614c87db0faa2abc3ca879122e250c42029413035e11fc0438fe91e5a038455f94df044e0e945f690f2a8630a645e34c2d8fb61f543dd85d30ba244d489c8c2d0506306c87b8ebb01425504a1895752ade332c17a8b30aaeb0bdc17c86731639550614190f70ba2028413a82cb21c21f54aa09575282605bc78f822717e355bc5f85575aa8255bc5f882ef199555be3c7847f226555b603293dcaac70bd41788be4aa830be433982f3159930b630391292a82092431f8f1f0b9e558c223843d226244ac2188521225e13242a88c2caac73c7c3c791332ac655ae57086d30b362b6aab1c0e108fe3f5aaa0d54117862d5456f8075010e3c7aaa9c2fb15bd55069d38bc7978e2b5c17e8abe978f0bfc1808bbe972b308c1808ae2955f2f1c17f8ae2920301fc3ed87d5226e2abc3dd8901080244941fb954118012abe3029172920344dc2e985d10fb61f543dd8901155e09fc60d910501423aeca18955305ee2e52a18c7db0faa1014a098369035e0334a1883a2aaa744dc3ea9541972a36b617c8af8972f36b43994aaf981201fc89b87db0faa1eec480917722e618fc1248f2b0ba62abc6008301172d54be2e885cf0d394ffe38192d98d521ccc60cc93712412e5e5718ae10f260eec369916f1562167c56d4aaf8fb61f54202941306d206bc5cb83a507460c8400b80891fce038456849018fb61f543dd913712022e543ea82f32a5e2aba480c7db0faa1eec03f890117862d5456f8075010e3caa480c90105fa2eea480d2d9228e45cc89b890121e24e9c60c4dfd92461aa260ccbbf044e3cac324875513ef45a421c8c1892031f6c3ea8bed220a240420281af074a554c4fb4901977e2404324875513f3111c8b4407f8ba21f54319807f080237f435289f905320a0c60d911521ee028411e8275059609349ff8be4a887320ca16c8f3284f0d845b84dfd8faa01fc20086330ba237f489b8c1b224a09fc11e83f7220a028413a82cb049a2f94980c2f9158937f63ea807f080218cc89b9125047a0fdc5df82552692454c6fe860d222310ec8a34dfda24a18cc3ea87df22ee1d646fe510185961a726d1c63511e5367e9808bc28743174c2e885cf0fb60e841998321003e055c10c82cb07492e5e5cb9136977b03dc1904b97981a2ffc1d783b51802504c5c949f7aa822ef41bf91108dff019421a407f8c66174403f86ff172e0a641418c1b21ee11ec050912904ea0b2c4fb824e972f1bfc03f86330ba2306c89b847b04fe451c88280a104ea0b2c6d14b95994a0ee41de8ba72826320a37fc07f0dfe27e63528c088dff18cc37f847713f11bfe5ca86ff1fce18cc3ed87d50f7e45bc0b69101049e367c3068423083e45dc3c98b97185a066c262953122c5367e6cf9146a203090c79580e10892451c30691770f262b8a5cac6ff043617443ed87d508fe11ec23587bf284e1a945ca8c3306fa1e548a191570ca651ac489930f25e64e4422491011e4e0284121827521da0ae4982934900ba453aa13c47b0c6627e68a389f91b47093c6cfc43b18334d248a94b9189721bd24fcc24318311e3622191528dff18cc3ed87d50dfe44dc3528fd70f1a093c4fb91290c1a11dc3dd913922661e3c61949f7a692245621d912a8f1b090c78f80e115bd1bfe10d834f0bda1f6c3ea868f08fe11ec23587bf226e1a944fc89f71866367c6d19133225244b43c787850f1a194ca358913122a20142248f1f0486438430a86ff120901fe03f8b911837306c14c82971fcd306e7eb829b226d2fb62e885cf2ac52e462e887db0faa11fc23587bf17da0a6413f9105014209d416590f1045254bc5578bf1077a2e42557c2f9159a0ef45574bed8fb61f543df9133226e1a9414190f701423aec13a82cb21c208a4a978bf1172215f4a168bec80ff1f6c3ea807f18362eec11490f10d4a509c3dd86e90c7230c2a13c6a518661e443ca90f321da183487184450b6643aa980c6351789306e60d807f8fb61f54980944300fd39ae8a38c1988923caa03fc5d30ba2173c3ea807f047e24043528e6b172924062e885cf0faa3cac031942712020b2c1d09111220a2e54aa9837f05fa306203fc07f17861a947f3956b1e56038455f556b8ba2173c031942712020b2c1d09111220a0dfc5de55678216003405d530180fe173c89b8fd70d4a2f0c11f8f1f284e0ae416590f70caa5324980946a80ff1f6c3ea847f0f7e01fc60d95670d4a2f0c61982290f2a43b2ab3d0f1045254bc9d38bc7171a0eec5df4c1ba26e) (q (ReplayFast.packedGroup 6 0x2b542e7878d049e2b8eac58ae3049e17442e792f906d2569caaf821895c70b2cad3478d95aa173c9ce82db07f62fb45aa878d053656d456493c908f6183c3a68b2f15c62aaa9e4d3c9263d56d61788bd697db173c5f6958b2b4f55bc3c682832206110c87d4ad58ba2173c34e94d10eaa1924122860505ee0be41a785b9185a2b54acfc36912752b5658e867315a953462e885cf2b4e0feca68824f2b16567c34e55ada9961a94aced10505023f9aa68c5cf2b4e0bcc17082f90ba22b04ace8b550f1a1a94141867329a2440c56683c71d7556762e78bed2b165672ad3c2f305c20be417b8ac515d2093cac5959f859656763c686a50506440a9e7c0d7279d55be7958f1985063c62a82c29b05063f4aa27c7ef039e54129b8c1cf00b70fe402d8732a5a71f6c3ea8aae943f3ec49698f8694374dc404c46b5837255bc16846579f3a3ef421d8f8e8133287c65288f314362dc46348c8d0fce07341f4812128ba1c0c2d880d3105e20dc44288cb101e242449e832f091a026432b86b50eca513c399559782be05541ef42dbab2e2b2416d8aeeab2f0b7c1788bccaaff2c0c16f8c40aac701b42948436aaa70e4419154e180ee4ed2a6fcc8305ea2c0a9b8c8f30a9a2dc297cd5ad16320b745774b5596aa4be49b842ef85de0b6c627539daac6256c56453718fc610dc9c7801d26e130b63ed87d5185924ee3ed87d50d1e2bd455088f30e061fb431a854d0e6624ec49186a90ce630b458352f98fc614a49ab801d01b24be2888d0b326664362796c70302424e526d1c74d0c1d1ab63568c089783307caa98bc295c701ec31c8f288d5b1ab45714b53a22e55fc78e4ae3880e02e256ed1732222454a56cc6f50c1d243e0bd80cc90cf013448746ad90ce4d9c433807f01720fec1a78bc104360da41b782450d592b569ce8f2b087a4f048a946ad8ba2173c479869d1b464f0415c87ed0c0e1814319914d0b663adc56e848b15aa3cb478b8f231e423c9c776861d00ba136c35693c295ab3adc3ed868f16a606e416680d726ee15c49a283a716b22a745698ad915c62b54a6f87030b62541c4994b5980ee2d1a5a9c7e305a202b49eb9377072a53ec0e1852515a201dc0708b4d16a210a47ed4add8c0e45342d9860508d62b747968f270f1e303256ec5390fda181c31985d10fb61a3ca7081b90ae62d2403b94df15a62b645718add12660fa438185b10eca24225a4cb4d16b22d245a985b107d21c0c3b28b96a9c31f8c1688ebb01420e541e2947b038603340098017026214942a88bdd169e01dc56d53c18fc64f7400e80d926e301b497cd3f526e20b426d1c7ed0c0e18cc2e885cf0d1e4e7479589f9088e10f4354915312424f7421889370d3a16cc009801d003e036429085510e6653840898bdd0e06304a5e0c3fb0c920dac3aa86070ba2173c8a692e50d3a2d569ab8431003a03649a793f5072a0b42433c34f1782086c05c836f00fe2d541218da30d4a1a9c1fd85d10b9e23cc433869ca2ab4be40fe4867a6824d248a890ef0c3a01741fa807f0ba21f8c34782b903fa216c4338875060645547f280dd2992440c16682772b2e0e549e081c2ab2f183c8a286cd08721cd48b3893d0b6623442458453091a300a8aad341008e05bc040805f29c1368e05c8bc106de368c8b94b558b9e093cac591550d4a3ca48a88441087a451430686a522ce1a948ba85b308f645b475b8fe50f1e2d528aac5cf049e562c3c64bc1810e2f0405c4bc58672085a5e0cbc10d4a3ca4ab5807722a92f062e885cf22e63cac11f878d0c6a1124225958b086210d45e2914722d21a742908553003a036430694e122c62f0408b9177099a41a24fbc9f7273945368a695971e4210e479155978882111c89d49f9a73a27e479555918972045aa36d31528d9562e03784348f1b45cc3c68f2aa86350c4796514d9e4a450421e914cab0f561c8a3558988524fc428f88e1116d561e1258f2b087a454c03793dcaa0b534ca8283f8aaff10f488c557d86aa2d229ffc7ed27fd55d601a8f20aadf0e5405493f4aad72a7417f8b34aa8310f48dc54df8a721ccc381807715a550b62cd8ebea79f028416841878366061c04482d0a5f72d2c1808a9ca2ab01ec55f4bbf977e0bac17e8bb8977f2efc1738bf69fd30bfc5684c338c722f0a616c5a10f712fee4798c0106c22d1a5f8c18b022d2e56221844924d92d560708ae295bf0c045704ad78c6a2b841768bfa959f2fcc1768ad0921f062c4874ab1804a0332557c5a70f71240648082ed05d62b5a480cbf706022b3a1d0d4c5096d02e6600830115a101fe3ed87d500fe240405c83a1053244d488a86050f762abc5588adf0c7e50b256fc299050643dc2e88c1b014209d416590e1044a181489c87db0faa1eec5f84ab18faa10046414aaf880255d21d0c07f120230243ea80b908021f6c1d08aaf0c0a1eec5ca86050f2a1e448b8912725f60fdc23f8fe915ae0384796934922aa16cc21c916a955f0e843ea80b90802576c89143a18faa02e43ed91350c0a1eec606860522721f5420083a10c7e30043c79133060255aa1d0c7d508022f1a05cc0b90c0a44d414c8c09274e2abc05c8adf0c0a44d414c860d228a2d5455883a1269230b48a84b8d903a28021d0c60d0c0a45147f2803f226a0a642e985d11e52093c07083a11c92555488791032b02) (ReplayFast.packedGroup 6 0x4e5c0fe808125e600c45ae4ad7885a2b4c10d85ed15ae413c01e81eb10964bcc9a492ab043617442e7869d0572101c1218d3523452b5e2168635080e0dbc4794ad3885a0fd410d85d10bda173c1278ad30d4a3e94425884f261e21d456b869d05720b2c18194c901c23d2a56bc5cf1df2562c81d843d206617442e7869d05720b2c8004ad3849e07c4216825506de0da42e7958b15ae3eec82792ab01c2110454e8ad315c22c4e3f6932095af10b412a836f0bda2d2456b442da78202e48018ae905960bdc17c8b1305c20a4c14a821b0bda173c37f842d207a4bcc214884b162e40fca658607206a574602281eca07f18d421f95c90aaa4b7a800d00108ca24c481f442d9fea10b481e45618ac2212aaddd493124f007c04048919122249a216c42d085607f2aa0d04f2ba240d29e0c0b9052a400c1498ae92aaa4c7c165824f0c0e40d4223843d25be40f42dc93c09f4b07ac67c80371df13bf677e8ef30da6250a5a4c2b90436093c0f882cb04064d5c49d8b492bb655025a4c03d03d6212c98792a101c23eec7cd843b12623e342328fa49277413c77d844320790266a82807f2bea17442e78b49127656ec14a827d0d3a1f545a485ed0d1e11fc23d840703ae16ecaf9834f06d20dbc29c824f0c0a30b404c8b02ab772d2449d8c08aa833d341658f3e96931f54add9341282605ba49dc5d10b9e1a7423d846b08fe24ec35286a7052a1f5405887db0d1e4e9c20381d70b760d3c1b4836f0a7223ccaa086050f72565c5a48ad12bf2034c60155f980ee07340728823106651745fe55418572086c2f685cf049e183c0f882cb2b1657e43bf95fd236a55047a555fd8caa57ee986867aabf314e43668735127a23443ed868f2b2e1bd45a485512bda2b4c6088c1508523b4249dd5f905f209f42e885cf08f61a74203834f06d20dbcaf9824f0c0a24eaafcc47f08f61f54347840703ae16ec1a7836906de14e447987ed2bf218cc3548921126e1ccc3818bfcabf3173c127958b0c6a57de7dd928d087a4aaa986c913123a4c3c42a930d03d557d6af894df1b5a57c2af9c245059647047a68449236d34d630e8d34abe302e460455ef84020dd2af6c54d264157ae01881ecaaa703ecaa955e990e621340f555e783960eec4a355e5a98a12d2af1c6d112092f0e16e8bbf17854a8601e92a12b01577e01e8001254320640f54da38eaa368a941d26d1f663e6c21c8f8ca4db4a84936844125054a8621e84472541576e8dd84432381565eacb8572a6971d543245343a68611725e3c04103d5067e5e38bc0828b15449a54141828a067c0a055d5a6ee122aae8c43b207956760d18170ab131c0409180770c6a5622aaac291052a0a4c8134e8b9d162f1aa82cbc1178e51b65e08e8b85e63fa25e0cbc117ad2fb623f8ebe978f30241788b0297832eec17c8ac293ef256c5e38bc08d5b10d406c82d0830f01bc9ab407f8faa1f7c03f86ad030e2fb4ace89f7271206c4add94d12a0a3a2c126834b0c7e4e72745c5d10b9e1f7c03182cb2aaa3a2c10c539dab0e0be497c49f78d5a574403f818717da5674a6885d515d20b2c35a82cd049a1814ab6939d13ee16e42d987e31d6e0f841ec819504da51b2ae2d5c50101574ea6f8dad85ee36b2ae8c07f2b762fb2ae6c2f705f22c52ae4c2f705f22c6aadac28321e956760438beca5eb1fbc6474bed830e1ab45f692f4ab0f23cc550835b15e94bd620385cf12b6092c12a86330c0e4c7cac5939d087a4bd4ac35505a99e44925f6c187080e2fb297cc8f318d20d6c5b84bed830e1ab42e885cf2a0a092c12a86072b164be47288beca5f3173cac5860705962fb2574d2f905ee0be41708ae8aadf01ac10b4bedaade2fb421e95b49e2f08ec1128f16aa0b256c3564e6b9cd645ca5c2c5410a8e2e124fbd2df0c6627daa68d5052b39061e0c3936729a127de4fb843925eb0a6c97a55c7a2de458c691915a991f073c64755ad80ba4c12a68c18729a201fcad686ac97db2fb48a355b5a1f60a0c8a955ada692090c2e885cf2b7656b41fd869d26921f8c35a93970102012cada55adab764e74a6595b5087e012c96f93410102571413a95ad25f157163f186b52b8716e49cb55c1813e243aadfc47f0b7556f6aaf9146ab774d04023890f26821f8ca50c04712065282adbc0610a6d56d69ce94cb08762b74aafc29b1fb14e767ed93018536454a16dc2db05f20b841798ac095b33afc2d0859b08ee2b624add39d12b60bdc98054d1810e061a9e4c3c502dd2fb614190f8978b16543dc42dd85ba0bdc17082f317950bbea65931f08964b7a16ec2ef17ca0b745e64ae380de0852566cf1704523ca24fcc06b1789061e356807f030e2b8a3c6cf25044e43aa0c3c607159a1e342e885cf17da0914aaf86070c66173c97c89f9229a0a6c9ee8b550026061c98f92df088e4bd25f6c607159a1e342e7939d05b60fec324914d06d64b945aa4ae380fe1ab45668bed049e173c5714bed959a1e349ce83fb1d7e0b6c2e78bed08ee4f2256ad169050643fa566c2f905ee1e342e885cf159a5344303824515aa557e1fd869d27932d548a64ad58c0a27e43398c2d16392b3617982f905ee1e3456294d113f23afc2d0867315991e3656a8b030f1a1d54324860515aa14e41a785ed0d1e30b49e4836901314f2617a8c82a6531c0c994945c8f1b))))) (q (q (q (ReplayFast.packedGroup 6 0xa5413e9078933326641ad8a2aac3325cc1ad8960ac2f259c17c89dca963078c0f081e529612f065e082f3033d584e0e680772c2558563d986f8ac2710a4091854917b2233441988b911ca04f422684cb0a35584630f8644ac1f0784125560d84623ce26aec5db0bc21a7241fc1230e0215340e787ef0776251c647889711ca24dc6ae413f820a073c1dd857f128e225c44d8833107e04fab05d3570a6d304e0908703182502e605c8c0897ff2e4c1d68bfe82570d241a3812b042958260d78404ac0f1554a3856058bc61a72b01c6350e6558060268112ab3b196c34653d383c207941a34e518cca394209fd59d027d253e2d793d30eca23b44a755ffa44e16cc91655f38c3e190205ec635017902e605c92aaa1eb15140e690f4abb71544aed52fb8fce1b4c39750b98b421ef205cc0b918113fa609795f310fd3c3685790b9087a3c3205ccfe925f602e4afec1d729b530aeafe8b570a9230aaafec54d2bfd57e6a7f92d2a5f757e4afe92faabf357e429c88f32bfa50b4affc547169d57f6479854d2bf357e405c5541aa82307aafccfe9124a23cc31a87ed168e101c1a78ad126522ff2af9c6c9069957c6100836d049557be2a995daabd7080412755db894204b6299852f025a10d2ad1c419082a14ba60bd5a3182d520e0f284190d9217aa492c3692906080449255c586aa02f2ad6c58b0ad9567e9118233223d56568a8843d2289550638088e112661ccaa72c5fb03d55366069848e9fd32eec7f48c08986718d461952d9a5b22d1a39ad2ed0a691cc639a87c70e614a56a72823b29b1498e7c892950892498a7a0c0db03852b5629a8f410a5d2106aa08ad481ab0354247c125091d05c63b2814b0f3221040b8558ba48e498421d923caad71b4c5ea555587720d844a3448f88521c1c247554184fa0a548df54df8466087479e54d1847e089c11890eea8db09f47a65003a00653429cec24d1d4a09529c0c1550b2e15ca87ac0771fe5304eaca872e9547009400f80da906304bc1a642e18462419a03fc83116e2537c17c82e100fe182430195f52702304c3ea88310cde1a3c5568a9f21ea4e74a368aa2a9bf20c45a3546d9f4a14e40eb9000a7ff049428e538190624e04418956aa7834f3c9fa538185e60be454d5327974e04146495321a0d60a4c7e752d99726041460252ab959e4a0617082f915c943d61b48b9f84020932586c36b0eb1286e5cf810518c920c603f95f50d0a182430190f51826101c5868369069e17b43478a1b16051f2e3f38831106e24ac49e87970f961cba87acb0d033d3fde87a8fd504fa3fda87ac293050243d2586cb0d28d93e9631a93fe98331aa460c8734961b57d403f86030c122c3460988f2982b10ec85a4c138faa1f7c1b78758961b57d403f866f2502101c1b4834f03ae01cc3ea868f2002153431a87ed0d523e9449087030e0220cc45c89370282114439a84e118260be458685511615304e609855118294a06afa807f0c0609541b788f32bea01fc301824f03e209541b48bbf17fa0be457a51a3824220ea867c1af0ae1302e8678b80891f302c24750cf85ea2aaa827c121191d33762a6854919b940fe14882971fc1400623e85ba9fe7048c60f9381028522463f686350a821aa444893f09f4b1fb496c4f41825212d279fd0af217210ec8674f3b804a054499a4f338e0a093260fc54d0246307a77ec5730ada05649ef4c2fa9be57c260fc4290e02147a41dc1c7107604fa608c24f04020dd412a4bf98b1a15ca5e1c59d0b7506a60d4848e943f4a0450f4bbf8c6a2c4e2a68b1296bb2ba4ad042dd97860b745df8c1f05c62fe25acc449088644ea03fc5d700fd2d56381835b0e652d3607d81c29693150c6174ae1a64e050a56cd5ef049d2b4e3c08908865b187421740dd82be055c25a409982864c9c397407f80fe541404c821b0ba217b42e7869d0572037414a9003052655541658ff515a6181c81a804515b21bfc81e8d35065a07b256cc5cf15a6181c81a85d10d3a4c7c223843d25be40f42dc8b5495a717442e7869d2996093c37f903d2a8210fc02595c525bd1f8e097834a81bb01fca82809901b910b62aa875e81bb302421684070fc618fc30280dd05f210b41a7959e8fc7037417095550526400c14a842d2996086c2e885ed0b9e1f8c34e82cb03ae093c7fa86b516aa4e5c81e80812b5a0cb4af5448da74a1bd206ec42d01ba2b4c2f6821b01ba181c42481eb109e21d442988a710964bcc246863f0c0a10b41fa85d10b9e1a7415c8c2d274e101c0eb8303048a2d544798ad901c22b847c08d351e652b869e1854715c234d47ce8f9509b616cc7cb4ae19e823ce426d85b31e752b6642481eb10a6229c5ac8efd18192b5e27c8e3e891b0374216848d15a70924203448d81ba181c302842d043617b442481eb1096214c42792f3114e21d424683f5043617442e7869d05724e9c20381d7060609145aa80e11f3634d479f448d9df6414481a8447208e16cc20e84db20950376216821b0bda2b4c56b86a70d4a2b8467c884f10ea0fd410d85d10b9e1f8c347869d05724e9c20381d706060d3c121836906de23cc06e86b515b24e5c29c85b30102012c307848b0d9a114c39a893d106e23442468b4d28ba3042570c6a5269240ec10d85d10bda173c3f1869d05724e9c20381d704863fcc35a805d0c3a) (ReplayFast.packedGroup 6 0x13242709060a08f0a1c5bb4fff9ffe411a8d5c659274624c2880c629220143fe3298655235530965a7854318493ffe7ff90ff051e3f82823d1bf208e0a1c8b44b8b8c4e1a725c3cb8b170d050e03d8142aae3136c20e54df9dea10ec77c52ad889210f495654d1813655c28c4c4c109a64ae2863c4d909a212fc8634fad89b6130c7d6517182d23c1a8aec23504424622832d15f20ca13348b84acda9a2537c5665107a2ba24c488356818bfa45d2b3ec05700b2439279ed087212e1324846421facfa08dc10f8f3cacfb59f47b45187847208848c351738bf217cc8b9528d8bea17ec300928cacff18a410a567d84463cbab3dd67b09c2132c90f567ba40613348fc4d9d9b3a0c3a36fc6b10dbd59e602684ed282d59de35786deaceb187cb39c6030c894d3e21893572cb659c42b2934e9fff0a247ff51c185964702831d0630266447ab38d3572cb6007c25a566f85424eb2b36cfd9087a3f6a629c6c918a559ae04782872a4959a62fd81ecaccf180495056658bf24a42b31cf4305123c7260bd00301712d2e60b8b4aaafb305cabe8b56acc30d6c609565fa04a0a8489a565da98a12c2b2dc7df0c4e04b4b1a54e5a18e13248584d778bfe05a46bb4999a9ca0d844cc438d91160e32b2cc43d2075146e472851aa5430a1c950565784ca054c1e483a482971d940a5857d0abd37f63c78dfcacab1824750550587aa4d82a69cf6d01c2406a62ec01f02c10d5662e830106a950862c887b8870b0c241c24c5b8a9a51725afc1e305592cc69c9887e83ff01740ff40bd96621f540cf80bd28222d7a570c12315c2531a598c7d5033e02f4a088b30817b02f462b8c3b86d2101a1f5c57f284102f60cf8b6118ae0f0c1e880bd11e6316c1f58c6905da30d21f5c68f07d60bb45cc82ed06b6310ca8282ed187a166c61d8ebe817b2a8457a8b0311e615344799587156a1fb45838ae515ee534c49980bca9a7221444594d3057650f25b0d3a716be2d82b29c1b10b752d869d38b3095cf2d84573565184aa0ce412752c7a58e16cc9654c5796be2cc2625cc4b18ae3302a85c1cf038e2ae261dc5390d1e2e646218c352a0a30f42a88c3aa7530d3c2034c5d86aa0ba462e4c5785d2315a575cb15164e0bac5754cc587a24e9a579caf3163931161e88cc48d0f1a1c2f54b61988a0c045b04ccb808e3a92662c68b2751316e5ad82ed16e13166079960095670bac5594c5381fe12d2628cf6d087a480a61fc8f315f20d845504c3b987630fca6c8c34988b31146564b9b8d7a139c37b4b0985da2e6a1aacccb05da314a02dc70306aa016a196c05d06592b9e5848ae7161d31161768c44989b2c1c1dd8ab4988f166c2884b6185d2311a573c2eb15cd2cc65988ae496bf542c18082ed18712cc658182eb15f12bce57982eb16610fae1f5812118d12c5e578854d153d2bb65af8b1715d92d7e5af82ed05d233125afcc4d0602316258bcb1705d62caa578cb5f15e233241748c5a95e32bc46284b5faca22cba54fcb6116be2a941758a9e96c32e0455582e916c159465788b1aac9f03d4284564da72636f4285564b8f2a0f02b24c19909f2064aa72c99906aa26529bac03d29c92d36903937524451ace07b8b4c87d731045d38c8d18d2329463a83eb038e05243f386b2ac8f1fc41fc56458692090c1a646b38ece1c0c2d886b2ac871fbc1fc4c198c6a1fb460c56418d7e0c82b1fd62b1905255e1bf895680b71fbc02d53718fde4dc2b1ec4a30a6549b69368fb299b34f344004b8b971611142258f6e971748e42238f7a970f494c91a84491eed2e165c285430a9a152466c4b85970a2e1c29d8b8aac77199413c56398c0a57cab1bc6072be558d6313843080e3008400e8013040e4bac0384735ab461cd2b19ca1111e60d844c954838d7e520ab18c1e3056158be30195f2ac5b1c04633562b974e0eb463a56058bba5812954d28b259210ec95456298c6a3ed4952843d250d027604f809d0385569e009801501b5147e034843483531c0421481a90a3d51b6a368f2aa383199413a50dd844e43c414190dc9e9b569c13e8295238246ec2218f4cac4f4fac10c5625a9ba1244a7d56238a16144c35e86f2ac4303d40895483a906143aacbc4491ded50360dc83a6a5c70d6ca82483f86c220fa66ec3610a9604fa0cfccdd033e55fc05c52ab86b630d28d1d055050641a266ec19f255530be00e80d927e9067e66e819f185d337605c82f905ee067c57c46738a822db20cfc19f16e2067c05c82f91541067e479867319ba4e943ea9413194a4b8c63a876707ce1f9c64685b10fb61a3c0cf8b0318d2073406987030242243446881ad029a32742c7940d2b2d3376203834f274e19cc05c819f19ba50b42a88b03191a43d464c4cdd869e0ea466e9621078e31d45818ba718d24c9c0a480b3234558861a78c69174e329464995058fce54120cfc925033d3f3614a82931f99587e835829521b558762a68c632a82319aa82c1c70a9604143698c128ce702e417c87d50d1e58740e993a527120d3ca8289250ce55876b0e8407069e4e9c1d480b905f21a3cb0f83c712de2bd44b68ab515ee04842a68fa5029219bc14d95f91076041457e561fac3a101c1a780b905f21a3c339caf5160e15343398fa4ac3b02e44928bc0ac3704145ea54cf8b423afaa66c28321ed41e6a6794cc9457)) (q (ReplayFast.packedGroup 6 0xa0cbab40b587e62d1405a95171bea2de413f8bf2816b2d141f783f303f62de433082a904f234f46d2803d004a001410e827b03ce212c429881d17ea384405a8db103e9202e0128015022507d66d2803d07e60fbc5bc95772aae398a05ac3f307de2de4abb8e630122103c13d83a9000a076c0da83f107da35cc657816701d202d43ff82e903ea2eb20fdcda504f62d141f783f3177237d4abb86610552398c13c8d3d081e024469e803d004a001410e8bf51c22202c0f381fb1096002c97981f897eb0fbc1f8831c901734f41f783f3186e001401e830b10164d0467f4bb987520fbc1f98257055a02c404a8e1106fe30da5a2c0051c865d4c6fa8b79168a33fc02b82272eaa09ec1558d3d2b5e5d246d24b459c865d4c5bc8df5000a0fc41f983ed1c0e56e46d2821d04fa2ee45fb8bf5049238a41a98b44ab735d4c002827b055634f46d295b9007a5d42703ce431ce65d5413d82ab1a7a369401e8dff10a620743458d3d2b720fbc1f68e0707b55d5672197551c865d4c5bc83f31bea0a045f9575787e62fcabaac3ef07da34f4a868164aea70a9ca8b5751ae8e017472fd56d1cbd5d1e6fa800516f20874ba3557d87ea55f206ac69701a959de34387ba9ccf17fc7339676ae9f4a8c2649296ae9b1bac759574b8d5e126a840d74b21061324840574b89c2132c8ef5749811e5d1eba385bf0b7a45568aa8260ae8f07ac2b0884b0b8a4c3c13045618ac207aaba2c57912b12f0e2ab8bc28f8f1c34297455f8f8e1f14249851d0abe5d0e47688e2ae831bb437285eaae7f0fcc34d87e4ae7b188c21854818b1a04723ccd4810f3122563cc88952c855cee35d86bd25cd5ce60af877b074551f62bf947d07d55cde30286f0ae6b39e4a968d1cae37105c304971a894f129c388812ca6530d6c9944c6b82be31aa2cac5950ad95cce3b987770bd55cc62ff84c50f2659dab97c6c1095d5cb642a8cf8999f16c42d68551199d383600a8e0cae57012ca25572980a213c497857279cca5c0c46488551bfe369ab92d5130bb6556ab91c4db1d895c86b8181692e3f231447d8582ae3b013c978571b8cbe17aab8cc5b10b5a026c32c845eae2f232442a8dfeadf35c24b7c9712ae2b1c343ab530b853e4c2a62cc18b18b15c0e2d885ad2e055c4e2d6970cae2316b42d786af09293b762d685af0d5e1314b888edd09295c462d6878f098a16029a8d35101755c3e3c788fd0b015c2e2d685af09921abcb858942ae1b1e3c2c0570ba77a1252b84c5b10b5a194c22b5707846e5482b82cdff1abd5c0e0488458ae0305a468196fcadff05a42c156fd8b5a16bc0758496adf71164b7cd31111e95bde07a802eadeb06c429856f38fee1002b78c29706fe0aec12e56ef89862dda8d5c65308b90e06300838083bb07748d556ed87e21c3c3f253298a9a4ca26d4c1cd00ea36a2b74c54d16a9565603796e8a0734b4410c4f45a36646d42218f449e4740bc81c843b20892d667918b592b295bae561807716715ba63178434a73f3ca47d18ef91e9617fc01e8931273e07ba791cf291e4210ec79156df80f601e455055278e2a14d2339c54d0ce552b61cb94ac9eaf5b7c1694f558bfe549a7a9cf571eaa10e47a956e7944e5b8c50a56e585a61f0c06c8216adc71b4c47946c18d8a1b043f256e18e221f943628536adbf035c13b55e9abd20c12b6ec625042d5b6e35d86b90fc95b661218086adaf09149fd56d58ee20e9ab69c10f0222502271bce3703855b4638587090bd51a1e3408686ad9f0ea49d356cda432489c26491faad971c042a28732ad931c342a98756ad8f2804998845aa95f0734a5756c58fe61ee2b61c0b102c9312e296806d086d2f963868534979b013c6e64ac195822f3456482e917c92bae6258aeaac6b10c4b1a96c18c561f92b5fd4370c815af6b548648ad7718941254c518ffa5042007c6af001d2f2e3128e54958b31449074ac1958a0c041758ac0958b2f2c1768ac4a57b502cb1a82d697df130c26d92bc942328441808a2097cf540c017940900c60b5a565cbe715960c045f756b98c6a2f5ab5bc4170826122ab5ac5cf25e1206640c8deca5634ac4964855d25795ace249842925315ac6346848aad5f4a1c263927a80b718d402d56ad8bb61bdab55c6050c82176c6f24c278c12309c34656a9abba092a614c5db0c813076311864095b72b6c60e830105ea30a256dcadb1629573659782f518612b6e59382f715b5307660e95cd1981308661095c9199122463498890ad4f176c28f56a58b9e176434654d98d265362b51c5790da64fdab50c06501055a7e34587c0ad3b1974346569b8196066a086c601099603aca954107821a000c0835699992631f41808afcad2f188c322480b83b2088402b880b03cd5a56122934aad2708c467c56918ca60a54a3551d181d603a48e8568f8c3e56aa73fc5f71cfd44063329100a2e718048b95679831a59e2b32c66f2cc9542e0e6950a97f31dbc5fc4fe98e323fa25ecc69717b112ae38884aa99f317ec67c47e38e321f8a571c62f15c552de1e694b6908f16c44234d3981d634e280bd017201a10ec80555b780ca56da654c6af01d632a2b46c61f0c0e19122b2c56502c15a2eb4582a1051e43e2b45cffb05123f62b44c61f0d395a1e99c940509ae12f486556858c4e1bfab41c1b70ae14e8e47c88a2a37f) (q (ReplayFast.packedGroup 6 0x124c0fb8bab194255dc2ba41f38bfe0ea42bb87932e621ef46438c6d188624bc63c81f310aa0eac0f4428b812e121c04941f7812e024c2418485056907060488e1c82cb1214761409783ee3b2420d8097038235341888164838307dc76480972ea638040e087b31b6a011400283ef07da0a1c1ed816310320e0204bc1f71d92393c04b847d0515025e14e8db5012e386472781f71d92070430480450c02106c1f98d4d02ca52ec700837f050a0dcc75886bd09e61be214ecdb5012e386472781c1008a18040fb8ec908360fcc3bf87b1051635340b294bb18be3804428837f050a223c1b983c11d62058c07a84f3259d0a2e7618db50382011430087dd03760a740f796ef10da214c7588d83103a53d414585732af238020e0c1c11d990c3626d951a838336d404b8e1903ee3b2400283ef07e607041868d4d2976380418885991c9d0c461f783ed05565432186c1f71d920fbc1f6830d09b63b0c1f183111c9d0f8e18684c91d6203d425c80971c3201140fb8ec907de0fcc14e8ce31096214c987881d07c638043308279002a022c9a843e3ade20012186c30d03ee3b24ba990471c010c460c7953a838336d404b8e190c0207dc764841b000a0fbc1f68d8302ca13840748939140a3b0c72787b707b6058c10e8e8e812f551c7588e2d1d9a1abc264841b012a011430081bf07de07040da81bb07e20fcc1f69495063e0c746c1850f0bc2039c0128c6518fa09e46ca8e011c6e0a1c04b430d9c9e0a745bb41f787de0fc40fb8ecd061a4cb470c430d9b6a0c44987884b061a38042fc8045051207ba188cdb507c602c41868e010bf2106c022828902ca07bc428888f0622058c0c5818d1c9e3b0c1bf964a86230c3470082890bf201140f7884f26da0f8c058841b02ca07dc766848905121dfc1888e4f06fe1e541b993911d863ac474e856329e90f8e1868e010bf2353401f828f1b6a0f8c0b18ded103a214c0f743e3861a38046a68db5051a393c32a85f907de0fb4a12877f07b50a36146930f10964d6a186c30d008a36d2186c30d1c9e0fcc1f795771d3a07dc76685f907c6102c6a68db50c2f0244151865326b6509442588532622207422e80bb0ab60ed4a7a83731d61102e1868e4f07e60fbcabb8e9d2a3236d413d8e9708fe3b0a1f1c30d1c9e0fcc1f795771d3a106c6c196c30bf23534151809102ce02ec40e885303de36d2186c3f307de55dc0fb8ecd0cde106c670830d06221ed4245430d87e60fbcabb8ce1061a06d40dd85a303290c461f783ed07b50c3674e81f71d9a1f740dd830d0ae63b0ca7a8eb10aba130c6ce41f78bf2102c00281db19ce0fbc1f183f3174a132475895471c321ac46da80450622393c0fb8e012aee338474e8d4d0ca602449ad82a1284a212c42987810f164c44482881d08b6187430d8617016e034c46941f79b6a01145d284b909c2360c26d8ec309923ac407a95471c321ac42fc840b000a076c32a828903de212c987887b120a07dc756800d057609820fbc00503ee532471443119b6a01145d284c91d62551c70c86b10d9a17e4337840b000a076c3ee83ef0fae0fcc1d48791053e20343dd884b109e21ec9b68dd91d3a55e4700865506fe0c4448281f7189138a6aa18d4c974b2e947008e291a9a4f0c454885526b636d2714d51904f62ddc6da4ba5974a36d2708c47f056d381e2ed85d30c8d37d6097871926b20d34100837a9b634c5408c4ce38bfe338a6d2c4c31a7935ce123962f05ad34f6300951a99ff0124b7b484587d204844224cf1800a089c678464b8ee21fd432583cd09021efa672c3d12de532b6aca9470986f5a94a004c0f8b9e176c37c4bf78d825792188c6b106fe0c425fad43726c52ee6387875e975b59ec79e4b99aad62f6a5c6cc5310fd2de64798a13183e28625a5c693091d254e31e863f0bd524062ef85d70c81200eabe8b4a8ceb18042fa91fe870717ccb40432ba3f64864265908e84bf5d3c93341fb8bb2174432041f98e1e0d220fad68b236e451c1439034816b200c0fe4097899a54dc7aa4093800a2eb45c68cff044e015c48080951c2234f405a8e7703f637d432a8b7903ea09ec67283ef07c60fcc1f68da502ca0abc2fd930d006e062cba381eb0ac20f6c04b80931096186c30b877f261e4bcc33a825f03f21a9c1c1832b12a62e6461c81cb10892eb60fd8b79016a39dc1f98e730d4a31025c6cbad177209245c64bb983f6240404a8e1116f200141f883f31c520ca461a4b8d83f62de41f98bc8920307ec0fa80b528ed07ee6d281fb1a7a24040708cff175a2e341f983ef2aee398c05a8e770ca607d413d800519f22d1442586a525e639cc69a8e5e920324045d6c005043a36925c6c00507e20fb45c682e305ce07cc6564b8d87e60fbcabb8e63016a39dc0fd8d3d0ca607d413d890105da36945a2c5fb000e33e2480c1fb1a7a0fcc1f795771cc607d413d80b51cee369467c803d04e32e3442941fb800a07d46d2821d19c2390c13d80b51cee17ec0f4884f26da0fcc1f795771cc6194c74141f587de02d473b81f52a3234f40fd890105c60bac1f98273053609c2480c0b51cee07d4a8c8d3d05360fcc1f6890107da02d473b81f52a3234f414d800503f60fc460781f307de0fcc13982718c9a09c46d241fb87e602d473b81f52a3234f414d8bf283eb02d473b8df516f2) (ReplayFast.packedGroup 6 0x20c3228fa902c21df44fc89d513a227744f089db02e6275a41dd43f04f602c42f3802d0baa104c20c8925274e101cafe8ebf07520a941e89601069e1bcc29c8fa90a22283c0a489df135220ec51f49df8292104c20c851103920ae420489df107628bc51d81731465277e20984190a22268c4d396a316d520ee090883b020a28524a6c94d1ce627324ebc9d70afa155cb1489de9ce73b34b5b894d0bce00b42ea80290bc61a34a1f93a7054e3ea43be816113f3008c2ea85dd0036101c0eb87fd01061914566821713f239ca7d4c4170832522c2b681b90fb61f0a79ecfdf0aba3f72766c94d2d6e1a2c764c9e505e2585a739c33b26d1284620b8419196d25365108413082e25342458a110d16289a508c2f913c925ee3fb83c72c124f924a6c4130efe179c01680230baa006c20c95fd0226020437985112dce25344bd89bd9ce626f24bdc57f1429253682680e11f71232e38695a28f3328444bd4671a49e496426192388c33044c2854173876a05243b383e70fd21a4c06985b10afe05cc4a68799107219c444588cb12121b44a1e8c9f1da218640ee479b876a1e6a761c55d1f55165620b84190ede1652758c5971cbd3ab60db81b1032d3a7620984191d2e49e426690b09d2f105420c8e8308764a6426590ba9d074adc26590d49cff4acc93f84c9258539de065848a9ce7264401184130036259404080771cc639cc7c484cb1e1d39ce26384c31e0d398e20984191e163ea426e8f849cbf0554a454e4f882610549438f89088649a2721c99d082a106409081231c6f28cc43f8a709c5b00b400d8119033538a66c5939301f6047270ec36b0e1e0d240d8938a9c331c3c1a3940f02550dce2a883728d8b1b142574c138da6152c6094c198c6a073c1b08731183224fc3ca889d128d380681f9130828f0ebc3b381469b6b0eeca9e4d9da53e54f26cad35d0329360e3b7974d096935362d385109a734d5c16b45678fca159c6704ce7854e0f825d2c6091749338636084b4999355dc2454c5f8cb619743f24aef813a3d023c0c781080924be62f892e85fb2bbc17f82fd1549328630486bd0df124be641892f1605326e5ea82ff15f9317e62f8af905fe2f4a62fc2fd189f0c045614c498d121a0c2f54c43a81a1f0a610c2fd16292e969e885eb0cc21f0a5ced32716e12c6658c8b40967b1c3ca7c4b35a2620a4c8114b318ba2564a597d4ad07fa1f9255ecabd05d22e7258dcc6916e20d4c6414b1995560bec5c04aef95362cf41808b4095bf1af425a4acb8e1a58f255fc7df0faa1d7a54ed28d22e6451c2f79144944b1b8c37485ea940b0f3c9ea4951a2ce1c8c8b5492f85f62f5a469cacb11a60bfc17e8b1a91a72cbc17d8cc8911f3084ae695c915bd21965938beb05f63302418c2ff06022f8a40cc1290a6520368fc84bf24051eee85a84d121610a0e315870d086d098614182bb0caa4c1400482608f171c34299461b80fe5672139c66104e50dfe2f0837e85c72544171861a8f0306cc16b42e385ca0b8c58c461b95de0bec6274617a6d6460a2ccd1230e42449a2bac0bf1c19158e15b80a1055d12162608d3884e7377413980a505ad11b67f2816920cd102e11e822f22cd0f8e1f18abf00f62a721f1c07900ee2cd21e0c71910610efe1358779074d0dfe134936486e716743fa85ba86cf219443983068623176c2e986408617085c10980670f850216031824701090a7692e84e1246d0a3638085412c050a2e1ad854d1f4905ce0a483b502e507de598935882cb0054023942882374efc37940978236025c6a6411b82ca3b246da82a1007a046c00283ef07e6087467c884b10a64c3c40e81f31c0255dcaab8e9c82cb1f5c0da829d0b75046e08d8e4f07de0fb40b183db07ae05943458ec882cb0fb408d8e4f07de058c1eb827b07b61dfc00281651b6a17ec0fb8d4d19c2380415d821d2bf507de6da85fb07da0fbc08d8e4f02c60f6c0b2877f284907ce15d94c882cb0fbc1f986550ca63804abb8e9c812f025c23d80928237025c04981b503760ea408d8d832a9a07cc0b3816b02ca35320f9c1f307521f741f787d707da2e845d181f707561efc345836683ef07cc0fb811b1b060ea404b809307de0fcc24287b11a9a3b2401d82a306ce36d415a935b2aee214c74e881d2aad07ce08d8d830752025c04983ef036a06ec1f6828b090a07ca145c11b1b060ea41f781b503760fb4761819702d654f20fbc11b1b060fbc1f883f31d9a36d402085ff0616317c425885110aa247c1458ec90f2239fc63c8a2518da310c75895471c3203a4358837f03ed0a2e185828b05190c2e3ee83a90fae1eec3de829d812e120c049428d8236360c1d483ef036a06ec1f681f3aa7e353208dcdb507de0fc4a4a8e19012e024c08d81f31d86120c242846d1d92353474e85fb007a185a0f9c7d7036a15dc2dd411b87de025c049805107521f743eb81b503760fb476681f31d6203d4278811b051a3b0c3de81990f2631e464383ab01963032146c097012607cc75884f101ea3b342ff83ef07e2525470c86b107521f743eb83f30906550c76487bb1a9a1e4463c803d19c60a345128c6d18860c2c425885503ef0efc70041f39d9a0fbc1f883a9012e024c00281bf0fba1f5c3f083f307da124429981f31d86120c2818ec90f761e4414f8c79190e325c64d8c0d075a)))) (q (q (ReplayFast.packedGroup 6 0x3b8a4cac5e70baa178c2ee841508321c04381899f10fe2652623c113188d397e1b188f294070fd401489e514060b7c4b7482190420392543c413082a10645438d7f0852397c7398ec900ee262c761898c9d93104c20a8419134e2694761c6352c52157494d4e73882a10647cb855d1f25397e29e89871516268cac48a8c9aff179c2ea85e30826177420a8419133e2a0c4c28a8114fa01dc31a8ec32c512a1e2f385d50bc6177420b8a870852267c5418985150201dc31a8fa2950f104c20a841724c529c603b81cd0a7a3fcc1a783611afd298e1b095e692e7105c20c8972945f105420c8a2f10fe298a197c41508320cba41cc4150832048c090883894af1c0c41c49dd8c6a28ea465ca7d10fe28da29ec539082a106429e85310362232cad187d30b7527063fc85ba8c33130493c453d919614e42f385d50bc6177429e899f0c323584a7989dd1506152c5384619919614e401684130036106430c853d1382178c2ee85d50bce267c465802d0826006c20c8a71022a041496690b1129b12ec856453d919614e429e894d14ad14f646585391cbe35844ee8a87133a14f44d34a878a7e2a1a72fc8cb0a7253ca406c80d09aa12f490f4e2d856e0ac41e182789197232c2cd8a578a8614ec4ce48cb9c5a232c2cd8e5f1339232e29c88cb0b36295c72fc5490a72232c2a389a69c5b166c53885e70baa178c2ee8549133d370634a8a689b6b1c3c3ad426381220a1c32c82629b3b024401e8601050e196420e95a5114135fe2038798950f151453c4a578a9a29e2507c0450c0211cc6e04a0d845e08948754a098c0257424fec70f068d27e63ae88f293eb00a450449ef82a60e7a4f0d23f0876494a4edc5af0b5a1272162c71d05891ffe0ec803d0122511a3c6c1ed0ec3008c00d8080880318046bf43659b6a367218ac413083216a428441ed882607b420a836483db104c20a8a1f082607b48a0878d062a47ec1b7874b0f324a142ff8a2105ee0bac2004315882607b48a0802d00360d3c18a92350ffe40bc3b0841303da3e1c857813313251ffe20981ed1f0e00dc3c6821b082e49c414980e1012254923c6c413082a17542ee8645143d100610d84150826287c0f68f8724ce0164122914d232a00dc30e8560862b0ea41fb879904bf1fec20041ed862a1054209914d13b607b43c6825f087a3ce40ff92f310960e0414a829324da120477b425f83da1e343ff825f049627323ffc41508260d969dc8a1e84bf104c20a914d03da106494b878d13b6287c3a592a30d5e097a0f6c413082a287c2ea85dd03da091432241ed882610548a6860113b60c5450f87ff087a08c490389cd141a07b410093b910a2280c44483648fff10547ca8415062a1064506887f143210a450943658e3a0d941758a20862b10542098a1f00461774193914d13c20c5410b8219048a00a43ff8f64862b105420985e7064e00b4190914d13c23d4c30089db0629278620c8415087a4a5c2f38327005a0c848ec86b70072104c50f823113de278412fc601082a104c50f841903da4ee4428871d0e96247c12f49ef882a10f419380230bba085c10c82450052481c3ffc3531325097e12f86dd25450c5620c8fa701da1adc20b8f9f082a3e540ec85e308121e3479c81ed00ba212c3ff92f310f6026c0488d35062a3d2477b82b906fa560a4f0c41513c210f48ec92070652466a4f0c413082a3d4c7b283291e71277e28787b50a15276e01c80451e491e363c6821d2c19275e30081ea93a31a4c53549678fb21f443ad41ff8c3a07fa41dd0d309964ad241cca3f10fe2a1a1f5c5392d0d01d60e38a272dce51f450a4029805201d42d189ac80eb1e64014896f1076259ca1f899307d628342f3802d0646105420c887f124a387441c8075139920e60e48a13141e28644e688f30b62034c1f3814902460d8c2a2948487d7264c4b3943f12de289c507812107d207240a483b5142616c4069880f10720fac2cd8a14939716c44cd496792ce27924b9c9a318d6265a4b3c9d712dd20ee2d08028865f25cc43f898480531e64014897f13161a4c2d880230036105441d898d27721fb431a897b13023afc2a88539130a2584040832f085255047cc89250476259a4bdc98b0c6a25fc34985b1082a10642a3890f0852261443f832f92e61c0c1f486350fda008c209801b082a105c20c961912c202047d296e9024258a4499888512120cbc3b18785061215b44c7897b130e1da44bb490f8826105420c92a524d6130c94d483b931625fc2ea85dd082a075c75f855529b626149f9896112ce1914214807b0c6e3e62014c79910764e944e881d30bce175420984190052536c3798511274e17542f18413082e0f3c4ed402998a2397c2ea85e30826105c34689cb0916179c01485e300364e9c1e2890f0efa27e24e5d617139527762f385d508261064379850893b7062cb5849d5952a295c5368a8f152e26a451f86930fda0f9c0a685b101a61da40e68f2c93a327544e88ec893ab27440e993a529b65b9c2f385d5274a074ca6d86f11cbe00b400d8119082610644ea93f713ae27f42bc89f493af0be451049d593de0be453b49d181960f3c716483b90761e624a6c02d0826006c20c861890772534014801b019a26b441d81c9287e09ec05882b90bce00b401185d50bc6102420985dd082a4e9c75f82a507a2) (q (ReplayFast.packedGroup 6 0xfaea02933907d620ea142c28512ad12fe26a84bf24f1106626884cf097649f21dac3b5190d0b8e1718ac0882721944188c21158d0bf617e8b1881073cc48c6843d231500a60148f6f088648e2014c43d08763dea011c01b0dca1bb4a7e401b80362884180896e8037106400d80230436020c2ea85dd1442191429e878d005225bc2ab863700f216cc20944198f3200a4afe89cc8827104c20c8fab1f163ed42618a148b2b0a94a564455a3ea47fc2218f5c88573d7c21d8f68882f10f4224920a882b598c7b54409848e1912197c5b309150c562c5877c83db11248dc41ab8e1e0d2a016c1d7271100a60d58029062a00b401185d500360cbc4ce899712e607b42d0811513224ee42bd80811d2e393a197c1ab0b421024011801b01020cbc20a841910fe06ac2ca8761062a00b42ea93b9121e10ac0f68115082e041422a8a8b131615ec03b8f0e88ab104c20a86352c52130c859442b80521d84528842b12ed0cbe0d580290ec20c54011801b0b424ee4040832f0c9629245288977132e10ae03b8454865f1024011801b035602049dc85a1082a106443f80290ec20c540168413022a105c197899d12e626942bd9628882f00b400d811513790cbe4878413082a10647318105216e10f485641ed8ee21fd41e685a5296e210c3de41ab83561d8420a8419081221fc4d48a95147e1b544c741ab835600a40f6857f082e10ac2f1832f00521d8420a841915161024349887f12e60a2c51b442b8ec214f42f385d5062a1bc40d586d30af21bf421592c28dfb1d8429e85e70baa0c5437881ab0da615e42f1847d258d178e0f681ab0af21e142bf87610da61f9c19785b10bce175418a86f1005214f49dc8417108e2a2c34986351dc21caa20bc417083231ac75889b283db06ac3b086d30bce175418a86f10a7a008c209801b082a4ee404092a90b6607b2215c41903561d8436985e70baa0c54378802d0826006c08c85b327ed0cbe0d585e70baa0c5437880290ec214f420b841914d24ee45368a450c6a1b4c63592c514ce16cc95841ab862a29dc4c0830105da27d203ac8a1267d00a618a84150832102443f8029121e2672014c32f00ea168c20a8419081221fc2f385e306fa3ac43be876108561f9c3b383e70da620e4014879907da1ff49dc897b105e58143f286fd275214f4397893d126620dc48481ab295e272a41cc76707ea0ebc4cc883903a2073c4b048398da61f9c29e83f9112a225c2bc8937108e4bea03ac075135920be4658dc1140d1b3e4c297432e8910ae20a8419085621fc204442b865e01d44e48eb106fa27544c740758ec20cbc03a86cf08561fb454a46cf882e10643b187692b5a2a3a215c32f00ea29b41978075152a0cbc03a898f0b621d84197807513ca0f9c34981490392034c9ca8839135101d61da8761065e1f9c3b38149062a01d44c9432f8b2a0f9c3b08315130e16b43b4814d12fe0cbc21588e1130229dc0e480d30fda1a4c72193948857261c19785a10af64ee40b183150bce175437b882e865f0cbc204c3150a7a008c00d855914250cbe1f389870ed225fc9dc85a1029a16b43bf87610046006c20a84190a2a21fc0408409121e0cbc367842b12c9243e3b08315130229dc51986d58fda18d4994432f8046006c04083e70a7a1b3c4b5898b12f60cbcb0c86350f321c0c1d593708d9f034c0e6807708aa28ec090835b28fe316a22ac413082a106431a96291f16130c7d5442b8826105c3458e7688134ee42d68761062a14f4204899d134a26544ae89610fda1a4c3e780d30c6a233c491890f0e56327c354842b0daa1b3c17c8455262525fe4cf8761062a26e44bf8d610ab2266c53485150fda18d49948a2e933f261c3b083150046104c20a8a5f0af6168453493b90c6a58a494394a51d2d2636295871a91c31d8418a8415083223824c3c76115161fb418a8a73082a10642d089872772299c31a890f085229f443f8a372652268a4c2c49327fd238638087031c6d232e34986971415211e20a84190e021c0c465480fa0624104264904c8ec30c5453c85e70baa4ee43b086f1152e203c5468eb1138a15fc2c5882f805a104c00d84152552045474e480f8ec22a5c2f385d5062a1bc49dc8a790046104c20a84190af2269c47092a91d3a5294a70898c8ec329ac2d0859527722a444e880230036105420c8761010228f443f8a868ec3269c0118413003610544c6808100ee1d847c48f9708763ed23b0c98d039a034c09083e90b2a2a342d6831514f214f42bd89c50c96294c0a68847101e157441794351cc50c563b08a6b0ec226344d3831514222a34011801b082a105c3fa859d14322a0c0408077085239cc7c8472f8a7a1cbc398870313b91d862f185dd14060c542ea85e70fea167450c899f150218d43b083150fea167450c93b91422105c4c28d7f00ee3e8a50cc41508321544b7a85ba9407280c4c94a13810207b2508c5911421280e4b78a711425279620a84190e02295a18ac315144d238629e85b30f190c564f285e70baa1bcc4c983150f3200b4209801b08323144623431591e60d8429e878d0bce17543798551143220fc4d68315105e23845bc49e58bce1754379802d0036280c3cc963313ca23cc4c981cf2aaa225c4198315022626b48108551107e286218ac53d082610642cf83150a2215440818a190246) (ReplayFast.packedGroup 6 0x31fc2148c7a941f18244f74a0b848a34c2503c5f31a25280e009948693ff4c4446a8d2289130a2424449fb856e0ac413583da93eb012408949f38c4a19124f8cd9908c527be33087b3054e1a324f6c03d1ea927ae8d5800d2e951b7e2ff86de93d317cc021841c85870b0c50449e78e9619224f2c5a70dd62dea4f1c4b50d7a1dac3de49dd87de1fd43b886268ec307343b049d98b4653ca4ebc9931369275633f86851349274e126808693a303ac2658498901317f426d878f1012250a1b3c367025214c24e7c76f17892736386875a9397433496690b092db25b401082ed1439272650f9033138f10e481d49c58c125852410c6050df101b6036934682bf057c3bd94fb09660e8a13ac0ad0cd609d2388c0c5017e261a138c29301c200dc138969286cf14bca38871106410a061408367299107de0fb95950fc51d86069812300ee1d8441049c38b1215442dd81b1027526fe35e84ef27bd26f631281e10c0a26ee3a1932f2db619a42f544098c4a1022313c6272d81006e00d8ba49373006c51249b780363122343c01b0d0d26d600d948c86ff006c1bf49b3803633fa4a9c01b12a526c600d9740935f006cb3b49ad80365cca4d5c01b17cd26a600d96d2934f006ca2f49a580365b424d1c01b18ed01c600d8070933f006cafc499d803653fa4cdc01b28f1266600d94fc932f006ca19499580364d7a4c9c01b27a1264600d93649293006c4a4498f80364e6a0cec01b0339262e00d938c9313006c975498780364bb2017c01b005d17ae00d85ea92f725ec96e49858f1e19e24c1c2cb13030ac460b497f8b922d0a4bec293052a40d24bdc293052a41424bcc04112ef1ac47aa4975a126088c82c497383761f92487c5d3121d12fe26884be92e3130c507436587ea0d924b7c3cb27b525ae00296da851b1fb414644a78bb6129a4b4c76f28410e0602283808bcb1814b47421f8bca087a432c70910c9211e3888846906f0a2441b4965808a275a4b1c553159525867498cf092bf00f4671430d8bfa0c321c1c601070525762fa970692af1fd45e14595814216524a7c01b05720084a04494b87d23cb24a2c627269d248e2638d1e921f176ca4141a98a8206a20b8c57d02e124262a1954091c300f4b3548cb86c24dc2432c5db2bdd215e13d8bc0908f176caed483b86c24bd241bc5fb261917a635e8d408bcb08d48c3455f89b2462228cc35b18b50ba61a9944e824b1fbcae24027804e04949d280210572315a013c9ab0bd20ba40f281e3024a4f840138019274e25a428c855e85d34e9c01082e90bc91e6e2d087c08d9f1fd4a2445e58bd207940f1812527c229040138019019a27a41d88836824b078c09286cf03c21e6c24085e5024a1b3c0f1883b21ee0a548d8483b857600823cdc125106e1b3a092ca230d9e09ec9d381e503c60ee41de812513de26d2367c9e30bd3078c157848116bd17968bc90e10512463a2ebc36f04bd157e06688368a775b541eb451992f225d41d68962891f0f042ac43b3a73e3ef20b9c54d2b1104964f48a5b07662902010c9ff03c2078ca8182d10fbe52c409281730b4600849ab87db270206f406787d50d1e17a4015801929d614e441d84b510ae02042ac8519091e14ec240855f0bae07842ef86450eaa092a2afc1e31e9914ee0d981b90056006499a4519836606e4015801901964cd2247c51913e105cea8187df2962078c0f082d1036606e406787d5005600642d1846b29d6065441d8118824b27fca8187df2962078c0f082d1036606e406787db0faa17a401580270bca211c09284630b1615c42dd93df08d211ac2aa9631033d04964ff950303c2078c16880cf03661f7ca588847037a06e43ed87d50bd200ac010853b0b7615cc29c84b510ae04944be898912e22d2c4c1412593fe540c3ea81e303c20b440d9853b00421f6c0dc93570b7614e42b980cf0fbe52c442381e5074e1a3c0b985af0d9e07242478a2d14ba290c53283e90e0e04940a4857b0ed2157c9ca448f8bd200ac25a848f146a28c42bd96b28d9f26dc24789ae8a3327ac24789e682e727fca8181e103c60b4406781b30fbe52c442385d700321f5429d87db03724bc401081bd0b7617a40158573096a215c29c81e5074e1a3c5308a6f137e29fc53d857b02e61464245868b05f227c20b9c9bf039227fc0f081e314fe257c0f282d10372540c3ed83a71496298401380190162033413d8173150a0c046228a588a7727fca8181e103c60b4406781b30fbe52c4423868f0b6614ea28cca170a3226bc4d889c313761b3c4e345198a3229345148a47149e29541f487070fd2253a28cc8650cde146451c8a8915261b3c53a4519944605241f381c90b621d9c3f4879b1296251446881ad12121464768486583c6400cb1889f313f6279c4f686cf8e0e1b3a42bc7df2c1514ee23f85e90056177c0f1847d0b16400cb1884b5025a279c4f689eb13e214ec24748478faa539c41dc68f0042175c0f080190a72155c2a895f301022b3412789d913a6123c4e74839a99a44da41bc1e3105e20c67eb828121ed20be13e82931ff11e663b787bc8f1b166c2ab850c8f0b07542cf81948ec310a4a2d472f86de021a395c625048e4fb237ec5212815192e2a98be48bcf1ce43a287e48bc752949a0806100be215a2eec4dd0996486a2eac7df0faa1d5a29ec70b0c61))) (q (ReplayFast.packedGroup 6 0x2b248954a7f9632021413d8297140e09fc23d80a105220fcc8a38a7f161e3cac0b7956d13ba454c595d3c10872345c0a995c30f792c3e13d8b1905220a5c503827f014211ec0428a7f228e111c21e87bd22a6188c9ee851f2ac6004c61785b92936033253fce6b14fe2b72564c0651a71021614b847b05222b248948b0f010a3c7c21e959522552c3e148829708f62b248948ccb15952b26503829708f60a4414c914715920214795843d2b2a454a564c291140e0a5c23d8ccb1cd52b0600f89aa940f120414b4839837206cc0cb48318fb21f443ac47bd852245a414c913084ff0a4413f88388b570194aca8d38852f0a4460d88310cc22c641f9802704f616ac14b8a070c061a3423c8fd915821fd43de8fe1088e10e4776956d1fb51ef6301866108fa1a343de82730ee250dc98e47bd8fb617943de4a078b560a5c1488c1b1fca281c59a401b87e6006a503c2910b560a5c7f28c1b08f23f64222843b1c023f6c0328d65294a14847df8fdf099603ac021847d13d235ac7f1488783e22b24595825504020d3c4438b0e8037182400d8b430d1916ae1488c1b1062198458c802704f616ac8708a070c061a3423c847d16961fd4894913304362d7c89586232ada262c72a824b0e961ef25afc2911836180c418866104f61a347eb8b1907e60ae421c8d351c02217c453830d22721d243ce96be940f0a4460d8a07052244d460d8479225210ec895806508660a4460d8469225a44d47eb85f3088a3804a52852120b644bc07584cb1a2622844ff847d226516ae148883118362c64013827b0b562b06301866116bd16ae1488c1b226a16ac895843b158116ae1489135183601bc317940b0a2a16ac503cacb158116ae1488c1b15820a4460d88310cc2009c2d585eb0d56111470094a52ab6416c8978a07277a27422d5c2911836182430591392252111470094a52ab6416c89791bf19524cfa148cbc1052a0a4413e85ab23620a4c8138b1904f62f0c8c7821d178a463c5f08f7d087a111c92292550c4610d4ab1851f002630bc04485b929352f861f982b92ada491469a885f114e11fc2f182bf24b613748534bc3810a3df45e18bc588f648ea5e1c43d2b2a4912042c04701092f0658c8bc1052216ac14a925f0526409c23d923b087611249228f7d14ff5a1453f4bc1852a0a442d5925f0526409c23d923b087611249228f7d00de345a5d2c13103852de692184491ee12d7e346894987e60b2c312894893bb036468b49498c8220be4d2898e8b571204417866105260a4458c827b12922774301868d169616ac5bc4a93833e0b5a2d5c60305220a4c7f6821d16320ae42d5824b2ada407c69a92f3109628222d5c29305220924778843d088e407c2d58a92969759d44ad8b0d8fee1e024eec29305222de41488293204a2524417866104f62d2c127843b161a407c6ee93490dfe27743464949905e1984149829116320fcc013827b05962d7c812860312921894346864127324c6c4d289bd0fe61d6a5afc29305222d7c5bcc47920392d7e58c8b4b040a106c2fa823305260a4421d8449088a407c7788a932b52556c5f08d4496970a4c1488449010e3bc25a1c7a72db520be1488481105d16ae31185aa84ff09fc14c9104906320c413f82971fa52cd6776844908f23f6258cd3a715d12c3622493411de12b2e78f844922692b0623c9128952f13746a24a95a68205ba549d03f16692a46079802e951f2bf455081051569248e88191591fca4584491916c951b1fcc545c98b0f712a264d68828950f23cc9558b5a82130424a804a85a9823f8a541c7a3286d2a064d6856c94ff0b5c02f8d1694fb00ec415881d2acd29ee02a808094f305840e14a778aa629d607b813094e71afc4a9965494e355440f34a47960e291c6434a6f85620e5415b4a6d8436021a535d21b02d24042534c5ff2a41299e0f1866b1362190252bc0870492101c52b8c5694a309ec8018a5127ad26169c2898494cb17ec2ff90da89371724326849b0ab6118a530c55d0b7e1704280887d0929297e98888d52356003424b450d8b36143252ec03d1401296e1508653168928964d88a2494b3194c9a14a5792da091c1249515009602049a0801f00be26ac16887df0c3e58dc3328557136253da52ad11f043a460a529d57714a353ec6c94a4ba8a60c82143ca4b14a240f414391ba94a30a241508ffc9053199c231456b8ad625ca083c09102d200ec05d8829020d27ae4d68572924700ec491482781d605a401d89ff104e042a483d393284635a22e6c5f70ca6103c2ae86af120e173446188db13d5293e0ad802e949b3f54890816920b11186230856e94973f6c8a9828f21f5141e019850694933ddc21e923e948f0c046524a4586da51ca253c431094e364a521c6032d2d29061c79392947f1fd42c685ba947b1fd42d085ba85b3253c16c4a3b89da35b251cc6af13a128de01d8169267528d6a768127096d28ce0ba81c2946328c451990cb09b642b2519c4c3098a42d2518d4e521ad28be3878b0c945b0b2cb1d49498c062524b4e4a29945228b409c813520b128b678e81371dfd28a68318f24944f30a437843a18d820e82512c9a50eb5288e0ba93189443003400180b6943b07843ce87a70cfe4fac2f54a198ff21554b8a4a1791f6160250ad38526e5284e2ed85d30c89241630e89049423) (q (ReplayFast.packedGroup 6 0x323406a8c989c8717f4300966522ed2b2630287a12d7d1dd61d38775159138de1ca90d696832d0498f4e018c4a40e26e0c6611b8a27bc4d287ad0eb536b63018e552d4a1eb43d196be952704cc08647bd8b2a02848e0931a852b28a414a87bd15253666165824a9aff1ebc13e8133145535ae8a68295250535163ef87d50eb51de63ba877912a514d63f081bf0a6935063ba83a69a271f646894b4192fa10f45a0897d087a59b414a903c9a6348047b5843d2419348e02395c126825282542c9a50ead0a4e54282950526412a51cd33f277a28e268fcc5f0d19344e33680cc8037006c64f427d9a2646bc13e91249a270a54ada4cff808e57049f44cf18d0a19fc0664ce3adb652d2665c56f0ef932a636093de993f4a04abf4a2f8ff628ba63bd2d104212d0614993008f5f51b414a8f188f4b1e943d74aab819a1f923fbc7d907260d22179c08504f60bcc3fb87a307e60b4c3e1806718890bceb52861b2dc90bc65a082f105e62aaa635c01d1581316e4f2974c985330a4a6f84492cb1215e15c802107e61f9416b80cd0c5a085a00dc01b10ad312623e8ebe96832a6c17c8b40988f0b241a64c45a7d6085a54bc601152d30be3f293eb019a085a614d0292066110c7794367a68a0d9a610c4dd1461306e51884e127ed305e32e87750bd52b060098ac097cf515438a85ea974b2be4550835315e9271e4e39029087e40ca4e3c445138d2e56224844324ca49bc262926889431b2ca6284a102612d2e360851095931de42f549c9a7ae122a4c6c3f30c4e4e3a3dec7bd1e2604dc7d9496b8d82221ea6293de8f5f1ebc3f247858b4e122a0c8c19101111c4e38984dd09be480a389d1fd09c248b22c8c4db212114ae27084df24fd0e5626b84d909a64a2a177c62708690a6e14d90b31e2210f485e429b8536112421d8f0885373c1c22190aa819b1c5c38985ea8037574c20395d30036086c042827b06de067ca4780cd04861ad468b80810092012c4cb829b274a1e14605429b92fa532c5f3829b088a4b7a14dc4b9299625f44f488a910aa10ec2a88d650b66122c52884e712f629a414d8adc819b006c06682ef2ba62fb4066d5d306de09ec0cf948f010a0fec00d82b9004203341ca93a518162d2c27e84f5032a10844d34395849e006c066931f299614e4ae9836f043609b422188f3172a18d403b888684db15445f340cd849e081413d95d306de067c492801b010a5074066817b078a26345d240cd84f6574c1b7819f283a0214127948f0036033400b804f072a09b410281f107f60dbc1fe892507e616541648b2f0a561c6c2cd896b139114ae291852b0b210e5613d95d306de067ca0e80cd009e005c0428867049e0814a4783fb07fa249400d83f30ab22d0c515859505922cbca2a852b1592070c4e483950b1605822c8c1c3072a0f7c0b093d70b2215b2605c6f516f225ea14dc29b1fb52f9e5a18117132d2e565ca8aa0931b0fec1f982c9165e3aec0e185e1131928ae51591a29393183c5bd89c907bd2f8615c80210d361a644d885d48ccf199c3f24bc5a5be153414c497d92fa56f25d2d5951e992d2ea65931f089225f4aaf8e6a95931bd437b83c70ba23aea4e4c2b900420fcc13783950bd6070ca2a8130932f3f347df829b20d109ce39d87470fc9006eae984072ba6249400d83f3010a09ec121836f07fa0fec0cf948f2682020468b82d304e62cbc02483c5078e5a946e285d30c121c6c23e85bb0aa22d0c5bc93208f6f345c5e14741a22e448c21d9118872f06cc2dd401b88f209ec042801b04aa0dbc0cf83fb07fa093c1018201040a0fcc1368b4b0592070c24083970f461edc1e387e5174a14ac2dd439784f602141368b4b07e60b240e18661033e1a342e983970fca1c6c2959000872f2d2c1cb94ad275e0f7c5d28015004a165c0ca8461093e046200dc24f0406081412a8c1108f20fcc0428be1053212044e4826d010a09ec1ec801b07c109b6aca8bc48037054c5f082b900420fcc042827b0cc20b241cb826d00361d0423e8ac90a922b6c4cb81830a252b2656482931e4a459c224914093931e8c3d689c897c30b2c9ab8bc596b209f40f649c98e821f94386940b16b2287c14989c9089610fc77a4bc385ee3fda139c27305a52f0633085ea974b0fcc1648b4b1bba070c0128130972b0be45b84b818fca0e9ca29871a96f32de457e82f919252de6b718ca505f22c1a5afd4bd030605dc5d24b4b872a02a46ee4b43951e0be45ce47418e821d4c3f24b358a3e0b5a595d59500512c66777900b087a4032052c0a501b529fe53f8b1924c21c949294b198e461ca492b4b0f961e48e421f9232961f10e42229242959757dc5ca8f8d08763e6a0f6cf45159607b47a34acb887610f47a54759934a1d62014c02916f248ca564d0452b2e40ba549d0951ed604d49124a7fa3e647c439091ec940f18c44c5409f813e03324eec4db24c120be417868c85ef36b458d429985320bdc60547bd827204cc8684299954a0be45c0429783e20014a29833f18be17aa148c1f1000a070c4c4903884ff48c491584df2129021613d8b1907e60a4414b8a0704fe028423d808514fe0a648948ac90f7a3c7c0b7956d13ba2cac89547bd84f62c641488297140e021453f829908f644a45648447087a1ef489586230862147c2aa8a92959344d4565843b13ba) (ReplayFast.packedGroup 6 0xbfc62042e796060b9c5724d878cd219941394b4b8e8e2d2a179d41f05e5360e6c191ff0872482a6c1c43f088a47d267fc04519fd35fe888933309ba4b22555c3f1155535aeae583249a4717642e8864485e300fc1784cff807a01047e24cad8fb21f443ab4c9f84ea400a642c4c32569316623e819a8c17182c21247bd8fe61ef2346c5d30d19306695f927f08764a72205c40b2b3d304e4c982d6981701742b04bffa51e137c9434bed819a268a5f3c01727dd2f1646a830e978724c4983955896f317d41198b2e96971cec62f89b0832706c40c944a78bb6129a50ec68514391a5e34b9612804725b40114b418fce2d0259bc76b166d0d7e1af8bfe8a5713642954191854a0642244c5fb091126d6a8189b486ff17441bf490f8bc2243a4ccc01b28d526464b6899888c325b44c8430380360c0a183c01b060d0c1600d830482bb0574230438180360e024b1c12912c512b60f884ac968b153460c40b583b602d25a1c1c728f91ffe20787fe96830d6c6094b378fb2360a597c01b2bd11a4600d869095d30a845a241dd881e077205cc01b01711eee2678ae8872b2cbc1ca87ba965f49fc94284df215d2b065609087098247e2574c4d51c6d2b0625e84d721192a6e1a493d31311067e0cf81e1068929562638c2124f928ee158838f056d22563f3889493474f4c4d14a2b87964e4c4ef4a0d888247d2500d1fd241210f47b349efa3f63d944cbc43d240d219e8fe8867241125f61e5827892f726e43ad495b940232149b9494986de0f6a140c2bb050112ae18e84ab063d240e3f58d87128d0ed61da8c6e91e3261c29940a9815209e2447d3f71836500c5184867887648a2420cbe70fc91c566068715180120be4138f1d044e437a413c21d046208bc79747bd934a2a143ce87e48f6f4b4410a47afa2622ddc91a439387263b9a3d6ca0d14a91e8e7b28231223d1c561dd8b928d6b1f6c3df461b8c361ad489a82351ef51ad611b82411e3d186e8f8911504723d6a29dc53b07c112d688f922304723d92256c00527d50f169c18ae329da10c21d8c4c7104d02be0db80af13110eae5d183b917550d8e1d88ba286bf0eac1db8ba085ef508c25a42f3adc2549c2f542f180863efa16ec2dd11e50b7e38a863085bb0d8c1af8b6685b712b408e42d587de070a166c04d29850a662e785db0de10a5633487e485273bbc78e82a11ed509f60e1839d0fc909b665683c0810b459c1208f2480ff4d649e6401b84f6021400d807f04da0b6c4ad87ad04fa0a4c1b5967505e50a4e13e826d04f6021400d807f0f5a256c16d87fb271206ccb3a87c284fb09b413d8085003601fc3d6895b0ff60b6c1f9860312da19846e289a50f4509b600d827b010a01fc1368c9f0526091c124827d28e60b4406c95fd0f6d09f613d8085193e0fcc136801b00fe0a4c9a0863d048e1ad4124860312da19846e289ef1b823774a5685eb105e26941c782cd0d96155c2aa827c85270fcc6d6426d803601fc042827b04da0fb4afe8dac84db09b400d807f010a09ec57483f31b5a0a4c122875505a60b4430d81b314790a4e574826d28e62f0c240807e84db006c03f860312da021413d95170cc237146d68293129209b41254293a8760f1c5ae427d88d216e45fc965c833f03341a440d7837a19f416b407f81ae25b400d808504f6067c14982dd0532400c13e873f06d601fc1f98b2f002a007401296dd136909f620382dc833f035c14c819f00361d545f6895a833f09f41f9829904f6006c06b808505ba1fec17882d51cf6067c14a8d7f0e7a165403f87e485ab035c042829904fa0b743fd938905e206cc1f9801d01424f3c47882d518b2387214ac0d7010a09f417883f304f639ec0cf829485bb09ec06b89f684fb0a6413d801b01ae021416e808705be1cfc3aa886706d6394451582130f5e2104735813504f90b7e06b827b080e0b7214cc01b01ae1922149c0d705b509f659b82df1535067e4818cfe81af067c06b826d86de574a06bc40704fa09b483c801b033e18f414c85550862035c123931f168204cca9a899681af09ec0cf827d003609b42ab8adb0aaa1d244bd873d200618fc64f896d010a092c06b8a5726821f6c4c982cd12fa4fd427084db071e265c14986cb0b1628ea13ec40704da4b7c83c801b033e18fc31e8c9f12da09ec14c8139026e152498f899715b61fe49a08049144a020434c8ac084db101c64f827b010a006c0cf83f31a46092c100829904da1ef417b827c84db09ec042801b033e327c1f98d230c7e18f44b682951cf6062ca0e8e0d0faa1a6451240d787e60b5c169931b01ae52b20cfd5d30ffa006c64f83f3010a09ec5a19003033e101c12282d701ae52b4a1b8b2f124a223c0fd96bf04ee174c1e2826d0e35223e5a1888f1d7e16842cd8c0a911f2d0c13d8bc5111d2d0eae987fd0036327c1f9808504f6067c203824505a61654a1b941d165e24945a58e7b03f65afc75d85d30c0a0f141e3871b0aa22d0c5bc961e969709ec042819f193e507473d801b169639cc12282d701b2006c9ee847b1ad539ce2038295053130de066834c96970fcc6914a83adb62d2a3d6cc370f5a27dc1f68a83186d39ae11890dc9ca30fb40508e508f471e8cb3a87e49cc7180c68f4e519ca22cba541ca83280101fe03f961091e323c46bf47338fda1cca727cc4118d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12da6bdd3a701ae09946bd8db92726223c2889698965748f4923843d1efd2bce5958b6086ab0d545794f958a2215444834ee1ab2a093a595cb2b17ef4e9c49740d9a57a03642194b2b8d162cac240847d055a0754a4f969b28ca51a4341816304360fcc9d3827b049e080c100959522023e541ba802918522d643fc8ee11fe6577c5fb86572d32432c5234b2b8d164e9c2408b2b05590c6e230831b20552cae132824f06ca2caa865c793101d2b6656c837a8d5b4084aca85cf0d593e9e6fa837487230f6c1c88374947f1fd451f876f036a50da2d4c5512921074e0c08fa681530f3c156941103a616a43ea92d705ae02a21c8cc1707220c641d350bb8c06357432050b78f3a1e9cb5f5037ac9e144a7c7cf8f01c240da857caa115ea2ad458392e315f940ae4a782d09ff70b2c4cd4ae3a0422b8a5a5d3930a21293e1f982a70556093c1018201040a0dd44db874d169627641ed8117278a0c6c0298a4e9f13212c429930f103a3e247fd893120553e2607080bb22e23e22854cf0f01c23f22831ca992c8541460ea85a3293d2a163fc8a849ad30754054c19927b202a20c2c74d0ab2210c0c24a358bb635a451a480fa76a03844074f9582223e52823c17926f928c60f8800503c60b2410182671461411605f903f818a00ba81dcddd0ded40e634586f4a06b4f9c6b685db13d53d0696883391e814086aca84612d4e0b4266dc4db213132fe85484dd2479329eb2a8b31186e0dd2592c1f100092aa65928cbf0602336a1c8c1b707220d321cdc54d0a822aa219ac335066e0e6c4b981c292e325c492743b5994e546a1b2c365076a54f273fc861268a142a343d6df1f151a0673f87e4832712b434341858c120f0443f86bd2a961a1c3408629032505e60c28179038537a600a8de89cff12b434e41dda1c644f487c81dd22892ede30a8560976739fc810439b83860e6c4a64abb976e2ecc1808abaa04f26241a646c58ede1b12811c16720913fce1c185ff0bea4a3a5f7c555086525c692591cd247225c489a44bf97de3fca20cc419097d3fce93d84c5251d27764ee92389f5b4b2494384c9256d3e167d68f85098a3e3a642d33d25cd106620c8c8509b63fca642c419190a4a1273fce7f099e134491e4e7fa4ae136c91a48418fa6210225fce7f097e4a2c25e92b8a043494492e84d5246d0a7614e90a2a03f05542b748418fb21f7c42050038c121a2c23e811a9ffb3f74aac8fd29ff34434187915e9fef37b405d809121f90b5616a83209fe7131493b43ad97a22e3c1d68bd28caf195c956926f08864a3a5cccb9911e53fb607096c6984713fc6f247918f22308a558c017156111560798ee6885b1c34216428388660a0c216442ba69a404a20bc455082e10aa2b3c5230acd3f860708f889faf28344f74fcd8892424a7e2c01f01b61aca7dfc4b927be2eb27d9c7a10bcd313622490a49507154c54194908e27313457c45918e26421c2c89096852b546414a8eba815f06f40574fa98ee20f5a7d3c10f02ea01b401748198dce1bbc2f54325864a54e440c4f2d93fa0d42406c80d2d99001e2fd800703dd28367968a0d1eb9292652492349f3f03240294f95821e266a7c6cf5d01c2402a7c0c6072a4526162fd898503d50d461a895109eab007c7aa4c318c6e30c278cc40713ed3c5e23b8ebe8f6f12b43db4357ab2a0d5a74bc44b1f0126ee0f189ba8f471f94a1b869c84771e8c78c823b0f4520be74b81c2904f20bc4138f169f0f50dc2f544b58c0e4fea1abc7e308624e0c315834a810b12d4042823706ad0c2e312830a8acb007400f856500d93d5600e816125a13d4e06683469e9b181c4f94f498256084a7a3d42318a53d1626a84d7212d1b863328669265d1b6e37085c10db50d5e11a8fb086a30d5c5b3835116c50d5e1ae835718c13ce68ae912690431d0c39b898f2db62082316d33725ca14bc298862d2add3cb622384391ebd3c9623c8f6a9e3308bc7924ef79776397c5a349cb9ece1e3c7b5494d8d660c8a0eec61503b91a36387868c8c334b3430c84d312991866966861913953b863a396db1dc13b0e85790c509864332749d4fb1d251eee3dd83948d1b264c76145e18bc21a3277ad28716ee45b2481c6d312053a1e74391449de7438c69a913a9dc75b14503ceb7140d3b0e761898e9dc31df41394ed1866a0e440e14e87a51e49d48da8e872165064e3d3879d155506260db819282ff06240bf81c29d9b1fb46d44ec9935a15c2689c7df1a2535762e7941494ab0c8c6ae8ee694631acc017488f911e28c426f8a549b071fe43fa86f497731fe45dc4b579b0e26c25a6cd83169924263f6890896a30f3c0cd4b4996a22d245ab4b518a8215345a84ec3841a14f21dec2b1077a0ada758c68b01713a763cf876f1052122a74bc56b17ed0e66aa9832307320aca16ac0fb01ee0b5418f463991e618e4b5c4a7987da0fec1e18a789d274b9c1ed4e77951e0bfc5ce4d7f8d160ac415b83cb2aed2ffe8888d7f17fd39ce35f86f89cd731f45b5835d17a939466ee86f89c6f09d41e195769bbb3574b6d46678cc6199a6e0c169292d12a6254878a993f09ec64f4dad90524ddcb764c9b9936324a16ec2dd16722f4c1b088f298831e846564bc9adda31121dec26507b50ede1de83b7190d0b9e3fd941085cb0b945eb8ac305da2f22172c2e705ca) (ReplayFast.packedGroup 6 0xe8e34580d108d2182404182430436050413d83751d42329c37a94b5200606dc4c484b90d761af42db8031074637741b282b90a4e16ac4b892332252462c30985f5181511364b68609291252943438061292653c465343d3891e0dd2155c7ed0c6a1aa44908937051a19cc7d28c66851711f49bd41c196da2dc44488b6881a307041e980d1079e0aaa068c08303820f4c1b4872f01a21a2c33788f304c6153462485b30cb20a2c1be8c930aa2393a145cb0315ca0a2c57a43d381061a1c0248c5102250aae23e969a83bb060ca4c41c198ae0346041824303820a9c168805f294a06cc0dc82d30d360aac4b682b90706086c0a0868b04f611f423489b7032a1aac3438081006211341fa872f06d250fc18e88f30cb203441e981dd1d0e18d45bc465997fe18d46528c6916e24b8c5d3444d8106090c0e082a705a61f5423e82d1036616ec15581b900be52940ca868908d21a6c4b689b70fb61f7c34583db07220e9c2ab8555120e223cb4c41c18106090c0e0804705521a1c81543b38092155c08c41c181060ab4132824312da0dfc0a0868b08fa1a2423481c106de1a1c54285572926066c1b2958b06de52241d985570a4e5a6417bc4df19b507061568267048625b415c8383043609ec0e0816303364b5c02482d713221f7c3ea87db05ee504425c810f005e015422685ab246648e480e91290d8e462a2d5c401225610ec89a4527a482496421d9236889b0e0c3a387510586204421d91750f26291a0e0c2ad04ca090c4b6837f04f616ac4c982430572086c9d3836507060dd47f48659089a149c91981c12251149e16185272269196625c8559176516ae121896d07e60b5c63581b9037a4e9c1b285ab294a2c3c3438375019a59149c98ee7295614442db8aa9249230642ae924c8b570fcc25c8bb30b6e1a1c1ba85591dce37d21e9c2c3083a228498792f3220e16ac32c843b1a6a43ba068cef501a21da41e9957303b91d461c187510382452487191291a6a1e4c67d885e902345448728fdb260a2044a8d47479dea1da43a390308ed30b0c21d914e838307a4425885325e6207469a918b23263fbc01e81c08ea340a48c8913b24d600f45db4747a28649a48cb86c7807a184c2b04687802e249a1c1cff3070645242f891448cb3442c49c8fda8b57417c49890548a531494291882e85171a54145452785862452226d237058644ca1e9d30f25e624c48d98d3522f50bde02494932a6203cc365414181065a140a040998e06048404c414181060bdc34581410e9a359437f8551053109f61f7831c828311a423e86830106019417b8081009200c400b8d172682021c1218539084e1a2c0398d650a2a149c29085290a22223c2db85b90dfe176c1e995a704fa0a9c10d827b069e2dac57583ed18a20da41e1894d14f22bf42ad8141106a22ec22683830802107445088a92622235440f8ffd1ff23fdc0b490571b9641821e9c5db0d5a34e4b9f82650372332a0a0c14128ba286a1e2c267205502a606580a884fb0ab4aec827d2b610bde04182f70e5e1a24341847d07661d1c2dd81b30b56315a1d9c96d15090bde04180650d16020400b80490d1211f42348c490dfe35942ed962306ea09b499b82f706450976358954f03d1073621e914e830b1ab4ab240d1a4e64abc21d929281070344041875518920972041c083054e03440c28633069e192412e83d1079e0da40e642bd8e0658b20e6c66f11e6312429c82bd0aa242bc13181cd06fa2e746348ca51682324a1bec2ed0daa30d2131c26316e10af672787ed04c65874994828b0d2a2b92131caa105da2d6a12ec0d101060a9c62b81858c0609740c282d10eaa1d440d9900084bb09144f941858c0658bcb6b82d281a30614172818501a20dbc62b418581a21a2c04182a7055625b413d82b90d1211f4234902118522d640f68263030a31243a683b2830b09ec1558c2916b20a9c0f6825d06fa1a241ed837129e227640c28af284c70a9c344902103da0aac61482b904f6086c1b78a4f10c903461e980d105c9038e6ee93ba81a311a423e808305560f1461482a703da023c5ac884907a61a2c13d821b049e02f40f8800518ae0ff41b48ce31fe6219495081eb05da034415e80e301c2212c429930f262220746f686870cb2098cb8c845d02921da44798b7118d232943f3894a8d0f3e447d1843b1f050f1634483d30d16020c153896d0d0611f42348b8b1dc22b8c1bd83c307fa0ddc55583c50d8e4e4c9748cca878b0f041e243d384f6020c15582a70d161a2423e846920422b6462888e11d7e0ae40f68b5918522bcc37a83d3097218e45bb8687113d2bce0f68b5918520ece432823104660eca470cebf057240846148b5903da086c43286f5264a12e444fc08f007a079c4708b771f1121965ac803d0cae3fcc0f592a11096214c070930f114e24c47d0830d1f05097601e825d10d64c3c40e88c7109637b4ac0889f01c23e8c7c58fb51b3a15ecaac408395e6180c9d380830c9259d44f987f90eaa11f42dd81b305ae0b8a041d3a715e609143458b610eaa1d2c62b821b274e25b413d82b906fe11f4240895313b20ab41328365176621948a68083165621242ff81eb1096214c97988a71a6a0afc9194865ae7a2194b4c4b618d162bcc12286030c8258bc23e85db0c42357424082ad1af62d82865c509206e)) (q (ReplayFast.packedGroup 6 0x31da06ac5d90ba2518c54540c787aa031c2d287f51b361efc3b583cd1ac216e40cb81b9194627c47568e87171a066cb4d86b5052a0352063c3cd1ac216e42d283d5032e366c65186b503361fd4b4d80c71d0e009c4d381b913e2051429495b7177616943fa8d9b07aa1efc1e68d610b72065c7568ca3037227c42aa876b1d0e2e3435c4e87879a35842dc85a5032e06e46cd86b5194627c475687f52b2a3a1c0a285290a6d3a1e1e68d610b7216940cb80270336031c4d380632b2a366c0dc87c11d0e1d349d280709d0f35846cd85a5079a16e40cb819b2d361ad46518ead0fea0a540a981b925d20d2406ac7c3003603525ddc01b104e092c5dd407186ea01c41bd4e438f7237743b6876b12a5366e1ea8d9a9bdb0bc420e4d9b879a1694240819a879b366c23483cc9b3b221c0e143cd9b3636743fa8d9326c254141e693d69b3b366c2d293a507aa1ad423592d7056636721eac3d5017137a69d1841c9b3702e41ea8d610b4a3ac40658d9a9bbb20c43dc4dc586ae21fa6cfc03d2aba30a241bc837091136763e18b5c9b371f046cd848a9af712e46bd45998b321ca439291749af74f7c20c4b25964a093a6b6c0492b750cd602480871d4a093216ac33505a9350612a8f189a734d14a7d94a6971b526c5c643f991360fe2683c8a1083933ee387947491db225c41981230a8652ba0a1c1230a86050a471c3572c0d1d960eb94e8834f1c043b2849329ba238c47288ed1216069c9db4cdb89d254c2665c0831835123699284ff09191e8e33387a299873cb416e42f199fe0bc2660c2a71b8925ee3f989d50cfe25ea655c5ff0c02480a5fdcbfb194f47ec200911e98cf448420091fc98b3150c9f84b818c3a2e0261ad2db23fa486c25e92208d6b1f5435a4c33a8460f7a586c3d1161930c626182be9387162424f89c30b761f648674c29807a07aa611c74911752e5625c840085bf148416f46db888e1b6a58accc31956330458a86d516d51b6e21c8f98897f1a3c5ca84be87bb1e3c36d83dd262d308627c84fd0915306e1e782b6982f1f9419d962681ab2d1c603854301a9304e221914e981b1a941834c0b8a72549c5a44bf3911e16cc1f54bc588fe1f025e0c6a51f692e364a6834c910f14944434b8b8122023c8de4b81857601748aa400f8ca6003a503c7b916f6281a5bcc5a70f0b1e14414c9cf10521ee2560c7492d550cae560832a96db17ecb378cf896c32694a7b49239246419a5adc627086d2d062ed955329d92cce94386a525111336844920f099a4812595c6d317b52c3e3458d7f09152c26219843100265ad23c8cb8d26b10fde20b80290cae2b2c1fb801b0f2125ceb718c0c852b0a544b94af3996e058214ac39d05292b8e721929095c3341c7204ad3a3fa17748484acf8f723ea43e04ac98e9219222e7c5cf2d592aa63b78efc93e31f5ca3747159a622b143c78a008757502cb9e824e850f0eac38a41f5850e3ffc21c81f493cb367c6198c308daf2794a7c456981060ac2055c0fd015503566018c0717fa03545f940ab815615a44f845f18be21b5a54cd10f178a458213bd4fb27ae09dc3bb856c8e430a8c7f246d78e421b5a34fc69f15a52a4613582ae87430e8455184b69497159421b44a3861e452a1dbc025094623c21b3d47106cd0eae1db83aa84fb09f45254a8782ee044a4c6c98d05ad2a1654c8b3294e7131c8fc46438e96190a538c9b9134a5cfa08cc04d0231299e2568218949f1f9c4484a27982e1df2511c7e50c6226b24f0c233047e3bfa052c2c9014926be78290a50472416a25fc4bf1f5925c63ed857283271b9c3ce87a70325227e0dd889e84c308a413047bb8a721eea4a5c7491845186629c8618906b25b460943938fa20e4a417c8350ec315dc41742db8a861d820acc15905b510b63fc842c895304a4254437f92da0dfa49cc1e5152124c60f18bc0894306f425049218c0a299a1f7c3ef170124563d58ac891c30794539429183c20a422e6c4c50b990a5e0f2829691771814513489f835e288a448c54515c1219601389ae87271f6c1c948358836306a417c41b18412046037824a85170a2c2e993e690071d1c0b6816b1f811f2e7e4904d099a41023d7c01b10051e667f0903082a300f453841119bd20544b24410f8222043c017476980361d465678c088e8f42148f7816920111cbe96a920286c72a1c97c82ed2b0d0d7e1af8c6f06c630022c6c7f50b1a1e62363c2010fc51ae69d283748b5716ac479419f833e4f32354d29527f6209a347cf85276919667b68f5d09923d8a1a2c347068a1f4cb2945ab98720d845ad4527a84e320a28ccf472725123e102824e889b0c0458443a386022ca2155d0cd25861334959428b9ada055481a41c188f2020a0a0c2031ff502a6101899a8107020c9b380830152021a068cb0f13c248d2054c0830282090c34580d107da0dbc59886f5015252241b48073069e0a2c1d483fd19c61a3c37a86cd200614e4337855111e607041558ca5160631a43e5851885174e9c0a0c96d01a2020c121868b089a1a1c2408141054e0a2c3a6836d2c8211f41d194f307b50e8e3048c570723118416881b91a810a2e30493bb194e357435c828b07210506041868b02820344121844d09024d044b6827b055a576462c847d07461d34247836504ca315a247c527161e1ebc85084dd2469) (q (ReplayFast.packedGroup 6 0x430402e861d1a6a07fc6b782b9064e0ca483d808d1ad60e3c1b1825f18ad1f5e22490b488bb194c0488d9f16da117423b857d21ad1cbe23c844721691ae62aa8be48ce71a1c127446d88da45b2201c6eb15050fde0dc81b303290a5e9ac82970fc5077e27f8117018e2202060c04d03bd01c6038804d004a0304089425b8aba46aa060c0c100e301342ab80050bc613fc27e84f912da51ec73d81d309021f042db80710c92096c20183f680e351ec002896d021e05d40c092d10bc6092c026947b000a25b408781d30aae178c339807113522d72339ce7b274d096e73d947b28260dea0efc0250182044a0ddc1df2b3106d60da872f245906d60da921b099247f20dad2d5098a47e204bc04d0372227a04ac6990d71024e5da844d157100463e987d90fbe1e7a002c0b108f600443eb81b52b7e0fb404983f106ea543c00281f10eaa155c6b6824e812706ec058847b012a024c592800503e20fc41f6804d04b6214448f809719b619cc9e68cc30aae56ec125467387e60fb47208ae11c4e38d4575973109f238e204bcb25037e1f5c0da87e1012e16eca7b967911e614cc33941bb816211ec04a81bb031611ec049827b12c2564420049618436021c4b04b25964a0fcc1f682e2964b2c9405c4b958a0a16ea0ddd51903760fb40c5853a964b086c058827b1b92024c0088b9507e20fb45dd8b250e960dd2592cd6d16492eee68d86871c612c76abd8278952713f408b4a87ae720d942cb819a94b700fc6fc4a159a2e018c4e949f18c1242da4d9c6871a2e2eec967473d8c065a9439e86408e9f300c5688bfd18125364603473d8e9e1cf473140f181e22a1a4aac2511e310b56a2982d48f7b2afc3de4873ac362e3a437c7fb06d636d2426d42f12a921063578e6e902b021c7b44807a7962afc5e4452f908214ba18ac5db0bb228f418a85ba8ec3183427d971c8e4f09147a6471f825e0612327c2351525121e31195d6858f1484b9e41398bf6006c50a8380811b02348be9113043a006c16391d70c020e042008853103a229c09c91e9090211a423e90071dc247748f18d9f01c230c426784dd02c63d648ef91e121060bae02492ee8273444c046917d058e475c1c0884f26da214c453881d10964bcc987821d00361004022813923ce121c2358467200e478c0f98c31099e13748d391df23c2420c0f180ad0c9e19e45b685c50e3e05b48e78727016e00240fe82b905d638dc13a8b0f16391c9e046917d2226087407082ed1eb234d440391da8e3f0e04429881d008a180410e801b0002513417680090ac1193e00d8e230f2a15fc8e7800101c23d6402489b303ba4bba243d113011a45f416391d70702213c9b6884b2622087400d84010272479c8ee8dd9090e11fc8f184dd0f2a15fc2bc9083239e55640c591a7054a2e4a243d113011a45f41c0884f26da006c30091dd26e6214c40e884b25e608748038ee104e20bb47ac8d352ada476a163c08d22fa444c10e801b08f611e42328477200e47a48ee91e319f217ec32980911b3e212c5b69311297d04e6046917d2226087409c91d708f211ec23291e9200e47743528a5a827318cc046917d2226087400d83810802213c2248445087612e49b68f5923c2476c0328087049a32548f495092d221c748ee855908ce14848f194a50ec10236889801b0272479c119808d058e1a948f48487200e03847ac806308f2475c23e840123c61374a529082858f04e48f3911304660b1c8eb801b12ca10ec8ed862f10a6229c32795a91ac1193e09c91e7058e3a1c8eb42c7858e366a243c47b090d0b1e243846523ba194c889813923ce08cc57482c6890f04e48f391d708763d1a046c13923ce121c7ac808d23ae10ec8ed884d010d023609c91e7102a47a42438f5903e2444c7128e21010e090c8e5808d058f11ec803408d8d4a08cc2fa801b007a37fc95089f115d2214c42787270e3e193c328881d10ea1f3c05b8c0d10de0234163484d890e3d64121813923ce20548f486a500c6444c11985f5003618bc21b93592aca0ae41838873109a07a240ac815090e3d6409c91e72226018c119801b12ca214c21d88a723b618bca528d60890f04e48f3801b222637cc429881d08923a948eb91dd1d5a47a42438a5d200d3ab6889813923ce006c6f9884f26da5a4209ccead200e3bf409c8f589dc3401c77091129d5b3ab47964f83854a1f0a756cead1e8f56548ed4ead887a3ab2796cf591dfb091c0434ead88f6475a752c4491d4904e6889801b0462038409c91e91d5a475c4b28853103a11a4770ca5d23b93ab609c8d9b88f247a240ac47923ad04e607091130462006c01b85fb2d26577c4298163102a207445380b7001201f409c91cb048a5a547a691e1088e475a09cd113006e04cc84181170972250c09c8d9b23ad3a9623291d69d0f11247ac4d9b9f0213f48f04d61a10627a426b908108764784aad91da992b4d9c88991e70466006c23c91d70bea10ec8ed806519da345c841900708d247746cf816908fa478a63bca031777017c009889f03024e5a5c6c1691b3d27c667c8ae9109a1714acd47a9a7260f02255d39310fe12aa27bc6050e9213dc14a97368f3f1f942f3946303391c4627f94928d731db464a45a596d623cc1b08c7c8313009c388818887ab264cb1d43cd8dc6254a14ac7a90f3e5b6c7c341459e82) (ReplayFast.packedGroup 6 0x70a4b5c3ed12d530be1f68c2e9ac30fb46ce4d1b9a3617943ee4d278e92139c45d4d1b87da16dc3b787dd286e181498e4cdb8276127cb414c95992a0952657cb3d065604cc9f14c9587da32540f186f50dc21d0c4a996db1b325a22650c3ed059626f264ac605181e1912299c4dd0a65056601294630dee056423149e589f650e21f1c3e313ca3bdc7b44a5587da29540128fc495474e9c1e880b893933aec4e442d587da362c55182d498ef3d5c41a4a1d87da2872626c5bb17eb166c2d1811697770fb45fa87a10c852ede00a802501510f1600a83c4976b17d45db4b9787925102135c3c904d5069644581a486c30d84b214ae9926618d4b744a4983aa167c6579459207e066a1e2c025078902a605489b4935f0fb472848e386da238a4a8cab90dd61dbc3b590ca8bd30fb429085e885c30b84788484d8c12078435f96550bd61e743d384ac8c5f0d9413582868b33086c0438acc8aa70fb430187430e6e18f462f89b91a3d0e9652483a5088210e47b743a5a466111c7b84229942620d41714225844a426423d8229214a089484c8fc3074a295c78243a5a0b608c41129099176a089484c83a5214e416c52c8465213908a61d290a70d4a18cc2a989af20b60e948538599213a194c1148ae91f85166611284652131154e82d822521320e94853847b08ca11dc7e1909d2146296410d82231c9a41ba114c22508f64262112c229214a08942a98f050876426c31786fe845308942a98efd1e09089683785531e0a0e94853801b044a429411486a50876426c82d8139213a1114b4290a10dfe119c6b282df172d098698792f304c108962a98f0526ce41bc2cc909b074a089434ec2b701710896842822520b60e0442592f303fe0ca483e8327003611fc9a28b968b33154cab68f048aa7416c62680b9074a09ec15b8231088e42844b2884f26da0e94853846b0802427425c8dd90efe11fc61190a30a67136c04643a588fa11e405c90992146006c041868b210a416c1178bbb08020e9425c8ca0874b426482d808d05ee0b0a18dc26506350e7e2a987c684d709941cf81b91099056e2cc8951223d055e1b28287075209ac156861f06ca0a1c1d481572ce631da0abc0c90fb609ac1d2815b02ae187c013802f192a14cc34e4c95840640aa63bc36507521a74143426b84ca09acb444a918e9658e234ec61f055e2a44132869c8e471c8c0464a8594ae09320e5c1cb2a162a1260ac083056d0fce300803f03d6213c9b6884b261e305495043ed87e60fb462b4c15a5fe0bb4a644c0d8d7a544a603c6251e91300ea1b875e97931484687497592ea41b25ddd099172f428c84f84c308012d5685f81692079256e0b48fb687d30fa43818b9681d3138407449058d4a03844ad416b920a05ac0b49024920b408c92c48458a9a3ec22afc845127e2d52295c8352e7e06cc18a436386c6157c26f84c7256909661ca852b0f76137496140e98bfa03a43588258881b10344824bb588ee428a5a0cb7b1d6529e62f5898b18be1efa242c2352a551046428891f10a601043578485108106ee20881ba94b317ec52c4005800a31da1eac1e307a928ce2fc9372938706dc5a043b7802e0eda0c9c1e10325178e00285e2932b00144ca47dd8fea273a178c5511385029620d82f080cf019c05243938fba0e4a250c181000a28ca0dfc1bf09410fc61f88f4090431814410468d87e21a32354c3cf14f1159e10d86a883a701340e945358ace32a2141d3dd05050e663ce8e9c81f703ec1cc42f38a6a0bca12ec5ff04b92cf630c8ec2937718144dd4b258b425a7a570c36d16792ae637596c4954b155c4e04a8386ae51c20afc58f0792057a4bec05109e2505a0e5c1c70392072c55247cb8f9625f404684c7208525f626284df1f8d25ee2628f0a905f4194417906b098e4592417c4c509be4182401c6852d7e50dc4bd47e1ad5209523a3c8030e8e40540b390908faf37142ac462b84a60b72299c65b0d3914c629985310c5610d2397c9a908b5117615b897d05610d8e2af82aa811b0234869845d216a111c2228362811b41ac3eb90c308ba42d40468f150e5e112421e90d92182188c3f08fcf08fe006c417821b046a19243228da3212d20be2008d27111d1f8639790db011a1f823ebc08d1e2a1cbc86d845d216a1f5c86c843d2182188caca90750862088423584670a423f3c4178a6585421002046ca651f9e023416090c0811b023486c845d1829299653685b30e5e436c83582a1011a436422e90b5080210ec44790c1113f14846b2472f88ba42d400d906b113e02e4041872f21b2112421d84451e2a43048698087049a1bf4200847d111d1cbe0468f1508ba02e4041889f20d6006c85a872f21a610f48608a4304961bf423e882f080125864c5931c913f41ac118823306c51f5e3eb845da0d61194861847721ae11e486d847b1f9e11745328a5888bb11740468f150c0e086c11089f320e91f861388f1488bb25843f0906b08f2436c44f8cf910964c4415090d90bea117244fc89f14da3c5252cc09119f2296432982a11b3e15f45b649a98bea23249888855122637c431b9372913f227c4b0c47b1f9d227e86c889f08f2436a44fc6a50bde0384019801b12b61f8623290c286c73c5486c808d811a295c85a408d810e086c123824920d641d484b838110964bcc34393412ada)))) (q (q (ReplayFast.packedGroup 6 0x5142aa85370c920dd49e681bd0436264413c8422828b09fc00b80130262051213fc2ab06c6431c04641458c461894308882f097216e42ac81c30eaa18f4ad38cc3057209fc26682f3068e0164110856081ab16843fa80d50ee211e43dc40d5891e0354063800f0972107c978801707e200540b085a10fea1a2c3dc8b251882377420f896d15163adc50c800f09724bc400b801500262a8c2dc8b09028a14f4098837103860814ad340d58b42003c25c841f12da2a8c3fa848f0d16035425c971d25e200542128e9d08b9123e55195f487e3031c55187dd07e21632228c0c70b422a8c3fa8ce113c630b41f8c68b07ad0f8e1028c76868f46047f5906d22fe0ec48c24319a2be05a4830425b9fba3f7c12d8fe285e717ec4bd400f883e25b406385a115461fd41f1800f2e3a4bc40098015002e11e43e089cf0f723adc545876d0ee2389c1eb816105e606c4a76820d08b90bce3fa85a112da1db40ed8771154616ec0a285590d0a0f046fa83f0828b1dac4b6883117de1a3429e836d0289076e3128c3707823d4c0d885bb0eaa1562007c479001d02d655586810c5244044c983190ee9003e1f1841f12da16843fa87b915161db43258623001e154409782f2801f031c4b683e3084216845bd87f50f721dc43b5841f15162a8c2478eb70eda159c104852b068e192c3119367043618444e78327146a076c23d8aa30b421f0406387f50f721dc41eb827b1d6e273c3bf82b11dd6364c228967d001e315ca59885b26da217c15c89b501ce02d42e585c30cf61732007d0f11fa243b487990e721d217dc00740b5a96602d442f88fd0b0e3f8c04891568b0f161c2c08f3d012205a482f45cd918e2374ae38fe68a5736e4405902688a31144a5992f31096079a228c451234a3fd48d090731aee467a228c5fb03d6214c427881d26da19ec3298ff120e24674070932283b71fd44b6841f084216845bd8eb70f721db43b88a8b1546123c2b38209068e192c311936704361f0406383d70ed61d8c4e781db08a22a8c62b44518c6609ec1d48327083e25b406385a115461fd43bf841b08c20f142958257054a409c29c953508c60c247758451116e222c1c3895712b617347768eff02d23c9a4adcf1312b63bea2e6c5fb03d6212c42792f326da07fc33d86531e6d076e2d087f5083e25b454586111e6a3e6c7cb8f931f3a076c2e684651f21255e5d88ab706022eba325c5a11d6e1fd420f896d15162a8c210848f0f722dec3b687710ace0824318972b049d159e4b6837b068e0834171434797da0d1c0128e26891f107c4b685a10fea155c4ab847918b62b840d889cf0f722a2c31286231426192c3b894ed1b7228d43c643e3883e25b42d08aa30fea0f8c247855708f2316c36b8a8b0c7a0dc2247c3e3083e25b406385a115461fd4b8e842525e2005423c87c10f722a2c3b6877107ae1174209863d091d0f8e20f8aa306ea0f8cb8e842525e22c5400a85670d162b6a2b3c41f0ace25b406385a115461fd43e087b9151603543b883d708ba2db460143e395460dd42108a85083e16843fa8c5712da006c49783e304aa092c312898a96db081412543e38f7238943458c1107c52a16040808700c62a124bdc5f7224d249e9d9808d12f63c3a342c5a10fea16ec0fb85588847108c3e542ab86c60aac04684c52189108e13f90ff16d9107e20f80c7022e2a8c30386850c1a16843fa87b90ee21f0406383d718ae3adc4e78423083e24bcb4c80a9003e3a9472089271d76313c6624ebb951e2bfc5808ed515693ab663d8c8318c2536463f4ea59432020474e4beb818e045a5f1cbeb17c60c045634e9d982224ba662caa30d0a1834303841f0ba25a6423d85a121522a8c3e087f50f721dc406383d705623adc4e78cc518a639046708a19004a11746fa8d9306ea4f3494a908b04fe3f04743ca5920b1331604687cb098a03847854c4f9db20c045ce419d8d160ac430694510d1658c413487f50f4229c40ce87e505963314a8f96ab159a093c5e98c03989e2f5a1f6c3ed1805200e1f6880294f30fb453c401187da0042201c3ed080526ce1f689b28f7b0fb43de473d87da1cf24b0c3ed12c127c61f689f083bb0fb40ee479f87da1e7a14ac3ed052905161f6814489ef0fb427b452f87da14ba403c3ed100d1e8e1f687a296b70fb45ad4e7b87da3b4260bc3ed182d39be1f6903a910f0fb444342cd87da0b325abc3ed16ad292e1f68a4a87430fb41d04a2387da288a294c3ed0a51038e1f680e283a70fb40e94e6387da411a340c3ed0d0105e61f681788a6b0fb429a445587da1152728c3ed1f6539061f6972e8f6f0fb43db482187da2082654c3ed195125361f6894c9c730fb47aa456587da15924ddc3ed13751b861f686e08d670fb4359417f87da05fa68fc3ed1a3d361e1f68d868ccf0fb433347a587da1e9248ac3ed1229338e1f68ce29c030fb47004b5f87da2d7a177c3ed05dd31161f68c4484e70fb41394e3787da4b42036c3ed00d926f61f689bc8c4f0fb431345e787da179a577c3ed15dd317e1f68c5e99c30fb46704db187da36c271ac3ed263538c61f6965c9c4f0fb47734e2587da5afa04ec3ed01391b061f686c09c470fb4b6d4e2187da58d26fcc3ed286d36d61f694c49b3b0fb49cb498f87da263a6cdc3ed265d35ae1f693188fcb0fb43f241c387da) (q (ReplayFast.packedGroup 6 0x3a542e68ebd01563aac15d84db0bc502ae2908433015616e403645cd847a02242fe84c905765c4475588db08ce22941868ed688e700fc04485fd047a173475e84c908e65c422e6c23d087a34742e685e38b663b5a2e6c23d011216b418684db114a23ec2c1816302d20bac6c845cb88ca3a8a2e1c4671ce116361508df28b0f11a4b818e64847b08f405c45679cea110c6804561a926345229ec5b31aa514ae15f8d28899b1354b91446d8b5a5bfa212c5ad1a125c8468a423d88f208f2211c0912e064cc428342bbae064d4ca8d423d847a020c04482bb1c5609ec2348e652e06133446442bb847a020c211827b011217f401f8469083a228498897031c6600fc2fe8469083a2284454931110aa5c0c2368dae847b09ec2408d3f047a0aec32f86611a46351c697821b2e3214ac46442bb8902108c11e8d3f04f60aec521821b08490aee2408423047a180c15d8d3f0106350c29e8b610b6216bc2ab8555199914f6301827b0b6216bc3248641043618443128d2b00ba10bc45a852b90aa2594694423d890209ec2118d3f010634dc6ab823d084b100469442bb83c607840108d2f057634aa211c47d090202242118d3f097239c426f84c51aea109473444cd90aa369c236c5ff08a308bc614442581ea09ec2348e6501225c0c464881f0a0e524c680442384f6135426d84c908fa0ec47628d531d6a00fc2348ea308465c0c70288c9054e21546dd895f1ca5108e2d8808f29a2232440f95570a0e058c1758d14883f215447f4241883e33cc1208dbe883f08dc11a8d1887e315543fc89cc8763136c2708d888113371c0448ee90762348423c8e7d08d23abc2408d5f2e064c4445084491dca10f474c847d1db630c42238ec1058e3b3a1d8c0891dd211e473e83b11b8e0fc4757847d09023b6c6af97032622228469e8c31099e14cc76097251d9d0fc604484691dd10ec674c80891dd211e473e85b10b5e12042348d5f1d5e5c0c460843b115a3b943018409065a37ba1b1c01b1fd90d1e22d9303146502260448dc6832323d42c1408981120d1c73e8191087a3a620c8c1911abe0a8404480370b620d8c757845b2d8e232403c972c86c702241a38e7d08923b9431184471d9e06446af82a12b2a119c2188def1db61484110840109863b020c8c36310964c44b84819086c7022401b85fb06a7006c70b4347868e11ec6af4347811211941388eae811334841a98ee5011239f4ab68e9914da0d1a044c0891abe119423b80871d5e3b6c10d8a5886a702246af83531cfa11dc2328edb1d5e296410d82231c9a37ba1a9c0891abe00f415085b106a63b6c233872f1d5d0d4e0448d5f06a6214c45393c30a6610ec6768e9886a70224b8242898c2616c42d7822300ba07ac459842e8113022423d8e7c811302240c8c46b1d5d022602380890b6216b43298457119221545368964811316c42d6827b05120a7c2358e0f1cba3abc044847b0316064432981631cfa3b6c22b85332e3d0d1e2fc85b10b5e10ec7728efd1bde017430e842f116a215467c89652a42357c13d85e3011907e61a881f905b90c6632187ab17750ad6a189148855731f463883af192d054e13c84311c42054c9d84283a15610fc859427f943e09fc22286da84ff09fc220843f1f1509fe74b926a84f301b4219425b8922052a0ddc9532795067603693dc80cf019c5b5414597823eda033c35318c900465b588f305d23192007c067001e004404dc4fb1581019e55187f50b42003c008847b01721a2c20f896d0b7606cc033873701365a343f287a1056d026e1e686e10561019e188827f0c91004605c800f083e05143758dc92e3a547c9788017055610b44df834708ca1bac4b68011085a005c00a80130dc653bc34580c70b421fd455485b902c20a0c04d809513261a342f58e51026218c415a80670385026e375896d0022005c6c5801500263bac13d877f2b4e06740e1879f026258ec4fe967f0d02086c326809b0376456c83491631fce0ec48b741bb92762e2c0f3893b1096214c40e80bb12b6096c2218059257606ec8f2425b96aa4a9a04dceeb03b63bac13c867b1226246c988881d06c6026c7fb831904b605a4280905e84b7304c793409b9fa6096c04d8fdc86c711b47fb8fe4868f003c0a2841f0dd60aac05c951f0d1625b455187f50ebe11944d2809504aa0b8a155c00f017253bc0a2841f0dd64bc400b8d8b002a004ca8f971d0dc61a2c4b685a115461fd43a6873b0b7611940d781b103662fe456f878b16120aac1b8868d069a0674b3f8c1685571b8c1b68991033a299c12741db8bf64eb40f5419d8eda1e84582414581721a2c007841f0b422a8c3fa847b08ca06742dd81b3028a388c37b842103b60dec13fc99118ad083e10482071316305a0edc2b70f424e7471186f712da0b8c04a88351032083c42b4145801e2a8c0a2896d133a076a13cc5c10bde248a0edc0bd05c5051605c800f083e1fd423d8144833b003c23d80b9083e1fd427d8145833a39ba06ac04b1509003e00784b9083e1fd4978801701aa051434594ef139e11420a2c7f50b42031c551814481ab1fd42d080c7154603540a2c479159d0356063800f0972045c2d0827f01aa545449387f5105e107c9788017002a2f34775896d15461dfc13d868b29de273c3dc8b7b1d6e2a2c71381610eda1dac31181db1052) (ReplayFast.packedGroup 6 0xd425c80751286228446a96fd1a96139c6a783b1888a355c11e8d3f088e10e4675956d1a8508f601a84b900ea13bc6a596fd11b2230c2328d472e1211e46ad403580ea08f401a8ac11aad00d601a8d43076210ec69f43b180ea547c2218cea868f22bc110c8c32e1100d61108ceb006a112469f846508f2351c6948d5b2e12006c4d44221847a08846a980752a3e34fc26e89e911422354b7e889f1a9508f66a7823d1a7e17c46a7823d1a7e0d1cab684391a850d1e6a7823d1a7e111c675423d80ea547c3068ceb0882350c978801308964f746ab4221844211dc69f42218442135c2d98d4e844311dc69f80430113119c6a3847d083e356a03ac34700ea088404484771aa502261a382210762349411e8d5b00ea022426f96f908ca351a1d8c221068e0ec46a5823d1ab601d404484771dba354a1d8c3b100ea0d1c11e82211ab6022423b84651aa65be46a343b180ea0d1c11e82211ab602242d68d29076233ac23b84651aa6351c268878f2e12353c46282eb11f6058c2c243b1868e088403a84f11f02355c11e8d5b08ca351cb8488c906c7215472b422188f601d61a3823d01120d8c03a822109720ec469f8e791ce2137c6ba8da70942212c45f8bf11c891286988846b08e75c2473243b1844212e403a8363068e08f404484db09920ec42668ed71aa63ad46dd847310964c4421e97091d1a02ac7514473917e2fc4729422186c6128403a80390b86088411e846b08e63b5c20f8ea288e702242fe841d114a23ec4509311047a16b427085811d561e4cb8c8e591d52382a110c363094201d401c85c3047a02243218677088e10f446a865f2e2211ac2e5933f08e63af445486fd10aa37ac6e1822114d119de2508075007202242fe8d068cbf08f40448e8d09c23a52321c23d011236242708d9089430d8c1a3823d011234fc73c86431ce101d61b18347047a022403a8d3f1cf239c42508643adf217362358e64894301d468083631ce20d1c69f808909a2137c2628e6d1aea1284734407586c60224321807509b613241d884cd1a2a3ad4250d4a505d6018402f84a080eb190c1b1823d00ea3b5c6dd8045083e173203ac643047a022432f804309c2347411e80890086138433b8edf1dfa37ac023944b1d2a0cb445580748cef011c044804309c208f421d944b1d29197e321865f047a02246e18d6319e65c4ca5295a911ea01946cb88ab065a36aa32fc23d011201142708d911a3a0014a52464381120d8c1a38d5309b6170c0228d288be311146ab45cd88d63a8a270c5fd09c1172e04485fd083a229447d841f2e263ad47518e8d01563b122e1c0890bfa0d1c11e8d5b1aa613866f4971288e708f40448ecb1b0a3a7c02184e1083f3684b844363868e08f4044847f08ce356c69f8d470ca65c2498888a112264cfc692852b068e022426a8d4f1a520d1c11e8d5b01124c2c56b8d3a868f0d1c1b1808908e617dc15d841f0b86119c6be85cb0b663a7a2e5c03f0bee107445488550576111c21c8d091d020124b508daf04360a844b245c3807e17dc20e88a511f65c4c454885526b636ea20fc08908e60d1c1b1803f0bee107445488551a5a229447d9713083e119c6dd441f807e17dc20e88a910aa34b415d8dae86c70d1c239808906c6170c23284770b96040c20f45cb811211cc1a383630b8611dc2328ea32e2623f449688fb12321e3c2e58d7d09e23e042e68ea71b5e3a7c150897f0be1107e6d78ea31afa5c4c20f8d2c8b97170c1b1834708e602242e58e9b2e22236447c971308ee3a8a2e5c4650b870d8c732834708e602246d385cb1cd23b742e145cb88ce39c43c7971311fe23ec47e8855123224b44af8ce90dbe39146fb8a411c250d8e1a3808908e617dc2d8865308b62324988881f10aa244c1b18da70542297467c82ff0ced0d8e23b85b108b6231447d971311b65c4475a8dbb0b62116c4648855103e00f41508d2d2aae36240b1897c868f11cc04485b10c860d8c1a384cd0b9639c21a3c36308e602241a384770c9b19342338e648c9b16c46d3856188b6232442a935a868f16c401f84d50ac2119c74f845b2d8e0d1c46482ff0c9721544b28db68ac30a846db43638b660d8a196c5b10b5e0cb21b1c64b0c8612e404484731ce20ec401f970b1d6a03d42b0803f0b6210f474680ab06c63a8a325c64308e611dc2d885cb9b764d6c425931108b6172a321c4b9011211cc2fb85b10f1e136c26284df0c96173473484651b66190c74d464b89a2136c3c785f70b6239b42328db70c863a7a2e6c47301121e3c2bb85f7016216c42e6864d0cbe358c232864a8cbf16c423295230ba6544c6d586431d01193611e8e610156122a2e6c78f0bee17346ba8da70f1e00f415095451a025a4c45985c58b6216bc02c8231085e17140ed45cd88ca16c42e68d630c9735f4321c2a110b117362d88f810b9a36bc00d88588b9b16c401e82a110b23a9c1448dd72b52110c6844473847a02242d885ad08e639e42e684b91b8611dc76b84df1b2211947c08eab1dbe0244b8b84588bc702442d885ad2df611b22e6c23d08e639e42328eab0bc6181c76f8dc31bfe173442545e3812208f42398e79011216c42d68459118a236c47d97111d7a5ca46c8846d08ee3b5a2e6d3112e0511ce11e84731d96111476f84391d2a55b42238d1c88e702242fe823d08e6))) (q (ReplayFast.packedGroup 6 0x1bd45f794eb022d0a06233807509fe059c2d885ad1d7e068411fccd7197a0c0459141a185e21f4c0d041679d7e16c42d78cd516420c0465d408989e61af44e2407d8876015e01a805700fa01d46e4847708ca11e404481672a3e352425c8273047e08b61168d9084e716b47518d7d2e023a6a11fd7030ca64c44111c9131331059e03a8dc902ce35f46c8849d1ac5059e23b8167084a08b4111823d9b76178c6d7422d9dae178c75542238b5a12742c68ea310a605a447e858282cf01d430684b925e2005c0b38ea31b76127476b4167897201d426984c702ce08b435e93df047a148411184432e6a1274684423d9d3e1274765422d9d36127475e42239d2a1274740416780ea33cc6db8db308861af49ef85211b5502267538edf093a36fa03ec05708ca015c01a808900fa059c23c8eaa82cf01d46e48d7d08ee3a8c0b4801b02ce34240708001103a214cb498dae82cf01d46e48d7d08ee3a8c0b4951f1a9212e474d8daf01d6342a03ec0751b92059c23b847900fa36420b3c0750b6211dc0b384b909de178c75a96fd11b2230c22d97191dae283c702416780ea11dc6e4951f08f201f41398d1c8113015c23b847900ea015c6e4819b006a02246be8ea31d56392c0b482a3056e2e4a044c07500ae372401a80891dae3624729803b02ce0a8c1d8408980ea015c6e480352e06231447d80891b2208f46b84089806a5c0c464881f007605a400d955680fb01d42d885ad08b612744628d631b7623ec0b485e30b0a12e4269877f184636da02bc0571cea0bac01a822300fa37442348e79045a34046d38dd1044e03842348e792d2617ec4258853254222ac40e80891bed08b600d956d1cc20cb445a88551b4e08749ba407d8446374401a82eb00ae39d403e88fb00ea18147388e652e0609cc4608d01091622b4211896d065a398431196851caa366c35d865d135a289a111c03505d6015c73a807d11b601d43028e7104463994139823e844701d430289f300ea11a473c95951cc2006c1238d011b4e00cc22082231cda212c3a4822d115622ec3bf85c480fb206c42888b1118a5c0c732807d1bee022414085871cf10a0603a8605044608fe2048d0084475a4c6d340898cd602b400d80750c0a39c46e8832d1cc24f74ab686230026007c6808b8308c60384b9d9323124204546ba407d918a5c0c732886900fa37440f9808880fb023c40d801b1dfa141c680405785d600d402b807d1cf2088c4628586844739c446d822d1cda112c1118d00845b01d427f84e71aea08ac7344223897239c403a85af08d23994b8185e3119235d442a84f31cd2021c530821b1b4e006c61441a18fa2336a03ec05709720bac738803500ea16b42d7807d11b623ec2c1816302d235d427984ff1cd239b424b844b01ce27d4680407d806a21446d3858d00fa340202bc4a11cf2088c29c82eb1ce200d411f885100ae34046d3807d94da33e202bc85d08863984aca8dd100ae185411688830066244440d88130bde01d436681a10f92006c35280e10c764c8cb30807c847f134473284a11cf2088c17580350d4a0a24680844301c208fc73095950156374402b861505021a446fb82b914a50a2647d84a11cf20bac7388035099a39846d3801b0bde00f41448dd12db238ac30985ef0b6216bc01e82a1046e37c4144884b10a63744455881d2b5210bc6e08d7489a30bac250941a884701d42d6877f0f6616140b68e4484e7006c211422b898e5bf2111c2eb1ce200d4736844b087e3404730822b1b4e00f41118e79003611a473283b102c605a408b8d74844701d46d396852b2a1bfc9a48dd10bb6088c67c885311fa08f472286f70df21e84139422b9cda10fc730844b1a0200d4715872909a223d447b9311100a161c73c85ef2b2a1bfc6e8861104561a9431d44d19cda112c680843f1cc2133625082eb1ce200d403a8e79047a391437f84cd0f421eac31344cd80ea303c37f44a1806a11a4b9342eb85d6193401a449d8b62158222bc58f02aa07540ca44518a5e1f1c62a43b1ae064cc4aab42eb88fa39e211ec5ad02da1e542c2422180361142044c4691cf100d603a80351a4a02246e48d3e811302241108d42811310e40444221811211142238d572ada33aa076c6b701da276a044cd4f00ea00d469284ff0112308c6ab843b044233ac01a8d2519da350a110cd4f00ea00d469284ff0112308c2248d5681131dfc1108d290b5a011415f8089114a285c6a94221847a356c17580750b5a16bc35586bd0d7e352c69984c301da354c24e846711b208846a342eb806a349403a82eb1296355a175c2eb1a96130c29e42eb806a0bac692423d806a349403a8609047a115c3d8879d0f661e9c6a980270986352cac786bd2a26148c6a18a791bf20ec222bc23d00ea00d469284ff1846355c23e8d530986352c35e82ebaa2610ec6a1423d847a0bac01a8d2500ea563c2908d4309fe308c1d8c43b1aad0bae11e80351a4a01d4ac785211a86031c175843d19d508f603a8609006a349427f85b10b5a16bc6a5852b114222ac98888d5092a0c3c24b85c90b8e1aac699800b08ae07944218dbd085e351cb8d86f90e8a1dc43138d42806b01d42d885ad006a12e411e8d3f008612846ad84691a8e0ec46a784e71a965bf446c88db1186229422b85bf08390ec611e83b11a7d128611e8d3f0086) (q (ReplayFast.packedGroup 6 0xc01a807500fa1af402b804d09e64f9c1a38285013a02842968e470316505a142c035009a01d4279896d01ea0a121dac96d01ea0134142d58d005d028601a807509e61af49f3804d000616c405180a128ce02742968dab1c2a37ec1428e80868f0754a0b42f188fe3a32175c2c1006901f6001803500fa35e4160807d088e33ba085c605183901f6085844700fa0bc4175432d84361002178c2f1008a00d423584811a12107c68e42f192da00d40269341000600d42d885ad0b5e11ac15f88a12622235424b800d01ce116401780651d010bae01a804d00063a14a258d0c8217042c116c44719e5042e0018ced1b5501f601a84bd099e11fc75a4003821601f4001822d08763b1a15dc4811d9508b621c810b80fa000c0278e75087e39b203ec003009e01f4736823f118222b415d407d806a11ac085800300fa22bc46184391d965c2474f407d8c66000c21e832d087201f2001c07500061af4116874909ce3792116c035045a120402782f0845b1094027822d1cca0d1c175423d90964c4411f422d876a109421d85f91d4e5c2446488c110aa22b411e8087045a36fa1dac3b5087610f468c43b5809e159a178c2f11cf1000e0278003006a01d4734843b087a3ae4686810b28c23af46ed832d115e230cb8483b4884b11ac01a43b588d63a6a11fc035090211ac2398e7880b3139c6ac404f88f600d2001c03508f6000a005c04f13ca01d2001c00b000601d4736823f1aea13fc02c423f847e002c0018e6d01d65bf446b88ad065a374417580750c0a1d24a30810b2dae340473c8e2b0266369c2fd848485d70cb46e880351cea110c68096d9142908fe00180350972016411f84c705d5016600580031cda0ed407688d7115a0cb46e880592b52340202cc0750b6216bc02c8443085e39d430895d6876b040c70980f30501002e0018035001612ec23d82eb88fe39c2005c00b11ae22b4001803508f60aee1968dd1088210fc6808efd1ce9002e001803500ea16c42d685af2dfa125c24a800d001617242e3842f115e230c22f823f1b921732140c035023208fe01a816788f635d2001c439006a000c261816708fe3b120b3c0030986132c21e823f006a059c3438280847f00d423f8d1482cf11fc6c440038006228445488ab11aa215421e832d08765bf411f40038b5a16bc0b38497092a000c2e0841c85031c4403a416791be235c42a88ad087a0cb40b3843b047f01f411ec43b065a00d403a823d047e51846b3827389fe26ca11fcd8d2b52379a11ec32d087a33dc11e843b1a3108f603a86050e92042c9fd8d1d19e6086c022966882cf235c456832d087a237c42a8075087601f40b38d1919ee18143a4810b27f6347410d85f92a4233ca0b3c0430876235c45688df10aa059c6df80870c0208b610d952082cf0cb477e810b128637aa085c481006901f66888ddf1dfa3b1a01ac22d08ce00d202bc4450872111c6c68d792ada33ba01ac0351d7e08f42d8805700fa068465c8b1f0602334203ec03502cd015e01a8ebf0b6216b411f4035847a08b401a80570b5a09cc03e810b02d2160c47a88fb11aa229411593c308d208b474a80ab1d79042e140805700ea35e415d8cef0892121c6c6407d806a015c116828100ea01f40858d8d08d236449e184251141042e01a8057007e16c42d685af02d2160c47a88ff11f622ac41688a52a3616f4217800b021509ce11e822d00ae00d413982bb1d1a10ec769845b115611a445093c31dad0aee2db807500ca4d5c6b2934917de0bbc7118551199e1dbc37842739a2a36ec1408d8900ae180415d82731c7608d4a9042bb847a00d41da805684e701d43a6805704e63b4c30296d70702378a139c22d006a16342348ed6847b015c11e82bb09ba132c7628eb505d63a34139807d1da509ce02b82bb09ba08f476284cb1d6a01d435e827288b701d421e832d1a2a51846f142bb847a0a0402b8d891b0a130c6c082eb1af201f415d8d8c884b22ac21e832d19de51846b342eb815608b215dc0750502015c6c484c31b021af411e8d8504e712e43028d54847b0a041398056845b0a0402b83b1045a08f4139c4d7099e362211ec035076209ccb81931111420a0402b82bf047909ce116853907620a0402b80350b5a3a8c6be82eb02d2160c47d88a5057e36ba116c3b1050200d402b80750b5a08b47518d7d1d3e05a426e82730b0623ec45289e927863a9c755874913e2349a116c3b1050200d402b803f00ea5c0c46288fb084a116c20f822d05761d24236c9f121750aee02b8035057617cc1408ed308da363222dc3b10502015c25c845b1b12130c6c0849d1b1a1124677843b113e35e224ec3b100ae106c24e807488b712e41d88057083601d426e84cb1d6a116c769849d98461d244f8848a88b70ec402b84491a2a10ec44f8e8c884b0a0402b80351d8a361426e846c8847132cb7e43b18b160ec2175c28100ae0bac6be43b18b6216b4645423d847a358a178c43b1dbd0bae26b8e9e854321f4076428180ea0a0428284ff054206840b342a1850216c42d680750a0a13fc75f823e85032fd41408057083601d42d885ad0b5e122c15087b30112360c08b86f5203e53ac2aa8cd2854316c42d682a119ae2c8c18093a719790a86a34811685030a0408b807508ce0a046c185b10b5e031ca7586f50aaa3222144cd8317d6) (ReplayFast.packedGroup 6 0xcdc0ac81ed0436006c5a48bfa83db1afc37b81e5012a04cc19b8f18812b056435f800f012a1bdc0f280b8812b1ecc007807d0d7e554c3da86ef0966047404a86bf06460094aea41e5814e0f2c6de8a2a82b3029c99b80952725029e3d986bf01720f2c1918017001e01f435f87b5091607942e880a7064234e40128462814f079437785d1001e01f43da848b0d7e554c3d58159062e07b409985350682047423180a70b72070a0f6c7b500fa003c24581e50dde07b40acc7b50f561afc1918e2902b107b60f286ef0dd21afcaa983172a5e253c2dc8e7b1ac21f5a0f2c7ab0f421afc0f2823d03da5bb44c985b9012a29520f6c6bf0f6a01f4007848b047a554c37b84e703da047411b85e526ee00940539341154616e46c58e7b079609444fb42378d7e1ed437b807d001e122c0f287a10f5608f40f680c7155608fc55185b9046e0f5a11fc7b500fa003c245823d0d7e554c37b84e7023a364c0f683cb078e0c5c16c8b5c847b003c03e87b509161afcaa987ab0f42079499683211a720e3c01293770f3e179c245802526ee118c2ec855107dd08de1bf8a54846b447c91092252026296490841ed8f561e840f284ad067e199c40c407d80fa02561e580b880fb1afcaa987b50f561e8406381e50efe36f49c98323063e005c012801f024e2ac415283d108f611ac04a82ef046a07b437786eb13be344c2dc837b00fa268a11ac6051bf219120f6c32317ce4e4c0f692951c922b320f6cbe317ba0b8c0f68acb057220da04ac6bf06460c7c04a867306661a1c12a4095818e1afc191846b08f62ac41e882a5063e049c00f8025002e4e4c6de95530f6a1eac3d081e50c0a37e468985eb0266025457782351522268a11ac333048e16e42858aeb195e2a7a0acc02508c636b42e8815880430ae40108992845b005479d400380060fa2115c0030abd069e00181a6843f000c34f41d38006541a06fc00301bd06b6001890a8303000c0d6417580061f3a0b3c003121904ce3d587a10fc903b64e98954818324e454d40ab8fe6390a04ed40b131902160428e37049d021660896510386029c06d407da6d21eda03ac2f7197d015e3dd839504b214cc86640558a6210ca027c4e71a1d00d600d85068017181471185ea800701d400586050006188c01a95ab00ad00d60278055006a0aec03a800b0c0a000c311804f00aa191410d8035003611ac74f97090c96232202ac00b0006121c03a4003800636ac001803505e2000c005804f1d1201d43a4860500aa2e6c74240558006013c744800b006a11ec73080750e92181461888a111aa108c0768d791c2a13fc421400b800600d4005807d0006002c0608e9080170154027800b013a0214005816700aa01cc03a85b1076202ac0998ed31c7a3ae4120864f0986363427f959504a22fa2099c0c1001502ae00580ab00a902160058055010a02ae2248dbe810b013c02a807302ce02ac04286fd043d02ae005816700aa02ac2248e3c8157002c02a804f00ea02ac04e84e7179102ae0058055009e03d407f8a0910a211244448ec71b1a387c37e80ab02660b146f3400b82ce015403980750b5e015c00583b11cea369c7158e71047205d473484e70a422f2437e84b304a23744a518e1306522f7a0bac057001639d402a8da7047217d40b38e2b030235d40e980f31c2605d407641d380ea015c0058d7509fe0a020c0c13301d6131ca95416780aa01d40b380570e9a002c73a8da70762077c7388d75015639a4115817586c6237a055c3b100ea1af42738521179202ac257801f01fa4ff414c84368017002c01a416780aa013c04e80750e9a0ec40ef80c11da636340b381811d71059e6df842311b6229461840c18892015602780750b5a03040b3817500aa344467983b103be345467784dd057e228445288d511f6108c2c08d0d0efe0636273888080ab0bac02a418189ce14842ac4055830200d4023804f000601d47448dab1d0a1d34536804509ce021cb6c80810ab2375402a805f0b7216dc294801b017a0ae45da4181809e000c01a807505d63a246d596d908fe077c6ea8e8d1af208acab4838082eb000c01a817519fa0b0471741758182013c001807502ea34446828cf304820ec468a8a0910a6229c15f8c31097213746868cef0d7a54a20bac0c102ce013c0ba8db7046e0604464885514110606027803508d63a7cb8482ba82eb000c01a807505d605d41398d7882eb059c00180c105d636ac01a895d10a6229c0ba84dd05e105d606089e902cf000c01a8e9105823462060c003006a01d402b80c12a5a0b0473040c180ae00d403a87611a0102762248ec680af013c01a847b1cd9013e02b8167045a013a02bc057013a059c0c08cfd026e03040ba8d1900ea013c26b85af003608bca80885311d6153c38e810a830303040ba8167013a346431180750c0a015c02784d70e96191c00d832c82eb11140274167806a011ca2580c180ae013c26b80031b56028600d8b76813b111c027c003006a01f401a804f013a0b04680409d809e369c03a844b1cea015c04e874b1c5608d400d823d2a010276085807480af00d402b816700ae027401a8181014201d204ec057006a030403a809d0143372401a804d00ea54cc7018e691c260a8411f409d813a00d403a818b02ea0634013806d03a60a2204ec003006a01f623d8e6080af))))) (q (q (q (ReplayFast.packedGroup 6 0x6561458a810d1e203c2bc807716dd053e22b8195111e053c25843c78b4616e4a4f85b70196181c52b953516a2115c0ca83c703721904aeb85570aaa38c4b4c87cb01c2249a1e3d3b11bf10e56b5d8648871f5b7cb75438b8aae53da0c2d5651942061216fce7b12990a8e5d5810516e9094600f93de82cf239c0b342398c0609520b8c047056d02ee0a48181111a0e2a006d38b0c91001e02e8479000e04e423b8d4908f6547c25c846520f2003402081712e5602ea0b8d019242a487491580eb047102ee23c8007027211dc6a4847b2a3e12e4232800d20f2012c4f2805d0bf602ec80a900f2022404c806855d0a2e297c4258a6d178d02ee23c8007027211dc6a4847b2a3e12e4232800d20f2017401d85fb009607bc4298a7d14d605a4075921314f61ffa006c1712239001e366847b08f241e4232847b08f204e402e80072032485401d8477245605a4aab881d10a6245c892400788ee04e423d805d001a4054909803b0ca6448400386a514ae48a2006c251201e003440e8853122e446a006c1690076137c05d800d1a16446a128c78f0bee4c5c48d891d103a215448b8fd502d200ecaab423f807608e60b4823e82e30174075907922423f54526911b007608fa09cc1711eda11e4918805d08ee48b4179912714da04e20b8d12708ee48b40b8922f08f6181c80d8465242e11e49188a59043627cc79c417188ee48b402e85f5047204e6232921708f6406c00d8b8c80bb017409c8477210d04e602e813908fa425209cc05d027211fc7e041398cde04e40b88251071e3c0a128c1391f9905c609c90930892021c781413982720944781413985460ea42fc805d010e086c123906d003641641c0840108ce212c429884f21164c4440e936d0122367c09c8395235629746ec81c90d4e423c26a8170854709447818a6d05be416484282a3004e106c20083f320ee0e54847832b08723d1435e90890c0a042cb4b83b18dc2254a1cac5b300b90b7e1288f030cde0e3c04342519f9a106c1e342318066241202ec3952122416400d805d212608cc118908708021124267843b1e06423c84483b105be122a118d05900ba424c11983951f82424423c909514b2094202ec231212a11e402e83c71e0508c602e8f0320b20e547e0827104620946232908a80bb021cab69089072a3f0484883b1212a41642fd801b0436091c6148a5920da212c845805d0c3a4bcc23281fd1ade421c15c90770802094421c82751afe12e4611908e85bf416416f959512ea100216fd59505bd0e5624083d508f6424484a90590036421c02283d721260e5411993851be10f5e843804508d6422c329801b04623c0c77e906d043a100412881db09721dfc61143d588f6421c848908f099e0f54849801b20b208c42008f03043a3bf483643d588f6421c222908e872b006c3528394878f08c482c43b188f2021c10d847d090211a4845905900363f0484890870c0225942008d9f109616443a3857b262218243d99559198241da1caca3308d6422a1c7c38f210e424c21d90892b2a093216fd68500ca119c37f909108660b7c261908c871f4254232847721164244043821b1d0d08c600d90870462111c200908f087a422431195d70b6616421b1c11701190d1e3fe81d7091a2e521a0c73b02661b8c374899285c31cdc333800a852f086c043811705c100e601f8039008a3bb2076c7fb1d1650441a08407068e086c9a58087052e0d8c0768eff043a3c021b1d5950e4e089a14bc2971d161feca08876517390a5e17f84071d161feca088297151d0d1e74587fb2822086c04383470eca0b8673b89e105c10d1e74587fb28220d063b28116852f4e9c1fd94e884131f8c1048296867f0934ad48254866f12cc3f193448667045c029432d990620ec5b84325898a382218bc653081e07ac0ed95e310950bde2b8811d181e26b2178c05f00c2398a175c22f2a010b664c180bc858b440415842c190e62ce215dc7c3278d0aae10b85b91c710a86043827e823704cc08d4299856e0ac41e4818f19910a261ed8a3b07c10a1603e8ea085030e6c55685431659089e7868227088e11048554259a66e0c92008c2ab002231f2128c533080109060708a5c847f27fc40b9556847b0ea4b4d8712846f14d46548ce113d6148c2b5420794d2214448f88531056212c46a85ff01d61abc7338499267620fc42040c5809252940ee8112817f080406280bf12da081c4c489a715dd089e78384391e1107d68a99147087a3caa0f6c7490bca07ec18884f683cb17f4ab84159889a2aca076c231044e414a053cc5704ca57d204ad36f091101f63d9807d012a1ba43d587a1014e5bb44c086bf071e24a401283d4814f025437480c70f6a1e843d98ab9014e1afc3d58861177a4cb419093450f160f2c1c78017003e2d6c97880ed00fa1a1c7ff92d91e1903b63da87a10f66025455c80a7268a1afc5de878b265a0f2c3748321002e4bc44308619184a1eac00f8b5b071e01f40fa4095814e1afc04a932d078e03b40ac86f706ea33620acc095014e1ed40ac40ed812a1afc05387b501da1bdc0acc00f1cfd03b604a932d07961bbc00d8c2a812b02540998337067e079430280ed0d7e05640f286ef0c0a0254099833f066e029c1e583d106462e14343862b10010796007809502661ed405386bf0dee59341e381e50972) (q (ReplayFast.packedGroup 6 0x5a620c4c041015e19f4006805d00d60fc40c496dd026218fc00b80f925e259ea0c4c67d015e0fc40938125015e003433e8a131e9a3efa092c1b129b6054208fc0af0cfa01ac19e83f114e90106020864900d601043128217067a02fe70e892e808302fc0b182011dfa003433e811f0c4a07c40208f1d024a2d8c51495630c82181c5a9412591e60174319870306622214499812516e2101c5b383011541049638181350e6604942038c828083047c0f8867d00d600340518efd097202fc0b1820111e606fc3818331110a24cc10d805d04f606c4319840700820dcc0c48aa116e20c045b34189823e1c0c198888511262efc6418ca505d2298c1d48189174d010602081e70262039c07c8109042a326464187ef2d95085638187ed0e66535c09a85ff08223d8a0dfcc69080e31841808af482c719f408cc40718ad02fe0d894db18ae046431f80af01460034035867d037a06c410089910e1202fc53b890e8233028c0d894db0c7e02bc03581bd18ae08044c881190d9229d41cf8163084228c208cc709036201ac33e80bf837e155c4b340af8c0a01ac0d88625015e085432094db18ad02be31280af0c0a1912057c0af0c0a028c312864105220f1a057c0a300d606c40db80af025e04a4b6e83c71c0102be30280a300d606f40d881b70c4a02bcb6e8e0113221aec05f8d9b0c8102fe03580af2dba028c30281bd036e06c470089910c4a02fc3728640817f1894aeb867d036201ac05787d5271204c407c800d06565a62057c605036e18940f08127015e03bc33e81b10c0a0034aee8749065602fc3ea93890826080457540bf8c0a57743a487d50cfa18940f08a250faa0cf4051800d00d619f40d881b70c4a1a6432d8665077e08549c482b1055e02fc1c4850b0e9202f2077c6bd1a1e13ac25b85eb0cc627aa057c6050c4a02bc3a18640815f0d0c3f2862503c2002c3348667024e028c03580ef005e030c05740ef8146003407782471f3d03be0f0862506861f94005866900d606f415d40a38cfa022e20395f480e32d1c6048b1317f900360d8807100d6189410b800d125d01c600d8247043619f4312808b2bae558ca9a8ac501463c747ae85ff03d201c44298eef114e0c3405bc5b31ecd028e33e824701161894ab1953516a6028c0d8867d00d603bc312808b2a6a00dc05b811929b6155409881518402315a08cc4b92bae06f40d88311110e16cc0da40b7848e19f4312808b2ac654d40388b190036086c03580ef2bae2b142ff81e910a2247c42988a703e202dc5538b27080e2bac1008131161615545df8b28816f17fca9a95d709d213e4500830d23f2399c19295b30e2901c607780710231028e0f081b1037a19f403580ef048e189404595d72ac654d40708b1900ee013423f802f014602dc25c81b5059a149414540b783c203bc035804d005e006c0388575169d01c60f080ef00d60134017808b018601c2045c2470cfa02dc0458151244e3d948fd83e9132d054604580b7048e19f450682470cfa0fa47b684472405022e05b801b048e086c035867d02a2022c09783ef9ba628320a8c6cd0cfa189488f91fb13de312c4068400811701ac07781310a2a19f412380b703c2022c017804d04360544366801b0c4a0fe4625880d07fe1abc1f7871d0c820c442f6840f088e100478e440f8d9a203488b81e9109623549708dcb23850ffe8fc84471ec50fbe4f683ef1e390fe633e82471419022e05b824700d619f40de81b1011626547eb81638e3e502a045c0b7048e086c33e808b02a33bbc80584472025022e045801b07e621242ff815103ce058c4298e0d103a229c25c8507083a3d721f9cf1d223e0fbe2239116816f006c123821b01de01ac33e862503c2181c6e480511f025ca4320802f0972140c38e8d4501160fcc1fc83ef1e3a3f54890911d01c200cc05b86af102e206c988891f064a386c2df91250a0211bc88d43f98036449c7b694d3203600dca9243f3818650743b443ef8bfe07a4428891f0dba547435586af238a0cf49704141848e189415886410282181c0294291837a06c40db8017004a4bc4011829087d3181403586250c82374c625933703090f5e9c483ff0faa3e0a1eacc4f151d0f1e31295d70c0a190403581bd03c208044c882c50262061437186bd08a10b163028ca10dca00843e141a18aaa27620c0c043008255d20a6c589034102ee4928c8307ca1b1c64c8b71039e048c1628ba716060f1c604814d28e6323412b826501a631d4b158149017606043e283f8878f0b145d38b0301662dc43638c9905b63232162c9252bea05341624385818e3292162c92519062dc40e786c7193252e4a398ca51606099463a83af11da251a0a6cb03191a034c4928c8303a251cc1328c750d8e326412b8201070a031c65283af0a4e0b14479814d13fa06ac64e939301ee165c642438596063234069892519060744a39826518ea1b1c64c825704022e9cb158149058b320c1f28b710a4e048c479818113fa22341c2422d97ae2dc403d8b03010e0b14479854d1f6208b465287e71b5232642a88ca511e6324c37a86d31f7908b611682c5925e03b45eb422d97ae2dc403d8e5f0c9218e4551837b1029065636a8bfc829f16e42d180cb0aae08b4a6d85550c7a18fc3a4875529720f1c4b68a472d32053c6b6819508d22a2471a82c50495) (ReplayFast.packedGroup 6 0xddc08b85570172013415b892f07f60ff462640858fe61e843748a70801b02e4028804d021e003402680510172043c042892e821f332c502408580320054009810f01720124028804d002e053c1b4836d182a15a40418e3f079205dc0c1829909160214100826908c652a4a55834d07a6035c3ea85ba829f012412582010172281462b400d925e006400a8013021e02e40248051009a05e400682b7182a08e40a796bc801b05e4024800d04960dd43aa89d882f302e40248051009a0954127800d182904c62aa94f2801b060c0bb818f01720f2400c80150026043c0bc8e010c4a091409882c9001a070a098c0b9009a0ac411d8e54801b09140c181771c0202e400b8013026200341e383f1279905e610d8017063a02e400d804900a201340188019002a004c12a856901060dd45168b1d153a1c74102959504fe2d6456581df0ea6368c11b81eb0cae12fc4bb84012a1247520a7c0490496004c12a8625043208ec65080b90c7e5a6400b89310e12366416480510ff20fc4a7b86c10262045c0bc814f036908ee02482550026092c312821901720134156823b059e045c0d08b5e84771fe405c804d055a004c02482550496189410c863f042a014400c801703e21f0c13e83f103721dd465483db031e53cc0a78235836a5a620a7c14f174908565f5804904aa092c3128051009a005410a95cf1caa08c62cd87f50f09085605c85570d161b5a01cc7d90fee11541a440338072212479080331fb1081e3f989d50fc907c631e882083cf2b3c1f041d987c204a20dfccff1fb200ec82e41898fe6100a0c2d2d906c506066c389b882c725cc6024139895a1c6a09ac311283104a623c847b0d39049614f872080df01bc505406989c6544c2ed95631bc201a4731411f8c0a5af2084c4f905e1039e08b8ed900b902be1af822481471bd4b71808c8113234c2a682fc80e302e488f827b100201c423c8481023e11a423e91fb194e404c9089221186a18046cf84dd011101c60388f651002047c09280a3048e565408440a3824a01c47b2824d01460494126918304f6447c05791fb1002047c4b2884f26da212c9798ca70972011491285fb12da076430e8d350c2e039c90886531bb20c5c206877f244e1aac1d888ba81cf200408f827b223e02bc8fd896510964bcc8c18d350c2e049412680e708d619acabb80ad1c5a029a092c071010e3d9208fc21b081627cc3d640af80e23d94057821b1c9a1eb2084c0af1699022626d816d00ba489c04491ec81ff56545a640f98ff2201a073d18300e23d9415c8d35014755b4903407181ce11ec07c911f202601cc215823b00e246b423c966723f501c6051922301f201cc03880fd872a3952038c0a3244601cc07e863d00e103f605c80f9054e097c8f6866103c601cc215911f01fa18042ff91fb244e372424189b9047903f603980a3244603e405c967304960a9c215801b223e404c019835310a6214440e891f2202200449886ab0e3a47b488f89bb244e1b643c98a5d244211c490840f980e6039c038821b015d039e8fd80a3244601cc21e8071240e20449ee40bf894e2e0a051c0a3244a17bc00d8449017e47ec908847b0462404a051c66f01464dfa05fc449270d02be23d847708ca08d2051c479244901c60388479244a11949088f650146404c138911e80e301c47b240a39eca11ec038d1fb100210f422492072d2e488a008c01100d6181400f86250e56009400b81e12bae190439b81850e6a0fbc4f7401180d60044302801f2dba189410c801703c2190497887430e6e1b9465084ef13620b1462f8667132606e433681010ef24cb2035c06b003e5b7410d872b0c4a006c03886070c821c74051813900ba1c7400b860725e2039c4bc81090f1a03fc2728f4f026a471a051d12708f2119423b91252236448417983dc80e3007c395805d00e2449c1f98b53222e502c6f0851514724472038c01f0e565b7410d806b003601740738cab014601c40848b77194e04d47ae40a38802480a038c5390036007cb6e821b178e214448f884b11aa1cac0c0862504320ae407381f10c660424051807101ce3a3c0e38f5d1e9e03fc7b186af1cce274442087e72655028e4bb83792a921b7a038c01b01ce04245e3884f10ea07c43198077060e0c0c3f88207080247e407f91c312ee57b41bc406b80d601c425c8bcd08fe1642038c06b0972007cb6e8625043201740f88633014618fc30186072cf623cc03882c91b6a101c0ea83d480e341e415880708147189403584b90e56017400b801125e259ec2c880fd0b6a16440e1851f141a16cc4f7406b803e181425c86250432005c00881e100d6264c05195d70c82061419587431b362f944d68e4081471814978406b8c4a12e430280170d7a4bc4aeb832a80832b4c2ee8a728023047c0db81b11c02028c02080bf015e003433e81bd03e201ac00b80f902521acc09294b9140a09ac0b18010824b23cc02e8633173a1fb409281639b9a2eb2092cb6b19225354632406b80d6047c0db81b11c02028c020867d001a06f40f08125208a0f5c0a0c3d500b90496035811f2dba06dc0d88e01014602fc00686251caa050208fc11f0402058a08fc127025e010405f80af001a19f431984b51c0e3efc6498b6b15fa2f546488ecd11e502fe08f8189017e04940c4c041031201ac0d896dd29b6))) (q (ReplayFast.packedGroup 6 0x1a9c35085c90ca2212c429887b103a229c18691c31f1a09745108003062507deaca8fd683130c941e88c56824f0c94060c3d1125d014e19886070c06030415881f700a60804abb85a10915014e32481f70c06030415883250662181c0f094b90fe6021c109870f05960b24133820b0eb6049c08b805313362a6c2dc86b2824f1fcc38787e50ede1e943ad83d103f2049c4c4800d031107e60fc8039169507de19283d106a218fc19283d12799030618580c104020b8c100863f0c0e180c2e985d1297211fc18c8b7b26b20d242ac81270fba580411e40c186620c941e8830b0c0e180c2e986490fe6084c387820b0eb6155c0fb80c90186273c25780c106732fccb4c430b864a0a941e8860308fe3adc185863f27990cc61e583258c0638443e043198632339419193931b72009422e847f111e144457542138ba618943f9863f278e084c70c801f06461dc41e5886485c70c941228649042621bc171432599ca315a18cc3cb178a28ea18bc70f04250c561e594568607101c1b7830317a9081e6a2875b12ce081c5bd4307822e2e7402e430381da104a17ec68718210946290825085e708f422b8c328383070405c42f197320b0404642bb81061922051c77f014508a63b6876b12a620c203dc117151e017203cc22900f601e45534229958e01dc59f400b80161d0cae74185ad2a09144f38056810711f46248083017225b43418689134a1fe44e0875f036627cc1144083810602e20b1c1630309055e887843b2215014617881350e6e1d0c62f896d12a61d2447082bb00a2181466086bb08fa101c4ec85bb07b606bc1d3405185e204d43a1873718be009c31e800b0e920aec3028a250bae2764028815707aa0892178c9f10d161ecc0138552817f188c05f42eb85a60b443ea839685d301b421b42cf87d616920acc6991a8a1a6c4d840938126056455e42c5801a519a0c8c0eb0aba27fc0c842bb8e9611b20ddc7730eee06ea062c6870189094621884330bb6094215ac6231ca902661ad809884c319544cc826112250a663a495d71aba188430f813283170abc0c582b0852f320c1d78c74852b00bc10189b485232a8c567428b922a04d213ed3a716b907760ee937c824b0494b2f418183c606020dfc70b07d9029605281be84e3006c1754037806e0d4a135c1cf06c106ae0de81aa805700ac1db414d8aa20532134cb7b1dc5097e1d48a86847b16a4289423b8d820e820d3c579034d08de20d8dec843f1a8c10f41118222202a118c7d1062908b6302829484330d3c66142158fe63772106c01b170107d66b283aa839b25b44eb41c38a5225aa0d5c1b1110d063e0f18b5682132e241808b7e800b021c0c794a500c60934043818f2912031ca52806303560774002810900be1a1c1568661010e0ecc6b98d6883571cf4126418f831e529450181dd01064e9cafa418f89fa182a0c1c18321aa42cc26190c883075abc26e8e8282f3234c203817782ee23cc31c8649010e0e3c4228b3882ef021c31c838f274e192411680b911e60f441e7817905ca02e464d8f2903823eec0bb8ef926b6214c41588a727863e2c27a84fb152613940a28fbd1e2228dc7d5417989721bd414b8b2b1f7905de7dd82b900360a9423f8f4b028a11ec2358f8b1f4601145bb8bc30af255820a7c07109ae017208cc4eb15bd043e4e38f2280a31fe44ec8a25022d00661ac8416802b06f4623400d829e046408780b900a2013400a8083182a00340bb83bd022e00640bc836d122a08c200cc119021e012456c870f009a02e41de811900a2006400a83410fe63acc08b93a10f0905e60bb804d017200340a780510232020c1de8c15002a0c64118811682ef315c0a7c119021e0da41728119009a02e40288c1507f60ff462680b902320144026856904d200340878c15022e0ff4041836906d619241fa80490062006400b80150026077c9d0860f029e0ce44c182c9185e08344d686a8829f122c13482b90972192454e859908c615442ad80d9029e2a7400d8b590cae2b2c0f5840110a65c3c599414f965e2d6208cc4070232043c05c804d029e05dc387800d022e05e4375838a82f30ef4171417782320b7402480510c9205da0a7c04900a204640a7864905ba05de0878357082d053e08c810f029e180c4f981ab037a08a20a7c10f001a045c2ab8bb88233043c024824b04020462087c0b900920134009810f029e05dc125840704aa189410c82151caa00341de417781720144041814f06ea02e46288117068e12e49d383c307ea043c0248051009a00c4158942d09f215442458d932aee156c06c82b915c6086c0bb8b5903ea0ad412281792e1a450c0e68f2682f323d447d92f3114a250c77941778436006c0f584011096214c42792f311fa21d418187991f1e160497e878f1a6a46641228aca829f05dc05c8051010601240878179049e05dc3fc95fd017201440268019056e0ac400681170aae053c10283bd03023104557417982ee043c05c805100321d2c31f863d0e7e020c006811702f24b4c4c74179822e05dc05c8051009a043c2b48c1501061cfc3a595fd0032252414489fb0ef2254c36584ed094a364c24541778ff2043cafe80b90092013400c801304960954312863f0432003408b82150aae0ef43418a24829f559413f410f925e101c02880b9010624bc05c804d1836) (q (ReplayFast.packedGroup 6 0x1a2086cf1f0c92086c01b8f6f069e047c7bf8a09109e4db442988a710964bcc0868601008a3dc41d281ff1e62189472a8f7d0036086610c85c9083a1b4433d410d869e047c7bf83271e3e192410d80371ede011418888f30e4a0d6c7bb810d1ea21ac410c83291efa2f2c7984219901206462d98f78821b4b849a28225021a3dd20b5c317180d01a62648f771ef201a47ba4137806a08cc78f41258bea37cc6148ef0806f11ec23c847708ca3bc47be80371ef1041e7bb8ef11ede0e945c386232ce601447bf84d51a79028613a853a80cf019c63e40438802448a01bca591ee500d601b80b1006a47c40e0869c806f00dc8124035825248e401a82250086494c26b80a12269010e0218107025248e401a8225226a049443685b324b1010e0838035044a04a491c804308fe496426e82191285041e0949239006a08940b5925309ae04dc92f847d08d2120492c924b204a006c083416b869e497c23e8035044a12040b5819b025248e492c84dd204a11a492593ab03222aec92784e7045a498201ac0350d3a00de23d80372471024615780b8806b08fc1a7861b090244d423c92390c023dec812801b1852214c40e84692496024401a423f869e0cd2116c225025248e499f82199152215413891348427086c54b420b94fe27e201bc48124be17e423f9259083600dc93089dd04264dbc1054037803611fc92c8037044a21b489a4037a26a120492f85f908fe106c01b802904e6034201bd259083600dc42988a7057e19c42678c0d24a500de00d803712ca29b47bd4213803611fc235848124b2492caf0925e84170afc89a4095812a250a103cf3f02d23062101c5051cc507f62c88d0f001507e60cd874700362e4a0abc6330892055c37f8f1a83ef1f8c25989fc81fb070407e41ed869e1d7416e41eb87b60d94112412b86a21f7c09586290431078e37385e082f318d431b8178819b2e1403840b5819a02d20f0c6a517ad076e00689388313070420341878a16122c24f8d8e830b4f34038416d87b60d94068415d87b604a209ac1c104a9049e038805d0982136490f41198fe6081a080c3eb0a1e0c0a07ac11705e103ae1e193c881af010409a8ce5122a192402886050c8218940fd8901001201c4b5e856302e22fb49e640cf80120144041409b8dc600844c7405983823842020c74b03f6010401386050c82187c6ae822d0b9e5b5c0e080090fea3afca2b85bb06ea06c4a76800f2c9901063a5828a8077445416191ea8013002430287490b6e38940758ac92be60c440fd95d728321dc41f14009801218143a485b71c4a2b2407595d70c4a57cc188805901362edc4c88461037206f4132941912964cb41cc81010192253a005c04100b9002630287490b6e38943b18ac9090e03ac00595d70c4a18844b681ed2be60c4402c85390d9a18cc43f803b0ab213fca3a834f26ce0a2c06b80b900120b5c230969b069a02c40678257061223cc398893d126624fc47388251116227407a9063070e32c45888cb516fa05cc65940f5ac7e03d41808aff15f6307c55040f583962be4072807716cd03ae3a483112832002c5648b5d01d61d240fd8051122a53bcac240eb959225b40f68059013601440ae80c30916364c14c82b28077575c3128749062200eca76828b036e4f94a0c403b959225b40f6874906220144302828528ae5062005c749154604d2004c09b0e921814b5e828b182a02e2000c0090016000401d8eef08fa3dac7eb80bf0c0a188c3208f5d0172583c0758f2f01ea4d5cb2d801f0b16046207ac03f104226ec25c8f431286218c0f940eb8c0a188c3208187137a0ac205fc6052d2d0006005800900023dac02882ba8003002401d866f0001002e004803b0e92575c0fd86490bb6177c30f805109ee00047b5400988f211dc23d84651ed63d9c7778f6100161d24004864880030004245403b9eba11fc7b3803b0c0a006c0c28f1d01ea100201dcf5d043600ec1618f1c80773d7401d8071099e02b623f8f66807712e4560400b80e2372423d847900ba3bbc7b584d3007605a404880091e3209ecaab80eb102e3d8c98884ef235637342ad801715bd002610d8a591e39000677784651eba17e430284671ece049c0f1866b015a0614a8d88a111aa00043128b830d7a1afc7b18f4f061e156c9bb800a800311947ae85f91dde119c7b381852a3622a440f801b02da296c00480011e5e11947ae85f908ce3d9c0c2951b11464db445092f3024e18140c480bf1fad062600d87492bae1924308821b03fa0bb433c877f0269061630284cf00e21d24b5e416d9dde05b47ad8f1d104e2994267829900e1049e235866f130103d64f9882681d703ac11f40538c4a1904017c053005e091419283d106f61d54171406b9af6106407a805680a700bc122832500a601ac30186490fe64d2c19d8c2d0f861e941cb406b805e014c19d832505961e94192802f048a0f443038603297219249a5806b022e0034089896312a101ae122934b030a144c2094053864a00bc12283d106e100be19286070c0607843bf827b00a6049c10d824703120ae4100820303b60a9435680c9018600bc03580f51a622d4c23f8837036a10048d441db8312049c30182470c0e00cc19885d304020c7c101821b00a617b43bf827b0c6607dc29c85b327ba2c646988ac516a628044c281db03d6) (ReplayFast.packedGroup 6 0x1f94034877b07b200da018c061009200240428c6b294a0ac46c984570ab60adc343892904ca09ec9a089ab006201bc027952d153a16cc00580870436024404f8bdd01c63f6482e9143227e44240b48d03061d038ea968bdd00122a7411b88a111aa54b45ee86871252021c21d80e304861bd416b85511aba4e3c251815681c7101c1ed409f810e086ca9680090b66012454e804f00c209ec15b8687056224a46c9855b012201bc0058df110a6229c04f8b91046d027e5c8885311fa212c46a809f061e41fc80296ff23a5027e93c90ad2dfe40b2048c1831dea02448a290b3206647540b49308812308dc2008a9911410216030804f009216cc0428a530561021664f875080c311ac2dc8d171b3a002450a834f00c2011c02785b30b6e14e400580870d0e0214a7d856d02aa1f643ed809f2b6e02a416a964504c623cc727837d0c6a2bec4848afe810b002450a834f0b72345c6ce805f00c60184023806f009216dc29c800b010e1a1c9a086cd010a526c04f80910dea0a940758551205603460e580bf80e60d545788a9f149e2bb2048c073080a0abc0e58265073a0d545788a9f017a1f9c04c88910fca2b9c38c8aec810b1a1c9a08161019605ec9e0827c80df013c2dc85b30d0e4d04063806f152a345c23594ef15e63672037c06f010e090c02780490b6654b400586872682021424585590b6616dc551809100d21c6467a4091a9f6362c1e9408595461bbc2d980870dce01bc121804f009254b400583751302122c6c98b832902270c367406f809216cc2db80092a5a002c043934113a6101c50a806f0aa21b9c04282d9073204e43f24085942a021c5cf808520f22c3cad04085a88630fc17685aa80df0024043833f080e031c02785b32a5a002c2ac81410b4a4f34a2181830d8e18d45784059994601ba027c68709ce2b7c02485b30b6e00240058087009e093402c876f0f7e01f455183d280b30024043804f031a0932027c68709ce2b7c0278523009216dc004800b2db21bd450a80870ede0b643f24049801618245cd80090382285420389d3000a16cc2db952d0016021c2349595009201640f18a1d296901660c98059055a4404671405984f612e40e0821b01c62e7c9e6805d18ce1d0480b8675080205a46cf91f68093001400481c1142a156443f90390382309c3d980378f5e07e2005c687010e1fe4afe80370092012c02c85b30aae1ce42aa804f01220214304800b1a3e1b8c50e400b8e9a02fc0059698817f0024304874d0d1614e44d78b9f01272e9458d83011d59021604380590aaa1a1c02787390b6600dc9a0804b008e0124afe87f90916199c034845729f602e4023896d02e2059404283bc80b300dc023808700b218f4028809313762602049c08713b20144afe896d01260f34b4483bd0171024e332898080b3024c02c94f10dd61bb401b804b010e57f43fc868712da02fc4e98bb9085a1d7c9e58c572c82502c4d2816d04de310a05fc09300b200dc02580470092021c9a081c104861cec4c0818f0c62166c0c381f48127016404395fd17c2315a02cc0370096012400980872bfa276404981b1017e1fe4343808703ea0bbc02c8b370f15024e4ec8037009601240098a3d01a201666078434806f01642da94e90126021c12481c1010201642da8d9d00c2017c1018063012200dc03280d102fe05f434e40d1810e57f405fc3d5012b3cfc1418439088a42f2049c08100b216d46ce808700c60244343934113a601442c589d908fe058453780b880b3021c0408063012200dc03080650d7257f43fc8687268225b42dd94eb035e0164020863d00a218fc39b80931d9201a4245816f13ea142c62b83d501360c6c0f540938d7a12dc07781bb0fc901663fc80870102018c04885bb035e53ac01b806100ca1ae4afe868712da093439d811300b22a5423580930d7a343c25b86ed12e2288a049c08100c6021c126809100ca1a1c28583d5167a2bac635902b0d3609940c0816c812300243a6824c80b300dc040806100ca1ae43fc86872682021c4b685bb035e0164020863d00a218fc39b848b15120b843d1806901de056417b40598ff253ac01b808100c2019435c8063010e57f43439341049a070439d811300b101be034848a80b31fe42dd81af29d6122c087806900b21af468786ed039a024c54f8aed0a86081a034c66708c5016608e94fb02d900de04395fd08f2547c37594f108f607640ae80a7056100a609480d0804f00dc78f801b004e04dc20d8069004e00d40928853114e10040148b87032201a4778830d1b4a137402c406980d211ec7b740699e3e009c01a8233003612047be8965109e4db423596911ee50116022878f09b6025202ccf7f044a30347ba4027804e00de0948f6e804f01642408091083600dc01380691efe002402086050e861b841d28623017e26e45128c9480d300dc02c84811efa006c78f804508361c740348f5b0eaa3ddc1d284d512ee3d44200806f043a3cc2034c601008a08bc4b28853109e229c9b682191eee13544a140599e3e180420d8ef101720adc60a8f5b0442214c453810700123dfc186847d1ef100de78f8649043600dc7b780691eb60914798838110a6229c0208f7f008a07947bc8059017101a678f8649043600dc7b78601008a0d3c08f8f7f1412214c453810d267e10740f2822509aa)))) (q (q (ReplayFast.packedGroup 6 0x7a4031810f1096214c428863510f620ac48f93cd294a47fc91791c901d20172033c1c108f2019c3568b4c80cf062449781c1049a00dc0e0875d03121c1202ac1c104aa06244974037831200dc02a80c700ce280ca5280f080cf00dc3d9805508f21e743d387b1018e18240e0867f01c60344479806700e2153400d8b4680cf00440e080d111e6019c9f2835f015e00d43948639226248d4109925080cf06dc0cf40558d1600de30480370de60c4423c86f5108e3574218802904fd00de01b8479019d00de30481c127962afc3fc89d9037e388c498847500ca396c01b8f19050e11e401480ed074900de3e181b329d10046035801106421b0c2ed96410382101ca7b8e55006e01461268359010500de03580110642176c0e086c32c8253dc72a8407268a02140e08407279a01c40319379294a0cac2878c93006e0c0458a401180d64d140e0801701e601540668687189208e412a87e1002201443c68dcf00cd033602a801f00d6085c2ec96dd04224d1408e80f303823c64a1f83510c5a070406680f9109903363ae81270a1a0332033c3eb00cd015623c806b01ee1a1c00f9345024a015413f412581ee1a1c00f806b268a07040928fd7056a1e2c6e9412580d604946248350824b0704343824a810b070412a8084811318e47b4408583da020e044807080d707040358bb9024a28f433f8085010606c4426834a824b07040358bb92caa020e62481c100d62ee423c846908fa2a0c483850908320332035c1c100d61c3ca7b8051010501ae624806a82372e1408b82cf00e101ae15a83670c92014418881c108f211a423e806b120e1424066c5a5019904060ee94a481e3070478c80511a8103b60e0824d01da5592041c479010503b60e0824d0412502a04ec0570c9101263f3804881230dec02bc2e5125e04a4092811b01720b9c04e80410e7e4e9c1fd812d0c3e015c080800d101603c404882e901d9015e096809d0c3e046c9d383fb008202e4a1f82e70252049409b813901da04ec18180570aca4f7209dc49f1496144a09cc12d023602749d383fb0252284ca74967101d904de0069620825b046c1b5809d025a03b60948125010e046c9d383fb01da1fec05c82e7189a53a41608226825b4b943118b34813b046c1b587fb017250fc17380870252049413f92e506fe027439d812d026e1f9471182d705a61e04586877d037a0a94254813b066626d209bc1290ff6021c092827f013a2f84b2d86bd04fe3afc0eb8944825b04a4043812501b209fa04ec757195a1754386809c825302e409482e7125d04a608d80b9125e50fc07687550e9a28bc1a78b8f17a22b0c5e78b390242155c16096cf01bd049608d812506d624ba092c1250172046c1738f1701da50fc0e0834f08f60adc1d48bd115862f3c59c8b8f0aae048416080de824b0dc408d411d863a0c7c00f8b3a8237101c497411984ca0e42089c72300b9043e14b83852c7d04364b68158821725b408c410992da08a2083c96d03e102d64b680b481ff25b450340ef92da083a055c96d015503ae4b68a4881c725b440140d192da1ef205fc96d12c102964b68a8a814325b4134409f92da2a3204dc96d1ea502464b688f0810b25b4678408192da1d62032c96d136d017e4b68952809f25b44cf404b92da261a024c6d31685011e4d087e4806f2ca42a68aa6806325b4386842d07e2155401186050c7a026c37c86bd0259008e3fc884729d206cc4c880230c7e5b22014c007001616842cd86f4800f001c0188ebf18ad001e04380070382011c040805f00ca090c12480311d7e0b5c17587d501720994a758037054a00a435a8364806f001c018800b006e021a023c007008e012c0244007809e001c0188ebf0016021c02ccf3318ad013e0188ebf00164d040438a57009e01645ae8b1701ad013e02895cf03f6122c2318a3f1ab9001e0278dc9000d013e0188087009e0144042404f801600c40388ebf162e016400d8087010a091cae7810b2c72013c16b81bd1815021607f89d2809f0ac434382b7125200c40388ebf0016021c1238915068a22ec25c804e80b31a1c9a0808712da011c50a96390529013e158848b1b26013c5b588f3029a1504084839a809f1534027814d19260e8c58a404f8a8615341408cc70602337a024c1c10092031434e4049810e07040188ebf001600dc02480590b761f4c02781bd07ee1a740e0837505125912027c08704860d3c36682d7009e046c1ba85d305be59141e0937b01a101660e08087006e090c1a78ebf0d9a07140d981d505ae013c1ba8289078202fa027c1c1056e09f2024c1c1010e002c01880371d7e4d043fa85bb035e06cc02486cf00b10126043824305ae031c0e0934100fa122c05082b10cd6117201bc1c11d7e1f7c3ea869d0b7653ac0d883752c8a01f41444031aa5a16cc0248061091601bc0058037006216cc030804903be1a7459886f5097254b405296850fb6013c0048a9d010e086c343934126ee156ca7d84571d2629441ef8d8b07ea38b404f809105722b74352830510e221dc43c88d5114e247411b899920ba44fc8e8849a806f00c403080490012002c04382d913a500c603080490b6654b424585b70012388c030806f009e16cc0059341010e02140188b91006e090c16982771b2500de63594a50b6e16cc4e98407173e081456d85510e36) (q (ReplayFast.packedGroup 6 0x1b5486a90cd1e1e31fc6308d1b26ce55b43c84047805631f457c8043174607246418c7b01a6321c17f8bd316ce3b6408b80770a920b6c03580e518fe208c471883318c2048409e40318062106c0158c7d00862e8c0028c830aee15ec2bf84dd1902321c3ee86cf006e24544798635008e045c7e5404788d62fe465b81af037228f42f482cd00c20a6a018c02b18fa010c5d180051906011c2bd857f1902321c3ee86cf001e00dc48a88f30c6a40cc2358bf9012e00c2023c02b0086320c023847708f6013c8248f811db23f22027c0050d4a412a023c02b18fa011c23f85b3205e15245b340478056010c76c8117216100ae2cd8c7b000a320c57c8047190e2d9c01b88f302e61b541768c7f18c230e4afa8551108e1c64136804f12de00ac191404795f2010c5d181c9190631ec06980470afa32040a68c7f27f223344198b6700ee048c16d854302d204f2023caf9190631ec069804700ea31fc9fc88cd11722d9c03b86a518b100ce57c8c7b01a6320c63f93f9119a24dc45c854100ca00cc62b407599062be417f8bd305f230042a8808111e62d9c641863515f201dc2a686d505da4afc7d78c6100ea30e2023cc8315f20bfc5e982f9180200140238551258201fc47980818046315a03fc54d16cd011e0028a11254e036462b4043808631f4a78804318fa2d9c63d800519062be447981d505da1b540b98c3918c231fcafa8df50e32154442380cb20a203ec6dc825900563652021caf919060bfc5e9804318fe12e45b38c8315f2031c6438047190215e42d181a111e61bd4b71863505da1b5403b92c9187231847dc8075a6ce1b1a023c04318fe163c098858f02aa031c0218c7f09722d9c6418af911e61bd417686d500ee30e463095f51aa237d4162939329561a1c4934043808e2f4c02195f4808f320c17f8af88087031c64380431902145425c815f18de1d9c1f38c830fd22d9c29f812318f61a4c023849100ea059c28e407589722d9c63d8af90e021c1c4798c6106da07dc10086971871011e64180c7190e1fa42c7815518f61a4c57c856f25ce114c3b9877716e6233c0ba87010e0e23cc630805f18ae0db410089d32be1010e02188f318f6156c249851509722d9c57c80c703aa168c3fc8c8702a615e403b84291f2e4a6434384b080872d9c6418c7b0d26010c0638c86806f315c0028057001600dc50c80d9001e002c30785a10142081404f40378016015c31e863f0b42027a010c021001607043cd402180ae002c3f981092171002e37585a10016002401b80210d6a041c02b40218016011c37186e90e6e04cc0108c56808f002c02084068017002ca67800b0e9a101a005c0050016011c3a68255252a01d42d086e30dd21bac06387f300fe1efc2f3807d00420b04095805c80ff002c023874d04aa4a5403a86eb018e1e843b883ad05820892023c00b0dc61ba43f9800f00ae315c13f8255049e008439d804680eb031c375811680e70db467d406b8972028a01cc7d1007100060208000805f18140174067817a0b92032cead15f1018e10080ee80731f6c01c40598c6a242202ac1c1172d010e3f381a6807705e45eb4033840218d42a0828d27e20d3c039824a80633b648594005807600c400286090f66010a002c0b90066180c23c8469002216dc2dc85b30062062434180051f2a015419c400580620044002800d01fa53a4a334055807600c400881c1268a4e4c364833701ba06ac3fb80b48067070400885b700661a243418081031211e423485b3006201547ca969917e62ffc9a28639173e315a02ac1c1067e24ba01dc03b03824eacafa403b8062004401d847d031211a423c86890d16010c7ca96990a32223a021c0111ce6155cb2a403b80620b1434481890022155c00881c1000a1f84497403183120044018800908fa0704497800704a900c600885b70b72070401d803100661a2434193890102010c03f85588087070400885b70b724e2401d847908fa010c1288234808711e401d81c1002216e42db9389006211f420b8d6d0b225a62019c1c1011500c60088031091e1cf2018c03b002216dc2dc81c127125a640e080110b7216dc9c4868b0c0600ec23c848108fa00c46b6840918ae046401982a707b60fdc1684033833618bc03a829c8063004423e848108d211e401d81c10b7216dc9c48033002214e40e08c57125e03f4018824b0402024a019c27b00220704b4c81b50b220b1c6b6803316a62c645008ac5195607bc26d885323ee3d7440e8240807711e423480110b6e16e4240847d038212e42a8855700aa021c3438d6504360164344868b0d064e24021840901360c44af993cd000a08f462b825f08ae0b4c673803a80b31a1c234848108fa57d40e093ab154603142f082f28087021c47981c12712016413d8383010e086c0e0886700861d0413d808704360704161900b23ee0cd46cf81690225010e02191fe80ab00442db85570b7207049c48055026a0e3c16e808880ab00442ab80fc80230624afa8011006e0154301806301fa395418882b508121a2c52b95f30c92062462b8d7305a604640dc81b3037a0a9c15482312a4e5194317847d08d22ecc2b990cb2d31018e01b81c129ee1c24385806480ab01540c48c5680ab015401b8479070606240e0875d002223cc0ad8067003657d449780a7173e0a9c10d824d0416) (ReplayFast.packedGroup 6 0x2c1c57e86f52dc6152caff805515ee1d9c1d788948027045c027400f8972045c38e806b0972045c1ea800b800e002425c800b151e01ac583400b800e00240058407274e12e400d816307860ea4479834f05fe03d41b4800f2dc62dd45d58c7918da048408280de801f001c00587ed07520d3c25c808d001e004c381872d126624d44958019002e0a8a00ccb65020a2e8200bc76703a61a843cb401394362d8a007c0070c6a002e25c804e8013075c3fe938906de015a003c5a10026002c01080070ab202e459280090b721fd434587bf0eda328c35a86cf29de003c55180c700de0abc6c9848b0192560c06180170592012caca81c30a6d005e2cc824f00760eb401a401380161fd405c868b0f7e1dac65186b50d9e2c940078aa30042001c2dd81b30052004caca82d718ad004e56a827f170a035a005ceb10026005c00596d900325654007809d04fd006600b800b00260914b6c9595001e09fa00bc00f1546031c0098007022e002cb6c96952b2a0f5414d400b80261fd4063801700165b143b6876b1546079c00c803d00be011200cc01700161fd406380130fba5b143b885b90aaa1d5400780190866007413c40198c1e03fa00bc013000e1fd4551837b06ea005c2dc855907a601f43dc8eb70ee20e4c97484ab14aa1a1c0ce95ea802f004c55183750fea031c00b803704da0c5403e8ace802f031c0038beb1546003c3fa85bb03660f5462b80d905ae0254b1c8eb68027001c06381170032003c00387f50026002c085855500e9004e5518017279a00640078013000e1fd43f1855900ea01f41a240199546005c00385a5001602ac7354017800e031c551807b060e0c040734013818e004c00b80ab001e2a8c0348053004a081462b4017802e006402e87f5000e031c01683d48033007c3fa802d00164f32009c01f000e1fd4972802f00161e8448a8c4526aa004ca1c8aa3003100be3fa802d003e1fd43dc87710fba003c0178649010e00ca017c7f5018e042ca0782aa803f001c3fa801f036206f4097833d0b76156400596c5042a02aca07816b1d6e1db43b8800f017e00bc4e487c2804b1fd430780a4803f007c1a4807d0fea1ee401c80070fba314c0128aa3010e003c1a4807d111e01e47358000804b007c1a4807d000e1f7462980c70156003c5518dc50ab2046a00fcb7b0e1e1c5c38c801f280e003c003855928160a8200fc7f5005a054200bcbeb000f003c551801700161674003801f004a01042a880432816105c9e6815105b9010e126892e808309fcaca835700a1009600b800b0b3a001c08f801f802e16740038aa300161fd41bd837500821bbc005824f0402019c03140178b3a1fd40638aa3001e011c00b8025003e40dc2dc85570aa201b43458b2512d21ee475b8b790b2a010c03f823b01b635ac6a6407f85fa014c169406d804a2ac40028b78808f003c023800500d9011e00787f5018e011c345960110162de203ac7b90d8a223a036c59d0fea1f7496985110d8208f2034c7f5052100fe01f8c5101710196002859f03aa516403280a90026003407540658b3e07543ef87d501965a6c088946900d23082030c18b0592092c3aa824e807f00ac063803f194900561e294eb0fa61f5441e82d305ae00540ed8839054a0fda026c8810099013e5ce806b194901364ec86f4808f031c2d387f515460014567404587a20242021c0c117ed00fe1808b06803b007462e403d80162d0201bc7a9266d00ce972801880630dd40c24027810e00060008f5d1e4a3c74013804d1eda00c4777803d0cde00cc0008f5d08ee11944e595611ec100ce0008f5d08f60a4a018c00108f63d72013c0011eba009c23d8eee804f00047ae80311ec229640134031800211947ae402788ee3d9a000c001000a3daa000c41b0002013c7b3866f1e3a0a4c019803f0061000678e8001004e0a7c0238b76800300dc78e804f1ece19bc20d8ea91e8610540228f6d00023da4021929508021114261841700e21bf47b1404f88fe0184233841b0cde013c7b684d5065e01c2030c47f1dde4f0c454885526b63c72027c41b0d9a11fc0198031883600c47778f1d006e19bc7b688270002092c5328f6917ae12e40bc8417088a01c41978bef0b72364c009801f022a055403640378836006c78e805d1eba013c77780370066209c532404f9e3a3d7402e847f10da3d9a026c0012529011e05684b909ba130c02e8f63009a54c201fc4db007d010e7b4859904a6078201fc827080100de0818f5d09ba02dc0a740319dde3d0c32a80371eda00047b4803129924c3c11140319eba3bbc7a1828f007e17e401888171226560417692fe80633d0c777930f006e3db4000803103e63cba01bceef1e863c7401989411e5e0ae43668eef011e19547ae826103e60b947b4886b0436229c10693c31ebe135432c82c700e100ce777866f1e3a0a4c01980570c9200c2019cf5d043633e42008853114e00c40008f6d061a13547b385b300e100c6aca841680572be40218ba3000a00c405880b3180200ac1de8c568057010c5d18af9006202cc600803711e631ec64182ff17a600cc0158c7d0a8e18d40588005001e1684a77848b08a62dcc4668c5701c222e4227842709562d9c6fa86d518c100c60158c7d15f2011c01b88f30a8e320c31a85a10062010c63d800516ce3b6408b807705b6))) (q (ReplayFast.packedGroup 5 0xc0048c570022001c1ea811700f607ac5d280a7148900461a78003001200ac55081cf000e2c1c00894f10aae2ad4af38897113620cc45e801515860dc40a1801c802b0d3c00180090056001c583801129e22ad4af3889b11a2225c472836d15ea000c550859b154a2bec0d8801b15a2005457f86b90046109c5ec8ae4802b150c5d4401183820d3c001800900562a840e783e51606001c58387e915fa152409f8ab500220db457a81a1009a168c57f8afb0e0e1a4c5d488e911ca22740d696470f0e1e0c3c492ca8023015c001caa1000615dc4798b03000e2c1c3f4801500223afc0158c3f07ca005c00c8ab50e2615fc531857d15fa225c4498b01126e053457f85450e025b2ca63821f24a9006600b80030aee005475f802b000e2c1ca75801907720ebc5688af7288a315a00cc0030aee0054a7587d50fa2075400b8ebf187e00ac00888f3000e2c1c1358893111657d462b82af2cae1bec12b8af7285600640a38b0115fe15c40cc81970b260ed200bc0030aee005400b94eb0fa223cc75f802b075209ac44b8937039e30fc0038b071606006c56883c915ee1d9c00c8aff003e2c042c98afd2dc6152c48186a50e61007e47980030aee005475f802b187e0ea400b801b15a20f2457b801915fe09ac449888b25ee0c24136854d006100661358897126e0a34581401791e6000c2bb80151d7e00ac1d4826b112e23940038b07156a0f6c2bf857d15fa2c040a68020802b000c4798007160e2c0c00a8017156a15fc57e855115fe2bec9d48058802f314400b401591e62c0c00380050a72000c583802b2bea315c00a83a9075e0abc1328af6802b18d43f488cb04d61f3444c8dfd1689000e00a93a711e62c0c001801f002a001c58380250382006c5508ad118a20f0c55a8af70ece0524024801915f9007600e8afe8033021c2cd8649071e0512001c01f003200543fe88f31606001c58387e9274e30ec57a802915ca00b400d834f15422b4462883c3156a2bdc3b381490c6a1534b74800304560694499402991e6005461d8af50e064e9c5818007160e1fa434a801b15422b441e18af703a62ba2012c40700290086b128afe803f5b3c00a4019802a005c6288ab5038e2a8200bc01b15a10056afa801500562ad44798aa1187e005c1ba8019156900760038b07029a4cdc12d8b008033315c4978201000e2c1c0158cdd15fa20fc57f8551006e51c405386ac802f001c5838cdd15fa153441f80710aa22bfa00ac02b11e62a8461f892f18ae005c00a83750a9a005457a8aa1039e2c0c03880650752016a00ac59f15422c0c1008afb002a154402c8afe802f2a840e788f3000e) (q (ReplayFast.packedGroup 4 0x101c00d800911e600346288177168e0da40ca400d800200ac004800709721bd400788f2800b000401593a70972002400380b9079e004a000c003060200044798b710a9a000c03b83f50a4e001c65287eb000a2f5c0e88c8d21ea02e462b8c99001a2e9c0088c932dc6026463480bb1bea015418484ab18ea0a5c3568767065a09ac12b81a3071a224a008c1d5000e167c2a88847293e01c4a4e83231f4d00365b883f50a4e001c6528cdd0776579c649832d113615440a68121117a3274634814b09224cda000c007194a1fac0028bd707ea000c5b8807700022e9c1dd800d05ea3024008801518d22c6c0908c8f0a86008c64c401586da02ea008c3f5022e2e7464981eb0a92099409f8a45163500361fa8c568003000c0028bd707ea00041a78b1b0176538a000cb7129e2324c2a4800300ee00145eb800d00e200042aa8d6d0b66035434381fc801b0fd462b80b9000e32943f5836d00aa31a414b904e800b0bec001c003001200ac5508011000a2b0c1ae838f004d001655080030012001c583801529e227640d08afd0a722bfc57d8123085257d462b905101962bdc0028b010af22564249851b11dd001600294f103aa51a422b8101001a01846d840158022000c00495f518ae00542ab810d00e62e940388aa10006008c2a18afe802b) (ReplayFast.packedGroup 3 0x140038c93000200ac00488f30006166c6468b711d7e154464c93a921e9001e0028001005600244798003000e002c5b582ed0daa30f44928c648017001c0028c9a800f000401580090006101c00382ff02ed001e000802b080e0d3c9d3801b0b363afc2a88539001223cc00183690e9e0af41e186350e6624f449988e711a2001c5b486d518c5001e000802b001223cc00387e70d2606a40e98c72800f000c0038ca500160bfc5ed400b800e00040158407194a0024479800306d22dd436a8c6c800b00040158009000e12e437a8005007e045c00540058006001417f80010056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39130 : (runProg 6 (evenMask 217) (s39130,get4 s39130 0) p39130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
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
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h88 h90 h100 h102 h104 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s39130 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,Z6943,(R u1 Z4 1)⟩,⟨Z948,(R (R Z4315 u26 26) u90 90),Z7650,Z948⟩,⟨(R Z1654 u88 88),(R (R Z5329 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2551 49),Z6330,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3560,Z7101,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1079 24),(R Z4684 u120 120),Z7760,(R u24 Z1079 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5537 u26 26) u90 90),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2788,Z6571,Z2788,Z2788⟩⟩,⟨⟨Z455,Z3756,(R Z7198 u82 82),Z455⟩,⟨(R u24 Z1202 24),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2179,Z5991,Z2179,Z2179⟩,⟨(R u63 Z3024 63),Z6732,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z708,(R Z4024 u72 72),Z7337,Z708⟩,⟨Z1464,(R (R Z5009 u76 76) u120 120),Z1464,Z1464⟩,⟨(R (R Z2369 u38 38) u48 48),Z6147,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3182,Z6839,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3392,Z6986,(R u65 Z26 65)⟩,⟨Z973,(R (R (R Z4412 u26 26) u90 90) u120 120),Z7678,Z973⟩,⟨(R u102 Z1756 102),Z5371,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2622 113),Z6445,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,Z7123,(R u65 Z226 65)⟩,⟨Z1095,(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),Z7789,Z1095⟩,⟨Z2112,(R (R Z5580 u26 26) u90 90),Z2112,Z2112⟩,⟨(R u24 Z2863 24),Z6614,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z518 15),Z3828,(R Z7234 u82 82),(R u15 Z518 15)⟩,⟨(R Z1285 u90 90),(R (R Z4877 u72 72) u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2217,Z6027,Z2217,Z2217⟩,⟨Z3085,(R Z6754 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z730 15),(R Z4100 u76 76),Z7393,(R u15 Z730 15)⟩,⟨Z1495,(R (R Z5103 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6190 u82 82),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3210,Z6859,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,Z7023,(R u1 Z43 1)⟩,⟨Z990,Z4470,Z7701,Z990⟩,⟨(R u36 Z1827 36),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6490,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u102 Z282 102),Z3663,Z7144,(R u102 Z282 102)⟩,⟨(R u24 Z1136 24),(R Z4769 u72 72),Z7844,(R u24 Z1136 24)⟩,⟨Z2140,(R Z5735 u120 120),Z2140,Z2140⟩,⟨(R u113 Z2952 113),Z6671,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z589,Z3866,(R Z7252 u82 82),Z589⟩,⟨Z1383,(R (R Z4934 u76 76) u120 120),Z1383,Z1383⟩,⟨(R u36 Z2250 36),Z6066,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3107,Z6778,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z754 79),Z4168,Z7486,(R u79 Z754 79)⟩,⟨(R Z1525 u26 26),Z5201,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2511 49),(R Z6226 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3228,Z6889,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R Z7047 u82 82),(R u65 Z116 65)⟩,⟨Z1046,(R Z4626 u103 103),Z7731,Z1046⟩,⟨(R u102 Z1906 102),(R (R Z5510 u26 26) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),Z6535,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3716,(R Z7177 u82 82),(R u24 Z365 24)⟩,⟨(R u24 Z1186 24),(R Z4797 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2156,Z5879,Z2156,Z2156⟩,⟨(R Z2991 u26 26),Z6705,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z669,(R (R Z3976 u72 72) u76 76),(R Z7280 u82 82),Z669⟩,⟨Z1413,(R (R Z4963 u76 76) u120 120),Z1413,Z1413⟩,⟨Z2319,(R Z6102 u82 82),Z2319,Z2319⟩,⟨Z3123,Z6821,Z3123,Z3123⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4252,Z7626,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1552 u90 90),Z5245,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2534 113),Z6278,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),(R Z6912 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,Z6971,(R u1 Z8 1)⟩,⟨Z952,Z4344,Z7656,Z952⟩,⟨Z1659,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z6342,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3585,Z7109,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1083,(R Z4698 u120 120),Z7764,Z1083⟩,⟨(R u102 Z1970 102),(R (R (R Z5560 u26 26) u90 90) u103 103),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2798 102),Z6583,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z483 u26 26),Z3771,(R Z7217 u82 82),(R Z483 u26 26)⟩,⟨Z1235,(R Z4827 u72 72),Z1235,Z1235⟩,⟨Z2183,Z5999,Z2183,Z2183⟩,⟨(R u127 Z3045 127),Z6739,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z713,(R (R Z4038 u72 72) u120 120),Z7342,Z713⟩,⟨Z1470,(R (R Z5044 u76 76) u120 120),Z1470,Z1470⟩,⟨(R u112 Z2375 112),Z6155,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3187,Z6844,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z6992,(R u65 Z30 65)⟩,⟨(R u24 Z977 24),Z4422,Z7682,(R u24 Z977 24)⟩,⟨(R u36 Z1770 36),(R Z5400 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2633 113),Z6454,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3641,Z7127,(R u65 Z237 65)⟩,⟨Z1112,(R (R Z4745 u72 72) u76 76),Z7793,Z1112⟩,⟨Z2122,Z5587,Z2122,Z2122⟩,⟨(R Z2880 u40 40),Z6622,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z551 79),Z3842,(R Z7238 u82 82),(R u79 Z551 79)⟩,⟨Z1343,(R Z4887 u72 72),Z1343,Z1343⟩,⟨Z2224,(R Z6035 u82 82),Z2224,Z2224⟩,⟨Z3091,(R Z6761 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z735 15),(R Z4120 u76 76),Z7424,(R u15 Z735 15)⟩,⟨Z1500,(R (R Z5113 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u102 Z2392 102),(R Z6198 u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3215,Z6870,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,Z7031,(R u65 Z63 65)⟩,⟨Z1016,Z4488,Z7707,Z1016⟩,⟨(R u36 Z1834 36),Z5453,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6502,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u102 Z292 102),Z3670,Z7160,(R u102 Z292 102)⟩,⟨Z1167,(R (R Z4781 u72 72) u120 120),Z7850,Z1167⟩,⟨Z2144,(R Z5750 u120 120),Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z6682,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3875,(R Z7256 u82 82),(R u15 Z621 15)⟩,⟨Z1390,(R Z4939 u76 76),Z1390,Z1390⟩,⟨(R u36 Z2257 36),Z6078,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3111,Z6788,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z760 15),Z4188,Z7575,(R u15 Z760 15)⟩,⟨Z1534,(R (R Z5208 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u49 Z2518 49),Z6242,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3235 63),Z6897,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,(R Z7051 u82 82),(R u65 Z127 65)⟩,⟨Z1053,(R (R Z4640 u103 103) u120 120),Z7737,Z1053⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2744 113),Z6547,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3724,(R Z7182 u82 82),(R u1 Z414 1)⟩,⟨(R u24 Z1190 24),(R Z4802 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2166,Z5954,Z2166,Z2166⟩,⟨Z3002,Z6711,Z3002,Z3002⟩⟩,⟨⟨Z689,(R Z3986 u72 72),(R Z7285 u82 82),Z689⟩,⟨Z1425,(R (R (R (R Z4971 u26 26) u76 76) u90 90) u103 103),Z1425,Z1425⟩,⟨Z2339,Z6110,Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z6826,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z886 u26 26),Z4270,Z7632,(R Z886 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5285 u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6286,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R Z6916 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,Z6976,(R u1 Z18 1)⟩,⟨Z964,(R (R Z4380 u26 26) u90 90),Z7662,Z964⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5344 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6410,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3613,Z7114,(R u1 Z201 1)⟩,⟨(R u24 Z1087 24),(R Z4724 u120 120),Z7768,(R u24 Z1087 24)⟩,⟨Z2083,(R (R Z5566 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u63 Z2811 63),Z6591,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z503,Z3797,(R Z7225 u82 82),Z503⟩,⟨(R Z1257 u26 26),(R Z4838 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2187,Z6011,Z2187,Z2187⟩,⟨(R u127 Z3056 127),Z6745,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z717,(R Z4052 u76 76),Z7353,Z717⟩,⟨Z1479,(R Z5070 u120 120),Z1479,Z1479⟩,⟨Z2380,Z6163,Z2380,Z2380⟩,⟨Z3195,Z6848,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z6997,Z35⟩,⟨(R u24 Z982 24),Z4442,Z7687,(R u24 Z982 24)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5415 u120 120),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2645,Z6462,Z2645,Z2645⟩⟩,⟨⟨Z247,Z3647,Z7133,Z247⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4752 u72 72),Z7816,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2131,(R Z5655 u103 103),Z2131,Z2131⟩,⟨(R u49 Z2921 49),Z6654,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z562 u76 76),Z3854,(R Z7243 u82 82),(R Z562 u76 76)⟩,⟨Z1366,(R (R Z4902 u72 72) u120 120),Z1366,Z1366⟩,⟨(R Z2237 u111 111),Z6050,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3095,Z6768,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z743 79),Z4142,Z7442,(R u79 Z743 79)⟩,⟨Z1508,(R Z5135 u120 120),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,Z6875,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7036,(R u65 Z70 65)⟩,⟨(R Z1020 u82 82),(R Z4504 u120 120),Z7723,(R Z1020 u82 82)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5462,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u49 Z2705 49),Z6518,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3686,Z7165,(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R (R (R Z4785 u26 26) u72 72) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2148,(R (R Z5820 u103 103) u120 120),Z2148,Z2148⟩,⟨Z2971,Z6690,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z646 79),Z3881,(R Z7262 u82 82),(R u79 Z646 79)⟩,⟨Z1399,(R Z4946 u76 76),Z1399,Z1399⟩,⟨(R u112 Z2269 112),Z6086,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,Z6807,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z766 15),Z4208,Z7591,(R u15 Z766 15)⟩,⟨Z1541,(R (R Z5223 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u113 Z2526 113),Z6255,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R Z6901 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z139,Z3545,Z7060,Z139⟩,⟨Z1070,Z4652,Z7743,Z1070⟩,⟨(R u102 Z1958 102),(R (R Z5525 u26 26) u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2764,Z6555,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z437 65),Z3739,(R Z7186 u82 82),(R u65 Z437 65)⟩,⟨(R u24 Z1194 24),(R Z4811 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2171,(R Z5962 u82 82),Z2171,Z2171⟩,⟨Z3012,Z6720,Z3012,Z3012⟩⟩,⟨⟨Z694,(R Z3998 u72 72),(R Z7289 u82 82),Z694⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2344 u111 111),Z6127,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3154 127),Z6830,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z917,Z4290,Z7640,Z917⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5311 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6302,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z6924,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z6980,(R u65 Z22 65)⟩,⟨Z969,(R (R Z4400 u26 26) u90 90),Z7673,Z969⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5352,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z6430,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3617,Z7118,(R u1 Z212 1)⟩,⟨(R u24 Z1091 24),(R (R Z4733 u72 72) u76 76),Z7783,(R u24 Z1091 24)⟩,⟨Z2107,(R (R (R Z5574 u26 26) u90 90) u120 120),Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6599,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3814,(R Z7229 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1274,(R (R Z4856 u72 72) u120 120),Z1274,Z1274⟩,⟨Z2209,Z6019,Z2209,Z2209⟩,⟨(R u127 Z3063 127),(R Z6749 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z721,(R Z4080 u76 76),Z7360,Z721⟩,⟨Z1490,(R (R Z5088 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2384,(R Z6174 u82 82),Z2384,Z2384⟩,⟨Z3200,Z6853,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z7004,(R u1 Z39 1)⟩,⟨Z986,(R Z4458 u120 120),Z7694,Z986⟩,⟨(R u36 Z1820 36),(R (R Z5420 u26 26) u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2667 36),Z6478,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z271 u38 38),Z3654,Z7140,(R Z271 u38 38)⟩,⟨Z1129,(R Z4757 u72 72),Z7839,Z1129⟩,⟨Z2136,(R Z5725 u103 103),Z2136,Z2136⟩,⟨(R u113 Z2940 113),Z6663,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z585,Z3861,(R Z7247 u82 82),Z585⟩,⟨Z1375,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1375,Z1375⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨Z3100,Z6774,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z748 79),(R Z4160 u103 103),Z7458,(R u79 Z748 79)⟩,⟨Z1515,Z5193,Z1515,Z1515⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6218 u82 82),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3224,Z6880,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R Z7041 u82 82),(R u1 Z92 1)⟩,⟨Z1025,Z4530,Z7727,Z1025⟩,⟨(R Z1893 u38 38),(R Z5496 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),Z6527,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3701,Z7171,(R u79 Z343 79)⟩,⟨Z1181,(R (R Z4791 u72 72) u103 103),Z1181,Z1181⟩,⟨Z2152,Z5841,Z2152,Z2152⟩,⟨(R Z2987 u26 26),Z6698,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z657 79),Z3885,(R Z7269 u82 82),(R u79 Z657 79)⟩,⟨Z1403,(R Z4951 u76 76),Z1403,Z1403⟩,⟨(R (R Z2292 u76 76) u100 100),Z6094,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3119,Z6817,Z3119,Z3119⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4230,Z7600,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1548 u90 90),(R (R Z5233 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2530 113),Z6270,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),(R Z6907 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3551,Z7080,(R u36 Z160 36)⟩,⟨Z1075,Z4668,Z7755,Z1075⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5531 u26 26) u90 90),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2777 u38 38),Z6563,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3745,(R Z7192 u82 82),(R u65 Z447 65)⟩,⟨(R u24 Z1198 24),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2175,Z5978,Z2175,Z2175⟩,⟨(R Z3016 u90 90),Z6728,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z704,(R Z4006 u72 72),Z7296,Z704⟩,⟨(R Z1445 u76 76),(R Z4984 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2354,Z6135,Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z6835,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z938,(R Z4303 u120 120),Z7646,Z938⟩,⟨Z1629,(R Z5324 u120 120),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6314,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6935,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,Z6944,(R u1 Z5 1)⟩,⟨Z949,(R (R Z4316 u26 26) u90 90),Z7651,Z949⟩,⟨Z1655,(R (R (R Z5332 u26 26) u90 90) u103 103),Z1655,Z1655⟩,⟨(R u113 Z2568 113),Z6334,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3561,Z7106,(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1080 24),Z4688,Z7761,(R u24 Z1080 24)⟩,⟨(R u102 Z1967 102),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2789 102),Z6578,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z459,Z3763,(R Z7199 u82 82),Z459⟩,⟨(R u24 Z1203 24),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2180,Z5994,Z2180,Z2180⟩,⟨(R u63 Z3025 63),Z6736,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z709,(R Z4026 u72 72),Z7338,Z709⟩,⟨Z1465,(R Z5010 u76 76),Z1465,Z1465⟩,⟨(R (R Z2370 u38 38) u48 48),Z6150,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3184,Z6840,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3394,Z6987,(R u65 Z27 65)⟩,⟨Z974,(R (R Z4418 u26 26) u90 90),Z7679,Z974⟩,⟨(R u102 Z1757 102),Z5372,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2623 113),Z6446,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,Z7124,(R u65 Z227 65)⟩,⟨Z1096,(R (R Z4738 u72 72) u76 76),Z7790,Z1096⟩,⟨Z2113,(R (R (R Z5584 u26 26) u90 90) u120 120),Z2113,Z2113⟩,⟨Z2870,Z6615,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z519 15),Z3829,(R Z7235 u82 82),(R u15 Z519 15)⟩,⟨(R Z1286 u90 90),(R (R Z4878 u72 72) u103 103),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2218,Z6030,Z2218,Z2218⟩,⟨Z3086,(R Z6755 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z731 15),(R Z4104 u76 76),Z7395,(R u15 Z731 15)⟩,⟨Z1496,(R (R Z5104 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6191 u82 82),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3212,Z6860,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,Z7026,(R u1 Z44 1)⟩,⟨Z1004,(R Z4482 u103 103),Z7702,Z1004⟩,⟨(R u36 Z1828 36),(R (R Z5430 u26 26) u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2695 u120 120),Z6494,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u102 Z283 102),Z3665,Z7151,(R u102 Z283 102)⟩,⟨Z1141,(R (R (R Z4770 u26 26) u72 72) u90 90),Z7845,Z1141⟩,⟨Z2141,Z5736,Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z6674,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z590,Z3868,(R Z7253 u82 82),Z590⟩,⟨Z1387,(R Z4935 u76 76),Z1387,Z1387⟩,⟨(R u36 Z2251 36),Z6067,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3108,Z6781,Z3108,Z3108⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4170,Z7568,(R (R u79 Z757 79) u111 111)⟩,⟨Z1528,(R Z5205 u120 120),Z1528,Z1528⟩,⟨(R u49 Z2512 49),(R Z6227 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3229,Z6890,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R Z7048 u82 82),(R u65 Z117 65)⟩,⟨Z1048,(R Z4628 u103 103),Z7733,Z1048⟩,⟨(R Z1923 u103 103),(R (R (R Z5513 u26 26) u90 90) u103 103),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2738 113),Z6538,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z367 24),Z3718,(R Z7178 u82 82),(R u24 Z367 24)⟩,⟨(R u24 Z1187 24),(R Z4798 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2163,(R Z5887 u82 82),Z2163,Z2163⟩,⟨Z2992,Z6706,Z2992,Z2992⟩⟩,⟨⟨Z671,(R Z3978 u72 72),(R Z7281 u82 82),Z671⟩,⟨Z1414,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1414,Z1414⟩,⟨Z2326,(R Z6103 u82 82),Z2326,Z2326⟩,⟨Z3124,Z6823,Z3124,Z3124⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4258 u26 26) u90 90),Z7629,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨(R u113 Z2535 113),Z6279,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),(R Z6913 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,Z6972,(R u1 Z9 1)⟩,⟨Z960,(R Z4360 u120 120),Z7657,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5338 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z6343,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z194,Z3589,Z7110,Z194⟩,⟨Z1084,(R Z4700 u120 120),Z7765,Z1084⟩,⟨(R u102 Z1975 102),(R (R (R Z5561 u26 26) u90 90) u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2799 102),Z6586,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z484 u26 26),Z3773,(R Z7218 u82 82),(R Z484 u26 26)⟩,⟨Z1247,(R Z4831 u72 72),Z1247,Z1247⟩,⟨Z2184,Z6006,Z2184,Z2184⟩,⟨(R u127 Z3049 127),Z6742,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z714,(R (R Z4040 u72 72) u120 120),Z7343,Z714⟩,⟨Z1471,(R Z5045 u76 76),Z1471,Z1471⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6158,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3188,Z6845,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,Z6993,(R u65 Z31 65)⟩,⟨Z979,Z4428,Z7683,Z979⟩,⟨(R u36 Z1771 36),Z5401,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2634 113),Z6455,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3642,Z7128,(R u65 Z238 65)⟩,⟨Z1122,(R (R (R Z4748 u72 72) u76 76) u120 120),Z7794,Z1122⟩,⟨Z2125,Z5601,Z2125,Z2125⟩,⟨Z2912,Z6623,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z3847,(R Z7239 u82 82),(R u79 Z555 79)⟩,⟨Z1355,(R (R Z4891 u72 72) u120 120),Z1355,Z1355⟩,⟨Z2225,Z6039,Z2225,Z2225⟩,⟨Z3092,(R Z6762 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4134 u26 26) u90 90),Z7426,(R u15 Z737 15)⟩,⟨Z1502,(R (R Z5114 u26 26) u90 90),Z1502,Z1502⟩,⟨Z2393,(R Z6199 u82 82),Z2393,Z2393⟩,⟨Z3216,Z6871,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7032,(R u65 Z65 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4490,Z7709,(R (R Z1017 u82 82) u88 88)⟩,⟨(R u36 Z1838 36),Z5457,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6503,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u102 Z293 102),Z3680,Z7162,(R u102 Z293 102)⟩,⟨Z1168,(R Z4782 u72 72),Z7851,Z1168⟩,⟨Z2145,(R Z5751 u120 120),Z2145,Z2145⟩,⟨Z2961,Z6683,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z622 15),Z3878,(R Z7259 u82 82),(R u15 Z622 15)⟩,⟨Z1392,(R Z4941 u76 76),Z1392,Z1392⟩,⟨Z2258,Z6079,Z2258,Z2258⟩,⟨Z3112,Z6790,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z761 15),Z4192,Z7577,(R u15 Z761 15)⟩,⟨Z1535,Z5211,Z1535,Z1535⟩,⟨(R u49 Z2519 49),Z6246,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3237 63),Z6898,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,(R Z7052 u82 82),(R u65 Z128 65)⟩,⟨Z1058,(R Z4644 u103 103),Z7738,Z1058⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5519 u26 26) u90 90),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2745 113),Z6550,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3730,(R Z7183 u82 82),(R u1 Z415 1)⟩,⟨(R u24 Z1191 24),(R Z4806 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2168,Z5955,Z2168,Z2168⟩,⟨Z3003,Z6713,Z3003,Z3003⟩⟩,⟨⟨Z690,(R Z3988 u72 72),(R Z7286 u82 82),Z690⟩,⟨Z1427,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1427,Z1427⟩,⟨Z2340,Z6118,Z2340,Z2340⟩,⟨(R u127 Z3151 127),Z6827,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z887,(R Z4282 u103 103),Z7633,Z887⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5295 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6287,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),Z6920,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,Z6977,(R u65 Z19 65)⟩,⟨Z965,(R (R (R Z4392 u26 26) u90 90) u103 103),Z7663,Z965⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5345,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6411,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,Z7115,(R u1 Z206 1)⟩,⟨(R u24 Z1088 24),(R Z4726 u120 120),Z7772,(R u24 Z1088 24)⟩,⟨Z2084,(R (R (R Z5569 u26 26) u90 90) u120 120),Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z6594,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3810,(R Z7226 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1259 u26 26),(R (R Z4851 u72 72) u103 103),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2188,Z6014,Z2188,Z2188⟩,⟨(R u127 Z3057 127),Z6746,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z718,(R (R (R Z4068 u26 26) u76 76) u90 90),Z7354,Z718⟩,⟨Z1480,(R (R Z5074 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2381,Z6166,Z2381,Z2381⟩,⟨Z3196,Z6850,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,Z6998,(R u1 Z36 1)⟩,⟨(R u24 Z983 24),Z4444,Z7688,(R u24 Z983 24)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5416 u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2647,Z6463,Z2647,Z2647⟩⟩,⟨⟨Z261,Z3649,Z7134,Z261⟩,⟨(R Z1126 u88 88),(R Z4753 u72 72),Z7833,(R Z1126 u88 88)⟩,⟨Z2133,Z5657,Z2133,Z2133⟩,⟨(R u49 Z2927 49),Z6658,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z579,Z3858,(R Z7244 u82 82),Z579⟩,⟨Z1369,(R Z4910 u76 76),Z1369,Z1369⟩,⟨(R Z2238 u111 111),Z6051,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3096,Z6769,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z744 79),Z4144,Z7444,(R u79 Z744 79)⟩,⟨Z1509,Z5141,Z1509,Z1509⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6211 u82 82),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3221,Z6876,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3495,(R Z7037 u82 82),(R Z87 u82 82)⟩,⟨(R Z1021 u88 88),Z4508,Z7724,(R Z1021 u88 88)⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6519,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3688,Z7166,(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R Z4786 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2149,(R Z5823 u103 103),Z2149,Z2149⟩,⟨Z2977,Z6691,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z647 79),Z3882,(R Z7263 u82 82),(R u79 Z647 79)⟩,⟨Z1400,(R Z4947 u76 76),Z1400,Z1400⟩,⟨Z2271,Z6087,Z2271,Z2271⟩,⟨Z3116,Z6808,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z787 79),(R Z4222 u103 103),Z7593,(R u79 Z787 79)⟩,⟨Z1542,(R (R Z5224 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2527 113),Z6258,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),(R Z6902 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z7066,Z141⟩,⟨Z1071,Z4656,Z7744,Z1071⟩,⟨(R u102 Z1959 102),(R (R Z5526 u26 26) u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2768,Z6558,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R Z7187 u82 82),(R u65 Z440 65)⟩,⟨(R u24 Z1195 24),(R Z4812 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2172,(R Z5963 u82 82),Z2172,Z2172⟩,⟨(R Z3013 u90 90),Z6721,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z695,(R Z4000 u72 72),(R Z7290 u82 82),Z695⟩,⟨(R Z1442 u90 90),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2345 u111 111),Z6130,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3162 127),Z6831,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z922,Z4294,Z7642,Z922⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5313 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6306,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z6929,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,Z6981,(R u65 Z23 65)⟩,⟨Z970,(R (R (R Z4409 u26 26) u90 90) u120 120),Z7674,Z970⟩,⟨Z1712,(R Z5360 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2609 49),Z6434,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3618,Z7119,(R u1 Z213 1)⟩,⟨(R u24 Z1092 24),(R (R Z4734 u72 72) u76 76),Z7784,(R u24 Z1092 24)⟩,⟨Z2108,(R (R Z5576 u26 26) u90 90),Z2108,Z2108⟩,⟨(R u127 Z2850 127),Z6607,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3816,(R Z7230 u82 82),(R Z510 u90 90)⟩,⟨Z1280,(R Z4857 u72 72),Z1280,Z1280⟩,⟨Z2211,Z6022,Z2211,Z2211⟩,⟨Z3068,(R Z6751 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z722,(R (R Z4092 u76 76) u103 103),Z7365,Z722⟩,⟨Z1492,Z5091,Z1492,Z1492⟩,⟨(R u112 (R u102 Z2385 102) 112),(R Z6182 u82 82),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3201,Z6854,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,Z7006,(R u1 Z40 1)⟩,⟨(R u24 Z987 24),(R Z4460 u120 120),Z7695,(R u24 Z987 24)⟩,⟨(R u36 Z1821 36),(R (R (R Z5423 u26 26) u90 90) u103 103),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2669,Z6479,Z2669,Z2669⟩⟩,⟨⟨(R Z272 u38 38),Z3656,Z7141,(R Z272 u38 38)⟩,⟨(R u24 Z1130 24),(R Z4761 u72 72),Z7840,(R u24 Z1130 24)⟩,⟨Z2137,(R Z5726 u103 103),Z2137,Z2137⟩,⟨(R u113 Z2943 113),Z6666,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z586,Z3862,(R Z7248 u82 82),Z586⟩,⟨Z1376,(R Z4924 u76 76),Z1376,Z1376⟩,⟨(R u36 Z2244 36),Z6059,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3101,Z6775,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z749 79),Z4162,Z7459,(R u79 Z749 79)⟩,⟨Z1516,(R (R Z5194 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6219 u82 82),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3225,Z6881,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R Z7042 u82 82),(R u1 Z100 1)⟩,⟨Z1037,Z4550,Z7728,Z1037⟩,⟨(R Z1894 u38 38),(R Z5506 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),Z6530,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3703,Z7172,(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1183 24),(R Z4792 u72 72),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2153,(R Z5844 u120 120),Z2153,Z2153⟩,⟨(R Z2988 u26 26),Z6699,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z658 79),Z3886,(R Z7270 u82 82),(R u79 Z658 79)⟩,⟨Z1404,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1404,Z1404⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨Z3120,Z6818,Z3120,Z3120⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4236,Z7604,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1549 u90 90),(R (R Z5234 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2531 113),Z6271,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),(R Z6908 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3553,Z7081,(R u36 Z161 36)⟩,⟨Z1076,Z4674,Z7756,Z1076⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R Z5534 u26 26) u90 90) u103 103),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2778 u38 38),Z6566,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z449 65),Z3746,(R Z7193 u82 82),(R u65 Z449 65)⟩,⟨(R u24 Z1199 24),(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2176,Z5982,Z2176,Z2176⟩,⟨(R Z3017 u90 90),Z6729,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z705,(R Z4008 u72 72),Z7297,Z705⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z4989 u76 76),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2355,Z6138,Z2355,Z2355⟩,⟨(R u127 Z3166 127),Z6836,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z939,Z4310,Z7647,Z939⟩,⟨Z1644,Z5325,Z1644,Z1644⟩,⟨(R u49 Z2548 49),Z6315,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),Z6936,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3320,Z6961,(R u1 Z6 1)⟩,⟨Z950,Z4327,Z7654,Z950⟩,⟨(R Z1656 u88 88),(R (R Z5333 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2569 113),Z6335,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3572,Z7107,(R (R Z191 u76 76) u100 100)⟩,⟨Z1081,Z4690,Z7762,Z1081⟩,⟨(R u102 Z1968 102),(R (R Z5540 u26 26) u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2796 102),Z6579,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z472,Z3765,(R Z7200 u82 82),Z472⟩,⟨(R u24 Z1204 24),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2181,Z5995,Z2181,Z2181⟩,⟨(R u63 Z3036 63),Z6737,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z710,(R Z4028 u72 72),Z7339,Z710⟩,⟨Z1468,(R Z5036 u76 76),Z1468,Z1468⟩,⟨(R (R Z2372 u38 38) u48 48),Z6151,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3185,Z6842,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3397,Z6989,(R u65 Z28 65)⟩,⟨(R u24 Z975 24),(R (R Z4419 u26 26) u90 90),Z7680,(R u24 Z975 24)⟩,⟨(R Z1762 u100 100),Z5397,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2624 113),Z6447,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,Z7125,(R u65 Z232 65)⟩,⟨Z1110,(R (R Z4740 u72 72) u76 76),Z7791,Z1110⟩,⟨Z2115,(R (R (R Z5585 u26 26) u90 90) u120 120),Z2115,Z2115⟩,⟨(R u24 Z2872 24),Z6618,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z531 15),Z3830,(R Z7236 u82 82),(R u15 Z531 15)⟩,⟨Z1287,(R Z4884 u72 72),Z1287,Z1287⟩,⟨Z2219,Z6031,Z2219,Z2219⟩,⟨Z3087,(R Z6759 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4112 u76 76) u120 120),Z7397,(R u15 Z732 15)⟩,⟨Z1497,(R (R Z5108 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u112 Z2390 112),(R Z6194 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3213,Z6861,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7028,(R u1 Z45 1)⟩,⟨Z1005,(R Z4484 u103 103),Z7703,Z1005⟩,⟨(R u36 Z1832 36),Z5432,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6495,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z290,Z3666,Z7158,Z290⟩,⟨Z1142,(R Z4773 u72 72),Z7847,Z1142⟩,⟨Z2142,(R Z5740 u120 120),Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z6675,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z591,Z3873,(R Z7254 u82 82),Z591⟩,⟨Z1388,(R Z4937 u76 76),Z1388,Z1388⟩,⟨Z2252,Z6070,Z2252,Z2252⟩,⟨Z3109,Z6783,Z3109,Z3109⟩⟩,⟨⟨Z758,Z4184,Z7572,Z758⟩,⟨Z1529,Z5206,Z1529,Z1529⟩,⟨(R u49 Z2514 49),(R Z6230 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),Z6891,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R Z7049 u82 82),(R u65 Z118 65)⟩,⟨Z1051,(R Z4630 u103 103),Z7735,Z1051⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5514 u26 26) u90 90),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3719,(R Z7179 u82 82),(R Z375 u40 40)⟩,⟨(R u24 Z1188 24),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2164,Z5915,Z2164,Z2164⟩,⟨Z2994,Z6707,Z2994,Z2994⟩⟩,⟨⟨Z683,(R Z3980 u72 72),(R Z7282 u82 82),Z683⟩,⟨(R Z1416 u26 26),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2328,Z6106,Z2328,Z2328⟩,⟨(R u63 Z3127 63),Z6824,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4260 u26 26) u90 90),Z7630,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5265 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6282,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6914 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,Z6973,(R u1 Z12 1)⟩,⟨Z961,(R (R Z4372 u26 26) u90 90),Z7658,Z961⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5339 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6346,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,Z7112,(R u1 Z195 1)⟩,⟨Z1085,Z4704,Z7766,Z1085⟩,⟨(R Z2001 u40 40),(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2801 u120 120),Z6587,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z485 u26 26),Z3774,(R Z7223 u82 82),(R Z485 u26 26)⟩,⟨Z1248,(R Z4832 u72 72),Z1248,Z1248⟩,⟨Z2185,Z6007,Z2185,Z2185⟩,⟨(R u127 Z3050 127),Z6743,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z715,(R Z4044 u72 72),Z7344,Z715⟩,⟨Z1473,Z5057,Z1473,Z1473⟩,⟨(R u112 Z2377 112),Z6159,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3191,Z6846,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,Z6995,(R u65 Z32 65)⟩,⟨Z980,(R Z4438 u103 103),Z7684,Z980⟩,⟨(R u36 Z1772 36),Z5402,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2635 113),Z6458,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3644,Z7131,(R u65 Z239 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4749 u72 72) u76 76),Z7795,(R (R Z1123 u82 82) u88 88)⟩,⟨Z2128,(R Z5605 u120 120),Z2128,Z2128⟩,⟨(R u49 Z2917 49),Z6626,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3848,(R Z7240 u82 82),(R u79 Z556 79)⟩,⟨Z1356,(R Z4892 u72 72),Z1356,Z1356⟩,⟨Z2230,Z6042,Z2230,Z2230⟩,⟨Z3093,(R Z6763 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4136 u26 26) u90 90),Z7429,(R u15 Z741 15)⟩,⟨Z1503,Z5116,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3218,Z6873,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7033,(R u65 Z66 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4494,Z7718,(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u36 Z1840 36) u40 40),Z5458,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨Z2700,Z6510,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u72 72),Z3683,Z7163,(R Z294 u72 72)⟩,⟨Z1171,(R Z4783 u72 72),Z1171,Z1171⟩,⟨Z2146,(R Z5817 u103 103),Z2146,Z2146⟩,⟨Z2965,Z6686,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z634 15),Z3879,(R Z7260 u82 82),(R u15 Z634 15)⟩,⟨Z1393,(R (R Z4944 u76 76) u103 103),Z1393,Z1393⟩,⟨(R u36 Z2262 36),Z6082,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3113,Z6791,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4200 u26 26) u90 90),Z7585,(R u15 Z763 15)⟩,⟨Z1536,(R Z5219 u120 120),Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6250,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3241 63),Z6899,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,Z7056,(R u65 Z129 65)⟩,⟨Z1063,(R Z4648 u103 103),Z7739,Z1063⟩,⟨(R u102 Z1955 102),(R (R Z5520 u26 26) u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2750,Z6551,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z426 1),Z3735,(R Z7184 u82 82),(R u1 Z426 1)⟩,⟨(R u24 Z1192 24),(R Z4807 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2169,Z5958,Z2169,Z2169⟩,⟨Z3005,(R Z6714 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z691,(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7287 u82 82),Z691⟩,⟨Z1429,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1429,Z1429⟩,⟨(R Z2342 u111 111),Z6122,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3152 127),Z6828,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4286,Z7638,(R Z888 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5304 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z6290,Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z6921,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z6978,(R u65 Z20 65)⟩,⟨Z966,(R (R Z4396 u26 26) u90 90),Z7665,Z966⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5346,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6415,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3615,Z7116,(R u1 Z207 1)⟩,⟨(R u24 Z1089 24),(R Z4728 u120 120),Z7773,(R u24 Z1089 24)⟩,⟨Z2104,(R (R Z5570 u26 26) u90 90),Z2104,Z2104⟩,⟨(R u63 Z2815 63),Z6595,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z507 u76 76),Z3811,(R Z7227 u82 82),(R Z507 u76 76)⟩,⟨(R Z1260 u26 26),(R Z4852 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2189,Z6015,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6747,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z719,(R Z4072 u76 76),Z7357,Z719⟩,⟨Z1481,(R Z5085 u120 120),Z1481,Z1481⟩,⟨(R u102 Z2382 102),(R Z6170 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3197,Z6851,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3436,Z6999,(R u1 Z37 1)⟩,⟨Z984,Z4450,Z7692,Z984⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5418 u26 26) u90 90),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u36 Z2664 36),Z6470,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z268,Z3651,Z7136,Z268⟩,⟨(R Z1127 u82 82),(R (R (R Z4754 u26 26) u72 72) u90 90),Z7836,(R Z1127 u82 82)⟩,⟨Z2134,(R Z5660 u120 120),Z2134,Z2134⟩,⟨(R u49 Z2930 49),Z6659,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z580,Z3859,(R Z7245 u82 82),Z580⟩,⟨Z1370,(R Z4921 u76 76),Z1370,Z1370⟩,⟨(R Z2240 u111 111),Z6054,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3097,Z6770,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z745 79),Z4146,Z7450,(R u79 Z745 79)⟩,⟨Z1510,(R Z5145 u120 120),Z1510,Z1510⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6214 u82 82),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3222,Z6878,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7038 u82 82),Z88⟩,⟨(R (R Z1022 u82 82) u88 88),Z4510,Z7725,(R (R Z1022 u82 82) u88 88)⟩,⟨Z1885,Z5489,Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6522,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3697,Z7167,(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R Z4787 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2150,(R (R Z5825 u103 103) u120 120),Z2150,Z2150⟩,⟨Z2979,Z6694,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z648 79),Z3883,(R Z7264 u82 82),(R u79 Z648 79)⟩,⟨Z1401,(R (R Z4949 u76 76) u120 120),Z1401,Z1401⟩,⟨(R u112 Z2274 112),Z6090,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3117,Z6809,Z3117,Z3117⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4224 u103 103),Z7594,(R u112 (R u79 Z788 79) 112)⟩,⟨Z1546,(R (R Z5228 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u113 Z2528 113),Z6259,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),(R Z6905 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z158,Z3547,Z7067,Z158⟩,⟨Z1072,(R Z4662 u120 120),Z7745,Z1072⟩,⟨(R u102 Z1960 102),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2775,Z6559,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),Z3742,(R Z7190 u82 82),(R u65 Z441 65)⟩,⟨(R u24 Z1196 24),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2173,Z5966,Z2173,Z2173⟩,⟨(R Z3014 u90 90),Z6722,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z702,(R Z4002 u72 72),(R Z7291 u82 82),Z702⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z4978 u26 26) u76 76) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2347 u111 111),Z6131,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3163 127),Z6833,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z934,Z4296,Z7643,Z934⟩,⟨Z1606,Z5314,Z1606,Z1606⟩,⟨(R u49 Z2545 49),Z6310,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6930,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,Z6982,(R u65 Z24 65)⟩,⟨(R u24 Z971 24),(R (R (R Z4410 u26 26) u90 90) u120 120),Z7676,(R u24 Z971 24)⟩,⟨(R Z1737 u38 38),Z5366,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2610 49),Z6438,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,Z7120,(R u65 Z221 65)⟩,⟨Z1093,(R (R Z4735 u72 72) u76 76),Z7787,Z1093⟩,⟨Z2109,(R (R (R Z5578 u26 26) u90 90) u120 120),Z2109,Z2109⟩,⟨(R (R Z2855 u103 103) u120 120),Z6610,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3817,(R Z7232 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1282 u90 90),(R Z4858 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,Z6023,Z2212,Z2212⟩,⟨Z3071,(R Z6752 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z723,(R Z4096 u76 76),Z7373,Z723⟩,⟨Z1493,(R Z5099 u120 120),Z1493,Z1493⟩,⟨(R u112 Z2386 112),(R Z6186 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3208,Z6855,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,Z7007,(R u1 Z41 1)⟩,⟨(R u24 Z988 24),Z4464,Z7696,(R u24 Z988 24)⟩,⟨(R u36 Z1822 36),(R (R Z5424 u26 26) u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2682,Z6483,Z2682,Z2682⟩⟩,⟨⟨(R Z273 u38 38),Z3658,Z7142,(R Z273 u38 38)⟩,⟨(R u24 Z1133 24),(R (R Z4765 u72 72) u120 120),Z7841,(R u24 Z1133 24)⟩,⟨Z2138,(R Z5727 u103 103),Z2138,Z2138⟩,⟨(R u113 Z2946 113),Z6667,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z587,Z3863,(R Z7249 u82 82),Z587⟩,⟨Z1381,(R Z4926 u76 76),Z1381,Z1381⟩,⟨Z2245,Z6062,Z2245,Z2245⟩,⟨Z3105,Z6776,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z751 79),Z4164,Z7466,(R u79 Z751 79)⟩,⟨Z1520,Z5196,Z1520,Z1520⟩,⟨(R u49 Z2509 49),(R Z6222 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3226,Z6882,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,(R Z7043 u82 82),(R u1 Z104 1)⟩,⟨Z1044,(R Z4622 u103 103),Z7729,Z1044⟩,⟨(R Z1896 u38 38),(R Z5507 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),Z6531,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3704,(R Z7173 u82 82),(R u24 Z356 24)⟩,⟨(R u24 Z1184 24),(R Z4794 u72 72),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2154,(R Z5850 u120 120),Z2154,Z2154⟩,⟨(R Z2989 u26 26),Z6702,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z659 79),(R Z3898 u76 76),(R Z7271 u82 82),(R u79 Z659 79)⟩,⟨Z1411,(R Z4953 u76 76),Z1411,Z1411⟩,⟨Z2300,Z6098,Z2300,Z2300⟩,⟨Z3121,Z6819,Z3121,Z3121⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4244 u120 120),Z7611,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1550,Z5236,Z1550,Z1550⟩,⟨(R u113 Z2532 113),Z6274,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R Z6909 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z162,Z3555,Z7096,Z162⟩,⟨(R u24 Z1077 24),Z4676,Z7758,(R u24 Z1077 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5535 u26 26) u90 90),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2779 u38 38),Z6567,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3747,(R Z7194 u82 82),(R u65 Z450 65)⟩,⟨(R u24 Z1200 24),(R (R (R Z4819 u26 26) u72 72) u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2177,Z5983,Z2177,Z2177⟩,⟨Z3018,Z6730,Z3018,Z3018⟩⟩,⟨⟨Z706,(R (R Z4018 u72 72) u103 103),Z7331,Z706⟩,⟨Z1447,(R Z4991 u76 76),Z1447,Z1447⟩,⟨Z2358,Z6139,Z2358,Z2358⟩,⟨Z3175,Z6837,Z3175,Z3175⟩⟩,⟨⟨Z940,Z4312,Z7648,Z940⟩,⟨Z1645,(R (R Z5327 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u49 Z2549 49),Z6318,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6937,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,Z6970,(R u1 Z7 1)⟩,⟨Z951,(R Z4340 u103 103),Z7655,Z951⟩,⟨(R Z1657 u88 88),(R (R Z5334 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2570 113),Z6338,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3578,Z7108,(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1082,Z4692,Z7763,Z1082⟩,⟨(R u102 Z1969 102),(R (R Z5541 u26 26) u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2797,Z6582,Z2797,Z2797⟩⟩,⟨⟨(R Z482 u26 26),Z3769,(R Z7201 u82 82),(R Z482 u26 26)⟩,⟨(R u24 Z1205 24),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2182,Z5998,Z2182,Z2182⟩,⟨(R u63 Z3037 63),Z6738,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z711,(R Z4032 u72 72),Z7340,Z711⟩,⟨Z1469,(R Z5040 u76 76),Z1469,Z1469⟩,⟨(R (R Z2374 u38 38) u48 48),Z6154,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3186,Z6843,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,Z6990,(R u65 Z29 65)⟩,⟨(R u24 Z976 24),(R (R Z4420 u26 26) u90 90),Z7681,(R u24 Z976 24)⟩,⟨Z1765,Z5398,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6450,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,Z7126,(R u65 Z233 65)⟩,⟨Z1111,(R (R Z4744 u72 72) u76 76),Z7792,Z1111⟩,⟨Z2121,(R (R Z5586 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u24 Z2874 24),Z6619,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z550 79),Z3831,(R Z7237 u82 82),(R u79 Z550 79)⟩,⟨Z1341,(R (R Z4886 u72 72) u120 120),Z1341,Z1341⟩,⟨Z2223,(R Z6034 u82 82),Z2223,Z2223⟩,⟨Z3089,(R Z6760 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z733 15),(R Z4116 u76 76),Z7422,(R u15 Z733 15)⟩,⟨Z1499,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1499,Z1499⟩,⟨(R u102 Z2391 102),(R Z6195 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3214,Z6869,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,Z7029,(R u65 Z62 65)⟩,⟨Z1006,Z4486,Z7704,Z1006⟩,⟨(R u36 Z1833 36),(R Z5440 u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2697 u100 100),Z6499,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u102 Z291 102),Z3668,Z7159,(R u102 Z291 102)⟩,⟨Z1155,(R Z4777 u72 72),Z7848,Z1155⟩,⟨Z2143,Z5741,Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z6679,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z618,Z3874,(R Z7255 u82 82),Z618⟩,⟨Z1389,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1389,Z1389⟩,⟨(R u36 Z2256 36),Z6071,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3110,Z6784,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z759 15),Z4186,Z7573,(R u15 Z759 15)⟩,⟨Z1530,Z5207,Z1530,Z1530⟩,⟨(R u49 Z2515 49),(R Z6231 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),Z6895,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R Z7050 u82 82),(R u65 Z126 65)⟩,⟨Z1052,(R Z4632 u103 103),Z7736,Z1052⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5515 u26 26) u90 90),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2743 113),Z6546,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z406,Z3722,(R Z7180 u82 82),Z406⟩,⟨(R u24 Z1189 24),(R Z4800 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2165,Z5935,Z2165,Z2165⟩,⟨Z2997,Z6710,Z2997,Z2997⟩⟩,⟨⟨Z688,(R Z3984 u72 72),(R Z7284 u82 82),Z688⟩,⟨(R Z1418 u26 26),(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2338,Z6107,Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z6825,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z885 u26 26),Z4262,Z7631,(R Z885 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5266,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6283,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R Z6915 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z6974,(R u1 Z15 1)⟩,⟨Z962,(R (R Z4376 u26 26) u90 90),Z7659,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5341,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),Z6347,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z200 1),Z3602,Z7113,(R u1 Z200 1)⟩,⟨Z1086,Z4708,Z7767,Z1086⟩,⟨(R Z2002 u40 40),(R (R (R Z5564 u26 26) u90 90) u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,Z6590,Z2806,Z2806⟩⟩,⟨⟨Z492,Z3794,(R Z7224 u82 82),Z492⟩,⟨(R Z1256 u26 26),(R (R Z4835 u72 72) u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2186,Z6010,Z2186,Z2186⟩,⟨(R u127 Z3051 127),Z6744,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z716,(R Z4048 u72 72),Z7351,Z716⟩,⟨Z1478,(R (R Z5059 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u112 Z2378 112),Z6162,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3194,Z6847,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z6996,(R u65 Z34 65)⟩,⟨(R u24 Z981 24),(R Z4440 u103 103),Z7686,(R u24 Z981 24)⟩,⟨Z1791,Z5406,Z1791,Z1791⟩,⟨(R u113 Z2636 113),Z6459,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z244,Z3645,Z7132,Z244⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4751 u72 72),Z7812,(R (R Z1124 u82 82) u88 88)⟩,⟨Z2130,Z5606,Z2130,Z2130⟩,⟨(R u49 Z2920 49),Z6627,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3849,(R Z7242 u82 82),(R u79 Z557 79)⟩,⟨Z1364,(R (R Z4901 u72 72) u120 120),Z1364,Z1364⟩,⟨(R Z2236 u111 111),Z6043,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3094,Z6767,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z742 79),Z4138,Z7432,(R u79 Z742 79)⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3219,Z6874,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,Z7034,(R u65 Z68 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4502 u120 120),Z7720,(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5461 u120 120),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u49 Z2701 49),Z6514,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z300,Z3684,Z7164,Z300⟩,⟨Z1174,(R Z4784 u72 72),Z1174,Z1174⟩,⟨Z2147,(R Z5818 u103 103),Z2147,Z2147⟩,⟨Z2968,Z6687,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z645 79),Z3880,(R Z7261 u82 82),(R u79 Z645 79)⟩,⟨Z1394,(R Z4945 u76 76),Z1394,Z1394⟩,⟨(R Z2265 u48 48),Z6083,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3114,Z6806,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z764 15),Z4202,Z7587,(R u15 Z764 15)⟩,⟨Z1540,(R (R Z5222 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u113 Z2525 113),Z6254,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z6900,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,Z7057,(R u65 Z130 65)⟩,⟨Z1064,Z4650,Z7740,Z1064⟩,⟨(R u102 Z1956 102),(R (R Z5521 u26 26) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2753,Z6554,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z3737,(R Z7185 u82 82),(R u65 Z434 65)⟩,⟨(R u24 Z1193 24),(R (R Z4810 u72 72) u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2170,Z5959,Z2170,Z2170⟩,⟨Z3008,Z6719,Z3008,Z3008⟩⟩,⟨⟨Z692,(R (R (R Z3996 u26 26) u72 72) u90 90),(R Z7288 u82 82),Z692⟩,⟨Z1438,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1438,Z1438⟩,⟨(R Z2343 u111 111),Z6126,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3153 127),Z6829,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z889 u26 26),Z4288,Z7639,(R Z889 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5310 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6291,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z6922,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z6979,(R u65 Z21 65)⟩,⟨Z967,(R (R Z4398 u26 26) u90 90),Z7666,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5350,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),Z6426,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3616,Z7117,(R u1 Z211 1)⟩,⟨(R u24 Z1090 24),Z4732,Z7782,(R u24 Z1090 24)⟩,⟨Z2105,(R (R Z5571 u26 26) u90 90),Z2105,Z2105⟩,⟨(R u63 Z2826 63),Z6598,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3813,(R Z7228 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1273,(R Z4853 u72 72),Z1273,Z1273⟩,⟨Z2191,Z6018,Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R Z6748 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z720,(R Z4076 u76 76),Z7358,Z720⟩,⟨Z1482,Z5087,Z1482,Z1482⟩,⟨(R u102 Z2383 102),(R Z6171 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3199,Z6852,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,Z7000,(R u1 Z38 1)⟩,⟨Z985,Z4452,Z7693,Z985⟩,⟨(R Z1817 u103 103),(R (R Z5419 u26 26) u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u36 Z2666 36),Z6474,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z270 u38 38),Z3652,Z7139,(R Z270 u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4756 u72 72),Z7837,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2135,Z5688,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6662,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z581,Z3860,(R Z7246 u82 82),Z581⟩,⟨Z1371,(R Z4922 u76 76),Z1371,Z1371⟩,⟨(R Z2241 u111 111),Z6055,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3099,Z6771,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z747 79),(R Z4158 u103 103),Z7451,(R u79 Z747 79)⟩,⟨Z1514,(R Z5175 u120 120),Z1514,Z1514⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z6215 u82 82),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3223,Z6879,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z7040 u82 82),(R u1 Z91 1)⟩,⟨Z1023,Z4512,Z7726,Z1023⟩,⟨(R Z1892 u38 38),(R Z5491 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2717 49),Z6526,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3699,Z7169,(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R Z4788 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2151,(R (R Z5829 u103 103) u120 120),Z2151,Z2151⟩,⟨Z2986,Z6695,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z656 79),Z3884,(R Z7268 u82 82),(R u79 Z656 79)⟩,⟨Z1402,(R Z4950 u76 76),Z1402,Z1402⟩,⟨(R u112 Z2280 112),Z6091,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3118,Z6813,Z3118,Z3118⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4228,Z7596,(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1547 u90 90),(R (R (R Z5232 u26 26) u90 90) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2529 113),Z6263,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),(R Z6906 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3550,Z7070,(R u36 Z159 36)⟩,⟨Z1074,(R Z4664 u120 120),Z7754,Z1074⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5530 u26 26) u90 90),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2776 u38 38),Z6562,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3743,(R Z7191 u82 82),(R u65 Z446 65)⟩,⟨(R u24 Z1197 24),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2174,Z5967,Z2174,Z2174⟩,⟨(R Z3015 u90 90),Z6726,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z703,(R Z4004 u72 72),(R Z7292 u82 82),Z703⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4980 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2348,Z6134,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6834,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z935,(R Z4301 u120 120),Z7644,Z935⟩,⟨(R u24 Z1617 24),Z5316,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2546 49),Z6311,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),Z6934,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,Z6983,(R u65 Z25 65)⟩,⟨Z972,(R (R (R Z4411 u26 26) u90 90) u120 120),Z7677,Z972⟩,⟨(R u102 Z1755 102),(R Z5370 u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2621 113),Z6439,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3620,Z7122,(R u65 Z225 65)⟩,⟨Z1094,(R (R Z4736 u72 72) u76 76),Z7788,Z1094⟩,⟨Z2110,(R (R Z5579 u26 26) u90 90),Z2110,Z2110⟩,⟨Z2860,Z6611,Z2860,Z2860⟩⟩,⟨⟨Z512,Z3823,(R Z7233 u82 82),Z512⟩,⟨(R Z1283 u90 90),(R (R Z4876 u72 72) u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2214,Z6026,Z2214,Z2214⟩,⟨Z3080,(R Z6753 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z727 15),(R Z4098 u76 76),Z7386,(R u15 Z727 15)⟩,⟨Z1494,(R (R Z5102 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u112 Z2387 112),(R Z6189 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3209,Z6858,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,Z7013,(R u1 Z42 1)⟩,⟨(R u24 Z989 24),Z4468,Z7700,(R u24 Z989 24)⟩,⟨(R u36 Z1826 36),(R (R Z5425 u26 26) u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2688,Z6486,Z2688,Z2688⟩⟩,⟨⟨Z281,Z3661,Z7143,Z281⟩,⟨(R u24 Z1135 24),(R Z4768 u72 72),Z7843,(R u24 Z1135 24)⟩,⟨Z2139,Z5733,Z2139,Z2139⟩,⟨(R u113 Z2947 113),Z6670,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z588,Z3864,(R Z7251 u82 82),Z588⟩,⟨Z1382,(R Z4930 u76 76),Z1382,Z1382⟩,⟨Z2246,Z6063,Z2246,Z2246⟩,⟨Z3106,Z6777,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z752 79),Z4166,Z7481,(R u79 Z752 79)⟩,⟨(R Z1522 u26 26),Z5197,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2510 49),(R Z6223 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3227,(R Z6884 u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R Z7045 u82 82),(R u65 Z115 65)⟩,⟨Z1045,(R Z4624 u103 103),Z7730,Z1045⟩,⟨Z1897,(R (R Z5509 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6534,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3706,(R Z7176 u82 82),(R u24 Z359 24)⟩,⟨(R u24 Z1185 24),(R (R Z4796 u72 72) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2155,(R Z5860 u120 120),Z2155,Z2155⟩,⟨(R Z2990 u26 26),Z6703,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z660 79),Z3951,(R Z7279 u82 82),(R u79 Z660 79)⟩,⟨Z1412,(R Z4955 u76 76),Z1412,Z1412⟩,⟨Z2318,Z6099,Z2318,Z2318⟩,⟨Z3122,Z6820,Z3122,Z3122⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4248,Z7622,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1551 u90 90),Z5241,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2533 113),Z6275,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z6911 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3557,Z7097,(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1078 24),(R Z4682 u120 120),Z7759,(R u24 Z1078 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5536 u26 26) u90 90),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2787 102),Z6570,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3749,(R Z7197 u82 82),(R u65 Z452 65)⟩,⟨(R u24 Z1201 24),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2178,Z5990,Z2178,Z2178⟩,⟨(R u63 Z3019 63),(R Z6731 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z707,(R (R Z4020 u72 72) u103 103),Z7335,Z707⟩,⟨Z1452,(R Z5006 u76 76),Z1452,Z1452⟩,⟨Z2367,Z6146,Z2367,Z2367⟩,⟨Z3177,Z6838,Z3177,Z3177⟩⟩,⟨⟨Z941,(R (R Z4314 u26 26) u90 90),Z7649,Z941⟩,⟨(R Z1653 u88 88),(R (R Z5328 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2550 49),Z6326,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,Z6941,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39130 ok39130)
