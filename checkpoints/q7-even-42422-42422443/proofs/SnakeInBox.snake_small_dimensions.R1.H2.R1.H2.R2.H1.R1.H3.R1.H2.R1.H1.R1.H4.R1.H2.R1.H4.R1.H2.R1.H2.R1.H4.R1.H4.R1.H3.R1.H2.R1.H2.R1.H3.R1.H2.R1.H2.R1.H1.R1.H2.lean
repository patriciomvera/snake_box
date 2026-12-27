import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s28022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 9002893904764476096550) (lf 57349)) (node (lf 2214830097) (lf 1080983770423492698) (lf 2214830097) (lf 2214830097)) (node (lf 869299194305118368) (lf 1080958476891324460) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1080994218402152620) (lf 122607895183416) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731907717) (lf 89619862028304) (lf 15570108496) (lf 9731907717)) (node (lf 32438747504683) (lf 819734305340571664) (lf 32438747504683) (lf 32438747504683)) (node (lf 120959836651660) (lf 927847081992372288) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121147507) (lf 7231871349203642138632) (lf 8121147507) (lf 8121147507))) (node (node (lf 44531361882121) (lf 783720904101576748) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 819740899725983772) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 122606687084582) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 9003001976861882023948) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 100066497888310) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 864783495753891880) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676933) (lf 122609640030244) (lf 15906676933) (lf 15906676933)) (node (lf 3506479) (lf 990885382684229668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3482023) (lf 8707709972986590625834) (lf 1335443)) (node (lf 417827) (lf 6346382602065745772560) (lf 417827) (lf 417827)) (node (lf 1459212463387459588) (lf 864786794020339758) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8855513644349823500462) (lf 1099000917779185732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 878294296783290396) (lf 9002902918560800620594) (lf 11476787339)) (node (lf 1417261) (lf 927820693847523344) (lf 1417261) (lf 1417261)) (node (lf 1071978770998018190) (lf 981890280205271104) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710125199416) (lf 6789203534629336137736) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570207763) (lf 94568939438124) (lf 5570207763) (lf 5570207763)) (node (lf 3825508373) (lf 927827293198991388) (lf 3825508373) (lf 3825508373)) (node (lf 68725718556701) (lf 1099000913752653832) (lf 68725718556701) (lf 68725718556701)) (node (lf 3318163) (lf 93468420816916) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 102265521111098) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 1080956277062631464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781927) (lf 14966669354) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 882803388063301668) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 111063023042616) (lf 13221568645)) (node (lf 100616656707719) (lf 7600815242275805528080) (lf 100616656707719) (lf 100616656707719)) (node (lf 1908935) (lf 95665834098734) (lf 1908935) (lf 1908935)) (node (lf 140753663525096) (lf 120959097602128) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731940491) (lf 981891931620196380) (lf 9002893916859104002108) (lf 9731940491)) (node (lf 130304812884109) (lf 79173159485456) (lf 130304812884109) (lf 130304812884109)) (node (lf 133055538421954) (lf 113258019946574) (lf 133055538421954) (lf 133055538421954)) (node (lf 68727329366109) (lf 846753699786424332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182981046450943836164) (lf 837765199141748782) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 6715389554328785485864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942183) (lf 860280997248581652) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 801722102901522452) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 105564055994432) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221912093) (lf 819749698234925100) (lf 35738221912093) (lf 35738221912093)) (node (lf 16175145129) (lf 13289119814) (lf 16175145129) (lf 16175145129)) (node (lf 3244363) (lf 1098986069003108388) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 10939760707) (lf 111063828348996) (lf 13355786375)) (node (lf 57728185999397) (lf 774698307187736592) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 1080963974449463350) (lf 15772278987) (lf 15772278987)) (node (lf 66528306159701) (lf 7231790284410349322248) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154255887) (lf 878304193193394216) (lf 9002956972751445442630) (lf 3154255887)) (node (lf 131403384938639) (lf 6715389547731715719196) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509764628) (lf 131949717749844) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 115457138689183988937637950) (lf 107761535320076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237141) (lf 95665833492515) (lf 1237141) (lf 1237141)) (node (lf 3825655849) (lf 783718702461075496) (lf 3825655849) (lf 3825655849)) (node (lf 1597603) (lf 122606686879780) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 9002956945263654748180) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 13086933076) (lf 1319067) (lf 1319067)) (node (lf 532543) (lf 8855364991469339918380) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 860288695843356722) (lf 1941613) (lf 1941613)) (node (lf 3408215) (lf 108862791794726) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 107763548586026) (lf 1106053)) (node (lf 6509830161) (lf 131952334995552) (lf 6509830161) (lf 6509830161)) (node (lf 1153027620231119008) (lf 8855256906177794457646) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211023) (lf 1098983324787834936) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187977) (lf 981891930814890000) (lf 134154512400466) (lf 1187977)) (node (lf 90068884478223274941366282) (lf 837748701971038224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129757137633420) (lf 927847084408291392) (lf 129757137633420) (lf 129757137633420)) (node (lf 7986896951) (lf 93467615510536) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389081661512728584) (lf 837764092583575587) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 3825623077) (lf 837755299040804892) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029609626) (lf 122604673597448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034785) (lf 828743699055018004) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 927833890268758056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 134153237332004) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 12616957988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3375481) (lf 101167015591986) (lf 872488965)) (node (lf 3020234789) (lf 7084252365015470014480) (lf 3020234789) (lf 3020234789)) (node (lf 1876165) (lf 1080959575597416494) (lf 1876165) (lf 1876165)) (node (lf 13577380161132323242088) (lf 1062958376529264710) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 878296495806578716) (lf 7231970454783723536440) (lf 13624500363)) (node (lf 33538124898317) (lf 927820696397660176) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434513) (lf 1080969471739166784) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615707) (lf 9002857859474782650376) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 981891932693938220) (lf 14161191059) (lf 14161191059)) (node (lf 7852236837) (lf 1080949679992766492) (lf 7852236837) (lf 7852236837)) (node (lf 794719) (lf 1004393985764278284) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 107762072190996) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 927847087293972544) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026797) (lf 1080956277868068904) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642341) (lf 105014769614890) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 1044932977064558628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882786900221427845) (lf 3383707) (lf 127555697705016) (lf 882786900221427845)) (node (lf 8486322024707362447522) (lf 756683908678221840) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613961) (lf 864791190456238134) (lf 1613961) (lf 1613961)) (node (lf 7986896947) (lf 1099000918718709842) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940485) (lf 1080971123422527516) (lf 9003002003250161090620) (lf 9731940485)) (node (lf 1062952877763674252) (lf 6346436651858344083484) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1089990970752647314) (lf 119852807929940) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672658419772) (lf 1098955282677268492) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 864786790463569966) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 774711500521963560) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 860288693830090772) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 7231952420594004721684) (lf 3473693) (lf 3473693))) (node (node (lf 8117288054694580748428) (lf 113260637093966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107757) (lf 837764095133827116) (lf 8389107757) (lf 8389107757)) (node (lf 7315742795) (lf 1564752) (lf 7315742795) (lf 7315742795)) (node (lf 3408207) (lf 1098993765584617508) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 878294295977984016) (lf 127556503011396) (lf 13355901063)) (node (lf 10920940896786378424328) (lf 6862972500923845558288) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8634058124478159274122) (lf 864793391358541882) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528306045013) (lf 9127100424) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731956871) (lf 107213658685480) (lf 9002956974950468698186) (lf 9731956871)) (node (lf 1071961176664227982) (lf 774704903452196892) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 8053850198) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105567) (lf 120955675049996) (lf 2105567) (lf 2105567))) (node (node (lf 12416360585) (lf 878304194132918326) (lf 12416360585) (lf 12416360585)) (node (lf 66524279136297) (lf 819747497601056808) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 1826852) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 765703198936973348) (lf 3326247) (lf 3326247))) (node (node (lf 1826977) (lf 131952334995540) (lf 1826977) (lf 1826977)) (node (lf 1581247) (lf 94566053740588) (lf 1581247) (lf 1581247)) (node (lf 68727060930605) (lf 882810542271004722) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391835) (lf 127554489745446) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 120957688315946) (lf 1597573)) (node (lf 12953329821) (lf 10939760736) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 837765196256067630) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 122608163618876) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 1080971122617221136) (lf 134155988795496) (lf 2885787659)) (node (lf 102815948431499) (lf 7600923328666862616592) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028331806791) (lf 1080969471202066496) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781943) (lf 107761266884616) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 864785690750451747) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094058517) (lf 864776895999770652) (lf 4094058517) (lf 4094058517)) (node (lf 68725987057755) (lf 14966390792) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 81369229459476) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111115) (lf 102265520832570) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393267) (lf 1080956277062533160) (lf 138001394393267) (lf 138001394393267)) (node (lf 6912794663) (lf 1004400584578973734) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 655396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 11946033202) (lf 1409392645)) (node (lf 25841275035655) (lf 8855139796094808195088) (lf 25841275035655) (lf 25841275035655)) (node (lf 12027736546106338197510) (lf 1080959575597432878) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132188991568) (lf 1099000917913403462) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 15944059559941) (lf 837759151358033948) (lf 7748515317645549535288) (lf 15944059559941)) (node (lf 59927477723173) (lf 79172890951696) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 1080977167783460942) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 666609713080860684) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 1080971124496269356) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966112276) (lf 8855419025868775440412) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1827035) (lf 1004400582834143244) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 115458653700116) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 105564055715904) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124061) (lf 783720898934194220) (lf 4094124061) (lf 4094124061)) (node (lf 13282196226605860044840) (lf 12819251250) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293509) (lf 1044936275599491108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 108864268189756) (lf 2617319431)) (node (lf 1384489) (lf 6420241635954756255760) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 100063611879478) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 5460866824533992112136) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049477) (lf 107212853706780) (lf 9002920942854914785348) (lf 95118293049477)) (node (lf 25841409253391) (lf 7084306414808068325404) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 119853210615892) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792886373586534460) (lf 93467883945996) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 107214061355054) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 8855211866882985787432) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 882810540257738772) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 9002857866071852417044) (lf 3440927) (lf 3440927))) (node (node (lf 8117414157133615890572) (lf 981897981551394894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 864785692092792876) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846266603) (lf 14967079004) (lf 16846266603) (lf 16846266603)) (node (lf 3178833) (lf 1099005860212703268) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188959098322862084) (lf 819744752043212816) (lf 120959567364166) (lf 1188959098322862084)) (node (lf 128105521160329) (lf 8855220860888101011472) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611403) (lf 1080966172667199546) (lf 15906611403) (lf 15906611403)) (node (lf 8389566549) (lf 909801896485879816) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706443) (lf 107213658783784) (lf 9003002015344788996178) (lf 13892706443)) (node (lf 3959840787) (lf 8855211860285916020764) (lf 3959840787) (lf 3959840787)) (node (lf 51133398212635) (lf 1080983764853325914) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056383) (lf 8560090967907697573900) (lf 2056383) (lf 2056383))) (node (node (lf 1515681) (lf 107214598225974) (lf 1515681) (lf 1515681)) (node (lf 66524816023593) (lf 8855274917277769089064) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315693637) (lf 122607894986788) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 846767993437601828) (lf 3244331) (lf 3244331))) (node (node (lf 1826971) (lf 13087244372) (lf 1826971) (lf 1826971)) (node (lf 1581121) (lf 94566322192428) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 990896933328093234) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375457) (lf 9002812839971183280166) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 6936777505910978658346) (lf 1597575)) (node (lf 1335331) (lf 131954482577520) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 864786791738638382) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 1004411581708681284) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 107212048400400) (lf 9002839868166017318962) (lf 9597722763)) (node (lf 8633913991695816810658) (lf 8855301925681393827856) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405532684431) (lf 105559559422016) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955258445950943288) (lf 120955406614536) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87970662170760) (lf 927836092177694764) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852154901) (lf 864776898684125212) (lf 7852154901) (lf 7852154901)) (node (lf 68725718605853) (lf 1004411577682149384) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 91269397528596) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 102265520914490) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109995) (lf 1080956277062549544) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 1004418176765280294) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 15838576676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 134152364916786) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 6420223621556246741008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 95665565466670) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153054011731837160) (lf 1062972121162809418) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652997286160605194) (lf 927831143905607708) (lf 9003056044246666379320) (lf 9887652997286160605194)) (node (lf 11068532865973856010252) (lf 981863890047156240) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 63227757748243) (lf 113258019864654) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846250171) (lf 8559955859918876213260) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946329107) (lf 94568939749420) (lf 1946329107) (lf 1946329107)) (node (lf 30239992635415) (lf 85770229252124) (lf 30239992635415) (lf 30239992635415)) (node (lf 106390194929471084095471648) (lf 1099000914021089292) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408145) (lf 134150351650836) (lf 3408145) (lf 3408145))) (node (node (lf 88521223348365) (lf 105564055797824) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 783720901484331052) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257833) (lf 12819333180) (lf 15638257833) (lf 15638257833)) (node (lf 3227975) (lf 1098981670956531748) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 102265520676922) (lf 127555966140476) (lf 4765048839)) (node (lf 31338833174537) (lf 7600833256674315042832) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175256455500754599946) (lf 1080963973644025910) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315699) (lf 9002641686692668473352) (lf 16846315699) (lf 16846315699))) (node (node (lf 6346382602072256233604) (lf 878296496611885096) (lf 8560280149878373056580) (lf 6346382602072256233604)) (node (lf 11142328850567594819598) (lf 8855193845887406506012) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 131948912312404) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007735) (lf 9002776796880513089548) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 107214061436974) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 7600842277067709333544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 990896931314827284) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 9002893894868871446548) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 1080977173353726030) (lf 221207) (lf 221207)) (node (lf 105565801365660) (lf 864785694508711980) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040943787) (lf 15839518828) (lf 16040943787) (lf 16040943787)) (node (lf 3162451) (lf 97867675353126) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188972292932182020) (lf 864780748316999696) (lf 129755928952906) (lf 1188972292932182020)) (node (lf 1044936279962468488) (lf 819734302656217104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832672909) (lf 102262635233338) (lf 14832672909) (lf 14832672909)) (node (lf 16443654372) (lf 1044909887320260616) (lf 16443654372) (lf 16443654372))) (node (node (lf 7600842263877932630150) (lf 92367030345768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 783712103512260636) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 131949449314400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 8707709956493916209164) (lf 1958079) (lf 1958079))) (node (node (lf 1946378259) (lf 1080963977066709046) (lf 1946378259) (lf 1946378259)) (node (lf 12953526441) (lf 8043645199630836695080) (lf 12953526441) (lf 12953526441)) (node (lf 6778560549) (lf 122608700391460) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 846770192460890148) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 13087211606) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601568) (lf 1080958476085887020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175177957) (lf 1004406083345154104) (lf 16175177957) (lf 16175177957)) (node (lf 3490145) (lf 8117414160427787976742) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 9002956955159259398182) (lf 90117)) (node (lf 4362346525) (lf 119859854639194) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151800) (lf 94566322470956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1957999) (lf 1004418177973239864) (lf 1957999) (lf 1957999))) (node (node (lf 11342520453) (lf 107212048072720) (lf 15838576720) (lf 11342520453)) (node (lf 32438747488267) (lf 7084387473004291375120) (lf 32438747488267) (lf 32438747488267)) (node (lf 129755929673868) (lf 927847082126590016) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147479) (lf 7305658325498614562824) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 878297596391964716) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089973376418857106) (lf 819740900531290140) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 122608834625599) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067553) (lf 9003056020057410568204) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361555) (lf 107214598537270) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 927833887852838952) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547845) (lf 120959097602084) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 1098971775351734308) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3506545) (lf 9002857878166480322602) (lf 1597587)) (node (lf 1368227) (lf 6420169578360718196752) (lf 1368227) (lf 1368227)) (node (lf 1459221259480481796) (lf 864786794288775214) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 909835989198389318) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 774704900767768604) (lf 1098976173398556722) (lf 13624270987)) (node (lf 33538124898341) (lf 8043708236831480463376) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 1080969471202164800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 6936804508817045258248) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 107213927137324) (lf 10134659219) (lf 10134659219)) (node (lf 7852204069) (lf 927827293467426844) (lf 7852204069) (lf 7852204069)) (node (lf 14832853149) (lf 860268902083624972) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 97866467393556) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 107214866939962) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 92367030583336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 860285396771553322) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 891810587452260388) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 12348686392) (lf 10000375941)) (node (lf 100617059360903) (lf 756683907872915472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630345) (lf 837769592691966006) (lf 1630345) (lf 1630345)) (node (lf 1990771) (lf 129757338239056) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 89620667432988) (lf 9002902924058358759484) (lf 10537246859)) (node (lf 103365704237196) (lf 1080943083460100112) (lf 103365704237196) (lf 103365704237196)) (node (lf 119860928987282) (lf 1080977168320561230) (lf 119860928987282) (lf 119860928987282)) (node (lf 68727329235005) (lf 882782497342259212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312403) (lf 878304193596047406) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 6862963506918730334248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 12819005460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 8560090972305744085012) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730837) (lf 107215269593152) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311917) (lf 7084387488397454164012) (lf 68723839311917) (lf 68723839311917)) (node (lf 1080992019110461608) (lf 14966898758) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293515) (lf 1098987168514752548) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 13153992772) (lf 11208351879)) (node (lf 57727112224777) (lf 8855211853688846254096) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 864793388674187322) (lf 13893197963) (lf 13893197963)) (node (lf 8389566579) (lf 7748299118475156291592) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301739535) (lf 864783498371137576) (lf 9003002008747719229510) (lf 5301739535)) (node (lf 855780147877691534) (lf 6862963500321660567580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 8322482260) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105595) (lf 108861046964236) (lf 2105595) (lf 2105595))) (node (node (lf 12416376969) (lf 95668451377198) (lf 12416376969) (lf 12416376969)) (node (lf 8120639543) (lf 6863008542915004121128) (lf 8120639543) (lf 8120639543)) (node (lf 8929278100447367282850) (lf 105014769303588) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 9003001981259928535060) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 119859854393428) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 981879282807242796) (lf 516155) (lf 516155)) (node (lf 68727060930667) (lf 1004403883919212594) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424599) (lf 111061815083046) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 108863060230186) (lf 1138821)) (node (lf 6510092321) (lf 131954482479200) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 819750797746552878) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 1099000916973879352) (lf 7584210991) (lf 7584210991))) (node (node (lf 11342585993) (lf 89619862126608) (lf 127558113624156) (lf 11342585993)) (node (lf 90068884532266470469812234) (lf 8855274904083629555728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 927847084676726848) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 97865662087176) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035389081661512712200) (lf 837764099630121004) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 3825623061) (lf 8855274910680699322396) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956382669815962) (lf 1004393985495842824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034753) (lf 846758097832935444) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 927848738104918074) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 927833890537193512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 134155384815652) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 13153894436) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 103366038880306) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7600761199080276983824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613957) (lf 95665565368366) (lf 1613957) (lf 1613957)) (node (lf 13577312605488510992464) (lf 1062972120894373958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 8117414170323392626744) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 981863889644453904) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192721) (lf 1080969472007602240) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389615675) (lf 7748515291257270468616) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 94568939520044) (lf 12013723795) (lf 12013723795)) (node (lf 7852236821) (lf 85769960718364) (lf 7852236821) (lf 7852236821)) (node (lf 778331) (lf 860280996711710732) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 927848738507571264) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 92367299215400) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642281) (lf 1004418177033715754) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 1098976173398310948) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3408255) (lf 129754720993336) (lf 1105927)) (node (lf 8486285992611741450374) (lf 8855193839290336739344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15637979273) (lf 864791192066850870) (lf 15637979273) (lf 15637979273)) (node (lf 7718199347) (lf 1099000919389798492) (lf 7718199347) (lf 7718199347))) (node (node (lf 95118293082253) (lf 89620667629596) (lf 9003056046445689634876) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 6420223628153316507676) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132995625029) (lf 6443155540) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658288700) (lf 6272640659568023879692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691175955) (lf 878307492130979886) (lf 3691175955) (lf 3691175955)) (node (lf 101717107859607) (lf 774711500656181288) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 1004403881905946644) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 7748461254658811691028) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939732) (lf 113262784577614) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107741) (lf 8855274919476792344620) (lf 8389107741) (lf 8389107741)) (node (lf 7315742763) (lf 1826896) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 1062970465587003428) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 774708755769425936) (lf 129755526299716) (lf 13356032135)) (node (lf 101716168335497) (lf 7084333429808762830864) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832722117) (lf 102261024522298) (lf 14832722117) (lf 14832722117)) (node (lf 8121131109) (lf 828737101985251336) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745239183) (lf 981877088682983464) (lf 1098993765584617552) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 774704903586414620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 8322285654) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 127552744914956) (lf 2105535) (lf 2105535))) (node (node (lf 1220745) (lf 864791194952532022) (lf 1220745) (lf 1220745)) (node (lf 4362543145) (lf 819747499211669544) (lf 4362543145) (lf 4362543145)) (node (lf 7047258181) (lf 105015306240036) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 11140382756) (lf 3424553) (lf 3424553))) (node (node (lf 1269911) (lf 131954482479188) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 94566322176044) (lf 1564859) (lf 1564859)) (node (lf 68726792429613) (lf 1004411580500721714) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490139) (lf 129753513033766) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 127554758180906) (lf 1138823)) (node (lf 1319057) (lf 13087244384) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 837765196524503086) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 1004418178241675324) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 89619862323216) (lf 134156257230956) (lf 5033271307)) (node (lf 129205167038635) (lf 864770298930003984) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556295) (lf 105561170018368) (lf 61028197556295) (lf 61028197556295)) (node (lf 135805928259766) (lf 108860778528776) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 720655664502898824) (lf 864785697394393132) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852236851) (lf 864776896805077020) (lf 7852236851) (lf 7852236851)) (node (lf 53332555816989) (lf 860285394489851912) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952513) (lf 945837291111481364) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698373275) (lf 107214866661434) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 92367030485032) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040927463) (lf 1004403883113906214) (lf 16040927463) (lf 16040927463)) (node (lf 3440955) (lf 14093533220) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 120958225186866) (lf 2483134469)) (node (lf 56628003282983) (lf 702640714760290320) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504384708614) (lf 981880382721572910) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507192107241) (lf 111063492853834) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740957921293) (lf 878304192388087836) (lf 9002893914660080746552) (lf 24740957921293)) (node (lf 59926403915789) (lf 79173159387152) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 113257751412814) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315739) (lf 81373255860236) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 94568939716652) (lf 14161436819) (lf 14161436819)) (node (lf 11363716797751540088852) (lf 981870488995971100) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1827023) (lf 860288693293219852) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 120956211920916) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 107215269314624) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107771) (lf 783720899605282860) (lf 8389107771) (lf 8389107771)) (node (lf 13282196226605860028456) (lf 14966734898) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342661) (lf 1098979471933243428) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 89619861889040) (lf 111063291478076) (lf 4764803079)) (node (lf 31338833174565) (lf 6715389541134645952528) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979639883) (lf 100063880314934) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662515) (lf 630578717038575624) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 774711497837576227) (lf 1098986069003206724) (lf 10537246853)) (node (lf 61026049810471) (lf 756690504942682140) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 1080983764853276756) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056891) (lf 6936741460621285212172) (lf 1056891) (lf 1056891))) (node (node (lf 1237139) (lf 981880387217866798) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 774711502937882664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 1004411578487455764) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 882786896194338836) (lf 3473695) (lf 3473695))) (node (node (lf 270363) (lf 113260637192270) (lf 270363) (lf 270363)) (node (lf 103916399599773) (lf 864785692227010604) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906726091) (lf 15570821224) (lf 15906726091) (lf 15906726091)) (node (lf 3211601) (lf 1099008059235991588) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740061023700435124228) (lf 878301992559493136) (lf 129755660517446) (lf 9740061023700435124228)) (node (lf 101166412513416) (lf 783705508053106704) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832722061) (lf 981886979791339578) (lf 14832722061) (lf 14832722061)) (node (lf 16443654372) (lf 74772159692808) (lf 16443654372) (lf 16443654372))) (node (node (lf 11745222791) (lf 1080956280485314600) (lf 9003056064037875679324) (lf 11745222791)) (node (lf 63225878437907) (lf 774704905868115996) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694859) (lf 119854821277786) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023663) (lf 7231952416195958210572) (lf 2023663) (lf 2023663))) (node (node (lf 1515657) (lf 981891933365026870) (lf 1515657) (lf 1515657)) (node (lf 106115288719529) (lf 837761897721184296) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315693605) (lf 105015977410596) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 1044926379994693668) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 119859854393430) (lf 1237135) (lf 1237135)) (node (lf 11806208975238779568160) (lf 981879283209945132) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175177963) (lf 1062954527366152242) (lf 16175177963) (lf 16175177963)) (node (lf 3408225) (lf 6936804525309719674918) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 6936804527508742930474) (lf 1204363)) (node (lf 303139) (lf 10939760760) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 8043645202929371578414) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 1004418178778546244) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 756690501989851164) (lf 8117414167024857743410) (lf 10403029131)) (node (lf 8633859947400709554314) (lf 864770301345923088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978770998051014) (lf 1080969471202082880) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259515448) (lf 127552476479496) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87970662154376) (lf 927848737165393964) (lf 87970662154376) (lf 87970662154376)) (node (lf 4094107685) (lf 927827290783072284) (lf 4094107685) (lf 4094107685)) (node (lf 68725987057749) (lf 1004418174752014344) (lf 68725987057749) (lf 68725987057749)) (node (lf 3219847) (lf 7231871355800711905300) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 107214866743354) (lf 51129237020685) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 981877084186689576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911047) (lf 1062972118746890278) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 16375513124) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 103366441533496) (lf 4630814725)) (node (lf 100617059377319) (lf 6715371526736136437776) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630405) (lf 95665833902126) (lf 1630405) (lf 1630405)) (node (lf 132507124990184) (lf 1099000918181838922) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887652997285959254020) (lf 927848736091652124) (lf 9003074058645175894072) (lf 9887652997285959254020)) (node (lf 103915460059277) (lf 981863891926204432) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438002440724053245970) (lf 981897974907617358) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846119099) (lf 9002677717688710758412) (lf 16846119099) (lf 16846119099))) (node (node (lf 5704425491) (lf 94566322036780) (lf 5704425491) (lf 5704425491)) (node (lf 65424633258023) (lf 1080949680529866780) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450596896) (lf 105013292859412) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3457297) (lf 6936777493816350752788) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638221) (lf 107215269396544) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362575917) (lf 7084369473998944649260) (lf 4362575917) (lf 4362575917)) (node (lf 16175145189) (lf 14966816828) (lf 16175145189) (lf 16175145189)) (node (lf 3293511) (lf 945863679390810148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 105564055560256) (lf 129754989428796) (lf 9597689991)) (node (lf 57728185999399) (lf 774698306382430224) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328513094792527882) (lf 100063611977782) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 666607514057605128) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 819747502097350696) (lf 9003002007648207601732) (lf 1171471)) (node (lf 96218744414351) (lf 756690507358601244) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 8053850196) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007727) (lf 97865930522636) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 1080959579020197934) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 8043564134837543878696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 1062972117538930708) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 9002902902068126203924) (lf 3195173) (lf 3195173))) (node (node (lf 221199) (lf 113262784872526) (lf 221199) (lf 221199)) (node (lf 864795044787617948) (lf 864785694777147436) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16846250155) (lf 16376127604) (lf 16846250155) (lf 16846250155)) (node (lf 3391829) (lf 101166210285606) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9731907719) (lf 878307490117713936) (lf 134153975529546) (lf 9731907719)) (node (lf 1044936279962468488) (lf 819734302790434832) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906414733) (lf 102262903668794) (lf 15906414733) (lf 15906414733)) (node (lf 16443654372) (lf 1098953083654012936) (lf 16443654372) (lf 16443654372))) (node (node (lf 1187857) (lf 92369916493864) (lf 1187857) (lf 1187857)) (node (lf 133603213598867) (lf 8855220867485170778140) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 131949717749856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 7748515293456293724172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 1080971125167358006) (lf 3959660571) (lf 3959660571)) (node (lf 105565532897448) (lf 864783493874843688) (lf 105565532897448) (lf 105565532897448)) (node (lf 15906709733) (lf 122608834625572) (lf 15906709733) (lf 15906709733)) (node (lf 3408175) (lf 882798990016725028) (lf 3408175) (lf 3408175))) (node (node (lf 1826959) (lf 13087244374) (lf 1826959) (lf 1826959)) (node (lf 11806492703664705568800) (lf 94566053838892) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132507057823917) (lf 882810542673657912) (lf 132507057823917) (lf 132507057823917)) (node (lf 3514795) (lf 8560136018197622521894) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3342691) (lf 101166478721066) (lf 548869)) (node (lf 6509830173) (lf 119857707188314) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 7084369475098456277038) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584211051) (lf 1044940129259290680) (lf 7584211051) (lf 7584211051))) (node (node (lf 1122437) (lf 107212048089104) (lf 16375513168) (lf 1122437)) (node (lf 58827831894059) (lf 837748701165731856) (lf 58827831894059) (lf 58827831894059)) (node (lf 129757137682572) (lf 927847082797678656) (lf 129757137682572) (lf 129757137682572)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389073414974177288) (lf 819749701120606252) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061901273685835922) (lf 8855256896282189807644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 860268901815189512) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067521) (lf 9932406804) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 10537361547) (lf 10537361547)) (node (lf 67623924883483) (lf 927833888658145320) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892455) (lf 129755190755364) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 11945787428) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 9002893906963499352106) (lf 7158066364012550996100)) (node (lf 1400995) (lf 6715317483540607893520) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 95663283666990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722695761) (lf 108864469598278) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476885643) (lf 774708756574732316) (lf 9003001997752602951730) (lf 11476885643)) (node (lf 24741897609229) (lf 927820694518611984) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 105561170116672) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615731) (lf 8560117987306438590472) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 981879287706239020) (lf 10403094675) (lf 10403094675)) (node (lf 7852204053) (lf 981870486714220572) (lf 7852204053) (lf 7852204053)) (node (lf 14832844956) (lf 105012755988492) (lf 14832844956) (lf 14832844956)) (node (lf 3178761) (lf 101165002326036) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 102265521143866) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 92367299018792) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 891817740988891178) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 97861903990820) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 115461069619256) (lf 13221601413)) (node (lf 127005875364007) (lf 756683908007133200) (lf 127005875364007) (lf 127005875364007)) (node (lf 15637995657) (lf 8855274924974350483510) (lf 15637995657) (lf 15637995657)) (node (lf 8255348851) (lf 134155384815696) (lf 8255348851) (lf 8255348851))) (node (node (lf 11610988683) (lf 107212853477404) (lf 1098981670956695612) (lf 11610988683)) (node (lf 129754989961386) (lf 1080943083728535568) (lf 129754989961386) (lf 129754989961386)) (node (lf 133055068520594) (lf 1080977168588996686) (lf 133055068520594) (lf 133055068520594)) (node (lf 68726792364093) (lf 945832893064970252) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312389) (lf 864786790262095907) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 7084324435803647606824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 14966489108) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 9002812830075578630164) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730829) (lf 105564056027200) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 837764094328520748) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 13557555274) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 129749620490276) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 115461874925636) (lf 13355835527)) (node (lf 57728185999369) (lf 774698308798349328) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772377291) (lf 8043645209526441345082) (lf 15772377291) (lf 15772377291)) (node (lf 68727597867093) (lf 9002677715489687502856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301985295) (lf 927833893154439208) (lf 945866977925791818) (lf 5301985295)) (node (lf 1071961176664260774) (lf 7084324429206577840156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672326) (lf 119853210615894) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105591) (lf 111060070252556) (lf 2105591) (lf 2105591))) (node (node (lf 1515671) (lf 95665833664558) (lf 1515671) (lf 1515671)) (node (lf 35737953558569) (lf 7084369471799921393704) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 122606955348004) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 8707908119275567382548) (lf 3227943) (lf 3227943))) (node (node (lf 1319055) (lf 10939531348) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 94564443127852) (lf 516151) (lf 516151)) (node (lf 68726792478765) (lf 860290894866645042) (lf 68726792478765) (lf 68726792478765)) (node (lf 3490135) (lf 11140726822) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 111062083518506) (lf 1204357)) (node (lf 1319069) (lf 10939727968) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 837765194645454894) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 1004411581171810364) (lf 7449731119) (lf 7449731119))) (node (node (lf 1384585) (lf 107212048171024) (lf 134155183489116) (lf 1384585)) (node (lf 102816082665643) (lf 837748703581650960) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139655) (lf 981890277923520576) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 101164197019656) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724190736521) (lf 837764093187670060) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852204083) (lf 837755300919853084) (lf 7852204083) (lf 7852204083)) (node (lf 1810525) (lf 860280996443275272) (lf 1810525) (lf 1810525)) (node (lf 8657969249) (lf 882786895388770324) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111123) (lf 102265520816186) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 92364748783656) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986798663) (lf 12819152934) (lf 7986798663) (lf 7986798663)) (node (lf 3522871) (lf 13288128548) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 107764085456946) (lf 2483101701)) (node (lf 1368103) (lf 702640712344371216) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 95665833803822) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323242064) (lf 1098987168514752575) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1155085) (lf 819744752848519196) (lf 8560136028093227171896) (lf 1155085)) (node (lf 59926403964941) (lf 79171280338960) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271053890756686) (lf 981897974504915022) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8255332443) (lf 9002893888271801679880) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161207443) (lf 107213927219244) (lf 14161207443) (lf 14161207443)) (node (lf 7852040213) (lf 85770229153820) (lf 7852040213) (lf 7852040213)) (node (lf 778327) (lf 12818939916) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 111060607123476) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 105564055699520) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 6715398563727063498796) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282160193960349040680) (lf 1062972119015325738) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195205) (lf 846777889042399268) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 134152767569976) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 756683910288834576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1908873) (lf 100062001266742) (lf 1908873) (lf 1908873)) (node (lf 16577896691) (lf 1099005865245966440) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279629) (lf 107212853674012) (lf 9002902928456405270596) (lf 10537279629)) (node (lf 129754989961356) (lf 6715371533333206204444) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327672045651) (lf 131948912230484) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672121417788) (lf 91268860657676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838659603) (lf 95668451049518) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669479) (lf 8043555127638289121320) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 860290892853379092) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 9002839851673342902292) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939724) (lf 113262784593998) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 837764096744439852) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181262891) (lf 14966997074) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 1098999263142838308) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7305658333200028598407) (lf 878296495001272336) (lf 134153572876356) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 783705505637187600) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906463941) (lf 1080966172667183162) (lf 15906463941) (lf 15906463941)) (node (lf 8121131093) (lf 882780298319003656) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892722831) (lf 981891932425502760) (lf 1098999263142838352) (lf 13892722831)) (node (lf 1466419) (lf 8043555121041219354652) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 131949449314390) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 129751768203276) (lf 2056439) (lf 2056439))) (node (node (lf 1515669) (lf 927841589735833654) (lf 1515669) (lf 1515669)) (node (lf 8120705081) (lf 819747499480105000) (lf 8120705081) (lf 8120705081)) (node (lf 7047258149) (lf 122607492284452) (lf 7047258149) (lf 7047258149)) (node (lf 3522857) (lf 801731996492808228) (lf 3522857) (lf 3522857))) (node (node (lf 1269903) (lf 13087211604) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 94564443144236) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 1004413779524010034) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539291) (lf 134151559610406) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 129753781469226) (lf 1204359)) (node (lf 1581217) (lf 131954482544752) (lf 1581217) (lf 1581217)) (node (lf 1614019) (lf 7600923345159537033262) (lf 1614019) (lf 1614019)) (node (lf 16175194287) (lf 1062972120223285308) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 107212048367632) (lf 6936804531906789441586) (lf 2885902347)) (node (lf 102816082649227) (lf 864770299064221712) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 105561438453824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306077753) (lf 111059801817096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724123619464) (lf 864785690951942188) (lf 79724123619464) (lf 79724123619464)) (node (lf 3422855189) (lf 8855301932278463594524) (lf 3422855189) (lf 3422855189)) (node (lf 68725718605909) (lf 860288693024784392) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248944320) (lf 1044916484390027284) (lf 17248944320) (lf 17248944320))) (node (node (lf 8043618171440365453450) (lf 981886984287633466) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 92367298920488) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577798375) (lf 1004410480183771174) (lf 16577798375) (lf 16577798375)) (node (lf 3473723) (lf 14764703780) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 127555295051826) (lf 4630618117)) (node (lf 30239724199943) (lf 702640715028725776) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503843527) (lf 981880384600621102) (lf 15503843527) (lf 15503843527)) (node (lf 141303419347177) (lf 122609103142986) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887580933094851559428) (lf 864780749122306076) (lf 9002956965054864048184) (lf 9887580933094851559428)) (node (lf 59927477723149) (lf 79171280355344) (lf 59927477723149) (lf 59927477723149)) (node (lf 47834460741651) (lf 113258019848270) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315707) (lf 7231790286609372577804) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 107213927415852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1080949679992864796) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695248) (lf 1004411577950584844) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326221) (lf 127553281785876) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 981890282822516800) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 8855220876281263800364) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175145191) (lf 12819300408) (lf 16175145191) (lf 16175145191)) (node (lf 3162439) (lf 103359462211620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 92369916026920) (lf 12617121852) (lf 2617434119)) (node (lf 22542605918217) (lf 6862963493724590800912) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081278475) (lf 981884780768084022) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 76974940848136) (lf 16577880243) (lf 16577880243))) (node (node (lf 11610988677) (lf 774711505823563816) (lf 8117513256112264724548) (lf 11610988677)) (node (lf 11142328850567594852390) (lf 8043537106642709839900) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135158293) (lf 119854821228628) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056887) (lf 7231889365801174908940) (lf 1056887) (lf 1056887))) (node (node (lf 1237127) (lf 981891932828155950) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651925158) (lf 774711503206318120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 1004413777510744084) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 7748515297854340235284) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 113262784675918) (lf 270359) (lf 270359)) (node (lf 106115557073053) (lf 864785692898099244) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906726059) (lf 15571083368) (lf 15906726059) (lf 15906726059)) (node (lf 3244369) (lf 93469628776486) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188972292462395396) (lf 837759150552727568) (lf 134153707094086) (lf 1188972292462395396)) (node (lf 127555698237606) (lf 783705508321542160) (lf 127555698237606) (lf 127555698237606)) (node (lf 15906463885) (lf 981886981401952314) (lf 15906463885) (lf 15906463885)) (node (lf 16443654372) (lf 945830694041714696) (lf 16443654372) (lf 16443654372))) (node (node (lf 13892706439) (lf 92367030124579) (lf 9003074085033454960744) (lf 13892706439)) (node (lf 102816619585683) (lf 774704906136551452) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961290) (lf 119855089713242) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023647) (lf 8560117989505461846028) (lf 2023647) (lf 2023647))) (node (node (lf 828750302433935496) (lf 100066497658934) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 837761897989619752) (lf 12953526455) (lf 12953526455)) (node (lf 7852564549) (lf 122608163455012) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 1098969576328445988) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 13087014998) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601592) (lf 8855419034664868462636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507057873069) (lf 1098983324385181746) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440993) (lf 8560118003799113007142) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 9002839863767970807850) (lf 1335435)) (node (lf 319523) (lf 13087244408) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 864786792409727022) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 1062972120760156228) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 756694358065217564) (lf 9002857882564526833714) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 864770301614358544) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 999912930287337614) (lf 981890278326222912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872496543863466164280) (lf 129751499767816) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1204243) (lf 94568939421740) (lf 1204243) (lf 1204243)) (node (lf 4094107669) (lf 927827291588378652) (lf 4094107669) (lf 4094107669)) (node (lf 53332555767837) (lf 1062972116733624328) (lf 53332555767837) (lf 53332555767837)) (node (lf 3227907) (lf 7748380189865518874644) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569877) (lf 1080966176089964602) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 8855419032465845207080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911015) (lf 1099000915765919782) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 828760191729549348) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 107764488110136) (lf 9463472261)) (node (lf 96218610196615) (lf 6862945479326081286160) (lf 96218610196615) (lf 96218610196615)) (node (lf 15637995717) (lf 1080959576134516782) (lf 15637995717) (lf 15637995717)) (node (lf 140753663541484) (lf 115461539381328) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887652997286160605188) (lf 107212853379100) (lf 8117450201319434911804) (lf 9887652997286160605188)) (node (lf 130304812884139) (lf 1080943082923098128) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438020455122562727954) (lf 981897976786665550) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1130536563082215610) (lf 747674506507878412) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1946329093) (lf 107213927448620) (lf 1946329093) (lf 1946329093)) (node (lf 65424633159703) (lf 1080949680798302236) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 122605478903828) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 7231925398996240449556) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682637) (lf 1080969474624847936) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362575901) (lf 819749695819005996) (lf 4362575901) (lf 4362575901)) (node (lf 132506789388457) (lf 13154902084) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162443) (lf 1044942872669356068) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 113260637044803) (lf 134153036005436) (lf 10134560903)) (node (lf 57727112241161) (lf 774698306516647952) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519691862294538) (lf 100063880413238) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224480056519836713138) (lf 81372987424776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 878301994170105896) (lf 8707908145663846449220) (lf 1140973579)) (node (lf 131403384971431) (lf 756690507627036700) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 8322285652) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007679) (lf 101164465455116) (lf 1007679) (lf 1007679))) (node (node (lf 10134659209) (lf 95668451344430) (lf 10134659209) (lf 10134659209)) (node (lf 1515577) (lf 783718700582027304) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 1098983322371915796) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1098959680724140052) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 113260637421646) (lf 188431) (lf 188431)) (node (lf 103916332482716) (lf 927836086876094508) (lf 103916332482716) (lf 103916332482716)) (node (lf 15772246187) (lf 16375513183) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 103365233573926) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9731907719) (lf 927831143100301328) (lf 14093533264) (lf 9731907719)) (node (lf 127555698237576) (lf 819734303461523472) (lf 127555698237576) (lf 127555698237576)) (node (lf 15906611341) (lf 1080966173204283450) (lf 15906611341) (lf 15906611341)) (node (lf 2007268) (lf 91268592222216) (lf 2007268) (lf 2007268))) (node (node (lf 9346855575561) (lf 92367298781224) (lf 9346855575561) (lf 9346855575561)) (node (lf 837769598262853778) (lf 783712105122873372) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439179) (lf 8322482272) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 9002893890470824935436) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 100066497855542) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 8855301938875533361192) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 122609103093796) (lf 16443580645) (lf 16443580645)) (node (lf 3440943) (lf 93463857414180) (lf 3440943) (lf 3440943))) (node (node (lf 8191210140627507527822) (lf 119857706958938) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 106115557171361) (lf 94566322274348) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175177901) (lf 1004411580903374904) (lf 16175177901) (lf 16175177901)) (node (lf 3539297) (lf 9002857875967457067046) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 103365502009386) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 119859854671962) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231151776) (lf 819750796135940142) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211047) (lf 1062972119954849848) (lf 7584211047) (lf 7584211047))) (node (node (lf 11342585993) (lf 981874338628845584) (lf 120960372670546) (lf 11342585993)) (node (lf 90068884532267570048622626) (lf 837748701299949584) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1062970471896088716) (lf 8855365002464456196160) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986896983) (lf 8560036922513145774088) (lf 7986896983) (lf 7986896983))) (node (node (lf 10035389081661512728588) (lf 878301994438541356) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 4094107699) (lf 7084387479601361141788) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029675162) (lf 105012487553032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034801) (lf 801722100888141844) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 878307492936286266) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665770) (lf 8855364989270316662824) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7986815079) (lf 129757338239012) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 12348489764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3252619) (lf 9003001993354556440618) (lf 1089541)) (node (lf 1466531) (lf 6862891436130552741904) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 95663954755630) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 111225898279995991999184976) (lf 1004418178912763974) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624369291) (lf 774704902311346204) (lf 9003056040948131495986) (lf 13624369291)) (node (lf 59926403964965) (lf 927820696129224720) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 105561438552128) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615723) (lf 9002839845076273135624) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013707411) (lf 981879282807103532) (lf 12013707411) (lf 12013707411)) (node (lf 4093943829) (lf 85768350105628) (lf 4093943829) (lf 4093943829)) (node (lf 1826911) (lf 122604942032908) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 103364025614356) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 107214866972730) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 1080956277599633448) (lf 4362575931) (lf 4362575931)) (node (lf 66528037642343) (lf 1004413778987139114) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522881) (lf 990889780730806308) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 120958627840056) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 8043537100045640073232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1908933) (lf 864791189650931766) (lf 1908933) (lf 1908933)) (node (lf 7986896979) (lf 1062972121699680338) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321394720901) (lf 1080953531236483100) (lf 8117513251714218213436) (lf 86321394720901)) (node (lf 129753983303820) (lf 79173159682064) (lf 129753983303820) (lf 129753983303820)) (node (lf 1089990970752647314) (lf 113258020143182) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672658419804) (lf 990868890009763852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85771907383428) (lf 864786796906020910) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 7600833269868454576168) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 860285395295158292) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 6936804515414115024916) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 107215269625920) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094009373) (lf 837764094462738476) (lf 4094009373) (lf 4094009373)) (node (lf 8255283307) (lf 14966931530) (lf 8255283307) (lf 8255283307)) (node (lf 3359055) (lf 134148203872292) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 756694357259911184) (lf 120959433146436) (lf 11208417415)) (node (lf 10920940896786378440740) (lf 774698309066784784) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14698504331) (lf 864793389479493690) (lf 14698504331) (lf 14698504331)) (node (lf 8389599349) (lf 747672307484622856) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956875) (lf 927848736896958504) (lf 1098989367538090058) (lf 9731956875)) (node (lf 1071961176664260750) (lf 7600833263271384809500) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 119855089664086) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105583) (lf 9395896332) (lf 2105583) (lf 2105583))) (node (node (lf 1319061) (lf 107214061666350) (lf 1319061) (lf 1319061)) (node (lf 66524816023607) (lf 819747496795750440) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 1564708) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 9003056024455457079316) (lf 3309863) (lf 3309863))) (node (node (lf 1564833) (lf 13087014996) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 1080958476085788716) (lf 516143) (lf 516143)) (node (lf 68727060930661) (lf 1004406082942500914) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359067) (lf 120957419880486) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 11409162282) (lf 1335429)) (node (lf 10805813393) (lf 13087211616) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 8855274920576303972398) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 1004413780195098684) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 1080953530431176720) (lf 129757942218856) (lf 1138699)) (node (lf 96218878664843) (lf 837748703850086416) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028331806795) (lf 105559559405632) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880247) (lf 103363220307976) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520417976457) (lf 878304193461829676) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094058533) (lf 7600923335263932383260) (lf 4094058533) (lf 4094058533)) (node (lf 53332555817045) (lf 12818907144) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969217) (lf 891794094777729044) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 107214866645050) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 92365419872296) (lf 103916399648923) (lf 103916399648923)) (node (lf 7986798631) (lf 14966636582) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 13556596772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 108863597101106) (lf 4630585349)) (node (lf 30239724216359) (lf 702640713149677584) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504854511682) (lf 95663954772014) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13577380161132323209296) (lf 1098987173548294214) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 15944059559947) (lf 878301993364799516) (lf 9002857885863061717048) (lf 15944059559947)) (node (lf 33538124849165) (lf 1080943082922999824) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271052884099088) (lf 113256140800078) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255332411) (lf 9002956938666584981512) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013756563) (lf 1080958479508570156) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950966112292) (lf 981870487116922908) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 778319) (lf 860285394758287372) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 9932767252) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 107215269298240) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124077) (lf 6862972516317008347180) (lf 4094124077) (lf 4094124077)) (node (lf 13282196222757368004648) (lf 1099000916034355242) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227973) (lf 990893079265738788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 107764756545596) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 756683910557270032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556637982856) (lf 1080963973643927606) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846332147) (lf 1099008066416705644) (lf 16846332147) (lf 16846332147))) (node (node (lf 11611021453) (lf 89620667662364) (lf 909834882237677636) (lf 11611021453)) (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 8322203732) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852565098911132447113276) (lf 6789149493632830849036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838659591) (lf 107214061338670) (lf 5838659591) (lf 5838659591)) (node (lf 100617327796375) (lf 774711501327269928) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 1004406080929234964) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 846758099175309332) (lf 3359007) (lf 3359007))) (node (node (lf 8117414155484147122316) (lf 981897979403911246) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187757) (lf 837764097012875308) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040960235) (lf 14765514844) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 1062977062656868388) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122313) (lf 783715955024183312) (lf 13288210502) (lf 1122313)) (node (lf 128104447402121) (lf 783705506442493968) (lf 128104447402121) (lf 128104447402121)) (node (lf 13624713357) (lf 102262903570490) (lf 13624713357) (lf 13624713357)) (node (lf 8389566565) (lf 891787497707962376) (lf 8389566565) (lf 8389566565))) (node (node (lf 11745222795) (lf 92369916264488) (lf 8560280157574954451026) (lf 11745222795)) (node (lf 3959873587) (lf 774704904257503260) (lf 3959873587) (lf 3959873587)) (node (lf 67626206978123) (lf 131949717749846) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 134149814779916) (lf 2056431) (lf 2056431))) (node (node (lf 12416458889) (lf 107214598209590) (lf 12416458889) (lf 12416458889)) (node (lf 8120639529) (lf 837761896110571560) (lf 8120639529) (lf 8120639529)) (node (lf 7852630117) (lf 105015708942372) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 828753594659684388) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 10939760724) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 1080958476085805100) (lf 1564847) (lf 1564847)) (node (lf 13429734148749317144620) (lf 1004418177570586674) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3318163) (lf 6936777503711955402790) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 134151828045866) (lf 1335431)) (node (lf 12953329809) (lf 131952335093872) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 864786791604420654) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 1099000917242314812) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 89619862355984) (lf 8117396152626348228658) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 864770299735310352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929432590) (lf 981890277923536960) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872528070710259515496) (lf 9127460872) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 87970662170764) (lf 878307491996762156) (lf 87970662170764) (lf 87970662170764)) (node (lf 7852154917) (lf 864776898415689756) (lf 7852154917) (lf 7852154917)) (node (lf 51133398294557) (lf 891817738707189768) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162371) (lf 1098959680723779604) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 981891933633462330) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 92365419888680) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 1004411579695415334) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 15570108452) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 129754318340146) (lf 2483200005)) (node (lf 56628540203047) (lf 6346436645261274316816) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165191) (lf 1080959575597514798) (lf 13893165191) (lf 13893165191)) (node (lf 1153054011731837160) (lf 1004418179181199434) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652990688889487364) (lf 878307490923020316) (lf 9003002001051137835064) (lf 9887652990688889487364)) (node (lf 11068316684945203691532) (lf 79173159403536) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 63228026216531) (lf 113256140816462) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250203) (lf 7748299120674179547148) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 94566321848355) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 85769960816668) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 1004418175020449804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375377) (lf 129752305074196) (lf 3375377) (lf 3375377))) (node (node (lf 121508719730843) (lf 981891934036115520) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 783720901215895596) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789404841) (lf 14966784056) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211591) (lf 1062952873400696868) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 94568939282476) (lf 120958896275516) (lf 4764917767)) (node (lf 57727112241189) (lf 7084324422609508073488) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519692063694914) (lf 981884782647132214) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 6789032397843495747592) (lf 16846315731) (lf 16846315731))) (node (node (lf 11611119757) (lf 774711499381112872) (lf 9002956971651933814852) (lf 11611119757)) (node (lf 11142328850567594852366) (lf 756690505747988508) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 119855089664084) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056879) (lf 7748398199865981878284) (lf 1056879) (lf 1056879))) (node (node (lf 1499287) (lf 95668451147822) (lf 1499287) (lf 1499287)) (node (lf 9076653869361651925142) (lf 6862972514117985091624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 105013293219860) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 8117450179329202356244) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 1080977171206242382) (lf 270351) (lf 270351)) (node (lf 105565801365676) (lf 8855301941074556616748) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040943819) (lf 15839256684) (lf 16040943819) (lf 16040943819)) (node (lf 3342673) (lf 6936741474914936373286) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188972292932182022) (lf 878304191582781456) (lf 120959835799626) (lf 1188972292932182022)) (node (lf 127554691580040) (lf 6863008529720864587792) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906611397) (lf 1080966172667281466) (lf 15906611397) (lf 15906611397)) (node (lf 2007282) (lf 990866690986508296) (lf 2007282) (lf 2007282))) (node (node (lf 13892968591) (lf 92369916461096) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 783712102706954268) (lf 133603213631667) (lf 133603213631667)) (node (lf 104575551798932480008470554) (lf 1080983765658763354) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958111) (lf 9002839847275296391180) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 107214598307894) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 864783493069537320) (lf 12416639145) (lf 12416639145)) (node (lf 7852564517) (lf 107764957872164) (lf 7852564517) (lf 7852564517)) (node (lf 3391789) (lf 11408850980) (lf 3391789) (lf 3391789))) (node (node (lf 1826967) (lf 131954482479190) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288241696) (lf 981879285088993324) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726061) (lf 1099000916571226162) (lf 15906726061) (lf 15906726061)) (node (lf 3473761) (lf 9002839861568947552294) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 8117414162626811232298) (lf 1597579)) (node (lf 352291) (lf 6198808649475800924176) (lf 352291) (lf 352291)) (node (lf 1459221260487139394) (lf 8855301942174068244526) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040714415) (lf 1098986074036666436) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 756690503801831452) (lf 9002893911361545863218) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 927820693713305616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 981890279936835648) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872528070710259417144) (lf 134149546344456) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1543675923) (lf 107213927120940) (lf 1543675923) (lf 1543675923)) (node (lf 7852236857) (lf 8855364982673246896156) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057693) (lf 1098983321566609416) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293443) (lf 9002758786880050085908) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 1080971125435793466) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 981877086065737768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781959) (lf 12819185706) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 846774590507466788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 108863999754296) (lf 10000343173)) (node (lf 127005338443943) (lf 7084306408210998558736) (lf 127005338443943) (lf 127005338443943)) (node (lf 13356277897) (lf 1080959576402952238) (lf 13356277897) (lf 13356277897)) (node (lf 140753663541480) (lf 122609640030288) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 86321394720907) (lf 981874339434151964) (lf 8707746011679214305340) (lf 86321394720907)) (node (lf 130303739125901) (lf 79172891050000) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361344659) (lf 113257751511118) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727732019293) (lf 9395535884) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5704491029) (lf 819750800632234030) (lf 5704491029) (lf 5704491029)) (node (lf 93694038668630720082395158) (lf 6420241649148895789096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876647) (lf 1004393986301149204) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 7305712375291212873748) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 1080971125838446656) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 819749696624312364) (lf 8389140541) (lf 8389140541)) (node (lf 15638241449) (lf 14966882372) (lf 15638241449) (lf 15638241449)) (node (lf 3195211) (lf 1062957271447273508) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208302727) (lf 10939531331) (lf 108864805060676) (lf 11208302727)) (node (lf 31338833158153) (lf 8043555114444149587984) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698537163) (lf 1080963974181027894) (lf 14698537163) (lf 14698537163)) (node (lf 2007157) (lf 6789068426640514777096) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 837761900606865448) (lf 9003074065242245660740) (lf 1140973575)) (node (lf 131403384971407) (lf 6420241642551826022428) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509879316) (lf 131949449314388) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974959) (lf 103363488743436) (lf 974959) (lf 974959))) (node (node (lf 12416376981) (lf 107214061633582) (lf 12416376981) (lf 12416376981)) (node (lf 4362543159) (lf 783718702192640040) (lf 4362543159) (lf 4362543159)) (node (lf 1990819) (lf 1099000914557960212) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 8117513229723985657876) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 113262784905294) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 105565801250972) (lf 927836087681400876) (lf 105565801250972) (lf 105565801250972)) (node (lf 9224444023324234301610) (lf 16376389748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359063) (lf 107763280150566) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11342520455) (lf 927848735286345744) (lf 14764703824) (lf 11342520455)) (node (lf 1400875) (lf 8855256889685120040976) (lf 1400875) (lf 1400875)) (node (lf 129757137682628) (lf 1080966173472718906) (lf 129757137682628) (lf 129757137682628)) (node (lf 2023543) (lf 6789149491433807593480) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 107213659013160) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089973376620322978) (lf 783712105391308828) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139091) (lf 131949717815408) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 9002956940865608237068) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644179) (lf 107214598504502) (lf 3959644179) (lf 3959644179)) (node (lf 33539064487979) (lf 864783495485456424) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443613413) (lf 14965932068) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 945849385739436068) (lf 3457327) (lf 3457327))) (node (node (lf 1318945) (lf 119859854442586) (lf 1318945) (lf 1318945)) (node (lf 141300197728441) (lf 1080958476622889004) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676909) (lf 1004413779926663224) (lf 15906676909) (lf 15906676909)) (node (lf 3162467) (lf 7748515307749944885286) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p28022 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa420051118c264442285c5310a15141e29885068a0b14c428245098a6214228e8c41723e9471e20d91c6a36708948d945618ac247420e8c22703a144d61119134a41f15f433a520d8c2a18fa905c1192413018c12542e7848e09342ce82e6a40f06bc0fe52058afa170c901c5510ce91dae417876a8fcb1fec3f24789905e1e22900c6150c7147fe07591fd8426046278fc187038d3c6e78d8f1ea3f7084420351f9842a101a8fbc6fb05c207f28fac06b0b4610e27ffc0f301de0092212c40d08493c7629487110a6d0666799905703323ba2262c41b09893c6e78d8f1d09ba3ffa78dc4d509a23c6a8f9c3c10a3a475a8f8c3ef01d644e28f7c17b034947b626a90d4a3d71c2429691e509661f9c3f48849107e1fc43f0853703aa139a8f4c7090a3a47748f3c2050ffa06943a6c7a90e99475e10591d6a3cb060435884b309f114ee294853a8c2318443078562a3c70fb40ab8352a3c3081428e85290e1214dc34b91df8fea20b6417882ca3bb14a4102851d0a6d476e2cc85c2a0073d8c86d84d321e1131632d84c49e3f3c7c80184d3200147668368f3909a64222262c1330989475e29487110a6e45ac33e51d582fa12cc27b51d3883217742b151d18aa60064126439f87d60e7a8e7c1e103d605d2144c5cb0122150c14488050eeb1e6c3ba51cd83d207dc0ba51cb8252131a8e4c05f0499471e29884c0a38b16842ce86faa38708340ba51c1856a3afa8dfc41b025213128dec41b098946ee2c480530b5e01d4406c80d0e571fbc39551b9a0ea41ec2469084a36f4334868848d21a544c6111859904911de689887788c93038416c458f8b1e192419d854304721c8c40243a187d60e828dac187039946ce2ee80a9053946c637f86670d9546be10780cb022d0ba61f782e8a35b0fa41088400a3573b4476f82ab1dd9187630e86190ac510862068420a353087c048828aa34f3a340808edca24f10442e69127234546961f5864f0ca60e728d1c21f012e0a2a213c571084d1ec63f787b0a34315fc33a51138f661d0e3cd87429003153c2a886bc8ee3168c889473b827e06920a5c4ab04121c34294860b07ce03841be87f10fee2124410874f0ef2211c39d881f233e0b6408381090c5a18bc13f858b00a2024401485cb0ace0a2c3b987710fde209c38f88010eca001c2a1823902961a240ef86e102ee1a8c1d0519f8c160f9c07082d6903720f441f881aa33b03ac08b43f98e060f8410583c307f1466e30585e90c59466638283f6a32f14a438684ab0a71465610b8406a32710342b884228237105c2998438822b046c0f28114a1bf464c2bb857321bd464e7df856f1f8146467c582551fbd132609984c886870f941a1518f805e108c03887278e4e1eb28b4c3e122d146360178422a317105c03280f7087146261a39112a30f00940ac82f906ad46163ce918390921de28c0cf0504aa3c620d1c5290a72068c8bfc7f322fb20fc3a3517b842e45e60758118a2ef3e447f282551d2d092e111824aa227088c889440987d210228bac217023545ce0be84faa2e3182c317516f8c1608bc16c449f8a6603dc24f516d8a52082c8b4853922d71e943fcc7fb0ff145a610583fa868b0f94117860b05b207741a251678d6206041c4516587d61ae430786fa83a3196c0998300839f073c0f081d0a29b150c8a685f0a2c7164402c8432a2c309548afc22b00e645763ad872790721c9a8adc6150c7945660939157808606fc0a3515590261d728a9c2630455454638c87aaa29f150c8a6c811106e1ffa8a5c39303f9452621185f1228f1ebc409c82710251ef63de88370f5545162ba803909ba109a8a1c6350c661bea8a0c6590d760c0a89fc0bb0f7a20dc397513d8c2618f289dc1e503c60ba43798358a27318541745137813a036289ac59904da0d2c033824c8c83057c0fe463b8c761b9c320512d8b9217c2092c53f0b59048e092812303f903fe07f912c893f187c24f512987de0b9a884c5330c3e128a3e1c22722110016002800322511da6299849e8e471c8c3b447bb8fde1eea3b7c7c30edd44ce370862f108e44c642488188f6b20dc3de47198e321ed2897c7b5106e201a896c02d1f2144ae41b876e8f6f1edc3df48098b5e1c6e38d88088f6f1c6c3db51298b92116a893c45b0e421dca892c5f122471ef43e1c83710210b8e1f782e28e431c843e14763906e1d8a890c8270ee1447e0948146a23b1fdc88dc8210e7505660ad8159004944660aa81530049101e1f48406a22f038408451158c7a15ec31f511380d60932888c53108be127a625c3d10422101a5b5c78f109220ea33ec3e107f119de33e85490ced2d965b2836d06be0dac5b54b6596ca312c1b08b7e96cb0d8c1b78b64a21f3b441599014a21b3afc7cc82ad1eed442e1598eeea213049c3298300a20b088c00c8553049d42660f281ed039908ae10d822a9f3b3e7484c91051f720c2484e4f9d9f3a0c7c183831b1f55440e881831f06363e6a883c6eb0dc6061c1cf5105861a0c8c7cf51019f120c5c8155099a2023e7684c831306523e7284ccfb3061e4262881cf8706524132880cfad212a0c5c85750ffa0b6189482c50fd80c6019c0fe4eb18086051a728d0fd1ca200a40168eb09ca343f472d80331ca143f60158031006e394a87dc2b505563b4287cc2ab05623dda87bc20b07ed) (q (ReplayFast.packedGroup 6 0x4b52973c60b01c21fc43fb91832236207c96ad19f25aa041a972c735102d4b8e1409006a5c3183424a52df8d6a0e7c32ac6550df54b7610892db8e26101a96cc60d05ad4b5e10891b4a5ab0ab431652d38e361d6a968c7a50ff214ea967c7210ea94b361e287050cf94b2e0708106a593147c963c7030a714a1e14686e30dce0e840f69286a58b1fdc40f911b0fe2460c070860b22e2192412e8108a5874a1c37783a0a58305ec95fc6ab07154af62ea8298a5771c1495b52b98e2618fa95bc67d0d9a4ad6413879ea56705140a18024a563185494e52af85020e2a932c18924c948fe91f862ca4431c349109196a55b114424a461985c60ba430c829ca5571d843d952a9a23a14ea953d1830e6d4a960f98174a54705641ac52a181ca125a94fc6bb0a154a762e0863ea53708541bc8408a53305e40d245fb8bf6158a94bc68d02a213a294ac5fd0c754a4e043821302214a46255924aa51f055c1ab52478c12491a946c0e124b319f492c8106a5131ad4944528b81d20462944c18b05f60e8a943c28d22514a162e0863aa5071b34422c74d10894a060458114a4ff0604358838aa4fb060427d527b82ae0d6293cc08923f949de02f824aa4eb0a6414b91b30be6030c2425273a2a210c2938c2a71fa949be9108538a4db1664125526b83121422934c6090929499e35484faa4cb117c2845253840a494a92dc0cd041e496a931c45f093d48f6355884b0c160a0440c91830f1e48f416b5261819a045a92fc8230c5d1b5e22f863183261aec284462b8c621b5c315525d8e1e19f292dc0ed022d496639e87a4a4af03ac89452558e2219f2929d19724a345fc0d3524f8ff21e02926c0eb2461492e388867d249345ac29c524781c61252922d11b021144460769110a487207c317524182f6069a412c7a7104948fe919853aa47b076c1c5523b82fa1aa491cc4b309f148de304862ea46b14e4919c7f9104548c630a9128a45f187c894522d8c1a0b62915ce911d3e137472e5229a2361d22913c3cf0605489635484f89037206c36652238fc6139a910c6cd243f209c3f9521da32e486e88e8108a43309747cb47758eea1d5a90bc7ff0fe10176108840880b7016c02e81fca42b001c3aa52138af6170a908c1df100547de083862d0e7e20928f5c57b23b547963098636a3ab038c08451c19f1615d47cd519b8e06147c8fa519989a23ca28c7c5fd22b5463640f862ca30f185417251738266196c181516d801200540a351618d9615bc366414b87d6052a8a4c3ef23ed0a2610f8288a2770fb48c35127881a4522173c22305cd43de34191ea8b1f08742c741a3840a068a428c40d231d213e0169160909b14ac8ea45378e1214da425c701233521261f0916c907f14ac8f2483d812e449a41cc2b1238119261f38648906f0f848cc4427881a109a417c40d23192086389863c8ff714ac8b947ef83ce44ea1fdc3e107f50b5e1f382d6850f087c143428b843e0a2a3f5c207222d14e62948538885f103c2174433881e10ca11cc21d04710b661f382d888b7104422d434187ca0d0219fc3e5067d0e1e1f1838685ab0f9c16a47a987c243da1fbc3e107ed0fd61f083f487e70f841f94423881a108a20fc40d083d12ee20984ba8863103c21844f78a5613da27dc52b09f51256297849489eb14ac27a47518f521d423d3c7a90f4d1e663d487988f1b1ea43c647838f521e0a3b6c7a90ed91cfe3d4873e83bf1fec0ef474b8ff61d2a3e6c7fb0f991e6e3fd87ea8e7b1fec39e47618f361d8239ac79b0e691cb63cd872c800f1fbc00347338fde1cca40fc821103d1f2e41087ca8eff20843bf47dd905e1f723c2c82f0f091f8e41787e2904f20fc41e47e9907e1fa23edc83f0fb51e4641f87908eef20fc3bb47ff90921ffa38fc8490e3d1f9e42487e68fbf21243ef47c790921f1a3c7c8490f1d1e1e42487868fab209c3ea47c1904e1f02398c8270e611f4e41c87d28a8720dc2a14717906e1c5a3ecc8370fb11b8642686e0908f2144370480590961b82401c84f0dc11ffe42386e08a871ffc2a14757900a150a3aac8030a85077e3aa81de8ea71d4c0ef47518eae077a3a7c75103bd1c7e3a781de800f1c7c003471d8e3a001a38bc717000d1d1e10285290a721fcc41f874702f6069441e86ab0d961fc4424878f06320e261f1838887170f8c1c544f98a5613e2272c52d09c9139e29684e689d314b427444978a5e125a22cc41108b11176208845c88af104422b44bd882612f28fac5290a6d14d629485349e3b082c78e51c9844647228e9c22523a5472e20d91caa313168c8c451978412465a8b4c71122d1468e2e691a2a33b085c8ce44c98cb613228a2c40d228945061139140a2cf0f8c8b35163881e458a89cc3ef22710b961f782e485d70fbc17544a38a66128a14bc225052d0a6e112829a8533089414c45038a62140a234c41908d11276299849c893714cc24d44a18a6612821aac3ed06a90d661f6835886b70fb41ad44c1883613021d1c3eb07450e761f5839c87370fac1cd424d84460932124c2230491093e111824e853b089414e42fd844e0bf2180c2270601130e20d84c2848f088c123435387da0d4a1abc3ed06ad312e1f58c4a860b089c18242ff844e0bfa181c22706050a7e112829e8873105c21c44c78836131a201c3e9080510161f484048803) (ReplayFast.packedGroup 6 0x10c2a04c09308b5374e0258dd2a7e336f4896c47b1bad387e2c485ac9ad702ec972912c8f6f1edc22d4d138ee61ccc9ec404b9b1a0fb41f7913104da012c6898d6f1ad634ea689c04b1b1a0fb41f7913104da344a68fcd8d054239346de8dd71b3e11ec1528d2c9a274fec6898d49062a3782689c3212811341601b93f11a09012e6b3804b06460fb46c683ef226209b46da404b888e012c6c683ed07de44c41368d771bf6387c3e183091bd1012e6c683ed07de44c4136826f1ace012c68a8d1f0f860c24689404b9ace15e41f68d8d07de44c4137940b0b32093c025825127e9502e01d802f1a0d502618493fb1a8d35ae18593fb1ad5501e3938424a80b0b3416194038baa0a7a9ead3d504554ffe3dd87548eeb17343ba91a2a7cf44ac1454e4d87d60fb41f7829927ce0a5a704d3cb0ef21922628c36518a137d69fd8df527fe19dc70f4df59ace500c6fa83090cee3822717c26b279d3826726803b27d638bc704940504d6347c02993f5a7ea108a726c3ed07de094412493cf0a8a154433d8e4d04c6347a6fad3fb0cee37d2a02c3ed07d20deaa01d3fb28030c5c6d853ff9aee0c5c6f453fd80a601d29fdc3eb07da0fbc17f82fd0aa2005412753f9812202da2efc6f107d61be41f683ef05424fe42a785df049e004c14b53f987d60fbc15082a70532367a9fbc5dd01520a7a9fac7b30e5a01d29f9c5cd08b54fc6016802b1a7539062468e4109da38f26abce410336355a9f7c1011b9145768ae822aa7db14bc07281dea7d70fb41f793e98b4601ac12753e78a9e004c12753e181264f829f2c6250bdd4f8e04b85cd08b94f863af873301754f7e3c18846a7bb0fac1f793d0a57b0fac1f792bca7b7194c17f53d9812202ea9ebc7310eb94f563af87b108454f4e0e08eb0a7a3027414b44338b12014c21953cf87da0fbc9e6c05f048d4f2e305862ca7930efc41b53c787c61aac3ff534b83ca07b49a552ab8e1e49661039258883f00ec20f92ab04554f16112822305c94f0e389929a8cab196432a53c18d561b32992c0251ffe4c929dfc1e50ed14ef62f0863ca5c3039497053bb8dca1bcc31c53b98a221aa4381820525920f2c9a044958412038c24a853aa76f033410781cca76b085420053b380a200bc03a84218e4e10829d8c1930d76141a9a1c7032685020607380e9004901ee040807b00494ebe0bd86ab07114eb6348835aa7571c0c2888538a7530f5420353a78412129c97c53a585d218643738c4aa5830f3414092c0a747147c0d353a18f121e4a9cfc79110094e7628f8b94a737097c7cb52838a3e4a0a9ccd21f0da14a0e1dc9282a72f3a3482482631f0d4e563fa87f7105a207c34f86df0c4d4e4e28c851719b94946102817d0a2649448fa53919dd60acc7cb538f9dba0acc7c3538d8d064e2441987f90fca14ec0ea84e6a46f16ac91b538b8d5249ba9c4c6830d35060e0c181c6825b04c409681fca70f0fac0c381fca5ff03d430992fea70b061c1d044658312119428446b98dc61ad435c91150ac54e0e65984a7156132262538c88a7031aa428886cc998708340e54cbf819a0452553caa719f22b0c2538cc2954f2a9c25584a9197d2a9e55f84a5154d4dfe30f80f709414df66cf82a51acd4dee7c48edf054a401a99dc15126754de61d4828124fd4dde1c5867d0f221e7a9bac09d26e7175414d5371a30a0b5a92ac20b24a949f6358927ca6df194c33c536d82fa145c39d52eb8ffe4baa9b5c0e30402129c9b4d2c926cf447408352c38e1a0824961536582a21a340ef878b06851d4e3a98106a6c700f406c5355a6aa063417e536180a208e299ec61f26794d7e17181f306b54d560e8935505fd4d762ed829ca6b719c484953598d521b329abc3171d3d4d5632c8506a6a71bb48a08356892b12543e5c7cb0fed4d4606b83d323694d3e0e580d707ad4d361a9868f06054d2e06b81c6a6930bbc8b35347824e0bf29a2c2291f354d0e8fa9341a43e1b2a937c70324dd4cfe20d84190a0940ae177902aa67b03dc174533b8d1a0d0a99cc49f236648ba99bc30d22cd119e23381910a114cc622f9330a66b19c409f8f62a3ef1c0410085e9016647da999c1510d1a4842998c6e30dce4cbe28481ed0ed131d635586a918e94cb61b984090dca1b9c98f532b908a069a994c7910ef54a0e0bd86ab2506069a8c6c5e909561c0c8cb92210fee1b6c8c65137808644da993c04301b11d1e28f8746a64b0a3c894532383da1422990c67115614c7611d82e505c61bcc98e52cf892e12542c492cf08b94c7e11d82e9263b07cc1ac531b82fe0e22943c3cf250d48be07b922ea63302dc98bc7350f654c561458051000e1dca94cc13925314c4e38d87aca6074c0c13953118bfa208296fc3eb25bd016e01f805b00494c3e90f91f4a61b07b408c530b886e1272984c1d9034d492e105924aa60f151c982c5570cf14c0e08c827d01d216dc12785630d1e44ea980c7e30fe94bfe21b84a0a5fb1fa43f944f5896613d297dc67d034e1d2c3d252f981c6041a961c60901c647da943d287051a101c0f081e525854bde12182f500494bd63899194a57f05ec95f52f38c1645bc3bc862ca5e3060c0c28024a5df062c0fe52bf87724afa3a9d11b0ea54bb611683588f931fa43e452eb903218b2974c5830cf14b5630580e10f9e1f1c39f87831032))) (q (q (ReplayFast.packedGroup 6 0x14c43128dd317de12dc5fa4cf799ee144c67d4d1b95424f6c6d04d1185660a946d6408f95424f6c04782a51b41023e0198dd50ada023c3d984231a35023e2988aa10a66174c234801b011e002c0198dd50ada1cd43b080bb045638d40cb82611b6635140b48d109b67051c6a54d1b954211b46df4aa1954235146b48d1b006637542b68dc71bb20acc6d9809322a536ce3788e3504c234440b48db69a3735ec6dd83291bbe0c3c68d8db2a7df1234a0151538a621d7c39980bb032e149271ac56d22a537fe299805300a2366e71591d11b3535ee0e185310a4935862ea829c9aa7162c2c48d3f9ac247446bd4d1b8ca64682552c20b0e220fec8b58f1c95432a846a24aa38a66162c2c48d3f23a2354a550c677015a07ec0f485310a663744a0a8e291bfe10ec2248113154238fc7138d1b091a040454f8aa50a1e2a8a550c6771ba250546ff8e35099a391405681fb03d210ec2248e31022634842468101154138d633b8dd11bfe13b471a853119a938d66e88677282a37fc71480ad1baa07ec0f485310a6605b40b5843b022638d47248d211c8a38c427693ee9c6b14c429986951c0638046fe84cd09da12346564dff9baa38ec71a869502da37fa71ace3b1c5238dc26680ad03f607a42998cdb1c6a05ac08993829c3338a46e64d958a66162c2c48d9523a238626cec5331b3a474471854198baa1802a0bd2330c5950560568480a827146c65e541199a2147c66b540f8a3a148467a540d8a362aeaa05cb2f0a362cca98bc1270605109e15693d9262e109aa01c0590b2210c208dc5310986471c00a855102352a862988533154212cc55153fba3be1a7a3a7c7e30e9d0186030811aa27f44fc22e53ef8202123455153e58a622cb466b851319b94f761be83d8a24f15c489353db8a6214cc9e7c0a90bba11a29b8c1270ca60c0a9b0c01301b14c4e2f086d0a5f70e341eb52d98a62132295bc2552765490e07292d8a2ab08148928538a29f14c4288851b1991339e2988ccf0a1e339a889d11302814516072860d26e138f63878609040e12a471e83faa25b1c342559197224b48cc317510580a22142720c70f07e938f692187a29c671cb49fe4e298a62388a712c651238d388e09484c28993106c2644d3583861492694cd3523a234a26fdc7030da137d65968b258a222c926f9c6bb03260e826f8c7050d524ada6f4c5290a36199429b8de5a3be1a6a6f0c37706b1375e98985ac9ba7453c9f24da98aa209326d2c29b0a9e092a6d1c567016e4b4c1154d8d82e205940fe4d898312142a6c2c0931ae5360e2c48053086135ce2e4845a809716240254d5d8b960ab48d44d59868e09326a8c58b26c135362c485ae9a930d1c1804d2f81261724892845a9a4b1c2c1fb8d3b0d35348e6b388171a4637a418a8d509a4735346b388171a4a34bc18a8d229a8f1c7c3ce4d259a4a35246a384d91ae637c26a4cd25062a35246b98d589a93135c33b8d5c9a83080c97d4d259a9234946a08d49062a368a6a4c2bb27b934962bc803b07d60fa46928d47084a1ecc3b08d4905420f5a692cd83062a0fac1f48d251be535262bc803b07da0fa4115830904a20dec6a44d83854e0c542bc803b07da0fa421287b30ec208ac190825106f637826b9c3eb07d207141ec4d4d9ace205c6b98de5062a35326b9cd67102e35ca6bbc5790076108a6b9c30f064e351a682c72b1a09358e2e585f09a771e9c41a4d2d8e160fea692c2c107ad205e40b8d2d1a7634923a0c7170e8134ee6bb83eb07da0fbc1f482fd268e0bfc00d8d3b0aae194c14f8d891ac635cc1ec83d7038a0b046c68d830d8236126c6c2a1058236142e58d2b9a5620542f84d739b1234ec1958d729a5b205c69685751aed355e2e585ee9a5b345c6ed4d2b8f62451268bc3eb07da4f6a687c01b05f934361f583ed268d34160288074902f0fac1f693471a860fac1f6832d05fe194c6ed46f1856608aa020c0411b624fec6c645dfa2aa17ba025c053281501066b38dd30ada086c37881ef1a0a012c2ef804108de11e42848817081e1624686822b0eb21d6c38d8d0f016e38cc2e485430c86192c2608e3c9a1f012c8968040902f012c020846f08f6177c6828d671ba615b46c693eb1c52389471186250b9217bc40b87610456094413193cf1a2d01066c693eb1a1a01046e04d0d9ba6359c6c6825104c637ea020cdd30082177c6828d670ada08ac3ad871b1b9202de2c486250b5901066eb8d2d03f2012c23684770bbe34146b38dd30ada36349f583ed07de441411181ef016e4f3c02f804104a2093c115854f0eb21d7c3da87331a1a02ac0128d9f01224f646878e251c66355c2e6812908ba390422d4d0f812236349f58dc11bea3712686c04b08ee177c6828d8d07d60fbc72682bd053e023c05d8dcf033e36e205bc5df1a0a359c6e9856d07d60fbc687826327de08ac3af873327f202dc686808f280534362ef8d051ace374c2b68d8d27d634ac6d28d0d1b52014c131810122bd177e2ef804aa6fb01cc40685ac9a3f1c6421845df883a359c6c6937d0bbe347a9becd8d054239349be4e2f8e564ff26fdd3cf1a1d37d62e6848d08b5012e6c68d671ba615b40258df49a3f36341508e4d1ace34ac1538d1e8bbf11ec23785df1a3d34166b3802d00760c246fd8d0502da34526fdcd8d1c5e11246fd540b891a) (ReplayFast.packedGroup 6 0xd6a920c205076a4902924c71124921ea2a2cc70d0a753c5638685349e1f36fc78a4dc39b863c3a30cc61903f9504e02994131c3d0e5e1cb81fca8af04bc0fe5455a25646a2a29c1930316131a9eac03b27a95146a198276a89f080ca26c3c5106d4f5e2528b4e800700cc00193d70455512e0be932b26b15126a158508835704fc0d4c1a903a606aa25bc529096e4b32a23c17b23d304fc8f454458a3e454c8bf81aaa8871c0c3a35441a3a2462c171543f8dce4a6aa1eca4b148250ee2528a489f87019c1264fa382c607f2787cfc31e1e0c647d1543983260e8aa1bc06b04951c9e3938078a83f019ca0f543580a24ebaa19d1d1089d321e64384a7194550c61fb942f9a761a7a6f2c6671bca14eaa16c667277110be333842e8c3307b430c82e2a857064c0c483dca8530e3c18154278e4a01caa12c2ef1c39508e37f86670d354d860049360a83b50745e0835f17b13e9618c8fa4a8430e346cc4f6d86323db28b1c72b0ee51eee3b387bb22c5507e1a5824ca24f00bc89352d184164b42736c02b1cd918661c980a50c3150761b1836d1775506e07691fca82b3c748b587a8a5a31c4496887a8a827203403953f9842e10229f6cbeb0cce2fa23b2c01b01b102f611d8de081731cc43b24003817a000c05c53af805e4eba5f0c4a717c14ebe0398727105d20768ef853a8c4f189c34f882d10394ea607582e2a7470efc5aa539b8cce0db48574bc397860efc1d38bce97872f0c1d98bdaa72719c43368c029baf375c21145ad8b1616b29c5cb81079a2b4225ec347097a35623bac4110ee94c969e29324a6cb14b49b246b98dde1ae297bc22725ed0a261568288a277157489d4dd3840e374a9bac035084537a637f8de8a66b14449c5441f8af2107a24ac4a7092938263058e08a58712a496152cd840a4e8a91ec3b724794a36103928ca29f148499a474787661d1a6f5c5931bd536b61048dac9b27144c6c946f180661bc205bc567016d339e8a78ce6a5930f9c9f652918a264e4a932c209252148ee28b923a909b145c42645378a5214da8b7c3e722dd488638984088483056c1204e35805a38d26a8c25d1aa137860ab8de0a39b184c250518587724eba232c52308c9456610192cca2a7081496450a78a4649921a2c3690d0a0d123d4c7110f51428e15f9374a143428485189a50756233a851c3ad078a22c2850c985138a0ee445a4f67844e08947a1c3d71e830f7c79fc1870745392e09181469c87147c9104e2b84224ea270ec6850685386604e80992251383629c87cb092d381e31d847b022937fe0c485069bfb0c841928e7a8cbb1bcc377865d0c2137d60f581e30391175e2eb84689bd7173c2bd85629bcf01940fe424184820d626f1c06f272e3766132939a9ba70fcc8c286489b8f371c18a832d2145371e7ae83171e81370e6e18317062a3d6a6e1cf3f065a42826dfcdbf214e0cb47a14dbf862e0c547b34dbba38a43f41264db38caa0c0a6d7c6170ac536b607084ab26ce465a424c7111091366e07184a90c12125a6ccc09d0539365e10884049b2b18248964d9382fa363a6c8c209094e4eaa6c7c205034d34fe38493889a531ff43d391689a3738ec9ed8dae9a330cb418c8d6c9a2306fc04e82bb264d02d60cd80b49a170e940e34d0397062e3c2528b909a0337d45934aa3863a35d23ecc38d26e11d3e38492508e8732c466c84a7155d161e7128d808b0b360c3dd875e8a8314cc69f44bb824e051a030c1bf264d01362c2858b0b12013468580610b0e35143a184bb0a8205a468e47438b0a162c2c4804d1a1601842c387431a3634723a1c0611b25161e2c58589009a342c2c28d971a220c5419084bb1b1e34722a0c3091a2112f600a8300809b364468185890b1601346cc8d9c897714cc694404d8b12162c6c8816d1546366c6ca802f1a02161c29e85410a4e389468c84d3024210943d587b30fb21d0c39684bb097a05040be804d04c63442026c07900ea0804027804d0e9e13a26c8c5890b1607dc37a85331a3a36b46ce8db31a8a34441848d1b23a20d643e18d909b6701bc09b91cc9b3716242c5843b1b36347468d83211a21346e2c4858b0b4a023c6a28d1b1a220c2418d8deb22b238326d6c3231a21366e681843b0b12162c6cc8d9d0b0619e43298deb062a34426ccc32d1a21340e0b68d449a0314cc68191d11a01364e6cb8d8f84d6017c6ac4d5b8f5e354e40985ec9a5337ac8e88d909a3314cc6cc91d11c4d342e2998d1923a2342a68ec5331bfa47446c94d1b8a6634a2688c5331aa533de04e829a95432a84184831b1bcd2a866fc830f1bc5213ea098cac813f14c4299809f08d11b167278e4b0d8a385a3adccf71679023e0478d688e67146428f8cd0896f1d34423442f8cda3382047caa11baa023c68d84b71ab61ccc2178e291c8d1cce299858b0b12366a217d3db1a2200cc2178d1d1bfe098c71a875f0e5601cc0808e42885f14c4299856d27b634446c787190066213c115875f0eb61ccc3d8871b27f2108c2d68e1d087e390c71584a9095610bc65d8da1896632ba427c261109d363e9ed8d11006615b43ac822b1c6a098468e884f82d2381a25bc4b71a8918e6028884e896f346c55093db011e34446ea80ad0dee1ba431c82c71c32086c2b685cb0a6636846e191d11b1e162c25b4da18b96162425bcdcb0826)) (q (ReplayFast.packedGroup 6 0x280425989ea9d8343ec15a8ec1054e3b4a15ac2b305693b266478b110a263232762c05f1d5d3b0e7618ed71e960aa476284d11d913b5e15782a31dae134476c4b47968e2d4276ac4d51df53af675e82a91ed13b0e76182a3055e3b52789cf131f923c5a789c4d109ba3c4a865d0cb1ffa095c7dc5199aa3a46648ec53d7a7ae3ce426b8f28a7af136c26c906ca1033e4484082571fc948d61b38b668c4f1a142d586269e2b1c34a0b8f148b3b167412452158e1a48d43164f6f9ede3a328e0cb4516a60d9c5a050f5a21a0a9c88750dda1ba423a15ac2ad056a3de286ece9d04c63e625a3d3d7168d3fd67518ff304ba42b27bfcf7f24b93ec65bd8b6906ce2e8a7c1c20b040a2b427bfc8252a053dee04b93f29ee709540394ec39ef60aa47614ecb855e0a8c7654f4b9f063dec2688f7e95ab143c56a4f4980b2485205ac09101693a965f38be5094a2f72743cf491e9a13447a54bbb86e20da45dd4e7d84be39f273fc56d21e9399e7b98e7f1cf2399c12d8e6a9cff39fc13082531d0d39fe73f8ea49ee73dbc132825904be3dca7b7cff51ede09747d84ff584c609547fa4fcf8ae215ac7e750b58ada15cc2bc90dca16303ac9054eaf8b3a092a73fc2571cfd3ab62ba88509d5747042bb857920d9399673284dd09a642d2732d0b309aa42c2731c05310a139867558e611cc613447324eab9d5613742698eae9d573ab426a8eaa9f93134c7e455218e5a01c2a8dc2a71e41486690c8e9b2a3639a290cd52124323daaa90c26304aa3fa2a8fce9b04c239a2a8ed1d909aa1374832551b84c6095c73e47bd8f7a116a7ddcfbb1e1a13547e055199d3a39a41538e88aa2f420c153900eaa2b543c4289190aa27404c82c82a31f2d3ede1d58fb6aa230b74a604727905e00bc393550f80a601447f0550d806e3982810c57121bd405680a9020aa173e5c80982a7211d43e680482a71f15405687c901505463e62a84c2a921f64052810d00720b60a9c7c44fb782f6350277ccef920420a947db4d3b8e1634ec1fd4f5f825a130a7abcf5f09a23d5aa83c5792869541638783fa86831a141a055038e1e18b28ccd1991e6148ce919862aa47f1c3491f550184161c4429d916b24a953fe387862889cb1a0c27254fd819e120a6f2c7091bc951ce0bb9472a9f7199c40ec709103a34faa67c6f90dee176414f94cf014207f270ece1d29f307641c454f7858e0e3416654f5811a09caa79c6650a364d0aa78d21f236134ee69d869ca9df34eca1154ed8bfa532aa75c225058553a61e58a9c8473016411c54e78b824a523a3c70d095630443a38c4096d72dac95f54e587620ecc58c54578e16515aa71c3cb18f5538633386ff040e0db49e494df9a764e22632c6a918c953760468276a9b7082c29d4c0b86be302a9eac57927a938363818e0ca9b3199c3368ab2a9af0efc1de8a34a2bb457403a4a7b8d0629eaa6ac43700d9515e37f8ca6a8531be437b86f306b607f4a2b9428a61f147c98754578df21bdc095945681570a4405554cf814a533aa69c59b08715346076849ca8631c2ca18515f805a457aa67c5d9053d0906120913aa99b0e9c1de83bf161952760f1949ca997089416354c9819e04529d7c571275d4e6e50983bf2735531e6478ca7229e2c4aa5dc6f90dde1bdc37394baa98b1be437b94ab813602640fe46198df21bdc16e82df0c31452e37c86f7295651c48a554c38012002c07c438f825e0e3c17e54c18bb20a6aa5fc439089d52f605281fca977471412754b98a3a5052911c7f50962488aa22c205288952463419490a96f0234a5ac5c104f94c4e28f87090cca47848ee85a50fe618ec4139312a61b07849864611804600849448610a96707b41d154b1844a089c4da943913092dae5b593c0a95f03b40458118834b1aa428c817d034952b620d93b1140d3c4628f8f1125992d6e2888b5aa957176414c535f844a088c113935ea9530ef49b654a784060ef41fb54a5844609caa51c209094e14eaa50c47d0c7521162a885570c4106960d2884523612b8e1de83a715c5527e33a8f9c82b70d5c1aa815b049552760f98118a8df1484a3754758dfe0814a3a549b82f60ec439d54998b9e1802a4bc223044e0d52a4ac5d919ed524e8ef869ca8eb0f2c28f866728ea47d2a48d3c70d560ee441d86ca8b27164c2e1548f811609f26d7c61b1b5d523637f86650d35522e1e58ae4a65b08f403647ef86e64cb411d87ee925b24cc49a85628dab24ac49685628d43089411193a88d3b1a8436a869ca9130ddc127548783120722a42c6650d95520e046827ca90303e40fe54778cce1c24a3b547f840a28a2a34c5450b7651a4044858123fa113c0748438a8fb19c409f84dea8f7022408a54798cda199c5ca54778a6a51d63fa87f3105a209c34d86d9236151ce258850aa8e3028414d546f8d9621140d2546d8cce19c4615546b8d560e1a987d30f278151a62dd863aa41749dc90554678312148c28454658e1214eaa31c01b002a03e2a30c5f90c7551161e59444a8371c243338fa8a7330224a0d51e78a861c927e8c15109cd3ea628f915307964e627d2d1e70a71296625584a514b13c468bf91f49e1f1c245d34dbf9b7e3c3c7d48fd09b8f371c7e38fa51e2137ee4138dfa9f530c641968fa8a8bf1c0c28d91f4a8bb147c1e294148c4f1c1c313545b83d6) (ReplayFast.packedGroup 6 0x283a3fdc7fb0a42147c4f347fb917a146c46247178e2e1c9403a47c9a4d21f243fd49b38d0626caacec0ad0905566e4e389bb10f6564c4d584a72b3326bc2ae854b138619ccacc546f827e19c4a3744b58e2e053425a84e6ab33199484255978a46563aac9c61f2b2556564c386a9253e26daac9c417083203dc25155918c26126aac7c189267d4a9e9d392a72485563606b94f8a21303dc8845107a20e47eaac5c5e108fd562620a84190901561e3b8933ca90f08349c350fb842a1c4c1ba84089f570834a434313875a53ca188c31106523d12188c3111e2e0c4c783431186220cac7d54ad595aa43ea327c64f095d56161e98f1e831f0dd48f140ab831e02aaac1cbc92ab62efaa26c2050a263e92937c3ad27813f0628f820524dd029e05384689e7b3cf47e04dfb8a3e51341e28dfb0f3d56062e785d10df55206a559480aaff146c5c9557d8bfe17dc2b152ef85b64bbc6b0557ba82a2922abcc6e508110e5e30e85630baa44a21a7c34f072d42d65948c9119b251746704fcf89fa14925f0ca6317c22fe27dfcb87094e2e827ded0b51f9e3efc2b38fbcaaef0f548d64c77aab631daabac3cb18d155ce3739256aae30af49b94035806a55be2b5858b1bad55b651f83671475553637286f30c7d4836389920ca9a7184ca69550981da54f2a32c2050a2614e29d0c5d5057e366299dc20928c93f0e0ab8fc2a3570e94a8491aa907320e47cc82af1dd9427e81c83151e713f0684f8fc09a27344c6ae44b9842a548a219c3b305de4d249d0933a8827014c20987190e2e12e421941958a02065284ec24d2262018c8944f3b862e0ca41968f3a9e8b3d1418a832721393d167a8830f1e89512e1bc93b4834f05ec1dc81a6a57f1464a2552ada99a5394583520781ae07323c4c21502e610221c3c7a50f9a12a430480e3255a038c25487a50f461cf440f81071db202b42f08484867f0bbc3fa87f10f121e3c1c4838703b209fc19f822d05c9458632a83048d1712a47bf42898f1e147c355817b257e0ee49e393c122c24b34344868b051104a6108954c8247048c0a38161240d042e01f8128820b04140eb810a8fb747d427087db0fe555ae29c92fd09f555a63898402aacf129c8a9556586323e6aab1d4372425558638993f89a3334f468c8d8aaabf1674898863eaabb0f248c65233895648cc8cb555b87663872a5ec297014252f28b4c37122d1556612982551d1939f673e8fda8c5317a438083c90cce18a434e52e78c16449638682b909564492743c70d057212ac97344ff89fe1302732ce651d0d555e2409533091155560e182cca13f3cf484f83151eb1554e2a785470b8555462a9854b0b85553e2aa854d0b850bae11282ea86630db41df86670661177e97881c6833f15cc2ef86f0833b067c759819d1dbd3d2610e8f48a6334c6441747bd8f7a35da70ec36305de1a143558e1d1052508a70ec7870f1e3872aa1c51f040a4d0a314c82b1062209c40f86c90db618a28b5c2b922d654123f4c515107d1f863f487e083230644aa1554d87aa4b6a995d32b0d95552e10b8400aa934ad433e4ddd8cee3772aa2c193253e1314aa255478326551635d839ea14f1aec853554188325502aa1c18d004955062308562a647126c24e86ef264554fe0668480a53f064c94f46b78d661adc2b1553d8c261da2a9dc0ed094137766ee953b0a5a14a4675866519d154ee2968529199554e63e987be82ff01cc39687d6825304a40124095a2560254145817f0e2d4d76a2c930109d1492628f83c524c943f610592488bf717d42fd4fa1a1fa093a79ecfa1065a0c5c79e4395872a4d727d0cf0d06323e82077c615227203bc17254df8caa0bfa3d7c7af13e219b450e47af8ce2199c4f640ef81de0a72327c7d50f5d1936327864d0df50fee103870b29be0feaa9bc201079a02cc0d355358d5214543635341840e0f0c33e522d873e04d435d86b5098145c6381851b0ce21aac9a08534a2df03949164ef98c1a08bc3244ed98c1212a431642b98e1a0ae23bcc5ab0e0e03848b8877922dd12fe38384ab05721fd43fb882d103e1a5c36f862e85730824255853a80f308a415c4077897e142a000c079000201da12dced91df2098412d8f6aaa67174c234459f8b3e1beaa95d4792a5554c60a2814307de3ffc0fe8185256554be2d58dbeaa5b4f140128fff00be0ba2a95cb930ce22eaa175c22305d554a61038f7ea65b01fc9964c6387660efc6315527840e19f2a92c515096643c29efc52f07ce18349ef82d8aa47055c0ba4d3b840e34eaa8ec66523714c162bf93050c0153e620c84150ab2152c300847ea8af194426053d7a7ae419c84684dd1e6550de2a2854f0c013b668248ed91f0d505ea1783faa7e7174430043438f421e743c4878f29f20d0a9bbc0d7039d0b2605682c8a5e71bbc371863ca543055c1ad525d87520a04387860b24ba0b5c0eb81db26ed49763bd91830f221e741c581d324b947662bd854f0b8545563869154833f066c0cf8f26a21f1c343818caaa21b14742878b30a1f72e6c5d2851915ad2b5628e8ad4a1ef3bac1529012a043143c87b4fcf8af23f3a7f4c5e120413f2638494569ed3183495046f18ae61bc27a5c5a3286d119635b84649df70f9c9794ef99fd2094c7cb4ed984ae3f6a760cec11df13b5e88690f5221e0a947764ed393ee)))) (q (q (q (ReplayFast.packedGroup 6 0x19d42d586672121121e1bc81e101de2324ac988bb0952143446888c5042a100446683a506c651da077c335090e03bc9e188a081df1c4c30a8559042204a4625922101de1584136863e890f1c4c00c85590aa6094412684870032154c128824d22720784ac988bb118a129c46281e525b60e94910835d0a1a2334a3b88d08e770b94acd81a503c214341f7855d0032152c00f85590aa61cec432886d038a0f441ea829d10d23b5c300861501de48c429192b903f61af41369143069a0932436c86d10d20dd42ae854b13060f241bc867512fe237433382291f7121b6943812910e621b41ba897a90e70dd44bb486da32e1fcc4138375130625a44bf86ab076646c2434c375120d2196108854b0ab24884abb86010aba008c00f8559235a07141e8829d06063b5c3a289068e77564c2ae8023117622bc10a87ef06ea488445088c909521cec943878b86061d1239dc8c911a2152c2ac88a90c0208a42f48fc485cb566c0d28865250e0784ac982e501c6277c4c5873b2ab6276a172c865250e078428682e50e7708042ae802306061cec3a2897f130625a437f86ab077251bc4b74745842a0dd40ab957906ad1cee0118419083605dc0be817b132e25a4285837502ae4d4a172d5930e8a4a1c00c85530832106c19a83e50e7605dc0be817b132e269c4c5850b0d461b8c37789a3253647e41e586ff0d0a46c41b18667049a210441d82e5105a1ffc15e86990c121694900899e8e8b14a429789d48e774a1c100959310d21ff439d8151132627ec1dc8e1d141e559c4ed473b87ca1c7c0ef87450f161e5c43689a707961cec4c7486dab5a28741b1942490d30f9494382010ea205444fd89932ab627e2432c1e10402564c2ae854b0ab2154c432891b127a14bc07188690fde241c1f286d5094e454c3f8886d0e3e0544491486d8832106c0be817b12524a7c487486983c2219449e850d0aba152c2ac85530daa2364ac9891b094e21a44988d950b5624d2434c5530ab2152c2ae86d50032106420d90fb125a0934077929f285a24a2432c197003e004406c81e12b26219443495a111e121a60cb801f0022036443495a111cd21a605984a71dcd21964328713256121960cb801f002203642a58559082a10643008482851348a46c941e1911a0a24448918f0512224438981e1003e1564432829d246207941ee840690cb078420d84190a074a7c292428985122252205c5e927810a2628188770e1a14340f08865040a564c43f84a50a721fcc413917d0fe2182429782cf0816436443487ef10e60a2444c450383c22194943850310d943662d591548a07106c20c929f111205f41e391e911050786ac9887f0a5e143420c841b03c221cc1f288950e121a1428188910c12129487787f10ffe1a8c6c490d8a1df1c2429a45038e26312c8fd85031131121e0948c4b01dd078644a88850d061c243f788692b2621fc1b790fb112212942d593fb0a690696acd81e1090e43ec0d250998e2647e20d2c4870e2647e444c8895090e2234389855d0046152c20c841b074a140c94f8c4b1112567c43283010cea081433381a51f9a0c548524503874a21cc70e8876890f564c43f88910a06121caa84503912a2244ac9887f213216ac43484878fde223444a87070a5e21cc1f286090d0a140c3ff87f1094a121c29a45038832106c351850321b322243548898890f220c243888ca1332234441855d0a96105420d848721de4364268867921e5121e28e850f10ca563c44441e1ab36121c0f049d993b2283c3868a1493b31c1c3848a0a8e93556c4bb448793b21d24ac782110aba006400f85590aa6121c30a87131896102414e86bd01de507c894824d03da07ec8a444878f5e1d244ec82110aba00642a58559082a154c20c860121320934339848724d20dd42005269ab1e49a284cc7490422007c2ac90990812100437383d1259942663a4801f274a152c2ac86010f5e563c2ae8415083219ec99f9099037e121a99fc1ed042205b40e552cd853a0b924ecc9d90f5e15742a582110ce6563c1bc840124d306fc84cc4150832106c9eb907b211a422427689e293b3563cac9801f082a555a3a4c3d52896035c71586e704220f5420080190aa64264174837504990786acd9593003e0044ac480ad01b24a1cad5926913b207843a492f9231e4b3297cd5a914254b36aa888ff143228742d5908a8e93567c3a441e183c20aec99f518f8e26463a3a4c2010e92069c4cd936b13151d26100874922fa446c3f9915325f22752934d287015a564c4ec92692b5e269c8a987f322fa4b341d2944aa59b4b346c995a4ab5f564c4ec87ef0402510c1d895af0a26364c3a2917d0f1e1fcc9a485390e1225faad7c4190836281c94d86e30a0549a63f78201250e02b44cd8977142649a40d387450f1e56b6177918493b3105420c847f0bfa276450584a913a9276625384ab13b156aeac988bb003e0044ac480d9082a106423f80ad0bc217f446492c311894cfe20c841b267e140c0f686ef2251078620c841b267e140c0f086e3080d56a62898a069f4f3f347d3830d1f5d40ce819908d062e3e52ad3ceef1db60c5c75f5149869a4522ad2c99702ee4cfaad1c609247d568605982291d7d49a69439268ab3f567c28c851f13fd567e4628511118149a63f79269116622bcaad88cca4d3147c4cd89772ab6) (ReplayFast.packedGroup 6 0x27c481089fa8d9b0d9c3d4401184ca00444f888cd14261c2410286cc919b14745094011832e1fec1dc82650dfe1aac1be855d004600442a987af06061b2c70e884112de20b434d836d0e8a0b9a008c55d0a9619cc20a841b2332065c00848958a5a52422a9c55304c921a67658ebc8d9b47743f9917d293518b62598fd08aa71a0c4f04265941e27b420a84190d9a28544ec88cd1406143c4df87f7103e268c132895f0aa622546d689352795154e4d189bf0fee207c3668a1510d227642a9862c84cb26fc36689d9142a21a44d187f7103e18b44f68a0f0d9a285443488cd140626fc3f887c70fee446c40f87fd0f4e268c00c959313b6099444a85538bc2154c2f48a1c8aa715742a58559082a154c20c94fd12590996105850f2a0a540c9d380e31b3644b40848567005209948dd49a38d9a285450784ab134526fe50789ed119a280c28786cd13b2285415c853513472254252833f13b523364d195971199268e5078a1d0836106494f89a30d9a276420a8205077205ec9878f11126b1784ace46cd941e27b420c841b0d9a4a7c4d18a1d0d561c0c49a8523119a08141dc89b782f651ba49aca0f0d9a2874381841b08324a7c4d184152b1e233410283b92b164c3a366c73b13b6283c4f6801f082a1064501850f126a287438186a92aae11fc2f086cd10861fe48ee94a3119a033444a46cd941e1c0c36689ec926b280c2ae854b0ce6287429289b7143a15742a58673141e27b428784150832106c06684830bc217f449a89bb05ce4bd40e1919893771c0c1e18f1d243e4d624dbc41b141e1cec4ed8895094e26dc875867113d926de39d89db141e36443f98827094e1aa438189ed0a1e105420c89b70382120c2f086cc936f1cec4ed89ed082a105c20c89b709aa134c8db49b793da10544d9cf5d09a23d4a4d7cd2929b526ae1e8887e930f0824743498386ea25ea4bfc3bf06da1ea24bdc55d00461d1491393b492b340147c382a51db9250e104921a9263106420d87ff278e1aa44a1929f12a9240e2ae854b0ab2154c49689031261252e372927a927b0dc4a2e491b8d0627d248bc52d0a5627ca487c3b923dd240e48183e70c16200c3418922920f4a7c4d348f19a7e27ea345c6090d15239e15088e19f0e4f5481e48dd859a0b1c1e7829e91b31c3c31748c98c12182c4ea959312b122ee4fb92f5110922de12a8e8a91531aa438286ca9143024c0198579054a173421293e70f5522460f886fa911b00644a7487f830e0e6a008c0230022051a43dc14b09564b12434c60b0c12276cac9895e8473164411c45618bc243d219fc41708325342173c9c72b320b9c2f089bb082a10642b0833f10f5158625584a7137e1cec4d5433f867e120a243c20926ce14e219fc487019a22da173c9af1376121c45b833f2b1e26dc28882e70e06158429a87f3104e1b3219fc9bb0e06158428689af067e1b3633886c6867f143417389bb0e06210c3fc853485cf0cfc17389bf13761c0c2948487116e158400c894b07ce007c2ac841508321cec4d584a710f6033424184810bfa143414d8917135e1b3441d87ff1366270a366c41508361b34363865f1d851cee20b84192b210b9e4dd88690a1a1cec17380191296182c78a48699376121c45b958f136e144439d8487116e105420c953e85cf105c20c84a505cd1cee00c894b0c1621ec320c20909564852243c487137518a628686cc8ac3106420d86ab2b29121e19f89c30dfe26cc00c894b07ce106420d8529040a147c8fa87f10ff2200c9e39594867f00644a584170832180c306849b13550b9ea6889aa841f05ec1dc86ab28dd069628f82050e0648ec97e91f481df033c161401981de069400c88b708361064107929f136e05f44e386a913761c0c1e5820528de26ba107c0ef034a00644c389c7116e564c4d5801f0ab2105420c89bb288612944df924d053a17f4a7e41e191662344aad88ae8033157401181e1250e0c0c07580190aa61d14107824d27520ba4373919505764672107c0eb2536512c94986e70576495a0f0c1e1010e45ea0f0c1e124ae03ac174820f042e00642a9824d06ea1d141c6840085cb567c97c88d083c303ac10b86f707de1b9c9fc820f080e07841c986410c2a4a6c37393f906ba152c2ae8415083619d48cc89f1123e27ac4f682e50c51078637393f901d60fbc00c855305c607841738d590e890b9647489eb0b5627b20f0c2170dce4fe407581e0841f085c00f855907ba0a74ab9840683c309ac08c41a581de083c075926081df566c0d282e50e7603bc24381e10a1a106420d856110d24a1c1ea95771c560d7437186e71b120cfca2588fe867f0cfcaad944b11c10cfe50a8a0f134631d48cb83b3067d21a62ae833500460c04434893d126a556c487887387a2441a434c54b03c215742ac86010a4621fc33d850d082a106c434887313e207048cc487f9432282c50089eb0792082435494f3142921ce2868415083621a44f8883923321ebc0e1905c90d317a41e4918d26b6279a2b0c019066a154c128824d0a961574011830103c21434ac98561045221a41ea95772aa248640b4867510db3cec7a248698aba152c2ac8553123624c436a80e30c1212a41049197225a1fdc13192448ac3152c2ae867b0f5e3e6a243c0ef090e1582432c1691b7d158646888a1119215742a588cd2aa2)) (q (ReplayFast.packedGroup 6 0x2e3c5698b7728ba2e5220bc711135d10562fe82c485cf1474a4d42e581c6129c90d94a284cb556473e41e18e0647d2011c66d06da0fea00cc02f27e9004600880191425004620d82e504ca199400c81e10aba152c33980110832266c4fa929f13fe12cc875401984ca078417284150a3643bc3fe87a70fea20b43d780110aba008c20c841b12fe0b9c00c8301038225a494f8973277221cc45741c18d0a0d8ca46401984ca078417284150a3643bc3fe87a712fe0b9c2ae80230832106c00c929f0f15006613281e105ca105428d90ef0ffa1e9c4bf82e700321fdc40f87f3104e1fd441687f90fe21ebc38481c10a5e105c36c86db0dba1aa4498848f291a0dbc476448f86ea4f0c4bd8a01109624a220bc375042a1b2c1d283c9080a1c4c4c18902882b1ebc17281e10aba152c339801104ca106420d89a7253e281c28790ef0fea20b4478836d06de0b9c47f944b13f60f44259852521e10cfe259830589ce076491241c185ca07842ae854b0ce6004413284150832106c18290d321d6132c26990ed13660cfc37f84171316275494f90ef13a214943f981c1104e120c2f09534882f07842ae854b0ce6099420a84170832106c39d849d093607b430186e70dde142c0b685251da607040e184831b2e17841738f1527350cfe20c841b134e4a7c3f08a06860b0b940f0801104ca105c20c841b0cca19a418289a713be284c94f9593067e1cec24d8a0712ce226450c86030a1e261c6d682091a5e4852172c01104ca106420d8553131e27c494f86ff13c614ac35482e5091e272c46489e6891f0b944f8841b083200444c7929f13c61aa429582650dfe154c0f089e70a2243bc3f887fd0f4e1ffc306894f12fe0062172c3e107ce22320f0c01104ca105420c841b1bba07842a9898f13e24a7c37f89e30d52279c24789cb094e0b9444188bd0a4a120405680cf24a20f3448f448fab2623241f3894e85cb106c20c929f13c6144420a84a7094a220c4f580cd090617842fe891f13760b9c1e892f483c3140c27984d305ca078424784930aba152c339801104ca105420b84190836149494f88b3133615644c5848d1eb605ac22789930b4a1a0c8f044f385ca078424784930aba152c3398011082e106420d90e1091a149494f899b13161ceca68853485cb123c13286650836106400889a7253e14940f0c7af091e15742a5867305ca106c0f090f085cb004420c841b05ca1fec48341e18a0615742a5867309960782247c48f09e61ebcac7855d0a9619cc20d862d13fe54944fa462d891e13cc3d7958f092615742a586730022105c20c841b0a36438c878848d0c5a1ceca68849d1da60794255887726a253e2316c9cd09662742279c4150832120406680d7113253e450984a70e76277a247c7af0aba152c339848f08364222247c5230a06124c2ae854b0ce6099426986cd0a1a105420b8419091a38b47ad81c10386120c86185e1091e281c4ff84a7094a222450092f50bfa0b9c1e18928891f123c27984b313f6377437f9535108620ec3fc87ff1236129c2528f1d11760b9a281c5030c5a148c3d7855d0a9619cc20a841b21ae106420b91b70d9b1d2425986cd0e762732366c9cd067e221436689f48e93274419f873b13fe2224366c4ab1da518b628184930aba152c3398415082e106420d958f0f5e436c8db90d709da2744240873b2b19140e249855d0a9619cc13284150836140c31686cd0e92199446894ad0a2e43543f0c4b313f51d2620a841b21b6435c27688c10a4252b2366c55d0a9619cc0088265082a269c4cb86650a2a436a316c55d0a9619cc0088265082a105c20c841b253e4c8c4d3898b0cca46da281c55d0a9619cc0088415082e106420d8503236e149494f898b1336156619f873b0a6b21dc255899e8a07004413284190836199428189a6892715742a5867308321ebc83d4305882a106420d90cf09a243920f0c4150836423484384d120cd075685e84d1218d007e2f0863680232334008837d04ca1574011801f118a22f418982e706061d140f0401f919a0754ac7801f13ce27fc28a8534803f0754ac788cd04ca007c4f185110926556c4b7401fab1e0994466855d0a9619cc1be8023003e156420a84190836199428d83132006124c00c8305053e4294813837f219206fc24041d58a1a148c0ea43138d56082c1894535919a0994249874883ab124c466826503aa14d44fa891b13fe25dc31687e10fd114d646682650926075449a955b12e1075648b8265119a1bfc35583e30aa6279c4f189e112de23240c089cb03aa1e94401860d129e00641d686cc8927099446686ff0d560f8c48b84930aa6279c4f189e1030223244e581d50f2e1e94401860d129e00641d687a906e20e2c1ae88e904fe4c720eac7f90fca1e6c8fa853524ce075424684e89193564c19f873b129e220c4f582b90c16485a249c4170836245c13288cd0dfe1aac2ae854b0ce60f8c20c8665124627d448d89ff0fd212cc3cd90e921c2200c24988c913aa1cec5054923919a099433286ff0d5624d44f9818112460edca7986cb041620ec00c878f255e2542491c8cd0d56099449180d7076653cc104820b110a0b9c0449174926b245c46682650766408434186650dfe1aaca7986cb0412082c41d888900324f1c19f89550c1a2742466c01111a2565c5098a0704ca) (ReplayFast.packedGroup 6 0x4bd4077860109251b461138223044a0e741cd86ed28b5124e1129014882b089480a890485930b241bc84058abe089c2a6949e8593124c20282c9082a088caa792188707063c45642c98926105415083830196089443388f311f6082430584ab0da2237c434889d042223046d682c924292306286851111d6062490348698d5608941dc851f02f6390c92982c98bc20b22368c4ab10aa032c1138219044a26ac0a591531139101624984150abe089c2a6818f2a9e19d420288fb11ee199c4648f9d02d21b42202c54d0abe19d41138f9d080a05a450d952f142d1016065822704463e740b483112196199c79d840512f9124e1c180cb0a9a156c11182250926180480a88d5127221ac4978703041212ac962919722a64eac28688a5124a08448d681892a9e072c0b4921889271c4c249830f11a9124e4348492831f089c111818e90d30dfc0658227003a088c112800f13560e741cd80d90dda07ac434835b118223ec11789809183032c46083cd045e22b2202c22f1ee10c3e065855f044e15341118939042a1014499867506ea199c482822f1fe23ff41878f748b1f0a142c748c1844e089446a83cd076e2302464c227044a0ecc1e588c191be26ac44e438394220e0c113822507660f2c4cc89ab11850e0e4778223070624ac20a8a0911822834aa785ab1ff5230647780cb044e088c117818f12e922f612a8e8e882b089420a438394220e0c50484938542007400792dd01b221da1c1c2a10a9a156c31185e90c02416a1bfc37f07660f24485437f92720ebc4d242eba886225a171c0d72995032e065838305c61a8445e88d1094e232444742e38706230406582eb044e088c11286a1278a461c17188670de6180c37386ef111e07b49af83a3253621d4112887904160dfc43583a9201e3e441538f7e86ff21e4438837f112e0d7c87e83ab8a3622021bfc3a50fc20eaa175c8c10196089c1118225278a0b8c37986ef03da4d7c1d182eb11be124c46d42eb81960bac9e286f326be1b9c1bf929b12d50dfe06593c504460894175837f044e1bbc17181ed07462614249c2ef20610e0611194f486ff50fc9e242eb8706082407d85291182032c2498223044a1c4417588e906fe22bc92a88cd278a0b8c379860301b64d7c1c0896c86ff0bac113822520620dfc80748e9919223cc47483ad142d23a611192d106ba53d2175c0cb07060bac1138223044a4f148c382e30dde52cc4ce48d18926088c112918713ad0bae388820909260bac9259255119a262408989cf0a222772466c50d070d0bae2498225074a0bac4c488cd121653ac16280ad0bc24b0a466c225119a4b0c15582b11ef9233611282a9055e3df21c1c0cb0926274c46088ef11922824304852f044e088c11286a1278a0b8c44588bd0de61b9c37780db03da4d7c1d1897513320e0494d89b887030f941138223044a1c3c1039031201e3f941c0838306720cec90848c9844608948c348c18196088c1129187118121be9378df110dd231638293409183032c24986a1118a230445e888f094e275a460c22304a22302462c0cb0d4209441118a09117a2306aa79080917b032c24988bd115722ac44548bd8196124c45dc4ab0952274a1d5c87910ea0eac43148b3894e492a457d265249622ae252887c9133147c9254825a9fe20947204889844e089479f4885875a242a441c913138a0edc4c242eb844e08941cd839d03da1bbc175468b840e1a2a437c887022621d23fdc3ad2a4d124e07b861f05d5032e3fd80cb092621bc4a9811307ad21be4b1888312c61aa424989470e0a21bc442867d0f3e209c444488d887a11fa442c493128e082c4ab48838a2a25323fdc86f0196240411288770ff6405243bc22526f51fee3fd886f8196240424983bb128d1fee3fd88ab044a033423d847512ae21bc82a90071f12414c82784a7012e17343de47fb88fa258c4ab851f20ad032e11287fb082a032c4b188ab09260f64446811312a51ebe8be879f07e5032e4ab80cb1106258a065c78b12821fec3f083a512c61ebc43780cb29d91ebe3558493128e1c1410387af0f3e209c43b86ca8ff71d24249894712c61fec4558203078a1ebc3d2879d0e961e3c4468953022625041ec9185110a04dc18c86d0911b124c4a382030f5e1e7c41383c50a321aa4444d1b112b922162498947078a080c0bd81a1015a53aa3fdc7fb0926251c1b6895c8ff7035c3fd48838a3625323fdc7fb0f3e209c4b1878b12821aac2498947075a256c38794cb0bc21b2443bc66712b91fee4b18493128e1e2c4a083ad0f52255a3f0c0d729d51ebe2498947077e089c111883706ba0d7c8f1893e8f17089c11283d310fd1d262af854d0cf11cee05694ca8927089c1118493031e24fa36ed54f04b5124e4ae84931282556c4b140ef844a03ba205c70108151b461138f451f71124e4b18227044a26ac455855f00421534007894d0cf6051c09f8671213e3c5a089c193092502fe0088213028a4acc04080bf02251b3e36886d30d9d1b3617a83a28ce7166413791c88c5b0e7c1cd85db19ed157607681188ab314fc6ad45538af215ac7cb4535807214d22a5d0851e5e0cb47c841218072048429ad1130849140e2e59126833b145ca074199833a0662279c2050406080454b4493844e089435d83a2891f080c100887888370efc1de8b2c8833))) (q (q (ReplayFast.packedGroup 6 0x1fc43fb91832236490c15693a68ea70df407783d705c717f417142f181960f9c4d889c10d06485c99d41a7834e231c06589d7141203bc1d28a170e060bc44de83d507a224bc4ce86ab0502490c3bd882711d227a2178ca09142e03bc1d2924b0a3627a20d3c88f1412275c50b80ef074a4dac28f80b3249624bc4de83cf2886267202ac17b040214bc06580e101de0e941f38219020e1d4c39b873923061e3c3e3917d248645bc8c292e1034e0684141805505e2146409e871d8e3a1f049f1496f815a53b245dc27711a922ae45d88aa92db48f443a4969a47a26624b3c57b0c0101a60348de692c724fc0e445dd8152177414d495f841a473c0e3495d86063e724adcfb906323e7a4abc0f50049255610494f292a70e8c0fe82db2411254635589b6929f05f4102956a8f7712ac104921c8b6712a4a1d45b1a7fe10c205fc143017d167e3dd82388a7b16cc29e85b08b37166c2cf494d879246c21cbc36d29de4f22008c011072d251e008957c8217004408546b780221ada0c8c0110321177e00885de92830044a96493f80224bc249ac0112a6124c600892a28bf700442fd492d802236ba32ec0110cb924a60088dea80f7004403d492380224c92040c0110101247e00892b28c3b004430e46b980221ae248dc01125ed016e008805a922f0044981415980220562480c0112231009600880248ac700442b148ff8446486412d88ff120205a47824907862e3fb247fc1370e92089c47f8dbf04ae240eab28f849203088c12d921902d2240c480822704ae0c5481a4903844e088c7ec8f6b062a3c62480cf0504ae3cd247fc227044623c47ba83151fe123c61138223065a3db2476c88b041650c2475c223044e03bc1d2815706b6283433f86e50de618dc2d2943091d319c428d86ca91b715c442848d992ea21c4253896c91a31f4c25748cd8dde18fa448c1ef11210e2e113822306f60e2c4564877840a21da3fdc7050ff50b9e10282e69197182c46c4311874a0c42464c20b22d52306079932c8c3318643f042418abe0902456cf6701dd1b262af86c88d9b062c36644ff8e22536a25cc65709fd06361ba84b880ef063403b48858e22443a441c011059e032c7ff487f840a3e9243bc703261d1f862ec914a84831a3c12047958e063ea23bac21f0ee91e2e1f293648da31c249c646c98d1e44ea33ac3a729c914ae07a94d489f7080ca5444b7a73251a2205d22f28810e2e376835a867708bc4be407981de0e9403c430f84ca3dac7c382591cd10b4ea8b8f9085a303b43b442a39da20a8c75f40ef81960c3c0778281044a14ac80342b5937221e425389a881df0b4c16880ef1332146c4c640ef861e089436880ef05a60cec4c282b50a560b4482b8523133226541058df0867714ac18780cb044a0cea15ac2d30a560c3c0658225056a4b8c45842b5856a0b4c29582d1061e03bc065838b130a0a040bd92c10f2e1e543c7874b0efe20eca9b840b10f226f4888924313510e2e169852b05a20c3c06591590f3a1e3c96091d713310ad6169852b05a20c3c07780cb044a0e2c25b80ef061e0b4429582d30716032c11282b5130a0cee140901f0cea11f419d438b819622d445f88b10d520a049bc818124ba1e5c3ca878f118e1e6c3bf879d09f6490c1c584512a1222e225bc9b5132a1c141408b6b1f6e0acc7bc42b582fa14ac168830f044a1c141018d41056a37c2169c227044a0e6c0c3811305a20b4c249c4b70a3e124a169c227044a0e6c0c3830f0cea02b416982d10e0a05dc1ce86a30a56350436486d18bc24052364d2bb0416230a25bc8bf0a22230a249c51913f90b4e33a82d30677124c18742d3844e08941cd8187015a03bc45a82d1022626d428c86d112d605dc1ce86a30a56032c1f3822308fa426c80f8ff913720cec1698703096d19d62958877061d14ae168830f054203bc113822507860f34441887f11690b4618780ef044e08944e282d107520f044d2887f119d0b4618780cb0abe089c2a6822505a2269414090191ef20c5c33a902285a3089480382d106ba03bc4e280cb044e08941cd8187119e080c1f9879d0226281429586d113020e7435183e70446286c38586850ffe0b4c7ee42d1861e032c07789c5044e08943648281134a044c1cd86d1030e28140bb8981119e14ac101835f05a21e941f946c9844e088c1128fd72032406c19b91e31301163e40f93ca86731a8c35486ab29610b4606583e7044e088c112835f212a3fcc80d833905a2077a202c79d23061e941f380e1040e192419e81de87171c14a93915910c50dfe1c4858f07150c3e0778227044a0c3c20289390d920dfc1e2839b030e2292364c55f0a9a1e2a202c30f080a157c2a686c90fc2233c1de878b8f1619d482e46c9a9d6035c364478b844e4402364c35d077e1e2c11282c5044e4404a27879f104e080c38285e11bf62214364478b877e157c2a686750f16232a442c227044a1a8c355839d13310c3e18780ef138a157c2a689c10cea1e2e333905c861f03bc489830f01de244c4e2878b079622d2434c683125910563e08f7a86ff2214489430f8fc24282164c0cf28f503be1138225059203bca25886911aa0dfc1ce86e3061d0dfe16480ef10d2032c20a944b11aa08bc113822312160dfc1778fee882b15342ad82c925ea03bc300818f082921a62a6855b0592) (ReplayFast.packedGroup 6 0x497c06580e10c16082419e878105b2467c2f185e70bd21c3429482230b4a0e1c3e7873f0212041c037825d00a20e0c13b8854870f032c070860b067a1e0416c919f0bc6179c2f4870d0a520f9c10c92471b36104404b8059070e09741c193a71b5a1cdc28886bf0ffe4b3c34486870b3d0e1e0658781233e491c04b841101c2182c16c858b0b4a178c2f3870d0a520f9c10c87bb0a221afc47f93e3259e200c3df868110110e0e3cb80ef074a032c1f382190052097468993d90d561cbc401809506fd0cf62f185e904121fe439e87cd275604240838029248e024c89f433981de22e44d483d512310bc63d282eb8ff20ae20e9c405000f032c02b860b01de0e9444580e1000e26e45089529255617842f480ad299624aa003c00700ae03bc0658a1111860f541e889691255015607780cb07aa0f444b6886a800f222c0038055032e0f7407740558402015c00380ef074a01544ee89890e0225444e44055942214bc10080cb0c160f9c11382230e0226640bd86ab10be015405694cb0bc2382476c92eb104619fc9648149067a0d6c4ba41a79e723c8c18b8f04827b553c47f413987b203ba003c05701de0e94003889702720f3c17589c50e1e549c3d2874b09f627ba09cc0071272001c44b82010196044c07783a501664b2c39c917d140a4db44f7400780ae1c04089837d0196182c07783a5000e04e4070820123ee0a240be86a928de247209cc70101de0e94065888710d61aa428c85e91036212a003c0570e02044c1be80cb0c1603bc1d283e705420f3c247800710fa221c43c852f01ca05f435485191be219f43e485e70f4a1e743cd87cd23061ffc9128f692486163409c40078e02044c07783a5000e143428c89b5139e0e1ca9340078e02044c1be80ef074a001c4da833902fa51bc4d641398c8e1dd2003c0cb01c21c0430580ef074a0864a9492ab2a4e178c05780b10f4a1e743a5873d0f9a460c94c87eb233e0b6402891a90ee6001c2078d9b10b9015e07783a503a6015c09e81a7027226644618113079e08044fe89b914221aa43a984932576178439d41398542032c07080ef074a0824178838302720f3c4c489a50c1a147c8a98e0d0fe21fcc8c187c722fa4b8494c936b22de02bc05888590196086402c80070ee6468c9214139841214a406580e101de0e941f3885b135226143068113136a27140be851322a61c0c19c813926690e0e07783a52496147c289851d05d62632178c0ef074a22c408983cf119e22d4249924a834f04f402b81d30196069c4958999118602cc0898201259627f4508873902fa124c0d4d17d2a6d069e00e81d3001e036409e805701de0e941128209034e22944588113117e233c2b09334834f082406581a7051202cc9658739223645f43fb915305d606a428e898c835303bc1d281a9027e2632175c11314090a2648581131249069e10485290196038407783a507ce05f428981a71232215c306893922a61c0c99a86a9027338349dc87f1129e51342e487ff0cde04e20d3c20901de0e9406580b305124b2a09ec05703a603bc1d280cb07ce218c43e8853111621d4102852f01ca1834089888702fa144c0d0886b112e454c38193350d5238349dc87f1129e51342f585e50ffe04e633188f108aa04f409c858d1e91068608988870a2605f407783a5079e21e444b871121fa4ee4192944c80af074c02b886305d6222a02bc2f103a6069c07783a501960f9c10c80e10ece14a4104877b0bfa532c05681070e6e1ce488d91830f8e45f43fb838302f6454c6c9871f03422774430813d02724b847b4924300ae0a0c38e438387e2032c45c87231df20e0a3bdc1d327ba03ba39dc0cb01c203bc1d2835f07e61e9439e873b020d1d9e0d382f113a6074c461885f142225bc02a4723916a4f0c44e42f183a603bc1be83dc8473063c48241d381de032c11282f107aa0f440e989390ece26920e9c0ef05e20f441ea80cb074a074c11c89d31256266414092430ef61e44a3582ef031e25d211cc0ef07a20f54391899101de0f441ea872313121f1411c86a30d5226542af80210a4646f46ff47c58d06268211cc0cb0c1a1c0c104852907ce1ffc42388030fe21cdc3c187cd1b224e9c8ea802904711c8e06582250e4624643b3c281201d1c8e35587030a52032c1f3860d0e461e044019243050224842af854d0ab6155443447238e061fe4a5141d381de0e94065887d111621ac43a87030d560a0492187810ef61fe43c892af03a614ea178c1a701de0e94178888b10f2492c1d5889685e30bc44e28a11080b03bc1d295008473231c11c42f1819610143a985290e061c8c4d483390c1a0bc2391c0ef074a032c92a924b0f4a1e7428d85110e7a1f348c187eb139208e603780cb04464b847b4924322de4f8c3e2872322ee08e23a9c0ef074a032c11189b913a61c1494695270f4a1e7439e87cd23061fac7b4916f00de00a48bb82391c5e1d9a202c0ef074a032c1f387531372274c382852f0c1a4a34a9387a50f3a1e7c3e69183104e4b84921891313320f4c444811312561a8c4fe82ad0ffe4d64278840492274f1c3428a0c8ea7032c07783a50e061d4c92a924b251a1e943ce851b0a221cf43e691830fd600a44e488c7a5c23da49218ef927c638cc3e24753841203bc1d280cb13521d4c4c283d30226244c4da93ab266a)) (q (ReplayFast.packedGroup 6 0x4edc19e833f03d20734061853106fe3344276838108ea0d0c36086c31c290e060f8850d03d2073406b8be50792383a1bfc33d067e14c428a84cd09962ae42548cf106860dfc23d86771c410dfe28686f70dd218dc223847e86871434298853308ea11a498386c4867f14c46758cf50966337219ec533067a143c2888cb5094e2aca19ec5310a660cec253884e8677503455543398d1a0d7c177834307ed0cde7078ded037e0c546aa42e59afa13b46c042e38a6238a496c94571a310ad6724832d1b010a065d28667174509a633885210d9508e6421879b10821f8c19f42318d1a3f4210cc5f30bf2158a0e9c0a502de3e8a0d0c4a70952336209ec57d26dd015e0e8929e800f02cc9b4400180ae1d2403c81d3043204f40d082150812001c00086130c7a089c11888fb0cce3e6c0b6909e8463015c3a480790432068400080cb045e17f44c082390cce4d1210cc0cb067623da0e9c1d30b4a03bc1d282270446478c0c7815706ba0d6c33f821910f223b444942198446089c0ab835b0cfe478c1ae818f03a6169402b80ef074a086447188f7040e50c210cc157031e088c11391e30e92001c00082b500f2184c09e863d03a6122c06582330462086414081010226112c0b484451d563cf46e1927326e9086602b80ef05820e2a09ec05700021d2411382230dca1c4c09e41d380ae001c00086130e92089c111863f25721b9409ed2a10341015e000822300ad04e6309929c80af1704a6e401d8e5e4f62007c2270446478c48240018e92003c4478893003a0004433954f03a5000611194dd001e223c00e835d01de0e94449837910f239043d0882d0f3a1d2403c82510e0e032c30585a504e2044c4128ddd06ee0d74449885301960f9c10c88710d0a08dc3ff86990002171c322866b23cd0076007838104461b74433400f844e088c007801d12fa478c1bb813d11ed007602b8227044604e48f183772a9e23fc07783a511c623bc00e950083a7089c11185ab10ca486209cc0570e9201e400780ef074a032c111896b12f20684103836d07e609443d1808d103e044c13b805104d216944654057801e1d240c7897912ea12ac15a400f83a61d24113813900ae003c7cd8f85063205b4782400f8272015c1bc80cb00f208bc1138021001e0b8c18b82ef213e237c439814685c740e4196816d1e4504e603c822702710ad61139031210a0c5c7c841d38e920cd40d080cb00f208d411780070916089c111808d022609dc13481d31f210a0611395a684d304043a48079000e122c07782270042074c7cd8f851d7e0c648ab8f0483a700b403a87250e5a1c643d994031aee074c18b902f087a40b20e9d075087a41b20d0c37b16ca015a09cc33720720c8c7c24079844e088c03c4113844e005a02bc22700ab41347c383172051007e1048106803b23cc43384ab11dd001e3a48006802f39a49ab8e8a800f007400380cb002e015400f82b5044e088c9e1818f00ae236411780799fb2241c7b5401d802e0154003801d003f275c2538a08803b005c10383f1000e03bc1d2801d003e015c1b583f307ae22b43d0879f02261b8c377876b0eee209c31f863d0b4a178403c84a70e2227749c089ce80f3157c2a6855b0aaa1b5403c8229020209a200fc01d002e001c1f880ef07ae22b408986a30dc61bbc07783a5003e274c4ee89c90e22495495a88e8803f081c07783a5094e28444fe89e50a2a37c42e0801e803b0b8c00e405791de129c472401d802e0fc400380ef074a007402b85fd0272129c92a87a50e96532c0568d93139e044c1ec4139803a001c00b85fd0196081c07783a513a61834a7388ef06d6374c11788eb11b1015e00b80071172129c461401d87e20f7c077401780ae015444793c300ae225c43e800701de005c00e855b0aaa219c09c887502260f3c234886b04523e3c24684391f1904e609c818f10e104e6aad889280af0154447813905c604e443c889710fa015444780570416222a02bc86b10f21c1402b88750226222444386e30dde0684288888a834321e438280ef074a19f43cf8827277a21ba09cc863091e225c43c870501de0e9409c8113110e1aa40be946f1101015e07783a501960a048a2867c80ab22ac003c0cb00ae001c02a81a103a60824070870d0c161f3c3e392d50f061cfc40c919f05b2042408393cb0c5e014401485cb0ace09742f888150e5601d20e9c05700aa06844ee80070412032c30592471b36074c19c923f01960cf422984550822038410c82e5232e1eec6d68d950fe200a402985670b121f9c2f8914d10221ab404a841309f10b96065833d0412144c27784f105ca4e9c88d87f728b10b9620882090196038438685290c1603bc1d283e725ce516417285670fe24b14014805323061e3c3ff8d1306fe0b6219ec45504120384386860b233e4a9c3c091830ff21cf440c946502124f2c31780290ace35aa19cc0070342015c4c380ca83a7068402b805513ba491c00380cb0e1a182c17587811046467c9e5862f0ace261c6b1912327c5068644b805580ae001c07783a503a601541d588ae80ab032c43c805510c6454c3fb881f109621ac0d0944310e9074e02b80070196182c10481d3247e0ce42f485e10196147c6d680ad01c21eec037860b225a1694104870d22a64b1411194cb11750ce62f480cb0c1603843868339067a) (ReplayFast.packedGroup 6 0x19dc0f88e29022e049c08d8d811b16150418f8d75038605ac0a38d09004e011c0298d7900ea1344210411b8cee0cfa08bc117023637da018c1a106ba1bd40fb822d06b20d7409d804d1ba207c471285310a4a35140cb81c506420c2c6938d811ada00c4329867b23420bfc2c18d87071a35e46b284d3084d07c60f88d8b064a34f20f8c3210646357a0f4cd8b063e35ec6ba41a1809a37441ae86f503ee08b41ac81a10a6207a46c5831f1a6a35d20f4c04d1ba20c8c18d8d7b1c2d06861ae804d1ba21f0c6bd8aa11ada0c1c6ba413b827606846a5831b1a9d068619083271bf104ee6b88aa31a79046e1918d6c822f0c341848d8a8223040498c40e586e23142047c1a1195d013602680e5011e4f92072c531033a039428785151671039629880bd833a502a04fc50f0a2a145c59c408f809a14c40478b25164d023e2988732809b039404f804d1c76045c1968d7c809b027c07281170a1a07c40f4808f039202f423a81110a1a07c40f4808f0392027c23a804d019a361c6bf8d8b0d820cf466e4111865a346c1538e4e813f14340f881e9011e07241a180e5074a027c23a91a11afa194c19b4103894e320204fc50d03e207a404781c90686039405e82a1074a4c1c04f8d7d1c720a9c6d39421066d039607282e30206039408884510a1a07c40f4808f03920334298853305ca32b455584a71afd040e0728111022e14c466884ed02060b8c15a4111822e133c2c3804c820703942288e2505c9039608b850d03e207a404781c9019a02f429880e50206146c28a8ce515720c841148b9b02223274a708cf28223045c26781108207045c07284cf0a1a07c40f4808f0392033405680bd0686046c0818ca7064208a40888ba482070e942998ac1198214c467a80e30822149c2788455040e0f8401b821b064208a409d83f30f4a1cf40ef81030283013c38b411b81ca14340f881e9011e072406685310a1e2aec28785310a6632f428681f103d2023c0e480ad06860e9407184a70236143c08b84cf09b602f429883210452050464b86d1193d050608b84cf0a622e7c088c37902820132072c0e5022e14340f881e9011e07240668cdd1566333c19e81108283389470140e5822e00dc10d84110a1a07c40f4808f0392033406980c3017a0d0c0cb85270a6214cc0fd8aad195e33446658321045213b422a84f1171e088464780e5029e05343a081408443332c2988cd107a231ac2198c4d06e609048e38e0283f7045c28681f103d2023c0e480cd0a62144419e8ce715560446196832104122074088411b8e22496208bc08f1a8904462988110809b14340f881e9011e07242988d4509b6133c26c8e491c424b64260811b08de11ec2248df70c8638c42238e3b1c8a393c6908221081e014c6ea85c9091a159c02685b08223336c66a851119c5023e1a181bf011e07ec0f48117067a372a047c08f19ba0cc46478343037e332c0fd81e902d6044455694e119b50cfe1918dde8663023c66e8ccb0a6233441a186e903d20f44635840906ba10cc1ba8c4c81cb0f8407188c5040e351a047ce29068606fc09b80e5067e34dc047816d1c060cc472484d7088e386a198ce29241e360432983091bdd03961a181bf0ce203941e883871c520cc433b8e490996111c7104331826e023c6938d3906124dc469840e58a62145464e839706da33ca05ec0e5066202f428a837f0a1a07a40f881c901ae2ff2072ce29066202f428a837f067e373205ec37f06620d0c28681f703d207c437a85310a6632ec6728bf301ae4d441ea81c918e6327467a8e290d561c1433883ab06ba0d7c1b58c5517360d5c1ac80bd26e208b46198e491b3a039427193de875714c467a83978ce20e1e33b816d1c150dfe19883430a62146c287837f17ee0f54650437f8662143c28d8343074a14c45fb837f25a213fc1ae836b0fe22e7c8c1838706be315a1c3c5330a6232f437b81f70dea0d6498f822d22de30d21bfc1fb235e0cf2198c3430a620cc46688be319920f546468cd719aa0ce61058683072d0cc61a183a50a1a07a40f8833119ba2fac06b935107aa07246378c9506720db46714339992a333c38886b104160ce462981f70dea1ea43ce878f22ce0bb40b6835686630d0c1d2850d03d207c429985110d522f946578ccb01ae4d441ea81c918d6323c09b8e290e0a0dfc2198c4d066208b41c3816d07c607dc29386f51c060d5c68e82ed0922138c9cf9166870f05b4700433183ee1bd41ad82ed22ce1e4c3c2833119b50dfe2998caf03ee1bd41ae835f06d631345c7835706b202f4176822d184e459c994916e868714340f481f10a62073406b837f06860e041c1cbeb0a222f8a1c0c51b0a1e2fda1a1c34306fe38441c0851b0a1e1ba40f485310776101c650438183d20d0c1bf8e110dd20e0428883bb080e32521c0c5310792335a1bfc34303e214340f481cd01ae0dfc1c183811c210e0e2988bed17e612cc5f2438186fe0f2419f437f868614340f481f1039638a471f43438a1a07a40f881cb1c52073406b93b7067a0d0c709838106fe2f941e48cdc870314c45f983c919e90dfe299851519822ff456084a919f60dfc71b848d1c4e0e0423d8e1b09ae19dc72443818a1a1bdc374888d0c6d0dfe9ed84751b560aac723434383e214349db833d0a6214cc1a18cbb1b4232da1a1c1f10a1a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e340de8f8e816b042c0f4844123e20a842ee862301f600b410d886304aa417c05a906084373f7c7f081bd1fc507a60858089088247c415085dd0c4603ec10d8e911d2a3a4c01d81e92325086e7408e831d0a00ec326919282170b4c7c8947b054247c49e88cf70b8a042c07d8e971fca095402893af20c5042e04e8225015a00f4087810d088a01f47c890631fca41bc1da8025043635dc2b9840d0b220e3408587ab0a8640c4325907c8b9b173404b848d0f6e4fba327c48d0c9e35da432c2a71faa2164431c05104aa4eba1dacf9120aa0ac484143a9876a0ea4430cb07076e2c6242fc3ed0ac61b2c198815a800b123425787d10fae1ed4396800500e106f624681bc90bb12346c29539095d216e8d58ec090b343e483545139f124164747826310b10f062ca869287530ea41e18b0c876b0f041e683b518d1022e04585c11c0e170431d92810a26022c2e0945090b33e2482c8e8f20a215b401694128cdf3e247ee8e8f2a0e413a157cf8920ba0cb4793405f8cde017a154c3bb078e0f2458c42a3a6f60a8c15782a91eed20e641c8f891dbe0acc82d485586ae215437286f3222901861af806090af146c52148558d960d5a429c2152441213e365928e9097113427d482f871a0bfc2ab8d98904b148c7d541f5842248820f3c1e703ea05d240dc5632512020240cc709040a4afa40ac1d10f91204603e928a90172dbc3558ba480f701ec04091fc90131c1c34f47eb8e121bfc67d457d8aea15e47f48fd2868715f41a147cf8b320cfa35ac6b507ad1d6e9448024825b1d6c28f85111661042e0858d2302591ad61f5826f056a1ad234cc69907c11f3620286008f931aeca1c46bd880a1af2308c17102da0722231c4630ed1085e1ee821728c20304064930d0f8a4ae408c83a30c2203a411380248f8b1b8c46647c3a4321efe5d38ad928ea2ea23d7ccf918ee31623d1c37904f91e4e00d80f88f13019c123477b84ee4fa42274775869209ba3b5c6ed07220d6a171c2e3067d1d9e72681e528e2153c19f44f98d9609ba1c9c6ed07220d5a17bc3d705ee13e2065c0630499009e12282cf01960fbc1c6829507260564013467d802619f2063c0c70cfd1d4e15083de8e830b8c12644d989b2116a39fc45b09ba400a2e8c5d10d6b1ad42b1467d801219f239ec68506c6379239dc55705391ce65168a93155a517455946d98412255436c8de88e67145464e472395662ac453c955b15091c7699c91d08df7143c28d8ca086770cec287851115651bde5958cdb28ba338a37aca9f094a2ab227ec4fd279d1ba626984dd1dfd1b7675a8ebb09a23ada36acfcf09051b4610681c88d9f336c671851f16551b2e348868f0ac51b1616780cb07de0a541c9890103f919e635b81910a110d0e1a186788d731a4c13746ad87261a8e0528d608d330e4c0fe468d83ce07e408c4689814203e2343c20d038d1a066a9880a8c5b05840b381fc852f0274316829686a308b4020833106a210142b1467f849a24fc0ac81fc8cfb00544a041bd8ae2193c41741b5837a06d40fe42e581de03ac17280108cf7127ca1942e58c2a493498682e5274119be30a8e19007a25041f780ef2742103c0c58159025619cc1cf86e30c7d19ae784832b1f65196e9c583c107862b7232ad0af065a3d1a326c7ad091a234217dc2fb0ac5191e07592788c8b032423d891b0ee2113a299c5332189190e48083f68b8703bc2e1460d80a2236a2b5c26b24ed05be2b58dd682c705bc0b1835e8be30ddc9f441d3a6e602840e945eb8af21c9a2f2c34727d1093e028858b26f9017e01e805f049d171e1928fb8849f33dc04e854f049e0a5a2e1c6b90741093e0778025049e062c17a862c8b6324fc0fe459f824e00922cdc537260213922c6c17d0d524caa2adc55b1205161e19083251f35160e2ab82fe8ac33e6c88590928abf1b94379863c8ab70cb484f454da71e412a2a0c8130f7114fe38987888a670cb47a745318d6e1422297d1730c621322294c32706523ce2293cf811d8e0ab47e54135826a0202289c4752a1113ee0f292a489f33d041ce44f1842603ac0fe44ef90da256c78544e3a3a6175424144938cca1484367406780ce018c0fe41338266196c6a44111805e0442248c33d091f06b40fe445b88b6123c7b084d71ea9123e26584cd1eb1116e7ab8f6288ab03dc8e64453814a07f2219c6ab0772550a213c211030e0f440e344219f3642441318e9e804f009c4a94069804e01a2209c0270b35074e01381d28823009ca6f440f804e4bba203c02729011016013958087ef009ca43434f804e0d3a091c02702450fce0138d8c87c3009ca5e43ab804e45821cbc0271ebd0e1e0138db286ff009c49a435f804e52aa1a1c0270c990cfe0138fa0867b009c7254337804e36ea198c0270ca90c1e0139386825b009c096405b804e016a172c02725bd0b8e01391c4856b009c8b2426f804e1bea0fec02703f908866ec951e83f71bfca4241f782f61aac995417f84060ef43d784fa816b1234029817f095d00ae0158101016907c629f845a83d345449f741a180be09bc936413b89562e1208dc5490b85009e013816d1ad2046c1968d44823719dc6ef411785664f52026c02d00a2095403a4027804e36da018c01b0539009e33b81f102d607c4013804d1ba207a4191825f1a41009e0268dd10062) (ReplayFast.packedGroup 6 0x3f9c12a8f9480bf400c39f91ed08b5001600280cf29d9003ea648005800a017c10980cd010e548c0ab94a523fa0454073804300f6049c0f78854800b017c0079561000a507205fc36d16a5003e02f800f010e52940de85bd0b6e084c8fe8115261a1a3407380e901d613ec05f80431d6209cc48b8127067e07be2f9855f251d003e007800516a6017c46a81bd0b4a084c0449279109620445a780bf1592043c5a441bd80be523c066c00f000a2d3c007800516aa2d4c02f9561037a2d1202fc05f019a09ac136837723fa03ac13240cd80be07bc2cc80cc83df017c04480cd0b4607ba132d3e903dd017e007800500be4f0c5aa80052786003c97a8b5306ea2d04aad8b4307a22b2434283a5000a003c5a793131691017e02f85c1001e00145aa8b4516a600140078b4f037b0ce45a5405f80be021c13b405f801e001431d85e10f8a47c4a3d8089015a428c65f930d169e0f7c7c183a100bd042e09b855a8117022ca458bda813f0ee443b405f96aa2d145a78ac916861c14941400f84a202241c8800f0b323f0c085400f8112027c1c8805f2ac200140de8079066a003c109947b24f2212ca4e881106be010c2cf8352837b09947c3409f87220224128809f0b3244d4085c22d0082084c98681bc819b084c8589278813f0e44085815707da47c410980890aba001407d947b096e2044986835f0192033404f40c787da18d42f982190d960cc41ad409f888e11040ab862322ee027c37986ef0c6652541ad80c7098a175c2398506813f09448bb90fb02da111c22080ad0b6a055c311838b0cee009404f92f30abe11141ad8473098a0bd49eb850717862f945f18be90e9e2ba204fc635214611d42f9847d013e0ed2144cf89117a3f72085c289011247c41c8821328f649e425b85b5261a527497983f525ea20843f0860f0192033428983dc818f0f6c063825502163e62289c81b044e0e8a222c441088e19dc0638eab2a290a268f880890722045485180ad23fa15ec2f080050b6a0fd497a83a5019217cc06683dd06fa206c1448939126624ac40c88a487eb09441bd4391811247fc1c882511e9602240f743a98c2a16721c8c08924310d961b7836b17b10b961c882fe856b019c12542598b76158a129c5331f6907be703844e8183062406041a1977e08bc5d9410f8e1219b4a4991dc821b3d2c22740c183de22440c386bc81170efc1de8af480fb1a0c385942f07e9017e020805f04b2094c683407997762f641b28bc080bf010468a82551add01662a785570d260ad201ec51517e50016002810d007a4c3431a857b28f601e497a85b505ca428c2e1810f000a51ec03c810d0af600f431a85b505ca428c045862301f6401c82a80591d1e3e2421e8f4b0cde09547ee403d821a017c92681a128f6001401e807925ea03bc03e85b5088a11d410b80cd018208643ad83a8842f401c82a8fdd20a21734829410d811251ec03c800501160a843e2930d021a17548518d99013a47c4322839e821b022498687c528f601e497a808b0c4603ec926951307420434087c0cd075104367c48e8f0a2615b40168f4b021a3f7202fd47b021e01e400282a12146017c8f8405988ea414402c90528323123482940bd8322141204fc85f0a620d7404f864b1d92085c680409f813e02f237bd39d15a5183635d860c8cfb0cb484843b59fce41fc80890770b9a41c210bd29128ba335a03cc079054202241da92b922f60454a4a82168ce7147428d8adc8c97192c04f819d165d192e66e864b19a1193e2278413297d193611093968c97144428c809f164d085e06682168c8f1bdc649460da37a142a280c6151d8913c677784699f360a9480b434387460f72089cfdb20923e1c0f4903c80f351ec066800528f60ed404491fd22f6428c319863507d20d0c150857b01f60f7423d80c90be63aac2da881b044e044c03c805110a2112e7c5906d062e40b21edcfe31fc201647ea40c7818e39a21dad47b019a1d4a1b3d1911d210b4e80290431fb641042e6903e800b001431d425795b62b341b38ad0849f143c599421ba4e23daa0f4c03b0b16095c0b7410d84ba093a05ac5452405009e2348501091100160028f99004e022c05a86471e9502d607d8005004e10f4222906b1d3a3fac2bc82552869016624684af2a723dea013c00520e651ec7cc90830c4603ec013844b1d3a00b4029846f20f2123425795210fad009e002906b004e191c04581e8804f001484180fb0c460a847cc8d770f5a1f4c257848d20f21ecc396803b23e23fac2ee80591ee6086a002c441016a022c169810d089651ec013862301f63e447c68e6908de014c0028f8e821b0a8408680271f22188c07d810b011239a2013c027016a022c169d24d03d349b400a80130012088c03d4027816a16d4013844b045a0104045930d293a084c0dec4f12415009e1508027021b191c2ee402781f6188c1588027016a0224063810d054251ec066809d2a2220841ef410da0a2414c0de904e818f3a54749864f1d21009e05a85730b6a03ec01390631d2e398c8374027854251ec04e9511104208b40208223011600f4087810d034219cc33e92f3076a009c06383da816b111c16981e9016a03ec42c860d1ed50b4e05a821b889a54620f4c0b501f6219405a82a7089a3a2205ac0b5011239a47c5857101f644147b5410b9f16)) (q (ReplayFast.packedGroup 6 0x120212bc079041a01840728e67006a003c0008623089e095c0d781bf118e120431680690bf7028c48f425780c201e413c8e670c46222c471825682a700bc02893f481cb003c00080792386083401a91cf11da072201ac079006a070c33b8888806b22f4429803500c201e48e1815502a6083427d95230a4611c4261953d297e02d413d919901c900d645e806108fa00d21c5c6dd0dd23b5477e40e581ca0e2a12bcff51185079e5b2800f000217ec93d41138a422b5a03cc061252a018400780010c7617e42f9821900c2044c01a806104f6214c089800f0c46399c03c8ecd1dc23bac0f48ebe80f301e444680b304ad001e1048006822722f42fe88bd00c209ec4298e670d2e02b400793610f8a553423a927b11ce473c27d81e70a1254f408980790c9e196c37e881091cf003c993816702c2531447486eb0c7d22f6030863a9023095c7d8838b24a247cc5bc469780c252822f5c7090d2d02fe05f8b4489b33b7c82a81011d1d0866365927a80c30c3c139885304322d9447384d904e6214c10c8b65061e003c0b3816111c63e1c821903d1d1a01848d385ea80c336d4030903a89b3214c26c8219a4f61a3c2ca82190abd13661398b651f0e136481e8e8d1fb6074440892b688a724048e140a18142114a3b2c00d0ec922d624488bd09050d861b088b48d3351c434c48ed81a6030c48048eb82c223a61af932687f72e4c5218b7707f62e32472cb6716c616dc5b641138c46044a471c8cb27462d1246fcb4f082e2d1246ccaef1442129c57348d59cd23a241528e5491a308240f0416f9492287c527809f147900d67b78623006a05ba467d57b147d2336a6b94e9145100d681e8fdb006a41220b7c16f1de9162e8a3842282df395c779802f1d9e162c77a816f1de5232e1e483bb1701231e0208dbd1c0a00d469948c3a15a3a8c8548ff3005e55ba2acc4230ab205ba460ca33094e2c8245fcea7065a397a06ac0d5009122f622f852480f301e48e0430182560c0245dc5d312cd22e67c893d520c522d65a9836316812236ab68a4c9113440c444888d20b90d861b78361178122c625080f524d922be8d39042915b106c5d348ab8b324272209c26f08261a4a1aac6cb06a9056e0ad913080e300bc038471d8e3a3d2a2adc55b23a12276033926c912f06bc03348938c1648fa448c0b31b25223e1868f848cab19547d6488d86463e22445c7131b2d2226881903a910f24b424d441b974612ac526424f833a146c127439f88360e7a3e9c81d17a50a562ab87d28317319c1d98ca682b303bc14a802502b2062a323cf131f75173681290d12002173486641039526040c647445b88b6191c56084a91981191e25284ab1551106632390b50b561062055c0ab0049220625295a28c6f534c31b4311862213ba060c0c1038d21f621a954087eb0fd4824486783a2069a10dc21b1fd521163128f36837706ec0d981fc86070c0c422838688b72b1467d84a719890cae797832b210904be4338f04825704ac09743f58c4a412a02fc05f08b6136c1fa487987aa073a434cf2b10d241d243bcf25209a0c6481448759dae0e3441c481989560cfa2c3c8191aed15762c3855c90e72ca451684ab164d21c65c78b910956290a437c347034d21b6a9590d327aa3f1a2c3c5871e0a21ae1918f3890d30cb47c6486786563e6a432d199098a069a33ec67d1f2d217e7c890850646410a428c49d09364dfc0f281f3299d212e797832d210920be1da84ab094a535c548467d8cfa3cd20d3c10b034d13e61f684f89043561c9bf44b78a9e151c25b46918d2249da3f5c0ef01521fac8d9481b969e28dc2558b5090334544a0144fd890613f4244411b8aa2046a001c56d0005204681e8f2509a641123f5c18b00491f866cf8dc10b9a37123ebca93154a2ab23e9c5490c011ede0f685308c3b2c7c51884a7166916ce56c8ba91742027c5b8413ba87a3efca1e85b302750ba630e82e88ecf13148cc43918d960e423adcf4b0ea7168c20545fb8d1e1a442fd93ba8e9f2f9452d84a717b91cfe290947c84d30f2c13442398a2a08e2090c4d30241191638188e88023191400845df81de177a1bfc20d06fd0aa61dd8ae281170aa404546bd857620ba32cc2db0ecd0b9632c82e48d671c1c3f546ad840a466a350c70923b9086600282188ceb12a4923466f82aa2302325c2bd0d5901de3598076800b001400046458d420002296c52d2665175e38393948b870f2ca374095843e02520c5c18b245916f63839236869f0fb41a7419f8566067a2dbc3b322e115767928f87065a41322adc49f1e9514ce19383291e99144e7c5906b05663b82283cf051e6e0acc75941bd831606f2271cf8d1f1e3dac7c885cd1eed0da67948f8b062a40b2072c0e5188e0da464944d99f0e3c9418a9028896f155c27143c1a0da3e2c1968f28804f009c24143b5876a0efc1e04191a0a2064482a444586ae525c0ac429f858e53dc14f43f5899e136486b43db8c6618d42cc885e87830f2c58943b596720ef4653439f992a0f2c5884391a92e24c21c5cb93246a2dda0dec0ef037a0e82097c12f03f90cfe5b48ba51746556c5b742fb96722c0caad8b08801f022400742659876301c61c955b181907be5d283cb15ad06f614982fb073d03ae33a9574819b155c2ed83c104dd0296052829e810f1a0c34f407b9d32) (ReplayFast.packedGroup 6 0x1c542bd80a72aa647ac909859302da0594060837b09f21dac400882507b10306015857b0e2a110405391eb0b2605b40b89213016a165408d80c103361a5c3b3839e83373a3c82784d920ba543c75640a78056110400082a106ba094413685b9037a0af433b85f702e205b40b283770a9601240cd830308e218447d589630a56029a181c4e327aa0f020cdc00107b20cdc44693d7118e1ce44398101033639720dec02b0b7209b412884410af60b0c2ea849302e205b40b281bd0c9e561405241bd809219dc150854b0586000438a83030ba20a440de80250a561ba2181c2c327ee50140758851003636e418184ee89874fdc428449384da094422082a1267a19dc0b8816d0cde152c02485df0dd10eae2ce8a96866f15ec23885250326205403041119f160444734427b90de486204fc201041d00aea64802b06f20dd404f83d5079e178413d844f0ee248642d9881902dd09ee015837906ea027c1fe83ff07d209ec90c816d0cee069c1c782e5066d09ee015837906ea027c1ea83cf0bc20d7419f86dd03070eac0b7409fa99200ac04f847d28960dd4227816d0cee1dc490c8253062221c40e8805e813f00ac8fc86e7042a512c04f867702da193c13d934b26ee060c0c4847109861da409d8aa70dee46642c7874284f700ac04f827b0cee08541ba816d03060bf46e343ab867e0eac5d58b930b6e2dca1d5c33f041214ec3fa882d2a561a6c34288e484f705b4213409f8056512c1ba835d013e113c33b877104f6486414081ef20b909ee13d84ab0f8509ee90c81d7943e2934a3a8a4e813f00ac04f944b06ea17841ae81d704f60eac59b83cb09b10eae1ae8375289647e437e827b0756199c2c78c59166a1a141e594231056209c2498cd88b1f16ac33b909087572e8c5b48ba1067e1a14943942316ba163c418427b974a317467d8cfd0ef209ec9438c3a83af2afc31392870f25027e015837506ba47e437e944b0bc2075c10488c3013e0eac59d87950ce2337a1d5d4751bca1a14582409f841214ec3fb881f2796027c1d5923f2b461b6c41083cb1f81208657e88211641027e4798adb16be027c9438b7291e751d46f286851599230e104853b0fea20b42f088c319fe3184342842f0d35230e104853b0fee207c3fa882d2796230c1d58c412b46208466348c397562db4342952b0d35075e46188f303ae08145198a1f144a28c4aad8efb144e4a1c51148f38a7623dc4798a3091ef506c990879491e728cc1d58a1e9187293c5638a35158a0eac479427b875616ac99d827b20b119ce339839c8763230c556427b84f60ec4a7148f3840a14ea478cbab1746147c56d48c39582145455c4867957e1e4e5608a7d2ab62a22313ca6f157a182c3134735a2da0cf43c981468d97397418a8e8a8cf7219c8cc45ff839a46d405245efa0ca41b42669066826700bc01c8e5a80575324099844f0bfe00ac2ea82250be219dc7a5921906f654ac0b2816d0d96421439a835a826700ac15e813308e20a34150816d26ee03ac4614133805617942ff849f0baa0af41129433243204ec1bd86cb0265179633d827686cb19dca9585ee82671a5c0b6936f04a500ae01580d700560b0415085ff0bee04cc13b921906ca230a099c02b058204cc22785e502da23be33b831091d31d6c205948886cb05b40b280ef06f61b2c1ad836526de46645bb83bd15a516167c490591d1e41442c28e348be317c413b48c39f124164747904f04c64f523a9c6cb0d2d00ae08a86770055107e24e849b01ea3aba099c753089d00ae150835d02da152c015850d1186094413b81a7078204cc8cc87d7118e107c0808e689187069c22787358ece23a2015c54b1ca23aac9eb88c3034e0f0422784250f661cd44748251118e107c7bb8e6900563c12474c87123124862473cf9b27aa41b21cdc39f01d60e6c02f4417882e14ec5688b1507562c5a463cebf083e3b82461c88b111902e66a8802901724f620e3c1ed03ca071a345ccad155632343458cd2912f08fc11e89472512248a123c22d048e010444b916c917b220c894488d9f2a4f54833488b9f2a422c1318e98905f3f7474793b3209d20468d291a081d74ab4a6680ea8b3b12942558a9089473d2c123859d00c6128a399c4a9190904b6255812c8bf715d42fd46f788b6199c55346e988b62a9c0f486670bdd1b7635987030e1a33fa367c0f112ad1ade2528a2a8d2f4a841bd46578c1618245ac464f82da1a1a03bc07705f9189e53e8a490c4e2afa2fdc091022117be7dc93d5218107560ea90c88bb745046ff43a798c632541d38c6e8317062c1df83a718f50e7637b8b8e873737cc264839d0736195ca2945d78e66329a2c5cb390a2a2cba1d5c5ab0bad0e665c7841716ed0d961b284c884af095c36783cb0cce3aa47dc8ffd256e430212bc87304ad0d966f99172865733745598c2d19c633842d592e684f72ce41d98b0884f3187451784a91639095e5958b2916022bdc516877915a5094e195825283d3116c41783cb0c3902fe1b280be83cf162c2f740e58a8a153c2a89317109d00c62ed839900620eaa030c6b70a1500d6030803504f6214c0f380611cce09ec31186772a5642cc85c8ff703d23eca03cc8ed238500d603088bd01ca09e401a825700f208340a28061001e00042fc85f30432113c5b283e92ad2048c0df80650bf6))) (q (q (ReplayFast.packedGroup 6 0x1d6a032c003000a558c2278295286e0594129818304ae0dec1ef83d707da0fdc032918b08723d2c078876b2ae21dd47a1425782da113c1f4837508260b940d3425380060014ab1844f02da094c1ba81592432238c157425388c6094c33d8870804b012401240058cee0012090cb231672129c51a40f382423e4a02ccbbd17d22facaad8bc4800b05cc1a886330b6a15ec001800102e205941ed80f300b200141bd405986a20f6c0b686330c6a0fa41ba80591896095a02cc6330c6a16d42bd800300020f7402c85630662069a079c6330c6a15ec0798375069a1ad2079c6330c6a0934aaf88ab002603cc6b043db82da05941a886330b6a15ec84c837b000a0d1c18843518006113c0b6817102ca0d74aa6835107b6486421b8697098a4664a9583fa886f0fa495c837529a601a41c781a687b7168c3b88f4b0e3a0dd41ef918b07ed0d46aa6909906f6056490c869711c613147ee8f891d1e413c8cc92b682b30d1c7a5806b0ab61d6c38e815908ea0122189ca5514c2295c533831314c9026604c80f885c3107c1e48adc85834864471882e847b2f449688be481e70934004801501e61b1445e40cf80821f846e440038cee000a015c45b0cca023a001c003005609442a882c1057a0a8411e88b91d56239c470808d06463afc0678f76800717f4015867706f2000a0e3c4370b0a113a04fc58b043100ae04f80010aa20af401583510af6113417084470542163c0e34351889a111c2bd85f50b6a18d4319803511560f6c1a8923103e621520b7cedd1f0e401482088a12079027e04f802b02d6044e33b855c814f49dc07293cc813f027c01585510bfa0b041d2864d0cee029c08988ad28f20db474f8eef020228fa089d52b210902ae33981131749027e01585510c9a17f42f083d5079e085420486fd02de19dc2d9952b210a21c42558b6f174a027c56b40a7915e293c5248857119d00ae05385fd088e00aa053c551014e0f542fe86770005029e33b85fd005611b42a885e100060f3c1ba847702da0d740b980ab014e1b7419f40aba43202ac264854a8b2717f4015458f816a484a2a8c6770aa1163637f86c68aa317f42a8433b867641fa2c5c351109d1616205877a8aa3161423b846d08f62224001816d10f247e437384930aa11616015888889a3421c268908c8aa31324129453b85b61a22030c47100c2149221ac435011d14ce2278f4b006902a60548bc281eb03d4985452d87a24b5a295c1ed0cb10c762ec831c8a33089c2cf44f98002003c4f440c78e1a21ea002c005018d088e111867e881f006c20740cd8bb203320e9d2bd03a513be28c858c86a3089c1a8449180861242271c3e50a5913660c9860c89ab0a549f987150d7113260478279229e116a127cd01049e162a047c743011e1bd210bc21703ad10de2dc844f0b4609da10bc437042d128e5f08a5914c212a45ef4493890210ec24d4463889e1dc490c443584f2148422d42798c3a09e4255861d0d6e09e2047c4ab011d0046a1b82950021107e1e583c716a90aa61e382a910c10096012848081530eec1d783c918d100968d980a90bba4ec4a998025086e4dfa20cc8bb0901105e221844104f90ed681e8edd200a3a3482685fb208500c6018826e875703dc1f9431f87363fb218ec2df28e10c6e1bb952283d30c6c0f4831d0b8e3c2a18ec31f063a3c5a18dc6550a6619aa170c64d23b60c3a135c20928fd08fe2e883a0847b111c224827c83d30c8418d83231ea104ae09582fc825b10d430d849a81d73974036c32d1cd1000e0b9802b08ee11ec001816d02ca05c41bd80eb0c2207b4000842b0876258c437806c81d700ac236847701d60f64318816d00060dec015844708ee0d7433e81a708320d1c264833724320442075c02b08ee11ec236800302da17841ae937703320abc07588cd0c620ed44428209082e04b419d40ab8ee2442425140038056000c046844704ed000e116804106ee05b4000802b000611b423b842b0e2a05c405581a705ca0e3c17140ab857a0b0411f823d128e258c1ec889725120b840554003805611ec015846d04da09ac128816d00560a8423b937703320e7c0f484d91f123b7c001905883d307a41d5439f84da09ac1bb849f0be20e7a1d5cf2f210a41fc1d584db16590ec624f8f4b083d0eae84286c320fd0e7e24d849d00c652ea1cdcf19065a3daa1b2ce891da20404807433b9d3204047744337a10e3ccc26a908c86570cec1d8419183221612181c75306f50ba66a485511ab100ae0b9802a84af10440d342178d9e12820ebc0250d9e118a0e3d52b11cd06f61d58a9883370f3c17f418387fe1c52088cad50739033e0488110814b3d4c19690d280f73e6c7f682551d3d00ae05280cf014a035c05282c100560d740c1837506f205b403d41838056029415f82c108fa11d40c1920523d6484c2cb816d0736085a0c1c0a508ea0a8401582bf04a209b4220816d0cee0c0a052d4c9014903069ea8e68814f0cfc0cd8182814b00ac060811b0af647ac05391d9000205b40de83d50c9e109c0e382c305d202920dec02b014e030408d9213016a05b41ba835d00f60f3c17f81a680f7484c05a811b23d606f40eb807b06220bfc0e892872332095c19541d788e21494188805780ae0bfa0dec2a104a60d940f7819b8f7e12ac0eb40c186f2029e08a80010056) (ReplayFast.packedGroup 6 0x186577809f019a01845788115895603c600b8a20819b117c576846d15d210ec223953b144212ac57891e515e62bd438986a90116255204fcaef05a2126c51084ab15e210ec030c00f11b22ba41cb8af315d61a0c577870915d24bfc309800f1442082445285370fea1fc43f1882d0fce045457a86651bd20d7408c87692b2204b40f681e503e603c42168443013e05d42cd84e9026e4c9c258814f0fb612042418677019a018208cc45108be2bb435484f4822b4bfc2d285c10b6a1104226869f08aa0d741258034813f2bac216800f1442082445285370fea1ff43f187a7252e45a45708ae50e260dd431b85f30bf2027a086c10d0e1a3c3a086cba10e0e2e8a07dc2fd05fe006c39d40ef8b960a2a055c0ab073903b6332949328bd03a613783490821039e019822a819f00b48ae40c9844a240406440cd883a05ac2b2906d00323a7a064c29d0536220c1fb40c1837e417205ecebf1caa098c775407380e620346a640b595de540457240898ade159c8484017811232fc00b40a586a61a44947408190721a8c151407180a201c200bc2c9002d017e8ef88088043172c1a640178112017c00b81150426003c01093f92a961b8c08c9179261a039c07480ed09f6010c28c8081016a52fcaa980a4816b153c052d4710685020602f930d042645e400b802107d2046407493f90dc6552c372811509f6010c0c78789061e039c28c846f08f2142408886772065008602f8017022a084c007811901ce03a427d80430a32008408d920f01490086010805f0426045408c84fb0086039c074851901da52fc05a80a48043017c00b811508de11e4109811909f6111c23d930d22f21a34a4e804301ce03a428c82dd0f120c3c0768043001e3ac488f8b65004202f48248399208e412c821862502fd017e109811901da05b400b800f00be0204223811b241e0324752854a81034c341099179002e1a3404083750f12017c1ae800f24322d4c5a48ac916a22d04383866d0d0a1a6c41987f90d422d3a040c213002e017c08c80ed01d245e40b6835d001e0304223926d010245dc75280c98236483c43240c18426005c02f917901f60324067810d06a2486439380c081930454109801700be0464076800f08f20d74040888b06ba0e5c11e4081968e237a02fc213023203b498691790d1a05b400b800f01f6017c1ba87890192111c08d920f1d56033404040c9a61a084c8bc80170d1a017c1ba8789023203b4074800f243203241ba816d297e02d4040c67b01010326986821322f2005c346805f06ea1e2490c81150192046407680e902da003c23784790cee02040d38227098a0cdc05e8ad48103340c036405f82da0d7400b805f088e084c8bc8119001e046c074926d01da03ec9078eab010203361b3831f04524414734408190ca0e6202fd30d042645e408c8017022a017c00b837b0426046407680e902ca05b41ae800f089e52fc8e893ad016a486426291990731017e1bd80c908f60f7c077901501020a5c17a93d0802f045410980fb04a20644223805f02321a348bc930d01ce13ec02184bb04e61f3c120920f1d56112c3938016814b0f7c7ce405f801e0d741bc8213023203b408a8191088e05b41bb826d22f20f6c0e3823d0b7e4c340b28251019204d41099179023202b4691800f019a03ec11f84c50c8e398478d805f27aa014423980a50582173211fc3df0621071e0c88115088e05b41bb837904da084c08c917907b616e42df930d02ca094406481c7026b483c3a4936f0ca204d20e3c213023245e40568d23001e071c066d4710e2a03320e3ceab038e11f4a8c950f07d5071e98693d707be40540e3823f055108f6752823c8323064413e423d847a2f441de8ae88323084c8bc8277042652bc1bc83770ef6474408a821308f611bc08c852b07da0f7c045819087db0f7c80a43ebaa32006442c4397872e147428d8af487b711042f840b78ace189434080b6875715f486f43999a060e621cfc5e919450e5e5fe852115dd08fe077823e86b7336c1b68c8e82ff443459a8ca302fe33c21a8cf8b1d2218e47ef434d8ade34aa038c071005e501a16ec35306ae1684905418f81ce063c93d80811b4a1b341ee42c18aee457a14fd4f70b060a7a144c68514f5094e20f8ac8838f0a2441741a183422d3a0c1cb4d169e14445aa40cf8aa63e2c2b69068804b43dc7cb4005800a0234012406d9f2205b442540319cba01b474f40258582000c01883df07ae061c1f580250e2a50dc14a800506ee1a4c3e6857b0306113a018c02505821c540019437052a0014000837702ca05b43498031088216fc4b389292832033c26a4031889e1dec1298277038e0fbc23a806b05ba00c402487ea8603258c1ef42c186f2001212bd58317f506f60de8c8709561cca129c5e50ef505c655b84a71971009600285c104ee00142e0844f04a6095c00285c1089e168c03593eb0006000431f94332662060c0b6817102ca17c4474839f03da103c23a83970049095e00285c108e2113c1cf91d084a701aca69418384ee01ac21c83ab0be1033e2e980ce82b341ec84684ed2111019626b84cb21110016002806500064c12032c173000a000ca1b9563052a113c03286f30dce1be42e7816d02e205940ac81830c32102c3108499034e50a41804159a3f20dec0ac82c10ece0d6a0c1d41f0c32)) (q (ReplayFast.packedGroup 6 0x4c4227acf9b1d3e033c7f644e9a04e3c041528fcc8597000c16540e58a5a039226bc65325d10c2e79c9039061621da26acbf92a022f5a04cc0630131075e007800103ad0a9e84982a7202d1346016950c899f0c8443540d982c2059c1af800103f20364031891e899b09fc2f082a70a4d1186230888689972a9c1b681bc89934f547cc44bda23a0ae20c1cddd03050b4e6ee82d28977377497544b59bba44ca24ccddd278d077e6ee81de892f377438f44919bba1d42247cddd108d122e6ee880488d3377440144639bba1ffa22aced7037e4052225c16d02d609f2222c5c104ed032610680a1019110e628c8444886f08340e48df503da01fc8e74431834e0d1c2ae441fa16e3ebc18b90968827005c53042319bba05441f287f50fe21f8c38f94730461032e065912902b5095601682550455103e3558c6486cf061c1e881ca847b081c11e428f802e0004441828f081d01fe00b8001010601fc1b3440f920207f2203c40f182e01b420344118882111c1a9844d0069103e615801714da3094a708c2c88170db44644407984e30a400b8a6d095630b433b946d21090eee1dd83bf17d50ef61de83bb00c10f6e03383da880b10bc66f43fb8bd248521f9d38319b50d265168b1b094e2c9a074c38d01d10cde19b83491e62133479c43ef865a424a1f6c76f1ac5080e03082030402295a1cac0a107290d2619b84cf09b64222195c3490655058e1a4816281430d2405040e9869203a2095c34902550ad61a482b487d70d2439a41b5869206d21f4c349113906ee1a481ba87c30d2431643db86921d021d4c3490f11019e1a4806684470d241114069869201a21cec34908210e661a4840482470d24091439786920f821c3c349070d0d7e1a4835e867b0d2419e433186920cc202dc34900b507f61a481fc849f12aca80419d849e4a440ce941087231604002827c829f0d240a181450362053a1c0cf970562423a1b3c349041a16c212dd21902e6096a1abd55b167509be9bf85dd04dd0d4e309937f1161049609292d30de105d600b8004823301fc0ba4033806615cc08c429385260a441c843518ae615b4847434d8af23e621a5c0e1003d0d261a486771bb6359c6869400831f005c0c743499a860d2468b8ddb065a359a1a4cdb1062a359a0adc59902b50d0e77681012105097612e956e8667199469d432f8ade15d485f407380a601ca195c34b0f110c7632b923e85b3182c16c42f586660cbc09b8d0a833f014c0cf40b78b9202da020c0410921027e28b809e8373018c29d40d9808603640dc8041091d09ae105801704d5031e10480c685e7159c2ac42e38df6175a072c55501c90b7600b8a3685a71fc48c187fd07ce1d4416c814925d9060e1f286ff0d0a1b82036c1830c7614fc33b844700d90b46023911e80db214c036817f82da069a036d0fb21320e3c0c187130c7a183c979913d22b6214c10a83e9001e05940b683f329860b4434c886500da1d3c76b835f02fe036400a8c4b05f90b46429816521f642641c7818325e61c4c89e915b0c7a08541f483cf299e0bf4163801502fd060e0c188530e26071c31f41838c660b449e186150dde214c84c85fd0e26003c002846d08ee11eca2486772a56423477780ab0306312c93a846885a314fc38990fb278648641d4863e858301841cb8beb0a3e2f92157c57f00061802154c08f08b6146c28a832b197612a4678419f812600a408081f1284d04962b68625024a067a14ec56d019d01de184903880af074402b929f00ed04560e78114844b07b40f281c883e74efc4b141f18f6a1c64029848d03e210c2065c1f306ae032a0fcc225008302b402088170cee359ca008dda8083005c020867708de376c20e86f903f211e49f88dc90ed2373c360845a80831be4375863f008208b4226844702da00d214dc47b000900f61c0803d17f90a5e35782f326350a2e00b800111d909be24d831d093909066168cdd19c2261c559423f9d4e0c5c750423d8e160dc4a0b422796ca0b4a112c167002e23aa109c0170005079e2b881e68177024489087311026357405d83b91ac504be1578529025d071e00784470009066628d8b488323493c8cf418f80060b32067c05104aa033a0bfc00f05c6101c0b2803480cb17bc03284d0829f1b3c316413580664f840734119a7b24b946b1411585460664030410787ba07d41eb40f18a92151425e40b983a24ec49aa40b59f0a22dc7ec409f82fa48e2030caef002e288404f806109562bc204fc0b5013e2b8205ac0b9011602d2066c7fd0f4e25fa05cc0b921f62bc205ccaf3002e288410494590ffa1e9c57a809f15c2199c4bf8ae501721fbc56485ab097d02e600b8a210412516404f87f722361fc48c18adf019a182c8cf80e125ce192405c8106813f2bd457980171442082439e4061801e027c03088d8819b445c56f409f95e603c400b88d915de2b9c51080e30412027c066810681e3122c3098af115de045457980f115ce187c56f80e115de046404f801e82332b9c30f8adf01c2184c57887070c061bcc1048aeb26764b9c3fa87f10fee4b142d387e32306446c5648649021208b4028802900ea37843928ae10e3210c494b40cd8412027c8ea80e30e12180c99d84950fe21f1c24b805326761fd43f180930052229c4518aeb15d21a0c05d84b50e5d027e88d87f72675) (ReplayFast.packedGroup 6 0xafc2ea85fe807b00cc00b80030066050c9e995548077061c01d803307a6083401e81cd0aa20b3201ec0d7006500ee01995770066005c001803307a60b1433b8033030e00ec0a18145041a005c0008291123e016c033830f2a560a8400b8001209a2d94149856509e900ce01d8143028a083400b800102c201040b68033030e0fdc33b86cf007a016422a80a10372016c18788cb025251e4060856080b319dc2a580bf209900f61e893b4806701040b08143028a083401e81fd11060e5c22a8143007605840b68069028a083401e81fd11060f5c0728081037e070c1cb8041032e017433b854b00b2407485d8ff7216e3bdc7d981a10a3600ca040d34d24f501760348143028a00ec0b0820d007a07f4441816d07ae039402e894b06c101a601d8161041a050c0a2803d03fa220c1cb816d00824ed4054903b08aa02fa01ec16d035e4ed40c481af036205b401d80a900d202fc01e90aa80d306bc0d6816d008205840a1814510b603242ab930712b901060b6808100d2010401d8143028a058410681af03fa220c00b80010d9e028ca1b8967056a0262051c069008200ec0a1814502c208340d781fd1106005c00086cf037e070c0fa81070cee0564123806707d20e4c48f80a308ce12040a7853b026a13c4012869502520fcc114836b05c63e520acc069008200ec0a181f5010206fc0e180170002048c26285db029e2d942fc8218829f411c4ac803c824719dc01340e5835e06fc0e1803b041a091c07282b4810300ec0348041028605140b0820d035e07f4441801700021b3c2a782b50be6020422380998a76096c09d408180d201040b693070aae02041e89317004d02060a1814502c208340348041035e07f444185570386005c000854f0ba6151c29893070676101c2f986cf02da131c0df83a50bc20f5c345837d02b205bc202835b029e048c30585110c8101a60b08143028a1754064404182da08342008041007602fc81d80a91022152c8264041807605840a18145041a005c000816d054606b423a804106be220c367891f276a02640348081044d00ee0b6803a81f303e41ac403b811a00ec13e414f99c60db464a412395620db454940818286478c1c3927a807702342e0801702c205b4220803b0cee0d4c040853b099614a2040c44102c2050c0a2820d002e000436784a1029e0f840918041060e533c0c4808105960c4a1a9c16d088e1704a259577038606fc20c84888077005c000866f06fd00be017803b1cd10d2e1538f9a83af184c0eb40d9802e0362195c4ab069505562e083528233055408c425d805e09720f5c1eb065509162aa824487071c3c1c142c380761342155c00f0ab109ee13d864c814f05a405341158586045205dc2ab01750c36a158504814b055c052408185420202164c67702e606a60b5855c82970c341928f06827329941b18a5282532e8c09482c916fd001e003915303b606a43f94129975604a456d814b078a2e9c0078a4d16a602cc9b58b890e2604e21e2cbab02522b6c0a58b5307f6005c20d414b9756052c5b986ab02522b6c0bd8703040a170c5c942c9825223c42b88ada829704a44788adb029615c45bf414b879e23d447c812911e20a841e28b5f059229340a5806d174d0f165d5812911e22b6c943828d16fe14ac1e2800f149a48bc2a2412982522dfc2bc8baa825304a42ba8ba682532eac00b8a4d2afe04a4aae8b52825304a429d44a581ae063a094cbab094a106c5d3812916fe15e62bc857e894b003c5d384a524b62e222bac00f149a1c4c2ba853a8aff2e4c5d1857d8a36475a2bcc3bf175515d62538139171115c65d18bab0adb0f148eb454591662e22295cba717562dfc56d8ba32492005c52644b7838a02e21fdc3cd040a147c2f483fb0db63f021c7cee51caa3bac7718eef017a15a470f912f00950d561d8825a8273184c09c838f2279052e0a5919681f3478c347931680ef01dc1b68c0a80ef30141b18c2080ab19344704009828a084c004402780aa01dc4478f9a8013002c0238043116a0b1c25b8027059219dc150803f008e002c004816d07c203e416d8273061e00d429542458a8a153c12283548ab745f4173452b827621b212cc5b504b1107e295841e89734f5c25c91988ab3185430994628aa71c14aa488a884c3128c1d8825b103504d60cb863b0f8a11b4935803d21163ba47ca904720ee09842b6813487131aac17783b30711154623b85928a974e4c9f6454988620c7a1c0c38120b114fe33b812e81e303c48ed453b8cee3e44425867702da217a19dd3d723960192189c03d06760c4a296c26b09e62c4a1edc67707b514ae1ae80771f4d0e1e37286ed0de64e141c3436786ce1ee2189c31314b514a622d808f154e1994826423f847e39aa099c03b026500e601c80371cd914566fa91c287071c2c3828cfe80ef0c8c03b40e78006001423b847b038e188c1c1825b1dd2422c7ca8fe70ada16b4407876101ce196c1ef90568707096c055403d807a0e0c5f244c3a6fe130a256c12f26de23ba22bc3c511310d9e2e487d50f82204c25684570a2217b2092c263024908461088366882b012c24684150f710f6e3388f38871f145431f42e585ca0e3c1ed42498492096a267c529099e22fa294ce6b1bfa396a293d0930d2a423a28cc4470069145e36d82d68a2b071c20845098c26)))) (q (q (q (ReplayFast.packedGroup 6 0x49dc445402581ea07ca009c017000605d42c0847b08da004c012826128320a8a012c0170006004c0ba847708f605b42f9801108da00940ce863105320452012c02502ea05b4009847708f6004408a80170006074c445402582ea004c23b8017000602ac0869056802705d423b846d002e00441ae83a500c6004c0559077004a3d2c838848d02520ec45c18b8514821b645c54025802e01b4073401380c6004400b800302ea11dc236847b04b63d2c08c85011d5e222c05e8013058253040124119802e000c03192b907bd018e0088017000605d423b8063027609e4047825b286e116c2b585211115018e00b8175087601a2008c0110232005c0018175000211ec0b6842b08ee050c08a9231230e07940318300828705d40b68581095a05d400b800308f611dc0b681190c961b441ef401182e6005c001817508da127c09d84770b02222c24f8001286e00443db82a88233005c00181750b02483423d846d093e098409d8449087602f4a0c802591aa009408c8f8f1f1a10547bb411991aa0a941b281750a760a94236900d01260464809843d201612340f887d1095e188cab14119854a098c0cf843b2015020e019820d0232257c04185de827b12a48ea41358dc6100a086c2e104a502065c88ba1026a2e7400b8a4b01022df45d486a902520efc4aa408197522e440868ad9174204d45ce850f002e292c10481290a6e1fcc413803d0102017209ac10d15b2062409a852300cd04d65d483a5027a04d45be413d874a2e440868ad91742005c52583d116e21aac4aa8128826b2e445d0857d175104365c8801714960804094810d16e22e8428e85370ab61fca086c129172219b409f8b99002e292c1008ba1021a147429b87f50fe61f7441384df096212cc5d48b9d04d24a7c36d845108be12545c3410b8a222342003c51f000d041e66d8371171d03965c18371196503465588a9306e2290a064c5470aae174c44340c38c121c3424a40c18cee05b409740b982c64d8a054c16d008102962b98e7e8147049c0198146813f45fc487405d97f22f9c00b8a6317de0824600945f0fe21fcc3fe87e7104e1e9c02e8061013e2f2c3f486ab0ff62fd45eb852301520e94322409f80ba01845f3801714c608245f78c0128be1fc43f387f50fc6028c2518bff0d0602e48538bf480bb2f9c00b8a6304123004a2f87f50fba028c251809f17ea117c052805d179502963818209041d027e5f380170146128c53184a704122ffc0be8bef0966147435086832042166c3fa87f1085a1f8c8c187e726fe139c27b809f176a077441e8516814730040518be7014a01845fc80c107a22f2c2db8c0081832fbc5f380a500c22fe400b8a6317fe1a0c99d87f50fe21f8c3f380a90a462fd460080b98966146c18240a997fe2fe40198be717de08440338bcb031240845fa40a598022fe48a987f3104e1fd43ee870317ce148400b8a63027e19c41348795288a138435380b103cd028e5eb83bf09a900160348003000a174c4b3809d8592113a002c00300d2001424d861712ce02660d4844e810b21dc1858323029501a6001858108da526424d40678066330a02ed29f09621cfa02dc649262a0b5a01dc06716f602340338b7b194a016c00b8a9700660834000831b18921a1401d827f013a01745ea80d10576114c1ae8ca72ab6508c6338829051a460c3c38c1d0cee467c1888ca305da1114116834080bb329c01d827f041a019c5bd803306363124652805b015a323c0e0805d1056209c042405d994a329c64786651892070433b882b1e721ddc1e482b7062a40e429180b880773294106806716f600cc18d8c490d0a016c01d84fb06ba01a465394231056209c02e8bd5191e02146f984b70f9102166538c9d05c60206354894c80d3019c5bd8033041a0c6c6248ca518ce556c653403b841a019c5bd80330636312402d80170002035c06180d311da2f5432181bb0076319c1d7902a80cf32941b7806700b601a403cc2c91d1901a60198017000201bc03c4067994a016c00b829b00ce16942d5863b1945019e033844700ba32946478bd50066329c33282291f163c147cd84d3241e19447c9406780b6005c14d805d17aa18ec847839f194d017606b805b80b61fb43cc805d00ce0e94019820d00d207247d5843703da061c0c291cf193a319c8b3934905da31248f180a5048a090c042822280d3329402d87e71076019c1d2850d194e46c4354806880b7329c02d8523194a019c02d850d191e0e9464e86a923623264341823880b7323c019820d03923eac0c38c9d05c6016c63340698a46327202ecc8f00ce0e94019820d194e01a40e48fab030e3274171840f00ba319a034c677191e329c33880331e72042c0338c8f194e19c4034837718923294aad8c6707a62f541c684f080d3148c6538c9d0d522dec03381b70a1a323c338835d074a083465281fb108220ec3c2878f00d20bb48b382f518ce08a41e98bd480d3329c64786710066042c79c406780661a1c0c481cf0a1a083478f818b193a319c6478ca70d62017665291b110861e6c02dc83f193101669c491df0a6d0106477813d025d00f61ea84a480770c1c0954033807600cc00b8003058a06fc163403b8066050c0a2820d00760a3c0d681af031d00ee01e8041037e00cc15e803b27ee1212020c03301ae0834019803d059a) (ReplayFast.packedGroup 6 0x3ae41598f64813b111c0354093889a01ae007863a80d3003c00b80470a7501260198514801f004402486350be6003c00082590c660cc40914049802252dc024809d2a9a01a42fe8011059200d429985a300d61dc4a5f8167251e462c3ad834f2671012604e80690be617e400780010022041c04982c9006a01242d1806b0ee2158c364801b03ae52fa049c09d00d20b24049409d80d20272083c08d020d01a6007853b08da01a2083c011296903660088416812700442fe8475088200d403585a3297e036427d953c80d301a4023843b2b22112423d84470c460044a5a864d0252024c1c781011482290ca8e8a4e80d316049b78068817b2e3c5c184a71485011e23d847704261604a4c846d0926084c251930508da160415093f308ee02f4935847b283252640838769044a011c0518068820f023c22d82a90ce213a205ec2a108ee16049f9949908da02f40ce932f086902f62c082a1283211dc23d84e908f611dc2c0949908da124c37b408591822cda034c011023a01a4083808480d3047408380bd08ee04740088f9d083e10ec2368017042614ec034830d055104762238011023a19dc7ce411d823a02f400780010b024a5433b865d257200cc1ef411d802219dc04240a58aee029208cc29f058e0a44687411582f6077a086c68508d1041e8d08213052903d602380a281cb19d43e5919681c703843dd40d1806610da049c44901260044267409381a211dc2368011088e10ec0718e6b1cf239bc7398e711cf639dc34a85690b12024c24685af100e1ed422c84eb09da388c73a40e38022038c02380a3047d038e1918e9e81a311ec0088e591ca60c8c72b40b3888209ba033c0d10166019a066c7d317b1032ea8d8f04807300e478640b38206129c083406781ca3202022c55f0195001e2cc85c11f85000e66f8003000e3382001ccdf0166019c5948ce1080a19dc0229287000631b4a218cd8808b02cc10a804501020dbc066837520990336203806716520f2c06680b3008a0204627955b045e31b41e7819307523ff2066ccd319b2019c5948ce10166101400193b88167338466c8c9119be0ce46664045808a338466f800780ce2ca402e83cd002e2abc66c851f000e03d40598c9122fa1e7c462404599c20114648800300ce2ca4a258cd9079e510c6364045821a337c06687a50ff2005c55780671652080466c85370a1a0112069c0a1058d03363858067294e2ca2033cce1002e2abc66c820900ce143401980e30e0614e43f887f30fee1e3c3f3882722360334648803d00ba148c0698cd3084e1aa463683b7030249f49e0927f255e11441568407274e127c65840cd99be005c5578cd90412019c28680e30e06033429c40e399b2038c0018c9119c20834019806701a6148c78f8cd3022a31b2071c067074a14340718be707aa475c64840e399c20a8428680f519220f0c8eb40d399b2338438180670a46334c2868017155e0824019819709f202b423e80d311da06d423c80d7038a036c02e848701ea023c64886cf023a0f0c7938553065e14d4827406799b200cc0718c91007a084402e8c6d19c20edc0a1812d00ce337c0c48cd30a2204620a1ccd901c632446708033042231b401e805d076e03d400b8aaf04123eac66993ab0a224cd43f8878f099a49fa096c0e3192200f466c8ce10e0603d400b8aaf0412083427c80ad036623b40fe80db2552007a071ccd90e2200cc1068017155e0514096814319a632c40c48fab01c6072c05683a524b105166708cd9002e2abc104820d011e05146698511022a31b49a883bb080a154a08ac511002e2abc10483ad022a1e940868836828b0fc4019820d0dae06249a78faa8287338466c87110066083400b8aaf09f204b466986d703123eac63681cb015a23b40dd83ad251a03dc203412d99c20fc400b8aaf04124eac28887f10fe61ff43c788270f4e0fe45f39351074e31b49e493371151000e66f8017155e03d401e8cd9011e1acc6708405165208241e5851f000613bc0fb8cd318da117c1e795448007005c55780ad0202000c33b84051d3d000e00b80f5000600f404788b5087e063c16383cf098504563fc8f1c81eb03d45948115002e2abc66c805d04123384096852319a61aa420283c9268504b6670811501ea2ca40198cd919be01741088c6d076e046667086ab002e2abc104842f2685045607a8b290066005c66c808f0a1a33842888cd30312117c282852f021719dc0d340f599b203d428f8ce081eb01741e38cd919be03d4059c017155e02cc66c924118da023c1008d8f112207640bb8cd30d76117c666850b0d06488c29b40f5a2fa1fcc00b8aaf040214dc66f404599b2005c27c84ff011e000c0858cd308be03d4096847f090a011421486788217005c557810b19c104361b68cde81cf00cc8e140258da61b6c317401182ea11ec08680e708ee00440b681cf1bea08941bc802481cf17f4073410d81ce17f4008837902ea05b42c083df0959039e0ba801700061604008837906ee50dc14a86010e2a1a4c1cc40bd80660b42031cf0504c63cd2008c0110a75004e50f8a490a3e293a008c017000600440e3956280230044036801302ea11ec23b816d044a005c00181cf1bea00961fb83d68023004c0088017000605d42c0800108da1804a1b949902da1194215847b08ee009409d82a904b6)) (q (ReplayFast.packedGroup 6 0x240548441074a02f400b81030a1a11cc064807d06ba005c0158085021a04c46428fc90d06199404391b71e7220cc269874b0fca4c24273408586ba053c41b80850f4a1d2c0d541038a7605641ae85a5017a040c00bc02b002e03b428d94150261005e00b94b90241040e1ae85a5017a032403e802b0cee531c1ae814f229e0212064c11d0192075c674833319d50326a0a851b019102f617180bd05c2040c14f823d0d06333c49e8cca82c7051c020806a828f19dc08980430146009a066cbdb0cce0332099c03b162504c66528c89030d041e1ef808b1d1d0256a858095020e3c0c3ec8ef0812b0bd479a405b84fa19340b1401d812a0074070805a81df014405d405b82f605e402d40bb8b96024401480750e2e1c94394912b0a8602ec14b80ee80bf4494a2c86df00bd049e06d8004821b06cc58984a709562c3c0058b14818f031c29c40598e120162004c00f001103ce0f181ea81b300cc0fc4099801e157a04bc0011169011600086d4808319dc01981a70cee01041a3844702e63aac0198197098a4664018831f07824ecc95b80f32301010633b8033025e00cc000837b04e209b402085c10e2a094410680970a96035cac282c7008a046204bc1d10cee000401982a107ae4bec43a95190436071419b93b3088e0f02020c6771d3e424c7f68f9b0ae6033c88582a70d7a0102034c3e50219019625584bd003d00ae14d826b02660c0200dc31b2839001625589430571000629d8213028e01a400780050af6110445d89672832000414885c5005641b48dc907b202e025c3de8f9a800b084c0028069028e003c14a801b237e019423880111112009c0e18127262e1364292401b842601a404c80d9000a051c007829527ae466425c847d08e213148de84c104c2127c00d813128ce4dcc1d183dd0545036604c82c9001e0044326813a8133084c0a380690022036404c40058426003c14a8011000a110429d808f03260afc20b808f06aa0ab20c9c0050a761104221800f00220b4432682ac800b14ec007808f0003001400082ae82cf12ac29d41558346076c2434147801e4c1207bc1cd0956323a06ac1a91e6903162268518802b0bf417f80151b51011609582df073900361f380e10921002e035800d001601b42e0800f01664bcc054837b05ee0112006c5c10821002e035800f250a1044005844102a9002e04e8093008a155c2dd8509001e4a140058613001a035410b40458b7609642208302801b0dec17c82cc8017003c31d80098b8205b4208803322da1704226844702da00d42cc8677018a059c022824b24420024005819303da120c9e79230801719dc2e08447089a05b401a80c50066059c0229221001200340058483032a1222004c16d07c206e476b8009017e0ed2062c16d0b82104406240458b3217048b68147067a028c12580f7055606e402240c5806607e406280430b821134223816d006a16640b381b50dca45b421c824c836b010c019915b059506160c28835036e0b0c0da817d0e121a1414c869a83a718148a64185836e0b0c1d287a7030a05dc3d4817c830b1d340be81dd07aa0f3c0c281fd05ce074a0eec1b7058606d412181dd0cee0a6482641dd8f061db43c6868506f201b40dd819d045216ac1a2880904ce07c4418822d267a207c0ee82b50b790b0e1b181b480fb329c67e807d19d506a6422853a8267081c0d4403982660b0c01c4171899241aa091cb05167a0d5c5854017802e048a08ec0170239032600b8170810b005c04240bd802e02f2033c01700cd000600080c88027005c00940b9802e02e2002c0170009098600b82608273005c09c4305802e219a12cc00104b10c0e00084608603005c29642f5802e3442101c01704050b8e00b83f285c3005c1a442d1802e0e42120c01704810abe00b82ae8057005c0154121802e0482144c017051106f600b81bc842f000410b40a78002029a0dcc01703710b3600083028597005c1f542c5802e1d9215fc00110f90af600b9136856f005c9b04103802e040a15ac01708b50ab600b8870811f005c04742a9802e1f5a152c0170e4504ee00b813a853f005c39c429b802e13ca14cc01729b10a4e00b93268523005c553428f802e29a2146c017148909e600b8a3884d3005c51d4253802e287a123c017147d091600b8a5a8487005c533423f802e295a11cc01714c908be00b8a52844f005c5454225802e29da111c0171519086600b8a548423005c54141fd802e2a3a0fdc017150d07de00b8a3c83eb005c51141f3802e29420f8c01714e9079e00b8a6a83cb005c53741df802e29020eec0171551076600b8abe83af005c55a41d3802e2aca0e7c0171561073600b8a928397005c54c41c9802e29220e3c01714bd070600b8a72837f005c52e41bb802e293a0dbc017150106d600b8ac68367005c51441b1802e289a0d7c017144906b600b8a328353005c51741a1802e2b0a0cfc01714fd067600b8ac4831f005c538418b802e2a5a0c3c0171535061600b8a3482fb005c5604177802e2a720bac017148d000600b8000822b0f8c08a416f8b921eac3da845d09d614920b1c06b010105861b5836d025105662e0806a829f19943418d24829753c49634145a11e4244360908a828711ac7ca412d86ce012a023c00f002e011a091cc8b153a129c653411d99322a542538c82820f) (ReplayFast.packedGroup 6 0xf3ca2540e98b4e181c8aa40cb8a3a198434a923303a64552048c7f50fc64a5c216849d0936036c3778230803b1924028809100520072059c829107617ac312858c811f005c02e402d8002016a015c0330da1005e0008009002e19dc06540178012005c01585071dae02cc10a802d054205941ff8619072a03a404740cb8056005c2f0938f0a0e0c942b040b3805600b400b82a107ae19dc0008875034d023e07583190cee1582015c1730056023c29d402b81960a84059802b088609ba0b9c16b002e19dc43240cb8cee00041a5801700020024065816b10b213740008009006a17a429d808f245e05f20b5c677024b111c001410182e600ba016c53f002f0a8406c800102d600b40b5816d0a9a00249c8844b0442005c04040ef889a00b2075cf8505663b6a06ac0ef05b1011e02e81f309562eca015c047005e19340154095808e0004004802f0a7602b404083f50c4a3e5c834832327aa0c8418480950701011e017827c80570004004802f0a7602041fa86251f2e00ac19080d4805f0044004853b008e03ac0808e691f163e5c017862504ba3dac09282512312065432f817e832b19dc7cd41259f2e3e2c0b68194820304040b680eb0022011c7de8197024a4f54128825b04c6462436541258022002429d862500ba05b47488f29024a38d41938ee10eba413c15d88131aae40220cbc011001214ec0808625008e05b401c82b10452020413b819506d2144c87c904f068e1af20cac011001218948c982f30f5a1c6c29e81438cce19dc005410182da19dc33e40eb889e011e33b80110006011c7348e9f001e03aa023c011087605b400180471d7e3bbc1968eb2808f002429d8101032a3c147cb8f9b1f1a011c42e80351f1e136c0a141958a760024092867c8247020456b84ab04a5001e00381228103001c040405d800e01720c9c0070f5d063e003838282fb001c1204179800e06f20b8c0070db9058e00392048237001c08d408f800e023a0adc0070d6504ee003813a82b3001caa9414f800e089a0a3c00718f905160038c1e8263001c618412d800e31c2090c007039504760038ca8822f001c651410d800e30f2081c007034103c6003819e8193001c0ce40c5800e063a05ec007188902de0038c0e8153001c67640a3800e30da04ec00715f502660038c088127001c62f4089800e326a03ec007195501ce0038cee80db001c67d406b800e3182025c00718fd00de0038c3e8033001c67f400380aa1124001816d0cf9000e00384790a76015400880090c4a006474f8e9902da397426d80028033001c29d805500220024312801908f211bc044843b000600dc035804b20e205b426d8f2a80d741dc0b684db1e59012e31285c9009615042f64037a0f6108405b90748033001c23c846f0a7601540088009011205143128037087600640018671237241ec096908c80cf0cb4005405588920154033904906464242033c0070c9a09f4040853b008f011c02dc6250011015629d8f97008e0024312844900b500de74f86c11d31006683a86c120e1002e02a90910aba002c00c817308410066003801100320022005c55d1f3604bc0d38037001641b202ac03720da069c097855d1f360154005c2510022002408b8eef00164f5202ac0070aba00440048f9b034e00dc836844d1d3e110429d9075008a3fb403d88630b0e12a40404045800e03c201bc447006d002e00882a1054e1af41c6800a806f001c2ae801100123ce47cd8037025e069c848843b089241d429d8e9f0842049431280811b463bbc13b82a708621af2021c431034e04bc1bd83ff05c900561a38014807f140c7bb4035800e000a016c02b0002002429d8441088e003c7348f8b1d7e3e34080805311b500ae02180a30cee00b2007c02b0646003c0b68edc801f00ac32f800f01ea00b60b68026801f00b4015800f064605b402a402d888e00ac19180090ae600b4378875f0f624dd40b6903c805b001c12884470056003c191865f02da009c44483b5071a046c98b402b801200ac33b8e9f005a41b408b825f02da4132016ce9f088e4244092853a805719dc77740198102005e312853a801f0024159800f0ac205b40158edd06123b6a007c009056605b41918edc80133e6400780091d3a00fc0b6904b0612028c81b4009802e006482580090cee149a00bc06f0012005c7cc8351005a4374847803520e60d0c039403580de002400b8f9906a2437421d906b06861c9a015c87526e100660b6800e802f003c0b68007001201bc86e801708de14ec7cc908f04fa0064150829d1fd60ec409d401981b2003a00bc00f02e20a8406c4009888241cc2238009001e3e6412f816d2095003e7cc8f370cee0fba005c37307ad00268358053069a0062003c06b089a001c01a806d005619dc1ae85a50a76002c03e8159001e00240548447017a0e9424480451cc20e2c00b8101031605f40eb814f03b100d62238009089a13ec33b806d001e01f429d800b02b200d491884fd012646640334093801e01f40058009089a13ec01a923109fa19dc03685a5000e14ec0ac8e65017900d604c867700120314226806d001e01f4244850d0a76002c0ac815b098a466403391a70551001e04e806b000e01b4020400780d6024c01a800701cd021615d8cf680fb01b4035800b0a76051c33b85a506ba02b40ac809d02c6))) (q (q (ReplayFast.packedGroup 6 0xf3c6f98174806f0dd4016801f0102182c01e8215276a1d142048129079e0bb4372927b045a00dc129803f8c92493c15c40378102182c102803703762dd4070817b05a60ae201bc2050102182c28f85370fe2460c3c78649230a07da016c01f0102182c01e83e715ae2e94380802d06ea4ed43a28129079e0bb45b7880b230a2e5c3c88683091500b65b48ba5007a07bc19f83cf02520a0401686a91736551c02b845f0cee04ec862402d8d0a02045d287010392182c1f3818308c61dfc41d919f236209fc6f98110804f03843059197225a038c3f885670b4e460c3c7802381aa467a00fc037005a007c60e803f004e03ac044401f803e00dc61d401f87e2007c0f28023080d00fe00b803700862eca01bc037007d010e013808900864a6c37e803d1876079457c820100bd010e6088037181900fe00f8c40806f010c01f801f1846102c01b4043803e010c01e8aff004e02240758c1306f24ed41d29447080d010e00f8017177100fe0f8801f803e00fc00b81f2807f007c0e0804703ce00fc4bf87a50ff2010a023c03f0e06009c044803d03ea03ac02f828e807f081410581f5007a079a00fc03f003e01bc01e804680df007c0868c21077e093a023c017176d007e00f803f0412009c0448033008e12ac03c806f05721ff43d3807b00fe01dc696407f804e022403d873d180901ee019820d02ae01fca914079808e12ac104835d0cce20744648c18808f051419c8130803f00fc01e808f004e02241bc803d04121c0c255804700f20ae491f88810fea1fcc3fb86db0fc6209c88d881f0c5601ec056801f020a037c07f80750e4a005c38c8bad1762360c94b407b810603441d2862880df036c27d806f000901e60138089008e00f401980b70bd22ebcaad8bac808f00cc0ab818d00de049c03f4043a8be101a01fc03f02ce027201fc043007e025c0a2403f8086492461084ab1292147c4a282090796199ca0d814b007e179c35280dd01ca305422f867721cd010e0b3851f04120434333802701120234098805906c6010c04c403f828a059460d402784a2009a016c0171765009e0448027005a00fc6f14043801e063201fc163001e1572016c047010e085404483750cee01e4016803f04b6046c1ba82150002237416380a502be028201fc00101e6034c46e402d8112021c33b8215005a096c0b68042805b0224043837500f2011c013806f018202141e78677007a00040048017088e046c89882ff00f6464413280b5005a0c5c333803e80f3153c0ac824880bf083c2034027808e021c05183d5079e01e40448027005a0dbc74683750cee026c74f85ab0cce2bfc0c2896112ca017a016c10d03821d1c57e4027810e0f3c04480c30226029c0ae802d04b6058c01340c3810e02241ba81690cee4f34052811b04b5028e04393b50cee028c0b4812e81473a3c74f83291cd101e60518087079e021c0448c3904ca0dbc1ba80788147021c61c803d15f230ec1e586670cee4172023c017008e14ea02fc4ab0402005c02f9125097e101c30386690cca032a043c0a300fa022420380870186059c0e040c3841616ac1b880ed119207c2043c07d01461c3c04481e51872081c2d583711a5a1e844168087185d028e03e8089018a028c103810d22d21e943fc840728be00da04bc51f0ad902265ae8b61012e01f413c8081095603bc22b8acb01ae02245ad8848812f101c13c80810956082438680f91596147429c87f322fa1fd43ee80ef05ce04fc5ab8155079e02b405880af025219b425f84e109be16a420e84230962025c5b0867716b20c741e581d502de030a08bc00f1e4903e601e80ef802e2cfa052c1a7033604ba04ac15b031e05c4652402f814a08aa011cc1d1872008c617402d81f24d1a007c2c902da003c077827d0c9a0204016853a801f0b2400080ef005e19347cb800f02d60252087cbfb041208e207bc6772099035e0b0807c8113062406b8523005501f629d80f7023a045c01a8121041201f4a2f87f5105a047c1b7813d011103de08f801701ee12ac11f81870b5604cc0e6810f0cda06cc34e80d71056209c0bb80ed03fe00ccac282110d560ecc322413381ee12ac0c3836f023d03de08f8ca506de04cc652811f0b5605f464c8683101205e464c9263193a187c414814101ed05f60c58ca5023e16ac60e860b02fa08b4324877d193220b4341880882fb05f4037811f194a19dc03d866d01ed05f61648ca5023e16ac74d80790cee05b4223922b191d050625987df0fce1394426842d08a2126a08fc17d16f503f607e8497023e05020bec08102ce091a0b9c1910571036609f83da817337cc2ee9544809f1c5c027805326b902de01084268137043401b80b72ab60262010c0d90a7e19dc2ae83d1056e0b140b5809b06fa004405c8039002e002433b8eab034e00c400583c1071a0ba4211839b081a1eac3d987b1043a44ac3b082551e0a3ddc26e85cb00424ecc143866304661d5209ac3d10269059625593b88137026c0b283d1058a455a0b2c3790225026e04d8135806614fa04dc37902ca0a4c15e809b026a0e820b2c3790cee07a209ec683291903a6305878110461924317822d0b4a09d205dc5a9017503762f180e90e1a1d5c3aa872d0e4204f49b5848701ba35ca09ed1970fee207c88d87f10f8e082405894091b3616f49fe813c81d7) (ReplayFast.packedGroup 6 0x9cc0118005000d0026136800c800b0024002402f80120ef2016c00900b900ae00481388053002405f402780120f7a011c0092839008600482dc803b0024121401980122ff200ac009047100460048bfa801b19dc22380110019002633b800f0aba003c00a800906f219dc08d83750149002600a844d001e084c00a84470cee0024128826d001b0eac00e801902a60032004c37b00fa005433b835d088e169410984410016002400e801910ca21a42b780390a92109401a80530b2201c43d58e3d1a3d00560078113003e0de429f801f079e19dc00581a72a56005412d401f803e0d74a4180d6803f04040094005859e0012001c0031f2d00760018f8a8037000c7c44019800639a2009c0031f0d00360018f6a800f08ec00f4003801e042c00384470006135c02a4003800e135c00380f50006004c00683fd07fe005c0038447059200c433e8e350ebe0dd439582e5009a0c7a009c003000e111c16487a28007001c26b8007024a000a006c00d000d000e00384d7000e111c02a80110006005c00384470592003c1bd8e5104f600bc3ac8763066a001c22382c9006219f46a885488007001c26b80070006003607a812e8007001c223801309ae000c006401381ea001a006c007088e0b2413e8277068e004412880171ca200bc3ac912b0026001c22382c904fa09dc1a3801129ee046416382db0019004e1eb801306fa00240338f211aba3aca009c38d01f500361ec820d0255001e00786770592157400b83c10062019c9ea8063230209440224005800a023c00b8007001a023410680330036004c5ed824311922ff2009c013047e104c11c8339037d004e04a8013077e0062009c03b0956004a00cd5270f420bc44168bfb17da04f45f2401380762f6410480cc801b0014003808d011e005c00f80610406041c04583df0026006448a823f122200345ea4019803e023c305801722b21e748c180010012179c00e80190c91007600084130e4e115c827844721fd00660678f88802700140458005011e005c1218bdb17fa0b049324007811e005c03e82dd040e2d5405f93c905e22d3a002c01f000e00140408017169e234c46b82dd02522d540cc860b0c82009c6d6400d8a3e00341dc8018801b12ac38680e107ce147c8a9801901c6121c3f8817b016202bc07e887e800b001c0478007001a001400b813500c22fec0468379004a2efc1b18117027e2f92002c007001a007c00980170009006630580e10c82038c6d691970bc600a43f8918305b20b5c02891a922c601d2002c37d003e001c00c80e1041212ac15c806502e6001444987f10b9646a401491830ee6341416c401980420de4122801907a2003c06c8060803309140df8083017201840d281c68027005c1be824301c2082425592e700ca05cc44985670b960fb48d4400d803e182c00383e700261c340068019002e2fc449b8c031276090c34180e1041212ac15c806502e600143f882830052118c0278385029a125a00ccbcf130e07f2006c01f000e004c386860b07ce003400b8909178e243410c8bcd0572038410484ab00ca1a0c3f8889308c61afc013400d803e005c00c808d06f2008c030803301ce473c006850d051600aa006c6ab0e1a182c0068209021e08bc122802d00d2199424c87f9016643ba006c0e702921c3430581e10fe21ff48c18499005a0384032817301c60034056821f050a00740c080490a46249a016c2890471008e2a58432803302341bc821502ae0c6c0738137002e018416086ad040a027a009c60b011a0de4009815701ce005c03082c117ca2ff45fd8bc917da199438088948027004c00b82568027005c5fe4007803e00f400980eb011a0094003830501c200643058023167233ac62e8cfd18f6080401f402381d60234012830525361bf401e802318f2316c59b8ce90d5605ec10084e2804703ac0468025060a4a6c37e8379007a199c17d82010046310c1b180f68047083caad8c4c8033064c0364007811a0094075803d000e0814011802d01c200dc00c804b00e601ac01fc17b05de0d8c3c54037840a00dc0a380a9012605ec1c48151022a1e5a01bc51f040a199c01b812d017a0d8c02c40378cce10ca016c10301e20324aad814e804700f40758007040a0234012929b0dfa512c1bc800100460614016805b006e088c10781ce806f0234012944b030a03ac333828923c20a92016c2052886088c0fd822506c653ea003c08d004a4a6c37e944b06f2001c0118185035a06bcaad81b0804b0854007831a804712ac17580e8802700f4150801f010200b438680370026094c0918add113e226c56682090252008c56783cf0156031a011c6850412182c070870d07ce1aac24c8183096a12ec24787370efe16a42d387990656008c0844013806e00b400f820501021c34305803d07ce04a401281bb002609a434285370fe2460c24c846303ee1aa41e781751be609fc92181df08be02441464025807a00fc040860b0542038425580250a3e454ca2186411b5a038c3f885e30162014403a91830e4a515416b4025810212ac070821d040a1c3430583e711fa2db43428237046a010c3f887f723061e3c231911b103e0b5c012832b021202ec9e54043810202ac8cb403f840a0204305803f01021c3430583e70376004c13486850a6e1fc48c1849908c60b540fb86a904fe)) (q (ReplayFast.packedGroup 2 0x34001801c8003000400b800706f200240158012800705b4333800b02c6000a003c00502ce001a006c00f02250026000808d0049001e00b800f0032050c0084005802e00b2000c001002e00a4009801f008201f40178027003500061288005011a00240008003002e00b402d853a800b005c128808d0026) (ReplayFast.packedGroup 0 0x38017000a005400080210b56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28022 : (runProg 6 (evenMask 217) (s28022,get4 s28022 0) p28022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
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
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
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
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h76 h82 h88 h90 h100 h102 h104 h106 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,Z7361,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4700,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1653 u88 88),(R Z5416 u126 126),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2801 u126 126),(R Z6468 u104 104),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4022 u106 106),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u76 Z178 76)⟩,⟨Z1025,(R Z4837 u126 126),Z1025,Z1025⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5725 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z3019 63),Z6769,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z366,Z4254,Z366,Z366⟩,⟨(R Z1285 u90 90),(R Z5120 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,Z5890,Z2330,Z2330⟩,⟨(R u63 Z3266 63),Z7033,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4466 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,(R Z5267 u126 126),Z1464,Z1464⟩,⟨(R u113 Z2573 113),(R Z6212 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3542,(R Z7198 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7442,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4752,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5462 u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2855,Z6568,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z4124,Z7604,(R u65 Z232 65)⟩,⟨Z1076,(R Z4877 u107 107),Z1076,Z1076⟩,⟨(R Z2028 u104 104),(R Z5746 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3097 u44 44),Z6806,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1302 26),(R Z5170 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2367,Z6028,Z2367,Z2367⟩,⟨Z3326,(R (R Z7068 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z692,(R Z4506 u124 124),Z692,Z692⟩,⟨Z1497,(R Z5307 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2635 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,(R Z7217 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R (R Z7504 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z951,Z4776,Z951,Z951⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5508 u124 124) u126 126),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6638 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z277 102),Z4172,Z7696,(R u102 Z277 102)⟩,⟨Z1122,(R (R Z4900 u112 112) u126 126),Z1122,Z1122⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R Z5834 u112 112) u126 126),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3194,(R Z6906 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z481 u12 12),Z4322,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1363,Z5195,Z1363,Z1363⟩,⟨(R u49 Z2515 49),Z6110,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R Z7100 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z4546 u124 124),Z715,Z715⟩,⟨Z1514,(R Z5350 u124 124),Z1514,Z1514⟩,⟨(R u100 Z2692 100),(R (R Z6366 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3665,(R Z7256 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3971 u126 126),(R (R Z7523 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z985,(R Z4795 u112 112),Z985,Z985⟩,⟨(R u102 Z1900 102),(R Z5651 u126 126),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2968,Z6738,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z308 15),Z4208,Z7786,(R u15 Z308 15)⟩,⟨Z1174,Z5075,Z1174,Z1174⟩,⟨(R Z2162 u44 44),(R (R Z5851 u106 106) u126 126),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3247 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4365 u126 126),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u26 Z1396 26),(R Z5221 u126 126),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2539 113),(R Z6172 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3496,Z7162,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4652 u106 106) u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5394,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,Z6402,Z2753,Z2753⟩,⟨Z3718,(R (R Z7311 u24 24) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R (R Z7401 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4710 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1657 u88 88),Z5440,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2814 63),Z6490,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4032,(R (R Z7556 u24 24) u88 88),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1046,(R Z4845 u112 112),Z1046,Z1046⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5730 u124 124),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z3031 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4265,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1290 26),(R Z5134 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2345,(R Z5964 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3270 63),(R Z7041 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4482,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1470,(R Z5290 u124 124),Z1470,Z1470⟩,⟨(R u49 Z2597 49),(R Z6230 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R (R Z7489 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u26 Z875 26),Z4757,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5491 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2881 u24 24),Z6594,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z4128,Z7633,(R u65 Z239 65)⟩,⟨Z1084,(R Z4882 u126 126),Z1084,Z1084⟩,⟨Z2040,(R Z5750 u124 124),Z2040,Z2040⟩,⟨(R u63 Z3127 63),Z6838,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4296,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1306 26),(R Z5175 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6040,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3353,(R (R Z7085 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z696,Z4522,Z696,Z696⟩,⟨Z1502,(R Z5311 u126 126),Z1502,Z1502⟩,⟨Z2658,(R Z6322 u104 104),Z2658,Z2658⟩,⟨Z3620,(R Z7224 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3881,(R (R Z7509 u24 24) u88 88),(R Z87 u82 82)⟩,⟨Z965,(R Z4780 u112 112),Z965,Z965⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5604 u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2927 49),Z6672,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4180,Z7729,(R u102 Z286 102)⟩,⟨(R Z1126 u88 88),Z5057,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2135 u107 107),(R (R Z5838 u106 106) u107 107),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3199,(R Z6916 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z512,Z4327,Z512,Z512⟩,⟨Z1371,(R Z5201 u106 106),Z1371,Z1371⟩,⟨(R u113 Z2527 113),Z6122,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,Z7108,Z3455,Z3455⟩⟩,⟨⟨Z719,(R Z4622 u106 106),Z719,Z719⟩,⟨(R u26 Z1518 26),(R Z5359 u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2706 49),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3682,(R Z7282 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R (R Z7528 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R Z996 u24 24),Z4801,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1923,(R Z5662 u126 126),Z1923,Z1923⟩,⟨Z2979,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z331 79),(R Z4228 u106 106),Z7807,(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),(R Z5081 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),(R (R (R Z5858 u107 107) u112 112) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4424,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1403,(R Z5243 u112 112),Z1403,Z1403⟩,⟨(R u49 Z2543 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3506,(R Z7173 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z746 79),(R Z4662 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5401 u106 106) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2768,Z6410,Z2768,Z2768⟩,⟨Z3735,(R (R Z7317 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R (R Z7407 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R (R Z4718 u112 112) u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5452 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),(R Z6508 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4040,(R (R Z7565 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1057,Z4851,Z1057,Z1057⟩,⟨Z1983,(R Z5735 u106 106),Z1983,Z1983⟩,⟨(R u127 Z3062 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4269,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1294 26),(R Z5141 u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2351,(R (R Z5976 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4490 u107 107),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1480,(R Z5295 u106 106),Z1480,Z1480⟩,⟨(R u49 Z2610 49),Z6244,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z923,Z4765,Z923,Z923⟩,⟨(R Z1788 u36 36),(R Z5496 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2885 u24 24),Z6600,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z258,Z4142,Z7646,Z258⟩,⟨Z1094,(R (R Z4887 u106 106) u124 124),Z1094,Z1094⟩,⟨Z2083,(R Z5820 u106 106),Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R Z6884 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4304,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1311 26),Z5184,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6052,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R (R Z7089 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z704,(R Z4530 u107 107),Z704,Z704⟩,⟨(R u26 Z1506 26),(R Z5321 u107 107),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2672 u36 36),(R (R Z6350 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3639,(R Z7235 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R (R Z7513 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z970,Z4784,Z970,Z970⟩,⟨Z1871,(R (R Z5636 u106 106) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2946 113),Z6713,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z290,(R Z4188 u126 126),Z7747,Z290⟩,⟨Z1141,Z5062,Z1141,Z1141⟩,⟨Z2144,(R (R Z5843 u106 106) u112 112),Z2144,Z2144⟩,⟨Z3203,(R (R Z6932 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),(R Z4348 u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,Z5205,Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z6130,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,Z7127,Z3463,Z3463⟩⟩,⟨⟨Z723,Z4632,Z723,Z723⟩,⟨Z1529,(R Z5366 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2731 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3689,(R Z7291 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3998,(R (R Z7535 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z1016,Z4810,Z1016,Z1016⟩,⟨(R u102 Z1958 102),(R Z5695 u107 107),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u26 Z2984 26),(R Z6756 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4240 u112 112),Z7839,(R u79 Z341 79)⟩,⟨(R u26 Z1241 26),Z5085,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2304,(R Z5863 u112 112),Z2304,Z2304⟩,⟨(R u127 Z3256 127),Z6968,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4448 u107 107),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1412,Z5255,Z1412,Z1412⟩,⟨(R u49 Z2547 49),(R Z6188 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,(R Z7177 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4672 u106 106) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1606,(R (R Z5407 u107 107) u126 126),Z1606,Z1606⟩,⟨(R Z2778 u38 38),Z6434,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3758,Z7331,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,Z7412,(R u65 Z27 65)⟩,⟨Z811,(R Z4728 u126 126),Z811,Z811⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5458 u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),Z6536,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4048 u126 126),Z7577,(R u65 Z221 65)⟩,⟨Z1071,Z4856,Z1071,Z1071⟩,⟨Z2022,(R (R Z5739 u107 107) u112 112),Z2022,Z2022⟩,⟨Z3093,(R (R Z6802 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4282,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R Z5147 u126 126),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2358,Z5996,Z2358,Z2358⟩,⟨Z3318,(R (R Z7054 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z688,(R Z4498 u112 112),Z688,Z688⟩,⟨Z1491,(R Z5300 u107 107),Z1491,Z1491⟩,⟨(R u113 Z2624 113),Z6272,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3596,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R (R Z7500 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z941,Z4769,Z941,Z941⟩,⟨(R Z1817 u107 107),(R (R Z5504 u112 112) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2907 u88 88),Z6624,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z271 u38 38),Z4158,Z7686,(R Z271 u38 38)⟩,⟨(R Z1102 u24 24),(R Z4894 u112 112),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2099,(R (R Z5827 u107 107) u126 126),Z2099,Z2099⟩,⟨(R u127 Z3165 127),Z6898,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4310 u126 126),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1355,(R (R Z5189 u112 112) u126 126),Z1355,Z1355⟩,⟨Z2478,Z6100,Z2478,Z2478⟩,⟨Z3393,(R (R Z7094 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z708,(R Z4538 u112 112),Z708,Z708⟩,⟨Z1510,(R Z5326 u126 126),Z1510,Z1510⟩,⟨(R u100 Z2683 100),(R (R Z6358 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3645,(R Z7247 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R (R Z7519 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z978,Z4791,Z978,Z978⟩,⟨(R Z1893 u38 38),(R Z5647 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2956 113),Z6730,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z294,Z4192,Z7763,Z294⟩,⟨(R Z1154 u24 24),Z5070,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,(R (R Z5847 u106 106) u112 112),Z2154,Z2154⟩,⟨(R u63 Z3237 63),Z6945,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4356 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1392,Z5214,Z1392,Z1392⟩,⟨(R u113 Z2535 113),Z6154,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z7136,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),Z4640,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5371 u124 124),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2739 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3697,(R (R Z7307 u24 24) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4006,(R (R Z7544 u24 24) u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1020 u82 82),(R Z4831 u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u102 Z1968 102),(R (R Z5703 u112 112) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z6761 u82 82),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z349,(R Z4247 u124 124),Z349,Z349⟩,⟨Z1277,(R Z5098 u112 112),Z1277,Z1277⟩,⟨Z2318,(R (R Z5869 u112 112) u124 124),Z2318,Z2318⟩,⟨(R u127 Z3261 127),Z6990,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4458,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u76 Z1437 76),Z5263,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2551 49),(R Z6196 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,(R Z7191 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4688 u107 107) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1630 u24 24),(R Z5412 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u102 Z2791 102),Z6452,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3762,Z7349,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7387,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z4704 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1654 u88 88),(R (R Z5417 u124 124) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2806,Z6472,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z181 76),(R Z4024 u106 106),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u76 Z181 76)⟩,⟨Z1037,Z4838,Z1037,Z1037⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5726 u107 107),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z3024 63),Z6770,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4256,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1286 u90 90),(R Z5123 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,Z5918,Z2342,Z2342⟩,⟨(R u63 Z3267 63),Z7035,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4468 u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,(R Z5285 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2575 113),(R Z6218 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,(R Z7201 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,Z7443,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4753,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5463 u126 126),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2859,Z6570,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z4125,(R Z7617 u104 104),(R u65 Z233 65)⟩,⟨Z1081,Z4878,Z1081,Z1081⟩,⟨Z2029,(R Z5747 u112 112),Z2029,Z2029⟩,⟨Z3124,Z6818,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R Z4292 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1303 26),(R Z5171 u126 126),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u102 Z2383 102),Z6030,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3328,(R (R Z7082 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z693,(R Z4508 u124 124),Z693,Z693⟩,⟨Z1499,(R (R Z5308 u112 112) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2636 113),Z6298,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,(R Z7218 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z960,(R Z4777 u106 106),Z960,Z960⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5594 u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2912,(R Z6648 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),(R Z4174 u112 112),Z7704,(R u102 Z282 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4901 u124 124),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5835 u124 124),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3196,(R Z6907 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z486 76),Z4324,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1364,Z5196,Z1364,Z1364⟩,⟨(R u49 Z2524 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z7104,Z3420,Z3420⟩⟩,⟨⟨Z716,(R Z4548 u124 124),Z716,Z716⟩,⟨Z1515,Z5352,Z1515,Z1515⟩,⟨(R Z2695 u124 124),(R (R Z6368 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3668,(R Z7264 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z986,Z4796,Z986,Z986⟩,⟨(R u102 Z1901 102),(R Z5656 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u26 Z2972 26),Z6742,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4210,Z7793,(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),Z5076,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2203,(R (R (R Z5852 u106 106) u124 124) u126 126),Z2203,Z2203⟩,⟨(R u127 Z3248 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4366 u126 126),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1398 26),Z5235,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2540 113),(R Z6174 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z7169,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),(R Z4656 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5398 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2755,Z6404,Z2755,Z2755⟩,⟨Z3719,(R (R Z7312 u24 24) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R (R Z7402 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R Z4712 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1659,(R Z5441 u124 124),Z1659,Z1659⟩,⟨(R u63 Z2815 63),Z6492,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4034 u112 112),(R (R Z7561 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z1048,Z4846,Z1048,Z1048⟩,⟨Z1977,(R Z5731 u126 126),Z1977,Z1977⟩,⟨(R u63 Z3036 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4266,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1291 26),Z5135,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2347,Z5968,Z2347,Z2347⟩,⟨(R u63 Z3271 63),(R Z7042 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4484,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,(R Z5291 u126 126),Z1471,Z1471⟩,⟨(R u49 Z2598 49),(R Z6232 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R (R Z7490 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z887,Z4760,Z887,Z887⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5492 u106 106) u124 124),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2882 u24 24),Z6596,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z244,Z4130,Z7639,Z244⟩,⟨Z1085,(R Z4884 u106 106),Z1085,Z1085⟩,⟨Z2050,(R Z5751 u126 126),Z2050,Z2050⟩,⟨(R u63 Z3128 63),Z6842,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4298 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1307 26),(R (R Z5176 u106 106) u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6042,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R (R Z7086 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z697,Z4524,Z697,Z697⟩,⟨Z1503,(R (R Z5312 u124 124) u126 126),Z1503,Z1503⟩,⟨Z2665,Z6328,Z2665,Z2665⟩,⟨Z3632,(R Z7226 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R (R Z7510 u24 24) u88 88),Z88⟩,⟨Z966,Z4781,Z966,Z966⟩,⟨(R u100 Z1860 100),(R Z5606 u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2932 49),Z6700,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z287,(R Z4182 u124 124),Z7731,Z287⟩,⟨(R Z1127 u82 82),Z5058,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2141,(R (R (R Z5839 u106 106) u107 107) u112 112),Z2141,Z2141⟩,⟨Z3200,Z6917,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z524 15),Z4328,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1375,(R Z5202 u107 107),Z1375,Z1375⟩,⟨(R u113 Z2528 113),Z6124,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z7112,Z3456,Z3456⟩⟩,⟨⟨Z720,(R Z4624 u106 106),Z720,Z720⟩,⟨(R u26 Z1519 26),Z5360,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2707 49),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,(R Z7288 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R (R Z7529 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1004,Z4802,Z1004,Z1004⟩,⟨(R u102 Z1955 102),(R (R Z5689 u106 106) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u26 Z2980 26),(R Z6752 u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4234,(R Z7822 u104 104),(R u79 Z334 79)⟩,⟨Z1181,(R Z5082 u107 107),Z1181,Z1181⟩,⟨Z2295,(R (R (R Z5859 u107 107) u112 112) u126 126),Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4426,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u26 Z1405 26),(R Z5245 u124 124),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2544 49),(R Z6182 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z747 79),(R Z4664 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5402 u106 106) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2771,Z6416,Z2771,Z2771⟩,⟨Z3739,(R (R Z7318 u24 24) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R (R Z7408 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z4720 u112 112) u126 126),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5453 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),Z6512,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4042 u124 124),(R (R Z7566 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1058,(R Z4852 u106 106),Z1058,Z1058⟩,⟨Z1989,(R (R Z5736 u106 106) u124 124),Z1989,Z1989⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z6797 u24 24) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z401 u104 104),Z4270,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1295 26),(R Z5144 u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2352,Z5978,Z2352,Z2352⟩,⟨(R u127 Z3299 127),(R Z7047 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4492 u107 107),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,(R (R Z5296 u106 106) u124 124),Z1481,Z1481⟩,⟨(R u113 Z2621 113),Z6248,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3593,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R (R Z7497 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z924,(R Z4766 u124 124),Z924,Z924⟩,⟨(R Z1789 u36 36),(R Z5499 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2886,(R Z6602 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z261,Z4144,Z7651,Z261⟩,⟨Z1095,(R (R Z4888 u106 106) u126 126),Z1095,Z1095⟩,⟨Z2084,(R (R Z5821 u106 106) u124 124),Z2084,Z2084⟩,⟨(R u127 Z3162 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4306 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1312 26),(R Z5186 u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6054,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,(R (R Z7091 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z4532 u107 107),Z705,Z705⟩,⟨(R u26 Z1507 26),(R Z5323 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2673 u36 36),(R (R Z6352 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3641,(R Z7237 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R (R Z7514 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z972,Z4786,Z972,Z972⟩,⟨Z1885,(R (R Z5637 u106 106) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2947 113),(R Z6714 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4189,(R Z7753 u104 104),(R u102 Z291 102)⟩,⟨Z1142,(R Z5066 u106 106),Z1142,Z1142⟩,⟨Z2145,(R Z5844 u106 106),Z2145,Z2145⟩,⟨(R u63 Z3232 63),Z6935,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4350,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1388,(R Z5206 u124 124),Z1388,Z1388⟩,⟨(R u113 Z2532 113),Z6136,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,(R Z7130 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z726 15),(R Z4634 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1534,(R Z5367 u107 107),Z1534,Z1534⟩,⟨(R u113 Z2732 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3690,(R Z7292 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4000,(R (R Z7537 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4811 u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1959 102),(R Z5698 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R Z6757 u82 82) u104 104),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z4242,Z7850,(R u79 Z343 79)⟩,⟨Z1254,(R Z5086 u124 124),Z1254,Z1254⟩,⟨Z2312,(R (R Z5864 u112 112) u124 124),Z2312,Z2312⟩,⟨(R u127 Z3257 127),Z6972,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4452,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1425,(R Z5256 u124 124),Z1425,Z1425⟩,⟨(R u49 Z2548 49),(R Z6190 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,(R Z7185 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),(R Z4676 u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1627 u24 24),(R Z5408 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u102 Z2782 102),Z6442,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3759,Z7332,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,Z7423,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4730 u124 124) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),Z6548,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4121,Z7584,(R u65 Z225 65)⟩,⟨Z1072,(R Z4857 u124 124),Z1072,Z1072⟩,⟨(R Z2024 u104 104),(R Z5740 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3094 u44 44),(R (R Z6803 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4284,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1299 26),(R Z5165 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2360,Z6008,Z2360,Z2360⟩,⟨Z3320,Z7058,Z3320,Z3320⟩⟩,⟨⟨Z689,(R Z4500 u112 112),Z689,Z689⟩,⟨Z1494,(R Z5303 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2632 113),Z6288,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R (R Z7501 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z948,Z4771,Z948,Z948⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5505 u112 112) u126 126),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6628,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z272 u38 38),Z4160,Z7687,(R Z272 u38 38)⟩,⟨Z1110,(R Z4897 u126 126),Z1110,Z1110⟩,⟨Z2107,(R Z5828 u112 112),Z2107,Z2107⟩,⟨(R u127 Z3166 127),Z6900,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4311 u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1356,(R Z5190 u124 124),Z1356,Z1356⟩,⟨(R Z2479 u44 44),(R Z6102 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3395,Z7096,Z3395,Z3395⟩⟩,⟨⟨Z711,(R Z4540 u112 112),Z711,Z711⟩,⟨(R u26 Z1511 26),Z5341,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u100 Z2685 100),(R (R Z6360 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3649,(R Z7251 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R (R Z7520 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z979,(R Z4792 u106 106),Z979,Z979⟩,⟨(R Z1894 u38 38),(R (R Z5648 u112 112) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),(R Z6731 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z4202,Z7765,Z300⟩,⟨Z1167,(R Z5071 u124 124),Z1167,Z1167⟩,⟨Z2155,(R (R (R Z5848 u106 106) u112 112) u124 124),Z2155,Z2155⟩,⟨(R u63 Z3238 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4358,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,Z5217,Z1393,Z1393⟩,⟨(R u113 Z2536 113),Z6164,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z7144,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z732 15),(R Z4644 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1550 u126 126),(R Z5372 u126 126),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u113 Z2744 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3708,(R (R Z7308 u24 24) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4008,(R (R Z7545 u24 24) u88 88),(R u76 Z172 76)⟩,⟨(R Z1021 u88 88),(R Z4832 u107 107),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z5704 u112 112) u126 126),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z6763 u82 82),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z353,(R Z4250 u126 126),Z353,Z353⟩,⟨Z1280,Z5099,Z1280,Z1280⟩,⟨Z2319,(R (R Z5870 u112 112) u126 126),Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z6995,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4460,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5264 u112 112),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2568 113),(R Z6200 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3538,(R Z7192 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4692 u107 107) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1631 u24 24),(R (R Z5413 u112 112) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2792,Z6454,Z2792,Z2792⟩,⟨Z3763,Z7350,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R (R Z7399 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R Z4706 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1655,Z5432,Z1655,Z1655⟩,⟨(R u63 Z2808 63),Z6482,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4028 u107 107),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1038,(R Z4842 u106 106),Z1038,Z1038⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5728 u112 112),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z3025 63),Z6771,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4262,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1287,Z5124,Z1287,Z1287⟩,⟨Z2343,Z5958,Z2343,Z2343⟩,⟨(R u63 Z3268 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1467,(R Z5288 u112 112),Z1467,Z1467⟩,⟨Z2594,(R Z6226 u82 82),Z2594,Z2594⟩,⟨Z3566,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,Z7452,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4755,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1736 u36 36),(R (R Z5488 u106 106) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2871,(R Z6574 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z237 65),Z4126,Z7629,(R u65 Z237 65)⟩,⟨Z1082,(R Z4879 u112 112),Z1082,Z1082⟩,⟨Z2038,(R (R Z5748 u112 112) u124 124),Z2038,Z2038⟩,⟨(R u63 Z3125 63),Z6826,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4294,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1304 26),(R Z5173 u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R Z6034 u82 82),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨Z3351,(R (R Z7083 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z694,(R Z4510 u126 126),Z694,Z694⟩,⟨Z1500,(R (R Z5309 u112 112) u126 126),Z1500,Z1500⟩,⟨Z2647,Z6314,Z2647,Z2647⟩,⟨Z3618,(R (R Z7220 u82 82) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R (R Z7506 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z961,(R Z4778 u107 107),Z961,Z961⟩,⟨(R u100 Z1854 100),Z5595,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2917 49),(R Z6652 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4176 u112 112),(R Z7717 u104 104),(R u102 Z283 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4902 u126 126),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z5836 u126 126),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3197,(R Z6911 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z496 76),Z4325,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1366,Z5197,Z1366,Z1366⟩,⟨(R u113 Z2525 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,Z7106,Z3451,Z3451⟩⟩,⟨⟨Z717,(R Z4550 u126 126),Z717,Z717⟩,⟨Z1516,(R Z5356 u106 106),Z1516,Z1516⟩,⟨Z2700,(R (R Z6370 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3670,(R (R Z7276 u82 82) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R (R Z7525 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z990,(R Z4797 u124 124),Z990,Z990⟩,⟨(R u102 Z1905 102),Z5658,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2977,Z6747,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z320 15),Z4222,(R Z7797 u104 104),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),Z5077,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2210 u44 44),(R (R Z5853 u107 107) u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4367 u126 126),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1399,Z5236,Z1399,Z1399⟩,⟨Z2541,(R Z6176 u82 82),Z2541,Z2541⟩,⟨Z3501,Z7170,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4658 u106 106) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5399 u106 106) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2762,Z6406,Z2762,Z2762⟩,⟨Z3722,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R (R Z7403 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4714 u112 112) u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5450 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),Z6500,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4036 u112 112),(R (R Z7563 u24 24) u88 88),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1051,(R Z4847 u124 124),Z1051,Z1051⟩,⟨Z1978,(R Z5733 u106 106),Z1978,Z1978⟩,⟨(R u63 Z3037 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z380,Z4267,Z380,Z380⟩,⟨(R u26 Z1292 26),(R Z5137 u126 126),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2348,Z5970,Z2348,Z2348⟩,⟨(R u63 Z3272 63),(R Z7043 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4486 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,(R (R Z5292 u106 106) u107 107),Z1478,Z1478⟩,⟨(R u49 Z2608 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3579,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R (R Z7491 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z917,(R Z4761 u106 106),Z917,Z917⟩,⟨Z1765,(R (R Z5493 u106 106) u126 126),Z1765,Z1765⟩,⟨(R Z2883 u24 24),Z6597,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z247,Z4138,Z7640,Z247⟩,⟨Z1086,(R (R Z4885 u106 106) u112 112),Z1086,Z1086⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5818 u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3136 63),Z6847,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4300 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1308 26),(R (R Z5177 u106 106) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R (R Z7087 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z702,(R Z4526 u106 106),Z702,Z702⟩,⟨Z1504,Z5314,Z1504,Z1504⟩,⟨(R Z2670 u36 36),Z6344,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3633,(R Z7227 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R (R Z7511 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z967,(R Z4782 u124 124),Z967,Z967⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5634 u106 106) u112 112),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2940 113),Z6706,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4184 u124 124),Z7740,(R u102 Z288 102)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5060,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2142,(R (R Z5840 u106 106) u107 107),Z2142,Z2142⟩,⟨Z3201,(R (R Z6918 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z525 15),(R Z4342 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1376,Z5203,Z1376,Z1376⟩,⟨(R u113 Z2529 113),Z6126,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7117,Z3458,Z3458⟩⟩,⟨⟨Z721,(R Z4628 u107 107),Z721,Z721⟩,⟨Z1520,(R Z5361 u124 124),Z1520,Z1520⟩,⟨(R u49 Z2719 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,(R Z7289 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z139,Z3988,(R (R Z7530 u24 24) u88 88),Z139⟩,⟨Z1005,(R Z4806 u106 106),Z1005,Z1005⟩,⟨(R u102 Z1956 102),(R Z5690 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u26 Z2981 26),(R Z6754 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4236,(R Z7829 u104 104),(R u79 Z335 79)⟩,⟨Z1235,Z5083,Z1235,Z1235⟩,⟨Z2300,(R (R Z5860 u107 107) u124 124),Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4438,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u26 Z1407 26),(R Z5246 u126 126),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2545 49),(R Z6184 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3515,(R Z7175 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4668 u106 106) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5404 u107 107) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2774 u38 38),Z6420,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3741,(R (R Z7319 u24 24) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R (R Z7409 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4724 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5456,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2841 127),Z6528,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4044 u124 124),Z7567,(R u1 Z211 1)⟩,⟨Z1063,(R Z4853 u107 107),Z1063,Z1063⟩,⟨Z2001,(R (R Z5737 u106 106) u126 126),Z2001,Z2001⟩,⟨Z3086,(R (R Z6798 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4271,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1296 26),Z5145,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2354,Z5982,Z2354,Z2354⟩,⟨(R (R (R Z3316 u112 112) u124 124) u126 126),(R Z7050 u82 82),(R (R (R Z3316 u112 112) u124 124) u126 126),(R (R (R Z3316 u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z669,Z4494,Z669,Z669⟩,⟨Z1482,(R (R Z5297 u106 106) u126 126),Z1482,Z1482⟩,⟨(R u113 Z2622 113),Z6256,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3594,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R (R Z7498 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z934,(R Z4767 u126 126),Z934,Z934⟩,⟨(R u100 Z1797 100),(R Z5502 u126 126),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2896,(R Z6604 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R Z269 u38 38),Z4146,Z7677,(R Z269 u38 38)⟩,⟨Z1096,(R (R Z4890 u107 107) u112 112),Z1096,Z1096⟩,⟨Z2087,(R (R Z5822 u106 106) u126 126),Z2087,Z2087⟩,⟨(R u127 Z3163 127),Z6891,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,(R Z4308 u124 124),Z455,Z455⟩,⟨Z1341,(R Z5187 u112 112),Z1341,Z1341⟩,⟨(R Z2475 u44 44),Z6068,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3380,(R (R Z7092 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z706,Z4534,Z706,Z706⟩,⟨Z1508,Z5324,Z1508,Z1508⟩,⟨(R u100 Z2679 100),(R (R Z6354 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3642,(R (R Z7241 u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3907,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u1 Z102 1)⟩,⟨Z973,Z4787,Z973,Z973⟩,⟨Z1886,(R Z5643 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2953 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4190,Z7755,(R u102 Z292 102)⟩,⟨(R Z1151 u24 24),Z5068,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2146,(R (R Z5845 u106 106) u124 124),Z2146,Z2146⟩,⟨(R u63 Z3233 63),Z6936,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4352,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1389,(R Z5207 u126 126),Z1389,Z1389⟩,⟨(R u113 Z2533 113),Z6140,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z7131,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),(R Z4636 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1540,(R Z5369 u112 112),Z1540,Z1540⟩,⟨(R u113 Z2733 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3691,(R (R Z7293 u24 24) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4002,(R (R Z7538 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4812 u126 126),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1960 102),(R Z5700 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z6758 u82 82),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4245 u124 124),Z7852,(R u79 Z344 79)⟩,⟨Z1273,(R Z5087 u126 126),Z1273,Z1273⟩,⟨Z2316,(R (R Z5865 u112 112) u126 126),Z2316,Z2316⟩,⟨(R u127 Z3258 127),Z6979,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4454 u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u76 Z1426 76),(R Z5257 u126 126),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2549 49),(R Z6192 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R Z7187 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4680 u107 107) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1628 u24 24),Z5409,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2783,Z6446,Z2783,Z2783⟩,⟨Z3760,Z7340,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,Z7433,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4732 u124 124) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,(R Z5460 u112 112),Z1712,Z1712⟩,⟨(R u127 Z2850 127),Z6564,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4122,Z7587,(R u65 Z226 65)⟩,⟨Z1074,(R Z4858 u126 126),Z1074,Z1074⟩,⟨(R Z2025 u104 104),(R Z5743 u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3095 u44 44),(R (R Z6804 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z406,(R Z4286 u106 106),Z406,Z406⟩,⟨(R u26 Z1300 26),(R Z5168 u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2361,Z6024,Z2361,Z2361⟩,⟨Z3321,Z7062,Z3321,Z3321⟩⟩,⟨⟨Z690,Z4502,Z690,Z690⟩,⟨Z1495,Z5304,Z1495,Z1495⟩,⟨(R u113 Z2633 113),Z6292,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,(R Z7215 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R (R Z7502 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z949,Z4772,Z949,Z949⟩,⟨(R u100 Z1847 100),(R Z5506 u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6630 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4164 u106 106),Z7693,(R Z273 u38 38)⟩,⟨Z1111,(R Z4898 u112 112),Z1111,Z1111⟩,⟨Z2108,(R Z5831 u126 126),Z2108,Z2108⟩,⟨(R Z3175 u126 126),(R Z6901 u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4312 u126 126),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1361,(R Z5191 u126 126),Z1361,Z1361⟩,⟨(R u49 Z2509 49),(R Z6104 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7097,Z3397,Z3397⟩⟩,⟨⟨Z712,Z4542,Z712,Z712⟩,⟨(R u26 Z1512 26),(R Z5345 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2686,(R (R Z6362 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3661,(R Z7254 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R (R Z7521 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z980,(R Z4793 u107 107),Z980,Z980⟩,⟨(R Z1896 u38 38),(R (R Z5649 u112 112) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2961,(R (R Z6734 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z302 15),Z4204,Z7766,(R u15 Z302 15)⟩,⟨Z1168,(R Z5072 u126 126),Z1168,Z1168⟩,⟨Z2156,(R (R (R Z5849 u106 106) u112 112) u126 126),Z2156,Z2156⟩,⟨(R u63 Z3240 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4362 u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1394,(R Z5218 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2537 113),Z6166,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z7157 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),(R Z4646 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5390 u106 106),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2745 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3710,(R (R Z7309 u24 24) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4018,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u100 Z174 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4834 u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1970 102),(R Z5705 u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R (R Z6765 u24 24) u88 88),(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z354,(R Z4251 u126 126),Z354,Z354⟩,⟨(R Z1282 u90 90),(R Z5100 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2326,(R (R (R Z5871 u112 112) u124 124) u126 126),Z2326,Z2326⟩,⟨Z3264,Z7000,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),(R Z4462 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,Z5265,Z1447,Z1447⟩,⟨(R u113 Z2569 113),(R Z6204 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3539,(R (R Z7195 u82 82) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z757 79),(R Z4694 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1644,(R (R Z5414 u112 112) u126 126),Z1644,Z1644⟩,⟨(R u102 Z2795 102),Z6460,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3764,Z7352,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R (R Z7400 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z4708 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1656 u88 88),(R Z5439 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2811 63),Z6488,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u76 Z184 76),Z4030,(R (R Z7553 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z1045,(R Z4843 u107 107),Z1045,Z1045⟩,⟨(R u102 Z1975 102),Z5729,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3030 63),Z6776,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4264,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1289 26),Z5127,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2344,(R Z5962 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3269 63),(R Z7040 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4472,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1469,Z5289,Z1469,Z1469⟩,⟨(R u49 Z2596 49),(R Z6228 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3572,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7485,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4756,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1737 u38 38),(R (R Z5490 u106 106) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2880,Z6580,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z238 65),Z4127,Z7631,(R u65 Z238 65)⟩,⟨Z1083,(R Z4881 u124 124),Z1083,Z1083⟩,⟨Z2039,(R (R Z5749 u112 112) u126 126),Z2039,Z2039⟩,⟨(R u63 Z3126 63),Z6828,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4295,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1305 26),(R (R Z5174 u106 106) u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2401,(R Z6036 u82 82),Z2401,Z2401⟩,⟨Z3352,(R (R Z7084 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z695,(R Z4512 u126 126),Z695,Z695⟩,⟨(R u26 Z1501 26),(R Z5310 u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2652,Z6320,Z2652,Z2652⟩,⟨Z3619,(R Z7223 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R (R Z7508 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z964,Z4779,Z964,Z964⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5601 u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2926 49),Z6668,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z284,Z4178,Z7719,Z284⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4903 u124 124) u126 126),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2134 u106 106),(R (R Z5837 u124 124) u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3198,(R Z6913 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4326,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1369,Z5200,Z1369,Z1369⟩,⟨(R u113 Z2526 113),Z6118,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z7107,Z3452,Z3452⟩⟩,⟨⟨Z718,(R Z4552 u126 126),Z718,Z718⟩,⟨(R u26 Z1517 26),(R Z5357 u107 107),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2705 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3680,(R (R Z7277 u82 82) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,(R (R Z7527 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z992 u24 24),(R Z4798 u126 126),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u102 Z1906 102),(R Z5659 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u26 Z2978 26),(R Z6748 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4224,(R Z7802 u104 104),(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),Z5080,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z5856 u107 107) u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3250 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4368 u126 126),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1401,(R Z5240 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2542 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,Z7171,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4660 u106 106) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5400 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2764,Z6408,Z2764,Z2764⟩,⟨Z3733,(R (R Z7316 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R (R Z4716 u112 112) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5451,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),Z6504,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z4038,(R (R Z7564 u24 24) u88 88),Z194⟩,⟨Z1052,(R Z4848 u126 126),Z1052,Z1052⟩,⟨Z1980,(R (R Z5734 u106 106) u112 112),Z1980,Z1980⟩,⟨(R u127 Z3057 127),(R (R Z6795 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z390,Z4268,Z390,Z390⟩,⟨(R u26 Z1293 26),Z5140,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2349,(R (R Z5974 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u63 Z3273 63),(R Z7044 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4488 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1479,(R (R Z5294 u106 106) u112 112),Z1479,Z1479⟩,⟨(R u49 Z2609 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3589,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R (R Z7492 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z922,(R Z4764 u112 112),Z922,Z922⟩,⟨(R Z1786 u36 36),(R (R Z5495 u107 107) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2884 u24 24),Z6598,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z249,Z4140,Z7642,Z249⟩,⟨Z1093,(R Z4886 u106 106),Z1093,Z1093⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5819 u106 106) u112 112),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3137 63),Z6873,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4302,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1310 26),(R Z5183 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6050,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z703,(R Z4528 u106 106),Z703,Z703⟩,⟨(R u26 Z1505 26),Z5315,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2671 u36 36),Z6348,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3635,(R Z7234 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R (R Z7512 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z969,(R Z4783 u126 126),Z969,Z969⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5635 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2943 113),Z6712,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4186 u126 126),(R Z7741 u104 104),(R u102 Z289 102)⟩,⟨Z1129,Z5061,Z1129,Z1129⟩,⟨Z2143,(R (R (R Z5842 u106 106) u107 107) u126 126),Z2143,Z2143⟩,⟨Z3202,Z6920,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z530 15),(R Z4344 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1381,(R Z5204 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2530 113),Z6128,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7121 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z722,Z4630,Z722,Z722⟩,⟨Z1528,(R Z5362 u126 126),Z1528,Z1528⟩,⟨(R u113 Z2727 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3688,(R Z7290 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,Z3990,(R (R (R Z7532 u24 24) u88 88) u104 104),Z141⟩,⟨Z1006,(R Z4809 u112 112),Z1006,Z1006⟩,⟨(R u102 Z1957 102),(R (R Z5692 u106 106) u126 126),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u26 Z2983 26),(R Z6755 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4238 u112 112),Z7837,(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),(R Z5084 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2303,(R (R Z5861 u107 107) u126 126),Z2303,Z2303⟩,⟨(R u127 Z3254 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4444 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1409 26),(R Z5254 u112 112),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2546 49),(R Z6186 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R Z7176 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4670 u106 106) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5405 u107 107),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2776 u38 38),Z6428,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3756,Z7321,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R (R Z7410 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z792 79),(R Z4726 u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),Z6532,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4046 u126 126),Z7574,(R u1 Z213 1)⟩,⟨Z1070,(R Z4855 u112 112),Z1070,Z1070⟩,⟨Z2002,(R Z5738 u107 107),Z2002,Z2002⟩,⟨(R Z3092 u44 44),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4272,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1297 26),(R Z5146 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2355,Z5994,Z2355,Z2355⟩,⟨Z3317,(R Z7052 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨Z1490,(R (R Z5299 u107 107) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2623 113),Z6260,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3595,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R (R Z7499 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z935,Z4768,Z935,Z935⟩,⟨(R u100 Z1798 100),(R Z5503 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2906 u104 104),Z6608,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z270 u38 38),Z4148,Z7684,(R Z270 u38 38)⟩,⟨(R Z1097 u24 24),(R (R Z4893 u107 107) u126 126),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2095,(R (R Z5824 u107 107) u112 112),Z2095,Z2095⟩,⟨(R u127 Z3164 127),Z6895,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,(R Z4309 u126 126),Z459,Z459⟩,⟨Z1343,(R (R Z5188 u112 112) u124 124),Z1343,Z1343⟩,⟨(R Z2477 u44 44),Z6080,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3392,(R (R Z7093 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z707,Z4536,Z707,Z707⟩,⟨Z1509,(R Z5325 u124 124),Z1509,Z1509⟩,⟨Z2680,(R (R Z6356 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3644,(R Z7246 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3911,(R (R Z7518 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z974,Z4788,Z974,Z974⟩,⟨(R Z1892 u38 38),(R Z5646 u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),Z6719,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4191,Z7758,(R u102 Z293 102)⟩,⟨(R Z1153 u24 24),(R Z5069 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,(R (R Z5846 u106 106) u126 126),Z2153,Z2153⟩,⟨(R u63 Z3234 63),Z6940,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4354 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1390,Z5210,Z1390,Z1390⟩,⟨(R u113 Z2534 113),(R Z6142 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7133,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),Z4638,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5370,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2738 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3696,Z7296,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4004,(R (R Z7542 u24 24) u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4826,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1967 102),(R Z5702 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R Z6760 u82 82),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4246 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,(R Z5095 u106 106),Z1274,Z1274⟩,⟨Z2317,(R Z5867 u126 126),Z2317,Z2317⟩,⟨(R u127 Z3260 127),Z6981,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R Z4456 u112 112),Z618,Z618⟩,⟨(R u76 Z1428 76),(R Z5261 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2550 49),(R Z6194 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3528,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z753 79),(R Z4684 u107 107),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1629,(R Z5411 u126 126),Z1629,Z1629⟩,⟨(R u102 Z2789 102),Z6448,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3761,Z7342,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,Z7440,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4751,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5461,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),Z6566,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4123,Z7596,(R u65 Z227 65)⟩,⟨Z1075,(R Z4876 u106 106),Z1075,Z1075⟩,⟨(R Z2027 u104 104),(R Z5745 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3096 u44 44),(R (R Z6805 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4288 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1301 26),Z5169,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2364,Z6026,Z2364,Z2364⟩,⟨Z3325,Z7067,Z3325,Z3325⟩⟩,⟨⟨Z691,Z4504,Z691,Z691⟩,⟨Z1496,(R Z5306 u126 126),Z1496,Z1496⟩,⟨(R u113 Z2634 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,(R Z7216 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R (R Z7503 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z950,Z4773,Z950,Z950⟩,⟨(R u100 Z1848 100),(R Z5507 u126 126),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6632 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z275,Z4170,Z7695,Z275⟩,⟨Z1112,(R (R Z4899 u112 112) u124 124),Z1112,Z1112⟩,⟨Z2128,(R (R Z5833 u112 112) u124 124),Z2128,Z2128⟩,⟨Z3185,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u26 Z478 26),Z4318,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1362,Z5193,Z1362,Z1362⟩,⟨(R u49 Z2514 49),Z6108,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,Z7098,Z3399,Z3399⟩⟩,⟨⟨Z714,Z4544,Z714,Z714⟩,⟨(R u26 Z1513 26),(R Z5348 u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u100 Z2689 100),(R (R Z6364 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3663,(R Z7255 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3959 u112 112),(R (R Z7522 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z984,Z4794,Z984,Z984⟩,⟨(R u102 Z1899 102),(R Z5650 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2965,Z6736,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),Z4206,Z7768,(R u15 Z305 15)⟩,⟨Z1171,Z5073,Z1171,Z1171⟩,⟨(R Z2159 u44 44),(R (R Z5850 u106 106) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3241 63),(R (R Z6948 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4364 u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u26 Z1395 26),(R Z5220 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2538 113),Z6168,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7159,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),(R Z4648 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5393 u112 112),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨Z2750,(R (R Z6400 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3716,(R (R Z7310 u24 24) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4020,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u76 Z175 76)⟩,⟨Z1023,Z4835,Z1023,Z1023⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5706 u126 126),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z3018,Z6767,Z3018,Z3018⟩⟩,⟨⟨Z360,(R Z4252 u126 126),Z360,Z360⟩,⟨(R Z1283 u90 90),(R Z5101 u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2327,(R (R Z5872 u124 124) u126 126),Z2327,Z2327⟩,⟨(R u63 Z3265 63),Z7026,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4464 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1452,(R Z5266 u124 124),Z1452,Z1452⟩,⟨(R u113 Z2572 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3540,(R Z7196 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z758,(R Z4696 u112 112),Z758,Z758⟩,⟨Z1645,(R Z5415 u124 124),Z1645,Z1645⟩,⟨(R u102 Z2798 102),Z6464,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3765,Z7356,Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28022 ok28022)
