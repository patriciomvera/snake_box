import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119856431841296) (lf 57349) (lf 57349)) (node (lf 59927477723179) (lf 122609103093796) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441748167) (lf 14093533220) (lf 119311441748167) (lf 119311441748167)) (lf 113643749955257345633878072)) (node (node (lf 15944059559941) (lf 136350985551916) (lf 15944059559941) (lf 15944059559941)) (node (lf 94905178124558541550665754) (lf 1004410481391730744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 129754720993336) (lf 1827023) (lf 1827023)) (lf 1007727)) (node (node (lf 450583) (lf 105565599039546) (lf 450583) (lf 450583)) (node (lf 178127595274309) (lf 7748299118475156291592) (lf 178127595274309) (lf 178127595274309)) (node (lf 136355080093924) (lf 9003074076237361938520) (lf 136355080093924) (lf 136355080093924)) (lf 3490077)) (node (node (lf 1564815) (lf 14966390792) (lf 1564815) (lf 1564815)) (node (lf 15101206735) (lf 15838576652) (lf 15101206735) (lf 15101206735)) (lf 132507057856721) (lf 3211609))) (node (node (node (lf 4630585349) (lf 95667980976156) (lf 4630585349) (lf 4630585349)) (node (lf 96218744414351) (lf 1004411579695415334) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901719) (lf 936857579513495588) (lf 8120901719) (lf 8120901719)) (lf 136904835801273)) (node (node (lf 11745239183) (lf 102266795671606) (lf 11745239183) (lf 11745239183)) (node (lf 9224227823600260169882) (lf 909834883244310596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 127556503011396) (lf 1990885) (lf 1990885)) (lf 2023615)) (node (node (lf 10330573028832359645192) (lf 117661569302606) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 117661570228358) (lf 97865662087176) (lf 117661570228358) (lf 117661570228358)) (lf 15772246187) (lf 3359023)) (node (node (lf 15100813469) (lf 122606955347980) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668838203410) (lf 93468420816916) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 16846332147) (lf 3309923))) (node (node (node (lf 4764917767) (lf 8265006121918684200988) (lf 4764917767) (lf 4764917767)) (node (lf 102266796662930) (lf 14966734898) (lf 102266796662930) (lf 102266796662930)) (node (lf 1794139) (lf 118758396592166) (lf 1794139) (lf 1794139)) (lf 16846315707)) (node (node (lf 114358941237384) (lf 116561118134336) (lf 114358941237384) (lf 114358941237384)) (node (lf 139100906021037) (lf 1044943972181205062) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906709733) (lf 127557845188696) (lf 15906709733) (lf 15906709733)) (lf 17249050849)) (node (node (lf 33537050976269) (lf 138552827412566) (lf 33537050976269) (lf 33537050976269)) (node (lf 1712331) (lf 8560172030501967134728) (lf 1712331) (lf 1712331)) (lf 132507057823917) (lf 3440961)) (node (node (lf 3825524773) (lf 129749620613132) (lf 3825524773) (lf 3825524773)) (node (lf 64327135158293) (lf 7231970434992514236436) (lf 64327135158293) (lf 64327135158293)) (lf 139104664576213) (lf 3277173))) (node (node (node (lf 79174032212100) (lf 116559775957036) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925142) (lf 14967046232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 8560181056392919564330) (lf 1843413) (lf 1843413)) (lf 16980599021)) (node (node (lf 14161436819) (lf 119860995244116) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 1062964968028889170) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 7969939296925250109496) (lf 16040911047) (lf 16040911047)) (lf 3178765)) (node (node (lf 188431) (lf 9150566962934502342742) (lf 188431) (lf 188431)) (node (lf 113813078204559) (lf 114354578292748) (lf 113813078204559) (lf 113813078204559)) (lf 16175194287) (lf 3195211)) (node (node (lf 96218878664843) (lf 1062930883168428052) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704470319253) (lf 828753594659684388) (lf 134704470319253) (lf 134704470319253)) (lf 16712130775) (lf 3359103)))) (node (node (node (node (lf 1161938600137375748) (lf 100065222246416) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926403915789) (lf 122610042732580) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441649815) (lf 16375513124) (lf 119311441649815) (lf 119311441649815)) (lf 136905775456473)) (node (node (lf 9887652990688889487364) (lf 1425454) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138001394393267) (lf 1004418177973239864) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450596896) (lf 111063291478076) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 909407)) (node (node (lf 12282159239) (lf 138550948364346) (lf 12282159239) (lf 12282159239)) (node (lf 1459221260487139332) (lf 828737101985251336) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7449976939) (lf 3440927)) (node (node (lf 270365) (lf 909801897895477256) (lf 270365) (lf 270365)) (node (lf 123709085573265) (lf 1062957271447273484) (lf 123709085573265) (lf 123709085573265)) (lf 1085498367919587536) (lf 3440987))) (node (node (node (lf 2483200005) (lf 1277980) (lf 2483200005) (lf 2483200005)) (node (lf 855780147877691534) (lf 1004421475300212774) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120967257) (lf 945870276460675108) (lf 8120967257) (lf 8120967257)) (lf 9187586568371679461560)) (node (node (lf 13892706439) (lf 116560447045686) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311931) (lf 972885278027612228) (lf 68723839311931) (lf 68723839311931)) (node (lf 133056612319460) (lf 118760544075846) (lf 133056612319460) (lf 133056612319460)) (lf 8658067577)) (node (node (lf 6107144219) (lf 136353267253326) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 108860778528776) (lf 1663051) (lf 1663051)) (lf 68727060930605) (lf 3309875)) (node (node (lf 1008911880453062800) (lf 122607492284428) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 133605092909203) (lf 108861583835156) (lf 133605092909203) (lf 133605092909203)) (lf 16577880243) (lf 3195245))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 14966882372) (lf 1499191) (lf 1499191)) (node (lf 16846119123) (lf 8560118003799113007142) (lf 16846119123) (lf 16846119123)) (lf 9298289549712696230074)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (node (lf 139100905906333) (lf 1004418179181199434) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676933) (lf 134155988795496) (lf 15906676933) (lf 15906676933)) (lf 17249018049)) (node (node (lf 103914386186389) (lf 138553095848026) (lf 103914386186389) (lf 103914386186389)) (node (lf 1712325) (lf 9002956938666584981512) (lf 1712325) (lf 1712325)) (lf 16980484325) (lf 3547567)) (node (node (lf 7046897703) (lf 122605478903828) (lf 7046897703) (lf 7046897703)) (node (lf 64327135043605) (lf 7969876226739257507860) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525) (lf 3375481))) (node (node (node (lf 1138699) (lf 131952938975276) (lf 1138699) (lf 1138699)) (node (lf 4362543159) (lf 15839518828) (lf 4362543159) (lf 4362543159)) (node (lf 2072789) (lf 107764085456946) (lf 2072789) (lf 2072789)) (lf 17249050861)) (node (node (lf 5704491029) (lf 123159664394326) (lf 5704491029) (lf 5704491029)) (node (lf 11806208975238779568160) (lf 1062968266563772504) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 9002893916859104002108) (lf 15503777959) (lf 15503777959)) (lf 3375377)) (node (node (lf 1319067) (lf 9298276037806919712880) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125297806) (lf 11408850956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16040911023) (lf 3211601)) (node (node (lf 102816082649227) (lf 122606955348004) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704738771141) (lf 972868784883023908) (lf 134704738771141) (lf 134704738771141)) (lf 16577781975) (lf 85771570872336)))) (node (node (node (node (lf 1138823) (lf 116557896908816) (lf 1138823) (lf 1138823)) (node (lf 129754989961386) (lf 134155384815652) (lf 129754989961386) (lf 129754989961386)) (node (lf 9076798002144061571222) (lf 1044936275599491108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141303956283609)) (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 1099000916973879352) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 127555966140476) (lf 843877) (lf 843877)) (lf 2105591)) (node (node (lf 5972877333) (lf 117660629778496) (lf 5972877333) (lf 5972877333)) (node (lf 1630279) (lf 1044909887320260616) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3227941)) (node (node (lf 270353) (lf 1044909887320743944) (lf 270353) (lf 270353)) (node (lf 16174948497) (lf 1044949469739221004) (lf 16174948497) (lf 16174948497)) (lf 1990771) (lf 3408225))) (node (node (node (lf 13221568645) (lf 119857237147676) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 14966669354) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 93469628776486) (lf 136904298930391) (lf 136904298930391)) (lf 8389615707)) (node (node (lf 44531361882121) (lf 105565599039546) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738221912093) (lf 1062972120760156228) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 127556905664586) (lf 7047258181) (lf 7047258181)) (lf 8658034801)) (node (node (lf 12550643867) (lf 123159530176596) (lf 12550643867) (lf 12550643867)) (node (lf 1486246156383641610) (lf 127552476479496) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 13429788191944845590572) (lf 3359035)) (node (node (lf 6912663591) (lf 108858027065356) (lf 6912663591) (lf 6912663591)) (node (lf 1089990970819895442) (lf 118757188632596) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9224480056519836713138) (lf 3211631))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 13556768842) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 103365502009386) (lf 138003407855819) (lf 138003407855819)) (lf 70926889558125)) (node (node (lf 10134659219) (lf 1785946) (lf 10134659219) (lf 10134659219)) (node (lf 9298023808194401632412) (lf 1062960569982378058) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449944167) (lf 7969876246530466807864) (lf 7449944167) (lf 7449944167)) (lf 9482761497348356702400)) (node (node (lf 10805813397) (lf 136355548954736) (lf 10805813397) (lf 10805813397)) (node (lf 129756332376260) (lf 81366276538380) (lf 129756332376260) (lf 129756332376260)) (lf 1957999) (lf 3260741)) (node (node (lf 7046733833) (lf 1004403881905946644) (lf 7046733833) (lf 7046733833)) (node (lf 119311307530437) (lf 7969930269934786052116) (lf 119311307530437) (lf 119311307530437)) (lf 1117027414004498644) (lf 3506553))) (node (node (node (lf 5033287691) (lf 105564659515436) (lf 5033287691) (lf 5033287691)) (node (lf 8120705081) (lf 1004411580500721714) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 103366441533496) (lf 1826911) (lf 1826911)) (lf 139104664527037)) (node (node (lf 954848892909928580) (lf 105565330604086) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171361) (lf 666607512983797768) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584161893) (lf 9002956971651933814852) (lf 7584161893) (lf 7584161893)) (lf 3490065)) (node (node (lf 1826977) (lf 134155384815679) (lf 1826977) (lf 1826977)) (node (lf 62128917192783) (lf 12348489740) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946281) (lf 3342673)) (node (node (lf 1053937981860438154) (lf 122607492284452) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295802005) (lf 882798990016725028) (lf 14295802005) (lf 14295802005)) (lf 66528306077785) (lf 94567664025616)))) (node (node (node (node (lf 1089541) (lf 136349106503696) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1004400584578973734) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 945863679390810148) (lf 53332287348821) (lf 53332287348821)) (lf 136905641107641)) (node (node (lf 5301723143) (lf 123156980039726) (lf 5301723143) (lf 5301723143)) (node (lf 7010609527555859234970) (lf 1004421476776607804) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 111063828348996) (lf 942187) (lf 942187)) (lf 2056439)) (node (node (lf 5973155849) (lf 136352327729216) (lf 5973155849) (lf 5973155849)) (node (lf 1468229558850871302) (lf 7674593206973476683784) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16040943819) (lf 3162407)) (node (node (lf 6509830161) (lf 122605478772748) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 936830091722522644) (lf 50033618231379) (lf 50033618231379)) (lf 8255332435) (lf 3514795))) (node (node (node (lf 1006706695) (lf 7084387479601361141788) (lf 1006706695) (lf 1006706695)) (node (lf 1378164162030886930) (lf 1044928579018416170) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1117015867454570708) (lf 107763280150566) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 16980599019)) (node (node (lf 10035389081661512712200) (lf 119859250413626) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 106115557187757) (lf 1004417079401119814) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693605) (lf 129756331606096) (lf 7315693605) (lf 7315693605)) (lf 8657969217)) (node (node (lf 14698373275) (lf 119861129461846) (lf 14698373275) (lf 14698373275)) (node (lf 15772377291) (lf 8707691939896383438856) (lf 15772377291) (lf 15772377291)) (lf 16980484331) (lf 3522875)) (node (node (lf 126456052433063) (lf 122609640030220) (lf 126456052433063) (lf 126456052433063)) (node (lf 64327403610195) (lf 7231952420594004721684) (lf 64327403610195) (lf 64327403610195)) (lf 13724936101522781798484) (lf 3482023))) (node (node (node (lf 1140924423) (lf 102266124582956) (lf 1140924423) (lf 1140924423)) (node (lf 100617327796375) (lf 13959422032) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794261) (lf 127554758180906) (lf 1794261) (lf 1794261)) (lf 14020102025499227553852)) (node (node (lf 12013723795) (lf 2064508) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 1062972121565462608) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 7748569360841078079544) (lf 16040927463) (lf 16040927463)) (lf 3285391)) (node (node (lf 778273) (lf 8265105228598277226574) (lf 778273) (lf 778273)) (node (lf 131405666967751) (lf 294924) (lf 131405666967751) (lf 131405666967751)) (lf 110620845065368920025317422) (lf 3211591)) (node (node (lf 32438747504683) (lf 1004411578487455764) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443416787) (lf 8707836061681529323540) (lf 16443416787) (lf 16443416787)) (lf 8121147447) (lf 3375485))) (node (node (node (lf 13624500363) (lf 117659287601196) (lf 13624500363) (lf 13624500363)) (node (lf 16644513974) (lf 1062947375842844722) (lf 16644513974) (lf 16644513974)) (node (lf 778319) (lf 114361557975096) (lf 778319) (lf 778319)) (lf 1056891)) (node (node (lf 116558702747780) (lf 123157516910646) (lf 116558702747780) (lf 116558702747780)) (node (lf 9445602264933595545760) (lf 666607514057605128) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803301) (lf 8707836095766389784658) (lf 136905372803301) (lf 136905372803301)) (lf 3424537)) (node (node (lf 1826971) (lf 74773166325768) (lf 1826971) (lf 1826971)) (node (lf 1513271053890756686) (lf 13959299084) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 13577380161132323209296) (lf 3342675)) (node (node (lf 33538124898341) (lf 122608700391460) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 13153894436) (lf 1761367) (lf 1761367)) (lf 113643749955258445950943288) (lf 1179664))))) (node (node (node (node (node (lf 90117) (lf 123154966773776) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 115455096930340) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415315) (lf 14496235556) (lf 135804250415315) (lf 135804250415315)) (lf 136905775554793)) (node (node (lf 24740957921293) (lf 138550008840236) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550600218) (lf 1004411580903374904) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 134152767569976) (lf 1843297) (lf 1843297)) (lf 1007711)) (node (node (lf 712727) (lf 9298023806540972556346) (lf 712727) (lf 712727)) (node (lf 178126521409540) (lf 7969660047360073564168) (lf 178126521409540) (lf 178126521409540)) (lf 136355549880550) (lf 3522845)) (node (node (lf 1826959) (lf 860288693024784392) (lf 1826959) (lf 1826959)) (node (lf 16174948559) (lf 16375513100) (lf 16174948559) (lf 16174948559)) (lf 141303419314385) (lf 3277145))) (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 1004413778718703654) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769429) (lf 945866977925742628) (lf 66526963769429) (lf 66526963769429)) (lf 9445854497302812360920)) (node (node (lf 13892722831) (lf 105565330604086) (lf 13892722831) (lf 13892722831)) (node (lf 1548349) (lf 1004413780731969604) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 129755526299716) (lf 1925351) (lf 1925351)) (lf 1958111)) (node (node (lf 10330573028833030750216) (lf 119860592590926) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 126457663250566) (lf 101164197019656) (lf 126457663250566) (lf 126457663250566)) (lf 9224444023324234301610) (lf 3506479)) (node (node (lf 12953329809) (lf 1564684) (lf 12953329809) (lf 12953329809)) (node (lf 120410953392339) (lf 101165002326036) (lf 120410953392339) (lf 120410953392339)) (lf 16443662547) (lf 3211625))) (node (node (node (lf 4765048839) (lf 9298023790048298139676) (lf 4765048839) (lf 4765048839)) (node (lf 133053390700723) (lf 12819300408) (lf 133053390700723) (lf 133053390700723)) (node (lf 12765696389844703002650) (lf 127554489745446) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16846250203)) (node (node (lf 114359947894926) (lf 117660629778496) (lf 114359947894926) (lf 114359947894926)) (node (lf 106115557073053) (lf 1062958370959122502) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443580645) (lf 129756868477016) (lf 16443580645) (lf 16443580645)) (lf 17249050817)) (node (node (lf 10477894764999764770828) (lf 123159932829786) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663173) (lf 9002893888271801679880) (lf 1663173) (lf 1663173)) (lf 16980517101) (lf 3473729)) (node (node (lf 2617548809) (lf 129757338238988) (lf 2617548809) (lf 2617548809)) (node (lf 64327403610181) (lf 7969840197942238478356) (lf 64327403610181) (lf 64327403610181)) (lf 139104933028069) (lf 3309941))) (node (node (node (lf 9195012228) (lf 117659287601196) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651826838) (lf 15570821224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239453) (lf 8560199070791429079082) (lf 15101239453) (lf 15101239453)) (lf 139105067180221)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 1062972121699680338) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 9002956965054864048184) (lf 16040911015) (lf 16040911015)) (lf 3244301)) (node (node (lf 516119) (lf 9298140915524447191126) (lf 516119) (lf 516119)) (node (lf 131405532684431) (lf 11140382732) (lf 131405532684431) (lf 131405532684431)) (lf 16040943823) (lf 3244363)) (node (node (lf 129204361732267) (lf 1062972117538930708) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564368581) (lf 846767993437601828) (lf 14564368581) (lf 14564368581)) (lf 16712130743) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 105562780467216) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 127550328922148) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164807) (lf 891813885987192868) (lf 135804116164807) (lf 135804116164807)) (lf 136905775456441)) (node (node (lf 9887652997286160605194) (lf 116559910174766) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103916399583387) (lf 972882535221231672) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471083827036192) (lf 114361826410556) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 909375)) (node (node (lf 14429642887) (lf 8043744288718243676218) (lf 14429642887) (lf 14429642887)) (node (lf 15369674949) (lf 846751500763168776) (lf 15369674949) (lf 15369674949)) (lf 7315742795) (lf 3490079)) (node (node (lf 2214830097) (lf 945830694914506760) (lf 2214830097) (lf 2214830097)) (node (lf 132505178595473) (lf 1044943972181000204) (lf 132505178595473) (lf 132505178595473)) (lf 1153054011731837136) (lf 3539291))) (node (node (node (lf 4630683653) (lf 113260167282716) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 1062972118746890278) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12691900407449987498068) (lf 1062963868517138468) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 9445854497302006923448)) (node (node (lf 13892968591) (lf 123157516910646) (lf 13892968591) (lf 13892968591)) (node (lf 33539064438813) (lf 1004421477313478724) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 129755660517446) (lf 1876069) (lf 1876069)) (lf 8658067569)) (node (node (lf 6107389979) (lf 138552290541646) (lf 6107389979) (lf 6107389979)) (node (lf 58829979639883) (lf 111059801817096) (lf 58829979639883) (lf 58829979639883)) (lf 13429788193594314408036) (lf 3359031)) (node (node (lf 1315106069726666756) (lf 122607894986764) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1089990970954121427) (lf 111060607123476) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16846315731) (lf 3244397))) (node (node (node (lf 13355786375) (lf 119857237147676) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 13289119814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569883) (lf 8707691956389057855526) (lf 14698569883) (lf 14698569883)) (lf 2072701)) (node (node (lf 3422724115) (lf 1687630) (lf 3422724115) (lf 3422724115)) (node (lf 864795044787617948) (lf 972888576562495562) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443547845) (lf 134156257230956) (lf 16443547845) (lf 16443547845)) (lf 17248952545)) (node (node (lf 10537361557) (lf 131956428636256) (lf 10537361557) (lf 10537361557)) (node (lf 15906513093) (lf 8560262102494514708488) (lf 15906513093) (lf 15906513093)) (lf 15906676909) (lf 3178821)) (node (node (lf 7046750217) (lf 1004393986301149204) (lf 7046750217) (lf 7046750217)) (node (lf 12544308436063486623764) (lf 8560172037099036901396) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9298276040563618513108) (lf 3408249))) (node (node (node (lf 2885787659) (lf 138550008840236) (lf 2885787659) (lf 2885787659)) (node (lf 466999) (lf 16375513183) (lf 466999) (lf 466999)) (node (lf 1745053) (lf 114361155321906) (lf 1745053) (lf 1745053)) (lf 141304224653501)) (node (node (lf 10182981046450943836164) (lf 123159932829786) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96718788228421268288241696) (lf 1062972122102333528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 9002983988851651575868) (lf 1908841) (lf 1908841)) (lf 3408145)) (node (node (lf 1319063) (lf 122604673818632) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125265038) (lf 846770192460890124) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16040714415) (lf 3244369)) (node (node (lf 129205167055019) (lf 1564708) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311307415701) (lf 1062940778772611108) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943) (lf 7084252365015470014480)))) (node (node (node (node (lf 1204359) (lf 119856431841296) (lf 1204359) (lf 1204359)) (node (lf 15839109290) (lf 1004396186532397094) (lf 15839109290) (lf 15839109290)) (node (lf 9076798002144061472918) (lf 1062950674377408548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303956283577)) (node (node (lf 3154255887) (lf 105564793733166) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109995) (lf 882808887433527356) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 129754989428796) (lf 876645) (lf 876645)) (lf 2105583)) (node (node (lf 3825377289) (lf 119859653066816) (lf 3825377289) (lf 3825377289)) (node (lf 56630687948871) (lf 1062924286098178056) (lf 56630687948871) (lf 56630687948871)) (lf 16846266603) (lf 3260709)) (node (node (lf 532513) (lf 1062924286098661384) (lf 532513) (lf 532513)) (node (lf 132506252353681) (lf 9932406804) (lf 132506252353681) (lf 132506252353681)) (lf 7852679251) (lf 3440993))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (node (lf 32439284424723) (lf 1004400584847409194) (lf 32439284424723) (lf 32439284424723)) (node (lf 136904298930389) (lf 97867675353126) (lf 136904298930389) (lf 136904298930389)) (lf 8389615675)) (node (node (lf 10035172900632860393480) (lf 1523770) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311917) (lf 1099000917779185732) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 115462680232016) (lf 7047258149) (lf 7047258149)) (lf 8658034785)) (node (node (lf 14698127515) (lf 131955623329876) (lf 14698127515) (lf 14698127515)) (node (lf 1486246157188947978) (lf 129751499767816) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 13429788193594314358828) (lf 3391803)) (node (node (lf 10847144912193109417990) (lf 122608834625548) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1089990970954113170) (lf 127553281785876) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2007157) (lf 3285391))) (node (node (node (lf 13355901063) (lf 8043744272225569259548) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669491) (lf 14966931530) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 107763548586026) (lf 138003407855771) (lf 138003407855771)) (lf 68727329366077)) (node (node (lf 10403094675) (lf 1835104) (lf 10403094675) (lf 10403094675)) (node (lf 1135011022429847708) (lf 1099000918181838922) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274567) (lf 9002893914660080746552) (lf 7047274567) (lf 7047274567)) (lf 3162371)) (node (node (lf 12684861589) (lf 138554572243056) (lf 12684861589) (lf 12684861589)) (node (lf 1695823) (lf 9932275724) (lf 1695823) (lf 1695823)) (lf 7584211023) (lf 3293509)) (node (node (lf 7046897673) (lf 882786897200971796) (lf 7046897673) (lf 7046897673)) (node (lf 134704738771155) (lf 7969939277134040809492) (lf 134704738771155) (lf 134704738771155)) (lf 1135041812513980628) (lf 3539321))) (node (node (node (lf 5033517067) (lf 9298023798844391161900) (lf 5033517067) (lf 5033517067)) (node (lf 991289) (lf 1004413779524010034) (lf 991289) (lf 991289)) (node (lf 794719) (lf 107764488110136) (lf 794719) (lf 794719)) (lf 16980549821)) (node (node (lf 116558702747794) (lf 7822284278442500816950) (lf 116558702747794) (lf 116558702747794)) (node (lf 141300197728441) (lf 9126903816) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121098345) (lf 9002983993249698086980) (lf 8121098345) (lf 8121098345)) (lf 3277077)) (node (node (lf 1269911) (lf 74773166129160) (lf 1269911) (lf 1269911)) (node (lf 53331750412305) (lf 12616957964) (lf 53331750412305) (lf 53331750412305)) (lf 62129722695761) (lf 3162451)) (node (node (lf 1053944578930204810) (lf 105015708942372) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16443416725) (lf 11945787428) (lf 16443416725) (lf 16443416725)) (lf 66528306077753) (lf 95667175669776)))) (node (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 1004403883113906214) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401685) (lf 1062957271447273508) (lf 5973401685) (lf 5973401685)) (lf 141303956185305)) (node (node (lf 5301985295) (lf 136351119769646) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 1044938474623066172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1594336947366314084) (lf 114362363281476) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2056431)) (node (node (lf 10330428900450144256008) (lf 138551351017536) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1468229559387742214) (lf 7969741112153366380552) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16040943787) (lf 3424553)) (node (node (lf 6510092321) (lf 6375637004) (lf 6510092321) (lf 6510092321)) (node (lf 63228026216531) (lf 945837291111481364) (lf 63228026216531) (lf 63228026216531)) (lf 8255332403) (lf 3539297))) (node (node (node (lf 4764803079) (lf 102265050841116) (lf 4764803079) (lf 4764803079)) (node (lf 133603213631667) (lf 1062942977796333610) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354006221012) (lf 108862791794726) (lf 136354006221012) (lf 136354006221012)) (lf 16980599003)) (node (node (lf 114908697059465) (lf 123157785346106) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115557187741) (lf 945864779774967878) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 134154378182736) (lf 7852564549) (lf 7852564549)) (lf 8657838145)) (node (node (lf 8043618171440365453450) (lf 123159664394326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314800843) (lf 8560136001704948105224) (lf 129207314800843) (lf 129207314800843)) (lf 15906726061) (lf 3350935)) (node (node (lf 126455515504774) (lf 118753631862796) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933972369429) (lf 7674674278363839266836) (lf 48933972369429) (lf 48933972369429)) (lf 13724936103172250566740) (lf 3506545))) (node (node (node (lf 139273) (lf 105564659515436) (lf 139273) (lf 139273)) (node (lf 135801968418983) (lf 14966980688) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072795) (lf 129753781469226) (lf 2072795) (lf 2072795)) (lf 139105067245805)) (node (node (lf 14161207443) (lf 123159127523406) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 1099000918584492112) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 7969930289725995352120) (lf 16577798375) (lf 16577798375)) (lf 3293443)) (node (node (lf 221207) (lf 8265105231896812109908) (lf 221207) (lf 221207)) (node (lf 114912858267791) (lf 101158828146700) (lf 114912858267791) (lf 114912858267791)) (lf 16175194347) (lf 3227975)) (node (node (lf 10994736874783114616842) (lf 1004417076045676564) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14295916693) (lf 9002983966861419020308) (lf 14295916693) (lf 14295916693)) (lf 7986798647) (lf 3391869))) (node (node (node (lf 909820593553129611) (lf 119858310889516) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 136352328261814) (lf 1062972119552196658) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 115461069619256) (lf 1843423) (lf 1843423)) (lf 1056887)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151776) (lf 81372987424776) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117024664621465828) (lf 9002984000946279481426) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490073)) (node (node (lf 1237135) (lf 122604673597448) (lf 1237135) (lf 1237135)) (node (lf 1513262256791076880) (lf 14093533196) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 132507192107241) (lf 3391829)) (node (node (lf 24741897609229) (lf 108858027065380) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587207) (lf 13288128548) (lf 48934106587207) (lf 48934106587207)) (lf 113643749955258445950812216) (lf 113259361976336))))) (node (node (node (node (node (lf 90119) (lf 131951059927056) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 122609640030244) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748119) (lf 15570108452) (lf 119311441748119) (lf 119311441748119)) (lf 136905775554777)) (node (node (lf 80999653353768227677749252) (lf 8855401020266358947884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916399648939) (lf 1004413779926663224) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738332016672) (lf 107764756545596) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 974959)) (node (node (lf 12282159251) (lf 116560715481146) (lf 12282159251) (lf 12282159251)) (node (lf 178127595151364) (lf 9002677715489687502856) (lf 178127595151364) (lf 178127595151364)) (lf 136355549880548) (lf 3359007)) (node (node (lf 8191210140627507527822) (lf 1004403881100640264) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027448465) (lf 936849882931986444) (lf 14027448465) (lf 14027448465)) (lf 9445818464107210014928) (lf 3359067))) (node (node (node (lf 2483134469) (lf 102265050841116) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 1004417077253636134) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288981) (lf 972888576092618788) (lf 6510288981) (lf 6510288981)) (lf 9445854497302812360888)) (node (node (lf 11745222795) (lf 1490998) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026797) (lf 1004417079266902084) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 134153572876356) (lf 1990887) (lf 1990887)) (lf 1958079)) (node (node (lf 10330573028833030733832) (lf 123159127523406) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 126458200121478) (lf 103363220307976) (lf 126458200121478) (lf 126458200121478)) (lf 1941613) (lf 3162419)) (node (node (lf 15100813457) (lf 778252) (lf 15100813457) (lf 15100813457)) (node (lf 133605092925651) (lf 103364025614356) (lf 133605092925651) (lf 133605092925651)) (lf 16443662515) (lf 3309929))) (node (node (node (lf 9597689991) (lf 113260167282716) (lf 9597689991) (lf 9597689991)) (node (lf 133053122240658) (lf 14966816828) (lf 133053122240658) (lf 133053122240658)) (node (lf 12765696389844702937114) (lf 134151559610406) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 16846250171)) (node (node (lf 936836693155233928) (lf 123158187999296) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 139101174472877) (lf 1099000917913403462) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638241477) (lf 134154915053656) (lf 15638241477) (lf 15638241477)) (lf 17249018097)) (node (node (lf 10478020867438799962132) (lf 131956025983066) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15906463941) (lf 7969930263337716285448) (lf 15906463941) (lf 15906463941)) (lf 139104396091565) (lf 3506497)) (node (node (lf 7046750245) (lf 134155384815628) (lf 7046750245) (lf 7046750245)) (node (lf 48933972254741) (lf 9002857866071852417044) (lf 48933972254741) (lf 48933972254741)) (lf 139104933028053) (lf 3342709))) (node (node (node (lf 9664798854) (lf 119858310889516) (lf 9664798854) (lf 9664798854)) (node (lf 9076653868811560468630) (lf 15571083368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072801) (lf 101167015591986) (lf 2072801) (lf 2072801)) (lf 16980598973)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 1099000918718709842) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 9002983986652628320312) (lf 16577781959) (lf 16577781959)) (lf 3293453)) (node (node (lf 778255) (lf 9150593984532266614870) (lf 778255) (lf 778255)) (node (lf 8781650092566125297862) (lf 828753594659684364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040943791) (lf 3457359)) (node (node (lf 129205167038635) (lf 1099000914557960212) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443449557) (lf 909818389160312868) (lf 16443449557) (lf 16443449557)) (lf 16577880279) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 8265006115321614434320) (lf 1138821) (lf 1138821)) (node (lf 130304812884139) (lf 129749620613156) (lf 130304812884139) (lf 130304812884139)) (node (lf 9076798002144061571270) (lf 936849882931986468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775325369)) (node (node (lf 9887652997285959254020) (lf 123156980039726) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138001394393259) (lf 1004421476508172344) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272273) (lf 115461338054716) (lf 15101272273) (lf 15101272273)) (lf 115457138689183988937637950)) (node (node (lf 14429905047) (lf 113262583201856) (lf 14429905047) (lf 14429905047)) (node (lf 14295801989) (lf 936823494652755976) (lf 14295801989) (lf 14295801989)) (lf 7315742763) (lf 3522847)) (node (node (lf 4362346525) (lf 1004418174752014344) (lf 4362346525) (lf 4362346525)) (node (lf 16175079633) (lf 1044946171204288524) (lf 16175079633) (lf 16175079633)) (lf 1153054011731804368) (lf 3318163))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 1099000915765919782) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709622509781) (lf 1098993765584617508) (lf 123709622509781) (lf 123709622509781)) (lf 9445854496202495295672)) (node (node (lf 7600842263877932630150) (lf 136351656640566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860077) (lf 1044942872669577284) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 114362765934666) (lf 7315726437) (lf 7315726437)) (lf 8658067553)) (node (node (lf 10537361555) (lf 117661971955796) (lf 10537361555) (lf 10537361555)) (node (lf 1486246157188972619) (lf 114358336749576) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 13429734148749317144620) (lf 3424567)) (node (node (lf 1368103) (lf 107758515421196) (lf 1368103) (lf 1368103)) (node (lf 981902380739747986) (lf 114359142055956) (lf 981902380739747986) (lf 981902380739747986)) (lf 16846315699) (lf 3309933))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 14966898758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119115) (lf 8560136018197622521894) (lf 16846119115) (lf 16846119115)) (lf 68727732084845)) (node (node (lf 5570207763) (lf 1736788) (lf 5570207763) (lf 5570207763)) (node (lf 1135012671898730668) (lf 1004421477716131914) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1099008067021611204) (lf 8707809056576439468082) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 17248952513)) (node (node (lf 12684861595) (lf 136354475212896) (lf 12684861595) (lf 12684861595)) (node (lf 1941713) (lf 8707836055084459556872) (lf 1941713) (lf 1941713)) (lf 16980484269) (lf 3195205)) (node (node (lf 3825508361) (lf 9932890132) (lf 3825508361) (lf 3825508361)) (node (lf 12544308436063486509076) (lf 9002893894868871446548) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1135043461982863588) (lf 3424633))) (node (node (node (lf 5033271307) (lf 7084387488397454164012) (lf 5033271307) (lf 5033271307)) (node (lf 8120639543) (lf 16376389748) (lf 8120639543) (lf 8120639543)) (node (lf 2072733) (lf 127555295051826) (lf 2072733) (lf 2072733)) (lf 17249050813)) (node (node (lf 117108525670533) (lf 138553095848026) (lf 117108525670533) (lf 117108525670533)) (node (lf 11806492703664705601568) (lf 1062977062656868447) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584161895) (lf 7969939303522319876164) (lf 7584161895) (lf 7584161895)) (lf 3440913)) (node (node (lf 1319055) (lf 14965792804) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 882798990016725004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8855513644349823500462) (lf 3260753)) (node (node (lf 837765199746654346) (lf 778276) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 134704738771093) (lf 11408850980) (lf 134704738771093) (lf 134704738771093)) (lf 16577650871) (lf 85771570872336)))) (node (node (node (node (lf 1204363) (lf 123154966773776) (lf 1204363) (lf 1204363)) (node (lf 129754989961386) (lf 12819152934) (lf 129754989961386) (lf 129754989961386)) (node (lf 9076798001593970114710) (lf 1044938474622779428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238745)) (node (node (lf 5301739535) (lf 116559910174766) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109979) (lf 1004411581171810364) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 134153036005436) (lf 876647) (lf 876647)) (lf 2105567)) (node (node (lf 5972860937) (lf 123158187999296) (lf 5972860937) (lf 5972860937)) (node (lf 1468229559387799623) (lf 91268592222216) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 15906726091) (lf 3309861)) (node (node (lf 794657) (lf 1062972116733624328) (lf 794657) (lf 794657)) (node (lf 1080987069898670224) (lf 828743699055018004) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7852679219) (lf 3473761))) (node (node (node (lf 107762072748165) (lf 131951865233436) (lf 107762072748165) (lf 107762072748165)) (node (lf 63225878470707) (lf 1004418177033715754) (lf 63225878470707) (lf 63225878470707)) (node (lf 1117015867454570708) (lf 101166210285606) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 8255135803)) (node (node (lf 10035389081661512728588) (lf 113262180548666) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 68723839311901) (lf 909835982755938374) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 118761215164496) (lf 7852630117) (lf 7852630117)) (lf 8658034753)) (node (node (lf 12550627475) (lf 136353669906516) (lf 12550627475) (lf 12550627475)) (node (lf 14698537163) (lf 134149546344456) (lf 14698537163) (lf 14698537163)) (lf 139104396091627) (lf 3440955)) (node (node (lf 127005875364007) (lf 111057050353676) (lf 127005875364007) (lf 127005875364007)) (node (lf 1744981) (lf 129752305074196) (lf 1744981) (lf 1744981)) (lf 68727597867093) (lf 3375473))) (node (node (node (lf 13356032135) (lf 95669054717996) (lf 13356032135) (lf 13356032135)) (node (lf 101717107859607) (lf 13959299135) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 114360618450986) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14020102025499227619436)) (node (node (lf 12013707411) (lf 1966192) (lf 12013707411) (lf 12013707411)) (node (lf 1135012671898615964) (lf 1004418179583852624) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7047274535) (lf 7674737348549831868472) (lf 7047274535) (lf 7047274535)) (lf 3187075)) (node (node (lf 846764701413228692) (lf 138555109113976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 44535523139655) (lf 936830091722391564) (lf 44535523139655) (lf 44535523139655)) (lf 7584210991) (lf 3342661)) (node (node (lf 1333122668064718856) (lf 1004410478975811604) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 119311307530389) (lf 8560235087493820203028) (lf 119311307530389) (lf 119311307530389)) (lf 1135043461982748884) (lf 3187075))) (node (node (node (lf 11476787339) (lf 113261241024556) (lf 11476787339) (lf 11476787339)) (node (lf 136902151184567) (lf 1004418177570586674) (lf 136902151184567) (lf 136902151184567)) (node (lf 778331) (lf 108863999754296) (lf 778331) (lf 778331)) (lf 16980484285)) (node (node (lf 116558232961156) (lf 117659958689846) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118368) (lf 828737101985054728) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196226605860044900) (lf 9003056050843736145988) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293461)) (node (node (lf 1269903) (lf 666607518017028104) (lf 1269903) (lf 1269903)) (node (lf 62127843434513) (lf 13153894412) (lf 62127843434513) (lf 62127843434513)) (lf 13577380161132323242088) (lf 3277139)) (node (node (lf 1053944579064422538) (lf 122607894986788) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470204565) (lf 12348489764) (lf 134704470204565) (lf 134704470204565)) (lf 66528305946681) (lf 102264245534736)))) (node (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 1004406082137194534) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526963769431) (lf 1098986069003108388) (lf 66526963769431) (lf 66526963769431)) (lf 141303956185273)) (node (node (lf 9731956875) (lf 138550143057966) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029082) (lf 1062952873400983612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 115461874925636) (lf 1892581) (lf 1892581)) (lf 2023663)) (node (node (lf 10330573015638220111880) (lf 8043744292016778559552) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 127008023109831) (lf 8707610875103090622472) (lf 127008023109831) (lf 127008023109831)) (lf 16846250187) (lf 3162411)) (node (node (lf 10805813393) (lf 14965571596) (lf 10805813393) (lf 10805813393)) (node (lf 12470512453668972429395) (lf 1098959680723779604) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 7718199347) (lf 3162467))) (node (node (node (lf 2617368583) (lf 9297996768450533867548) (lf 2617368583) (lf 2617368583)) (node (lf 133602945163411) (lf 1062972119015325738) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354476007638) (lf 111061815083046) (lf 136354476007638) (lf 136354476007638)) (lf 16980598971)) (node (node (lf 114909770817673) (lf 138550948364346) (lf 114909770817673) (lf 114909770817673)) (node (lf 139101174472891) (lf 1004418178912763974) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 129756465823826) (lf 7852564517) (lf 7852564517)) (lf 17249050873)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (node (lf 1053962173398212746) (lf 7748515291257270468616) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 139104396091621) (lf 3375425)) (node (node (lf 126456052375686) (lf 122610042732556) (lf 126456052375686) (lf 126456052375686)) (node (lf 64327135158341) (lf 7748461254658811691028) (lf 64327135158341) (lf 64327135158341)) (lf 139104933028083) (lf 3539313))) (node (node (node (lf 79174032212100) (lf 1409068) (lf 79174032212100) (lf 79174032212100)) (node (lf 135801968320663) (lf 14966997074) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794205) (lf 8707709972986590625834) (lf 1794205) (lf 1794205)) (lf 16980599029)) (node (node (lf 12013756563) (lf 138552290541646) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 1004421478253002834) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 8707800052675719594040) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 221199) (lf 9150593983432754987092) (lf 221199) (lf 221199)) (node (lf 131405666967695) (lf 103358119837708) (lf 131405666967695) (lf 131405666967695)) (lf 16175194343) (lf 3260743)) (node (node (lf 10994736881380184383498) (lf 1004418175557320724) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 134704470319301) (lf 9003056024455457079316) (lf 134704470319301) (lf 134704470319301)) (lf 16712130803) (lf 3416479))) (node (node (node (lf 15944059559947) (lf 123156845821996) (lf 15944059559947) (lf 15944059559947)) (node (lf 16644571321) (lf 1099000916571226162) (lf 16644571321) (lf 16644571321)) (node (lf 1827035) (lf 118759604551736) (lf 1827035) (lf 1827035)) (lf 1056863)) (node (node (lf 188435) (lf 136351656640566) (lf 188435) (lf 188435)) (node (lf 1153027620231119008) (lf 7231790284410349322248) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117024664621465828) (lf 9003056058540317540434) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522841)) (node (node (lf 1564823) (lf 1004393985495842824) (lf 1564823) (lf 1564823)) (node (lf 1513271052884099088) (lf 14496235532) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 132507192074449) (lf 3424597)) (node (node (lf 59926403964965) (lf 122608834625572) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834326425623) (lf 13556596772) (lf 47834326425623) (lf 47834326425623)) (lf 113643491687329514818043960) (lf 116557896908816))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (node (lf 59927477723173) (lf 118753631862820) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804250415303) (lf 15838576676) (lf 135804250415303) (lf 135804250415303)) (lf 136905775554745)) (node (node (lf 9887580933094851559428) (lf 8855419034664868462636) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399648923) (lf 1004417078461595704) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450662432) (lf 108864268189756) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 974943)) (node (node (lf 14429642899) (lf 123157785346106) (lf 14429642899) (lf 14429642899)) (node (lf 1459221260487139332) (lf 9127100424) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 1925227) (lf 3408159)) (node (node (lf 1318945) (lf 1004411577682149384) (lf 1318945) (lf 1318945)) (node (lf 132506252353743) (lf 1062952873400696844) (lf 132506252353743) (lf 132506252353743)) (lf 1153054011731837160) (lf 3391835))) (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 1004418176765280294) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120901717) (lf 1098989367538040868) (lf 8120901717) (lf 8120901717)) (lf 9445854497302812229816)) (node (node (lf 11745222791) (lf 113261912113206) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026781) (lf 1004418178778546244) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 114362497499206) (lf 1990891) (lf 1990891)) (lf 9445859000902036996286)) (node (node (lf 3959660571) (lf 131955220676686) (lf 3959660571) (lf 3959660571)) (node (lf 1035945575865442438) (lf 107761266884616) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 68727060930667) (lf 3277107)) (node (node (lf 15101075617) (lf 1826828) (lf 15101075617) (lf 15101075617)) (node (lf 133605361377491) (lf 107762072190996) (lf 133605361377491) (lf 133605361377491)) (lf 16577880275) (lf 3178861))) (node (node (node (lf 10134560903) (lf 116558702215196) (lf 10134560903) (lf 10134560903)) (node (lf 133053390676114) (lf 13154115652) (lf 133053390676114) (lf 133053390676114)) (node (lf 14698569931) (lf 7674674288259443916838) (lf 14698569931) (lf 14698569931)) (lf 16846119099)) (node (node (lf 114359947894920) (lf 136352327729216) (lf 114359947894920) (lf 114359947894920)) (node (lf 139101174472861) (lf 1004417079669555274) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613413) (lf 129757942218856) (lf 16443613413) (lf 16443613413)) (lf 17249018081)) (node (node (lf 10478020867438799962124) (lf 136354072559706) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1941707) (lf 7969939270536971042824) (lf 1941707) (lf 1941707)) (lf 16175177901) (lf 3522881)) (node (node (lf 3825524745) (lf 81370236092436) (lf 3825524745) (lf 3825524745)) (node (lf 64327403610133) (lf 7748515297854340235284) (lf 64327403610133) (lf 64327403610133)) (lf 136905641205973) (lf 3252619))) (node (node (node (lf 9664798852) (lf 123156845821996) (lf 9664798852) (lf 9664798852)) (node (lf 1515577) (lf 15838576735) (lf 1515577) (lf 1515577)) (node (lf 1843357) (lf 103366038880306) (lf 1843357) (lf 1843357)) (lf 17249050869)) (node (node (lf 46731190509587) (lf 138552693194836) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581121) (lf 1044953867785855064) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 7969876248729490063420) (lf 16577781927) (lf 16577781927)) (lf 3326221)) (node (node (lf 86441664369572614215221262) (lf 9298240000213807661152) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8191291231262545068174) (lf 1044926379994693644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040911055) (lf 3178833)) (node (node (lf 129204227498123) (lf 122606686879780) (lf 129204227498123) (lf 129204227498123)) (node (lf 14564368533) (lf 936839987327189028) (lf 14564368533) (lf 14564368533)) (lf 16577880247) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 113259361976336) (lf 1204357) (lf 1204357)) (node (lf 12617883818) (lf 129757338239012) (lf 12617883818) (lf 12617883818)) (node (lf 8191327264458147414166) (lf 945857082320945188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303956283625)) (node (node (lf 9887652997286160605188) (lf 131953073193006) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 138001394393243) (lf 1062972119954849848) (lf 138001394393243) (lf 138001394393243)) (node (lf 9445746397715736690848) (lf 118759872987196) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 2105595)) (node (node (lf 963870385950048390) (lf 116561118134336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125358554259588) (lf 972852292208590856) (lf 125358554259588) (lf 125358554259588)) (lf 7181262891) (lf 3178789)) (node (node (lf 6509830173) (lf 1004421473286946824) (lf 6509830173) (lf 6509830173)) (node (lf 15101206673) (lf 972891874627551244) (lf 15101206673) (lf 15101206673)) (lf 1153054011597586640) (lf 3375457))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 12819185706) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136903762043093) (lf 1044953867785797668) (lf 136903762043093) (lf 136903762043093)) (lf 2056315)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (node (lf 68723570860061) (lf 1062957271447494724) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 118760812511306) (lf 7852597349) (lf 7852597349)) (lf 8658067521)) (node (node (lf 10537361547) (lf 119860995244116) (lf 10537361547) (lf 10537361547)) (node (lf 1486237360290619402) (lf 118756383326216) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 13429788193594314407980) (lf 3506487)) (node (node (lf 3691372583) (lf 122608700391436) (lf 3691372583) (lf 3691372583)) (node (lf 1089988771796639890) (lf 115458653700116) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16309182643) (lf 3342701))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 13557555274) (lf 101717107957927) (lf 101717107957927)) (node (lf 16846119067) (lf 101166478721066) (lf 16846119067) (lf 16846119067)) (lf 68727732019261)) (node (node (lf 5570453523) (lf 1753174) (lf 5570453523) (lf 5570453523)) (node (lf 1135012671898730652) (lf 1044946171204460618) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892455) (lf 7748515317645549535288) (lf 1892455) (lf 1892455)) (lf 17248821441)) (node (node (lf 103914654638229) (lf 138553498501216) (lf 103914654638229) (lf 103914654638229)) (node (lf 1941701) (lf 9002983960264349253640) (lf 1941701) (lf 1941701)) (lf 9298240007368016167084) (lf 3227973)) (node (node (lf 7046897701) (lf 14966489108) (lf 7046897701) (lf 7046897701)) (node (lf 14564368595) (lf 7969903248337021779988) (lf 14564368595) (lf 14564368595)) (lf 1135043461982863572) (lf 3449251))) (node (node (node (lf 2885804043) (lf 9297996777246626889772) (lf 2885804043) (lf 2885804043)) (node (lf 532537) (lf 1004410480989077554) (lf 532537) (lf 532537)) (node (lf 1135030266031145116) (lf 129754318340146) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 16980549869)) (node (node (lf 85771907383428) (lf 131956428636256) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806492703664705568800) (lf 1099008066416705644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121032807) (lf 8560235113882099269700) (lf 8121032807) (lf 8121032807)) (lf 3457297)) (node (node (lf 1564833) (lf 1826879) (lf 1564833) (lf 1564833)) (node (lf 1712209) (lf 11945787404) (lf 1712209) (lf 1712209)) (lf 1974385) (lf 3293521)) (node (node (lf 1053944579064430763) (lf 1826852) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16443416773) (lf 846770192460890148) (lf 16443416773) (lf 16443416773)) (lf 2039929) (lf 94567664025616)))) (node (node (node (node (lf 80273610948740) (lf 131951059927056) (lf 80273610948740) (lf 80273610948740)) (node (lf 15839232173) (lf 14966636582) (lf 15839232173) (lf 15839232173)) (node (lf 1777753) (lf 1062952873400696868) (lf 1777753) (lf 1777753)) (lf 136905641238713)) (node (node (lf 5301723147) (lf 117659421818926) (lf 5301723147) (lf 5301723147)) (node (lf 138001260044443) (lf 1004418178241675324) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 108864805060676) (lf 942183) (lf 942183)) (lf 2105535)) (node (node (lf 5973155861) (lf 131954281152576) (lf 5973155861) (lf 5973155861)) (node (lf 1468220762757849094) (lf 6936723444023752441864) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 15906726059) (lf 3326245)) (node (node (lf 4362346513) (lf 81370235961356) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 882786895388770324) (lf 1728595) (lf 1728595)) (lf 7986896979) (lf 3490145))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (node (lf 1378164161762451474) (lf 1004421475568648234) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 123159866687700) (lf 103365233573926) (lf 123159866687700) (lf 123159866687700)) (lf 16980599027)) (node (node (lf 10035389081661512728584) (lf 117660227125306) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 68723570745373) (lf 1004413780866187334) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 127557308317776) (lf 7315693637) (lf 7315693637)) (lf 8657969249)) (node (node (lf 12550627467) (lf 138552693194836) (lf 12550627467) (lf 12550627467)) (node (lf 15772278987) (lf 7674674271766769500168) (lf 15772278987) (lf 15772278987)) (lf 16175177963) (lf 3506491)) (node (node (lf 100067236438150) (lf 115455096930316) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933972369477) (lf 134150351650836) (lf 48933972369477) (lf 48933972369477)) (lf 13724918087124272316500) (lf 3457393))) (node (node (node (lf 1122313) (lf 100067101294636) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 13960208464) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843419) (lf 118758665027626) (lf 1843419) (lf 1843419)) (lf 14020102025499227619388)) (node (node (lf 14161191059) (lf 2031736) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 1004421478118785104) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 7674755362948341383224) (lf 6912794663) (lf 6912794663)) (lf 3219847)) (node (node (lf 270359) (lf 8855392031758801862734) (lf 270359) (lf 270359)) (node (lf 100949364644900102929432590) (lf 1044916484389896204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449927727) (lf 3162439)) (node (node (lf 1400875) (lf 891794096455729172) (lf 1400875) (lf 1400875)) (node (lf 14295916741) (lf 9002956945263654748180) (lf 14295916741) (lf 14295916741)) (lf 8121147479) (lf 3219847))) (node (node (node (lf 11476885643) (lf 116559775957036) (lf 11476885643) (lf 11476885643)) (node (lf 12886417590) (lf 1044932977064927282) (lf 12886417590) (lf 12886417590)) (node (lf 778327) (lf 111063023042616) (lf 778327) (lf 778327)) (lf 9445872513900345131196)) (node (node (lf 954848892909928580) (lf 119858981978166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231151800) (lf 846751500762972168) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136905372803303) (lf 9002983999846767853648) (lf 136905372803303) (lf 136905372803303)) (lf 3326229)) (node (node (lf 1564827) (lf 105012487553032) (lf 1564827) (lf 1564827)) (node (lf 62128917192721) (lf 13288128524) (lf 62128917192721) (lf 62128917192721)) (lf 13577380161132323242064) (lf 3293523)) (node (node (lf 1417261) (lf 107758515421220) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 12616957988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66527500640313) (lf 105562780467216)))) (node (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 1004410480183771174) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510288983) (lf 909835981346619428) (lf 6510288983) (lf 6510288983)) (lf 141303956054201)) (node (node (lf 9731956871) (lf 8265069182209072152622) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150619963546) (lf 1004411581708681284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 118760409858116) (lf 1925349) (lf 1925349)) (lf 2023647)) (node (node (lf 10330573028833030750228) (lf 116562057658446) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 126458200178887) (lf 93467615510536) (lf 126458200178887) (lf 126458200178887)) (lf 16846250155) (lf 3260715)) (node (node (lf 12953329821) (lf 122606686879756) (lf 12953329821) (lf 12953329821)) (node (lf 12470512451469814947858) (lf 91269397528596) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16577896691) (lf 3260771))) (node (node (node (lf 4764852231) (lf 105563585773596) (lf 4764852231) (lf 4764852231)) (node (lf 133603213598867) (lf 1099000916034355242) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354476007636) (lf 114360350015526) (lf 136354476007636) (lf 136354476007636)) (lf 16846315739)) (node (node (lf 87970662170760) (lf 1572928) (lf 87970662170760) (lf 87970662170760)) (node (lf 103916399599773) (lf 1004421477447696454) (lf 103916399599773) (lf 103916399599773)) (node (lf 6778560549) (lf 134154512400466) (lf 6778560549) (lf 6778560549)) (lf 17249050865)) (node (node (lf 15944730714125) (lf 136353804124246) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027415749) (lf 7969876220142187741192) (lf 14027415749) (lf 14027415749)) (lf 16175177957) (lf 3408193)) (node (node (lf 1035927981531652230) (lf 127550328922124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734814781461) (lf 9002839851673342902292) (lf 46734814781461) (lf 46734814781461)) (lf 136905641320661) (lf 3178869))) (node (node (node (lf 79174032212100) (lf 113261241024556) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925158) (lf 14497079384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980336797) (lf 8707746001783609655338) (lf 16980336797) (lf 16980336797)) (lf 139105067245757)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 1044950569250971730) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 9002947957855609290808) (lf 15638257831) (lf 15638257831)) (lf 3326211)) (node (node (lf 778267) (lf 8265123247394833252438) (lf 778267) (lf 778267)) (node (lf 131405532717255) (lf 107756703219724) (lf 131405532717255) (lf 131405532717255)) (lf 16175194319) (lf 3162443)) (node (node (lf 102816082665643) (lf 1044916484390510612) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 11140382756) (lf 117112149942421) (lf 117112149942421)) (lf 16712130791) (lf 3539325))) (node (node (node (lf 24740152582155) (lf 131952938975276) (lf 24740152582155) (lf 24740152582155)) (node (lf 1531963) (lf 1004406083345154104) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 127555697705016) (lf 1827031) (lf 1827031)) (lf 1007735)) (node (node (lf 188423) (lf 138550679928886) (lf 188423) (lf 188423)) (node (lf 1613893) (lf 7674512142180183867400) (lf 1613893) (lf 1613893)) (node (lf 131957033582820) (lf 9003074072938827055186) (lf 131957033582820) (lf 131957033582820)) (lf 3391773)) (node (node (lf 1826967) (lf 12818907144) (lf 1826967) (lf 1826967)) (node (lf 1513271053890756624) (lf 15570108428) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 141303419347177) (lf 3424599)) (node (node (lf 33538124898317) (lf 111057050353700) (lf 33538124898317) (lf 33538124898317)) (node (lf 103367511432038939215151126) (lf 13959299108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113643749955258445145505848) (lf 117657408552976))))))
set_option maxRecDepth 524288 in
private def p23313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dca346c7e50d191e7e3f3868c8f3b1f8434645598f62156224dc79f09351c363ce849a8e171e8424d41678e16059a384c70d02cd1c1638481668dbf1c140b340098dbe002236dc6db00111b4e36980089abb12d46ae428185b20a02141c2d90505110e23a844287ff11dc1ff435788f20d5a243c473090d1216239848497a7066c5e94de985c237a217cc2df05f10bf60d382fc9b930b846e44d8b89d2362a6cec1991b3935be35d8d6e9b47068c6d14d918b5e36426a4c4b91a9103e617280f887d713141f5422b85ca08aa1b6c48106d90d9e240836686cb12041b2436b89020daa12fc2e304bd098e171826284cb0b8c13242a185c20a8214dc2e105350a661708298882b11fc20a441388fe104a208c47f0821098617182609a1f0b84687440d88fe1032207c47f081d0bde16f82f685eb0b7c17a445588fa1152163c19f058d34d623f8d349a8f0b8c6a34e0f8ac21632706c0c5009a06ea705c11f1c131e4c37cc7cf0df1381e02d8b328e0f1c1c0b34e0580560c1a701c4a50b991c6e3e7871a8e5b1f3c3964e018ac2161a6ffc05b164537f609881549bf716dc6fcc3071bef1d4c3e1453d833e0bea29ac5350a7a12a26fac6a7044e06126f9c05509d20c9a676c0a7014a005a5e9c4730d76121a5e3cbd307720f1c1e18bc697a72f4c1e083bd17912f4e5e983c919d923c6137826b11e137c617280a101f137be093814499df0f241e08cee9bdb130428047038e921c0a6eec19b1bb937ae09586350732110a6f4c63d0535122e239848a9bcf00c41874de589be14026f1c55d0ab612a23e6c7cf0f9933ce239818f090d33c626f84fc979b2f3467983bb19e1377e2d78dde9bc3279457283bf156532fe6528bb7077e32fa6efc0e1075d377623986bb090e35c4176429d85c20a726edc0d7076137666e88dd480bb004c02e4dd788fe11ec21c4dd5809206f26e9c47d08fe0eaa6e8c4e709c61a9a6e7c3bb077e2cfa6e6c20b16b1372e06b83ae9b9318f414e4d6b8d7e35aa17cc6c305f1371e01780629b8b098c08480629aeb137419147b589be06e2390c09305b6155435b83771aea15e43da8720843f024c10f429f85c20a7a6e1c2e10c7a0a7a6e0c52100f207ca6dfc19d018508be172822e9b7b0b7c0cf82f484032da45b98201170136ee1158db98ad2159425441dd84060772463c421083e253217ec6cf05f922b65d18b23022a31f2451c8c7114609c445648c784d209b44634db78d321a3c3154db58d56195a6d9c2e10b421694150471d804e0c2625b830883bb12dc286806b004e077438e83088ea71e343a946f58f1a1bd26d8c2730b6d36be3aa86f78e761bda6d6c4a3094a19226d5c49f09421922688c4e91a2136a626084df0c6d369e36781a705f536962aa82dd012608726d1c0a101850b1e1638da18d860bea6cfc6af05d5367623986b706ee12226cdc1a305f5366625b83048f4712d43d14d978c6e1af43534d95890211fc193448f8d9e123a392c60b0c3a1a9a063c7d50e490306063816d0181123e23d81a7091d364e5fc81c31871364607083b284970b6c1254d6f85ae35ba6c7c0210609363602780ab064d362e1278d109b131f8c3904d879726070c5cf4d858f221bfe3ee86fe8c6f18e431b84a89b07068c05080c49b032ffc61f81c3165935fe16f86c904ea0bf26bec2df05f935ee0d180c69af304a42224d778aaa15e26bac555035e087a1b4c48101560da26b9c473033635bc2448d718e8a1e5e3cc87969adf066c1774d6d85c219146b5c55b0d4d35a623e82e10c8e1a9a6b3c5af01c209126b2c0a11ac7068c05f4d618792032c075431b89ae010c18d4d5f8ac2162a6aec207035518b631e86a68c5318b434886289ab71eac3884d598daa1d2a6abc49b0f4e1f543ce4d49804a35226aac2091aa715cc285852c9aa31434101852c9a9f0a2c0c24d4d860a14c46a5c74f0f571f1c3d54d438ca616e236ec6dd0ea60c1238ecd430e391b6636c87c10b71352610481aa9a8f17b408682609a8b111c1d8475f8ebe350e3ea874a9a8300940d54d3f897600ac1e483089a7b15fc2bd86a69a7716b432382469a730f0406680ea9a6f12f40d54d358bda04342084d33831e059c24387050fc61e3a379c0eb0e261ecc37946e18ebe1f543704d318c06183c35345d78206175c09185ff0df61e643e847c987061cae2af858a81f3158411740f385b604042ec824d0bfe1cac3f187c880cf03e400780f280cb019c00580649a5f11ec2474d2d8c12186c353458f89be14ce12a852f80a206f2249c533092614ba2c4c5890d26163a695c50b0a6134a6254856d0b421a9a693c0d301a206121b4c56b06d108b6172822c9a4b12042b5836c9a4712041b447b58fc61ed23abc7d50ebd1b5636a87569a431f5438e47598eb21d8268fc50d03b51e8e32985308eeb1b643ba46d78dae1e8a393c6d90e4d1d6636b87589a3b142c198422985ca08a21f5c3eb061d1c663ea8718817302e468dc7950ddf1ee43774d19820e042c00b4d178212041400b42fb85be0bea68ac093016d344e2c584c10b19344602a81bc9a1f0aec0cf82fa8fb31cc43f187d885db0b5c1764d0d81aa09122eac0830165173e2ea84a10b9d342e5b4820918b534265ac8c0704062fb25c1c2091705341e34b868f02620a72682c201040e2fb2681c19b05d5) (q (ReplayFast.packedGroup 6 0x39b278dc595019609ac11b80c70f7e36c278cc39101853c5e15388bc8dc71b8c3884f15898a0c3a789c4c30ba13c462d1866f0ba53c3e0a08837904e209415488369e1b17c446b4f0b8802372a2cec40109ba0c92067c59d019e0e7a784c0d701e93c1e26583e91bcd3c1617182df11e13c0e0d585b70f421c4a780c3f51dff00cc1874efd8b2a16da77dc4c51bcd3be62d18dda9def0b8c16f82769deb0b8c1728d9f809206da493c38b1b3d205e45f82a91165203e40b880f124a0dd440a480f86ee0dc44074817902e249c1b9894a9de7129419183a9875210522d4c5ad0b513aae319865899db005c6768eaa9de306941c986cb1a5d3bbe0b984549ddb1a4434e85869dd71af42e286269c331ab470c4ee98d8e189a773c09d013e005a71fce3f05dd0a06093863305013b962f582649dc70b0c17d4ee1839a3012282c127055e14147384edf964631fc0e88bf4849b09b408085d904993b765bf820918093b6e5b8820917e9231e463893a9db3300c661820916f93b5e08684149cc306547304ed5832a048a06fc41f085224fa06dc0df01b60612769c03100c53b461d1840c9d9f109449a4ecd801a00440314ecb8d6606542148e609d930b8409881849a371a3c32086451a2612a24a8c56b01560daa40cc8191a362542758c1fb13d538f65fb8b7303f6314268dc37712991b7e28b81f08c6b066c71e412b8c6a04aa164c2c90a9a085a282ceb1028d140e281849d0a0902d673c8d1b016904460cc8473016e1ba437786df0f2a04442454ebd8ad63af2763c17b04c93b1628f81f29d873ac40a24ec1805e017a3b2c7650f293afe08684129c33121c70c86569c371ab470d4ebd815608ba75dc161016d3ae63c784889d6f00bc75ac05f1d67004c07747058e0a048a758c7010e6d1c1637c87049d5f12c41824ead888a195a755c1e104593aa6274805506491f7e15c87de9d4f0ae417d4e238156388a752c0891d471b9c3aa4e8b868e162a675c2e11d15339e0178dcd002d2f0e6758bc30792339a750ce19090d3a7e0ba80c49d3b1be43a082ee9d1b15142c54cf3831e10940748e8d19e53a6e37f81469c73066c71c4e9981d2050a74bc05b016d3a5617681471d271c043a24e919cba0c1a73accb9040e2ffa6a1c6cb1a851f7e3ef81df05f605a40b68e749cdf1b346cd412f824e39ba096c12d025e005a737c2af1cdd36860d18da09d1f122c746ce0902491ebe37387ae9d17190414e85a98b521a9a744c19f1d0f1b3417d4e858e8a3a0e3cb848a9d03009c0464e7f8a3e07d273ec645053d39ee15a86af05d9076e0c58e79055e076a73cc6ad09111f7e0ef868f0d260a7c0ba87de9aef1e543d986ef0f1e362404985551aee087c0e580b69cef075c6d24e758fbe39ce34d829e9ce3049c737c633050539b628b81ee9cd71abc7334e698d9a1632733c2ed1ccb1964731c7b10e7d39862458e090245397e114822f0aca07ca72ec7170ea9396e68d848a9cb336243744e3185d638c409145db9a2e098a2abc64708a90b662a3858883b718cc09382d90d5a063c239878f0f221cc437f87b105060a040a281470cb2195c5e6806b0a1a1654065852d0f4e3484063870d03b608dc2ed85570f39395e1bb8e389cab0bb471f80b48fbf077c1164703867a0d42222c7030fbd04ae09584449ca7075c1094e51814236fa727c0490375393605180c29c37386c2444e4b89be06ea6adc4b9041235246ad85309c93058408d4e4781d20512722c69d0825390e08e86fd8dfa1e2a720c6b905d938fe37887449c7b1aec1764e3b8142389271cc6bb05da38de6b884889c6b130c2804e338f6615e22ddcdf70b751ef639d87bc85d309bc1744e318df61d12717c399088538b622b83aa9c571224714c7970f75389e05081df1c4b15841164e238ad608b2710c4c509ba140270fc7750ea1387631884429c37196470cc7b10f21385e6ce8d1b016d38560e58c0485fb0b7c17e4e138ea61c2a708c103023d37d61f380669bd7067c6be4dcd808a011c0c24dc58db61c2a05cc377017236726ddc1670f3d367e2af836a9af312ec6fd449b8f42126a3dbc6310f6d35ce04a80b69ad72fe425d8c089ac30ef45d34d438a8e357a69bc561045534ce39c879a9a2b03842d782469a07002c00980f6979b195c25a86588fcf0b946fa47e588e634ca3f1c2e31b891f861728dba8baf10842eb47dd978e2f32079c26d01e51f6e25e8d428faf0b5c6b945d5831617523eac4751bd51f3e31c8d6a8f8f081c6e6421f85ba087a3e0c2d71b3d1ee6366858a8f6f11d46bc4799805234da3c6c02b1ac10bbe16b82ee843b0b7410e4749832e3452244c4730911093616d824c8e8f0b5c68142eb85ae0baa174c2d705d1111623a84448e131d24384473b8e921d1a39cc7490e711bf63a486fc82cf1e640b347018f321c02378c7990de11bee3cc86fa80131cec00447178e761c5a373c73b0dcd1b6e3c686da8edf1e343b746e58f1a1b923bbc78d0eed1ece3dc87b68ecb1ee43b2477d8f9e1df23bfc7cf0efd1ec63ee87da8f0f1f743c3477b8fba1dea399c7dd0e651e763f1879c8dbf1f8c36f47858fc61e12398c7e30e611e863d987c08f071ecc3c1476b8f8e1daa3b1c7c70ec51b8e3e386e28ab31f5c2ac47818fae1e023b4c7d70ed11c363ea870c8da71f5436947738faa) (ReplayFast.packedGroup 6 0xac24844ef80560c1c3a580c70196093411b44918922125c27746f389a613541fa8abf1f9a124424b84eb14b62f4c7d68f39005a2af47dc83bd09df13bc6fd43f589a613541fa8fb9082e3c321facfd509a613542488497099e11fc23e83f5157a36446ab8f8707ba168c4e58fbd076600ac0648013060e36543a581151442261c53880c713650fd67ea8fcd09a613542488497099e11ec23f84eb1fae2f4c3798a5b07ea1bd6471841f11bd1bce7c688d708f6033401481151fa23e845108dd50492093c13a8a71046e1bcc39487270dea1ddc38980eb073e06ac09e841f03ee238c2e282d493673e046ea46f3805204547e88fa1152a1bcc4d94fd79faa124424b8fbd1fae0fcc4e580cd00560c1c3a58773073e107c23d88d29faf23347eac4d309aa3f5c7ea8fb89faf134c26a84eb07720f1c55e8fc114b53f561da84d309aa13ac7c38abd07760e6c4d94fd3805a37ea55ec47f0902289c6f98abc9f9b2f4c26a84d3039e3f327e8c47f0902261c6f9897c9e1b16cc26984d50d2a1a7c27586231e1a2afa7e7c47f09020c7a7e6c47f09022a0c6f98a1a936711fc24089b297a711fc2408bd29e73186479c4f9183a226027c2c35514a53ce61f68dd69aaf0f847c24d5380923b4a52dc39b13312916127824293c700b4182499582a6019a443c6d5063502e60cc80b8895b12b479c439b873627ba442c3d91f0d14c62f78dd68a2b02bc40740f7802a03da1cdca650a2a0e6c4f1853103a22652298c1c51f7628aa1cdc9cf148a14c47cf8515147a299435186950b0e084c1cd8fc114b90e6e259839b1f2229321cdc50d09a60e6c1a08a5a873711fc23e85731aae22141cd8886948b14c47cf8a30947b08240fd8a3c8a2b14c47cf851503f628c228ac02514ca12cc28a8755060a291228ac47d0a62120428a833d002a01a400680250dce023409e80ef139d29a62a182d4948b14c41a28a488a63273c4f78a45004a29942598a5314d208246a4850b00da3f0429883b507e20fcc6a94a45804a2994259834f1f9a292418287550e2e3e0c7e78a449f0711ec23e8f829f9f08146a04fcd94ca0ed41f983e7069e00945248a6d14c23f0452e84b30be2164c6fd4fcb81aa03ba7e4c3e701313f1e1aa87889ce339c43a64d538e1e1c543a98307154e2acc7de85930e191e9e2568adb1f72354c1aa87118f4e1d5c68e453188f611f438a87110dca1eac04685311f8b04f4325846e9f37054c23d847d07e63e6a7e1c51703e53f061ed8f8497a7135426989e71be627f24ecc19b0d760bbc6b88bd2939711fc24084d509a6272c6f989d89f4f11fc23e83d11f4d3efe007830e9cb70dcc04a81991cb602da7dec47f090213542698a1f1be62a7a55fc47f090228a46f98abe9f7700bc7c74fb988fe12045168df315893ede0258dc69f6b11ec23f843c9f6713241874fb181322aaa7d7c5170a9d35062598d409ce31b5c27a478b81aa091a3c4c04309ae0c6239cc47b08fe0f8c21b459b807e1b4a221cf8d0b6d00f62ca86f709761e3406585b90b6e0624094859b047208dc22182af02021e243c5872d0e721c24126803d1ce13eb61ea8f849e6f11ec23f847d08423cda7d5c5950b713ea60818195083e1ab470584869f4f0eb46e9800f09420c3a7d2c3dd1f0d3e8e30c8dd69f4311fc2408f7c8db31b643a84f9f88fa12047cec0790a420cf27cdc67308dd3e662d28246813311ec23f8436812f025c04c86d29f2f11a47cac46d00cd3e4e23f847d1b213e4623f847d09020c7c19084a300220cf2719ce2909111e063c0874c8e871d0c1774e299c5215e23a1ce330e853e3e02480629f1b11ec23f8f8b88523e2621088e89f0b11fc23e8f849f0f168c6e94f8581ae0eb24d4c9b91b2226a27c1c67502a611ba7c0c249046d3dfe2f7843c936726cc6f9899e9efb012c1904e678d5e18c4733459b8b3618cc11c4f7b8d8a18aa316c6bf0c593c9e2578f269ec7137c7b14f7984121e62799c06d0a163cca7bac5171ee91bce10286f29e5f0a146e04d579aae3cba7bbc20503553dd614281f29ee717c42154f71828234e2379c1410de606aa7b7c1f1094606ea7b6c35306f93dae03680889ed310fc7b286c50d4d3d9e09984549ecb10fc2f084369a3b01b468e4a6389a6298a7b1c24f03793d8631e86769ebf093c1224ed78bda3b5a7aec4471bb53d6e15785b89eb30bac7a885fa9d2b063474a4f57897e00b40d54e91897e00b47484f55898e174a748ce9103553d4e154885a9e23131c7884f518e761f4a437c2b510dd00f6037803d00113d367a687ad0a613d3e3e18f4d8ea634fa37ec5f30b6d048e37e812294c700ec7a64a1594c627ac50a81d11dea25fa7a6c3550631298e7a68a628eb31d641984f4d942a0b8c17287b49e970f8c1874f4987ea03d27a3c61509f53d163a885950f4216da2e6c4a70b993d0e2d180d707c20eba7a0c00b002603d279fc2430482129400981be9e7b01ac0444f3b8a4201e40fa4f398a1a1c32741c50f06611cbe741872e9e6f10a44af4f35895e3cd23bac39f0ebb1dd43ae4f358b2a3c9a799c70f0e2a1c443ab86e50f560cc404483750a593cc626983149e5f15cc2964f2d88023cae02583249e53123421b4f278be20f1c2db4f258dca0232791c6a901e53c86246843e87d700cc1f54f1f8dc6022278ec2e105ca))) (q (ReplayFast.packedGroup 6 0x1d1a126c6b3032a0932397c6b70915093612684290e5d397e72f81849fab0e3c4694fd18bb209b42ff4fcf81ba06127e6c43f074610f27dfc139026a0ec27dec10d04c53ee61f389949f6304f416a47d19afa067c1694787831a0ad43e0473f8f0e1cfa37dc1a5071e030a0abc6210a05049630087d10df60486092815702413eb60ad81449f4b0f247484fa38646029c1144f91887e10f41e7841491f7245c13488fa9c63064c7184f8d887a118421d4f899a2a09927c3c04708293e0602a81ba9cbf05d472f8228826704e409982d28813014c20483249ee3099413c495d9f12257279cc469087d3cd651082789e233b340f84dbb8bb204046dd4f0d8092011c1324f0b850a0992780c6b3032a10a42454d4d80423532742c19b1d093be61c7843e9cbf0a2c03b8e5e9deb0a2c0f94ef382f602fa742c6bb1d0a1d1a771c4330729023e0d18d7c8117050440e4003811e000c0454ee1809635d2767c46107293afe05082289d7309c446b4e8f844615b273dc16902ea02fa0aac19d02a939e62ca8d789caf040c7304e5580960c8a726c595019608e21acc359142538160ce80be9bf7032c2594de1832a3a3a68dc69b1a3537660cb8e549a9b12dc6a646fd895e1bf26cac0270609331e76e8cc69aaf0e447264d559dea3762695c3c3144d285e26c8a16931f03744c74965884e259268fc4b11c0918b6170862c97a712dc6954add88523b3a564c1991cad0ba60c882e893c712fc4f14a29840628a255fc3d91e212af63668d7c87770ed41dd43a98bca0ea2140c2af05012a561ea8f0a94fb063473d4a71831e39e23a3c6bb0e8d28fe1f08ef8924f028c4934a2d82d205d40614a2b8962363a514c06b1a3d289e25d8306944b00bc07a4a218bda3afa50fc4d909b61a9a3b2c19f1dc5092e2ec824a86af12243b28356943b1a7434d85b11bc5286e00981071de5286628c833c942f144426084a89427138419149cb809e06124d9c1d31dc126864a78425126d267e0ce809f0309217e3f7885f06e6219a4bfca15038625fa4c7c17902ee26362d48246930f12040518184904f209c07488c092fb0a9c419482f854e20ba4b2c425083625924b5c2c51b41255e2b184a891bf1a6c69147d78d761f5a3d3c6bd0c451e760d2839301851dde1c2872981461c9e0d180c287770eec1e383c515663e1c5534711831e051a379c79b0e7635ba26acad31f3e28fa259c595046d12b624884eb096612b426a89bd073609243518695090213ac1f78343069e0d245668aeb0b0a1bcc56b44d5895a3e9424886a30d2a120427584d513720e6c1f78343069e0d241248ac915c6161456a86f386aa15cc4ab44d5895a132c78084eb092212b41fd847f14b609241f7892c895b135427584ad14b5141e1fd80ce895b12b47dd85068dbb109420d893a8a0f3e444f744d5895a141c024847f08fa13542d183b3001e018a26ac599092213541fd8a5c8a0f22142488a49049212c401583070e9a1b5c3a587730daa11ec23f8599022a26341fd80cd0a0e24ea2ccc4b314c1141e0ca83f508e210a408a841f09ea26344b58315073e154c1b886b70b2e16643ce8eb889ab11fc46744cf83fa2682259c3e5013112b62758727099e28b42568249096628a40bf869f1bae186450d826304d622a2267c4ad04921b7450f86f309620c1c3a887a109aa289c2598a290b26133a256c7291456092424886dd143e1bcc25883070e96135451384b314520f945168593095a288c3aa86f70eae031c3518183069a267c5128f7100da0d5450e83310a0e143c509820d0e2208bc0f747118e2209fc142823914311ca626a8a2704921b7450f86f309620c1c3a584b314520f945168593095a288c1fa850b0e1912b61fa8f9f068e284c2568a2a8dbb12cc51483e30966026451444d5849212cc5148fa7143e12c43798fa7143e11fc23e8d91143211ec36e83d3145a165426a46dd9f4e287c23f847b086a3e1c6e985ef145a16446fd44b389d61b7450f8727096604544be46dd89d61b74393c39b133d1b7637984b1092211fc12483070ea21e8436e8a2707f6233a36ec47f08fa364444286dc8e2311fc23e80cd0196289c6c88a188de700b44f346dd94323cd451644b38062092424884170d2a11fc34f84eb0966188c36e8935127e0f5c1fd8a268967132c25946dd945a17c45144531899600c4259c3ef061d09261da82491f0e1bcc25983c5077e2b747d181cf151112ce1da82491f0e1bcc2988aa707762aac7d181cf150109262988a490de600a42598531076a039423f847d079237845168d91075a374c53e80c9002612942c886dd046e09240de46dd8dba1ca2379c5310de627e41e48a108de71bcc1da8f8714091bce29883b5077e0eec7d84531876a14c425084cb1ba61bcc50883c114091bce2488531076a12846e984cb09920d0c1a486f307821c42298c3b51bce14c2388cad3138a2bbc10487a68de712cc4dc8ac915aa2b8c1aa87111aa914c61da847f08fa14c41da86f3131a0eec04c898e8de70ed40e88a050776026450445319f7e0eb226acf7f1bf5133e29885b6892311fc2408a4d1be6285a1fac4d309aa133c1fa8fbd1f9e28846a98fd103a22f4a1fac4d309aa1bcc1fa83b507920efc7dc8f8715790fd67e684d309aa0fd455f84911f72186426984d507ea3ed455f44918de6) (q (ReplayFast.packedGroup 6 0x146c5f047eb83221faa1d2c5e50749092e136824a9437179450d4d2b804234aa72ec5ed1f7938a62748f808753041c1d44dc580963e1a397ce290e5d310e62181c11809342e2bd8e9e9a13071461a4d0589c212a22fbcc8118e62dc45fa84b70bee39746a445f7860a278c0138b5a8beb41542fa85f719912e1e007801300c52d765ae8b8697e334246e28d0b03f62e025f7c4d9098a13fa5b6cc1d16d70f0c1e28bb696bf2d7c104820317e12d7e5b681fd16bd2d766828bef16ba07f45b54bef84122fba741c04b142539e626c856c9ac32ffc7488c9a97af1f745e383c5076e2f5a67ecc03198207146204c2d89c20d7c72a4bdd80923852443c8870e952e7667e83bf17b92e6e5cd8c2d17392e6e1de83c9173516ee25d802b079216ea65fc0271cf12f8e5f18d61197d39065bf81c516c538ae5ff8cb7038a30fa625c0a1017d304e27181b88f7b1ef482d4beb8d6e38ac2bb4be189c63a3a43fcbe1164521d658e887510fd2c7643887d710f92c4e58e8c1317d62c4a58ecc4b17d6070458e4c4b9672070c6254beb839a071c5f54dc59a1207f46854bef8406082c5f747bd8f7a414a5dfce410f7a415a5dec0731d0516ee2dd83048087010c6e24bb997722efc1de8bbc962b073458a4c499eae39744f14c11877a35e25f0cc4917c2072c6084c4983a2070c6244e1589c606ea6b5c0211af12d266b584bd097e32921e0c3c107920efc67143c199a60f046674b0596922bf458083bd16092d2670a83c9077e2d2270acb4307822cf2616c3bf1859313666283c9176130766528c9f078e2e9a59dcc1d16622cec5834c1d983a38545ef4c1d83a2070c6214c159662073c5834be3997e0f041e48c9c967707440e28b14962f164c2dc4b0b97c62cec58581c5162d2f8e60e8c1503962f8a60ec1c303a2313260cc75f06612e5e60c8b9707823072830cb2f1882070c601505f997207f462a4711831e1c4274fc4d91c67130427f4d0199423a44602496592ca3a7c0628987205130365978c0303a2330258cc6b71c652c366068d0116322c32680c1c7039a2f9a606cc47181a070c59b4b1983822c6267fc223204933e667c83b7078633fa67ccd01077a33e282eca1320ba004c1d8504380560f246bc500b8b5e410a7f1cbff04122de262ecb2f18fa044c5d8490198ba20fc43882ab1201316e0ff8d0518b521060c988409c531adc7144c5d98ba0ac48054c5d903e0a9441d4c17887e3f8c21e4841832a21025c3cb8718ba07ec60b45fd8d6a17f41774421884224d420d893ea0bb1a742708ff52055416e35c82eea0b3104c06f50578d7215da6b0cd61175d415663e8cc10be6331274cc1891d3135c60cd86bb091635c431a50538d7215d2828c33506cd413e35c8575209b1ef4720504b87ce10fa699c0e107ed05163198127028a1962097ca711a6604ba81cc6a50d46146c0fa903900ea0612824c2bf042d411e16282168bfb3d442fe4807900e1fda822cd151dad1f663ec812e913f0254049889e8fd7064c0c487ea9c17066c24546558f6219520a1c195090a050c705504381c20ec2820d0290829201e40382b50fd140b61bb88d483430684697501f8af640b266dc45907660fda56ecadd203e109c4984bd19afa05ac1314b45968a2f4466d503f8572090281ec213002240d27f3c69b0d3a3f9a81dc39106a13f3e35286a301b23f3a81cc077206940de05183668843109c210892ca06b146c0fa4bd182262f42819ca2101bd40c62618e08a057138418f4ef382d63bca494c49d2055231e138892881bf037c46350098206040447a496582d64022420c189108125764b28add12b940862d29020912f107444b502f842a0a740fa502d89823822815c49f0ad9397e35286a30446089472f4d4f8d4a1a8c80a8feb1a9d0a1e06e8287048140a60278322a04f0e3c06050258a3607c2811c07703093a7e0b48e9ea0433fcc1fb501f95ba253280ec3551219238622b88e0a0370adc464500782d6401a80cc27120311f663ec8eaaa033109c08f47e582521f9280bc46b1041405628d81ee82871e440ad86ff0285404e023810ea023118446642a184460a82807c5bf09511f0626c84fe8e031294253856c823f03a40c982b50f821d043a286f90e02047a806c16b0821402e15388588213098412f8109037540260bd80c4a00f05ec06150018d361a7411d900104c940161c880c0874b0e94208500382d20bea800c17305413ffe0ce80a3070a030a7fec42910f93fee288854e9f5b062424387930f221be437f811f9f5a047a761c281055e049c7614ff988ce019a704c4d909f5255e2b38956823b03a42428e0902393fde440842710ed3fd6208840d02160c8a7f9c5af09513fc620f887890eb21f41b888749fdf014c1324d19871e123a33dc5af07ed180668c84128bfb180433d85fc9fdb14fc7f447118e2212127ebc4131fae10327f5c07503e13fa61c885889fcf11540b984149fcb03a44104445832a04047054145888a0512718c1031c613a867508eaa9fc70f4420a412581d20492706ce4f1c193f861c685889c17382c2424fdf821a0992472c83501d223926c2c81d01d22182388cd850e21395e35b8e569fbb1adc71b4fdb8852234a1ffc39907fd3f660ce89869faf041c1d84389834a028c1c480c29c6f0404730424b8202092a3a3c6bb1c6e) (ReplayFast.packedGroup 6 0x1da43d485f10ede1e9427a849500fe0c5c3b687830a56194c185834313fe07f44da430b86160f1c1da89d3132a2a4a187ca6b006e01fc5548573062e0d0c565416580660f7c187407f895e06cc0b287670ed21b543a68f311a7e0c046cc8d8f077a01fa01bca6b095e12ac01b8aaf02ca2ba41ce83c9077a278457083ad08022b0c79886d50e960c1401389c0875b035c1da847708e60eb422b893a873b12bc557816515d211dc23983010e961b543b98f31073a2b0c570840100be115c1e7895a806f12ac1a38037148d01fe013807e806f29ac01b8a5089570d3c533442b8ed61d6a01bc4af134a009c01b875f060901fe4db807f136225cc2528f2d13750c5e23c8473065a0de410ec7690ec10006000831704390dee2f08622862f1314264837b06de16242b9831686f71324533431788ea11cc4a5845712890c2e23b84731ee507f623c84730ae607f41bc421d800229ac2628a0b099212ac185821d049711d4239845d08ce250a10ec9bf004a2bb41048343159e3ccc7bc806713bd00060008a4683fb1dc438b8d48836711e423990b080bf11d423b89388003000453584a10956017c0d9802702ca2834182874b0daa1d5c7988037140627ec4ff8a07088e10041e783aa8367017c4cd416588ee11cc1e185f106021e04215405f800213ac26689a5095600b4182874b0eae00dc1a38a50806f11e423a90b4800329ac2508001006e130402f874b0eaa1d5c38b8165132625e4196802d216e26244c5844703aa25cc7bc897482cb1d343b4847908e6016c1bd407f936e265c4d88a951375017e2558d8f132625e40168d98806f26442558021141a2b7c250805f03aa277c1e48037079e0454573405f88f211d42238acf1b1e1d2c3ab832f00da26fa000c00114d500de23a892e800301fc25084ab08f211dc00080370096017c180874b0daa1d5c3b98317065a0e7455d8ab5036605920eac3db1bb5017e000804b006e01fc23c8477077a017c3a586d5062e27ec4eb8aba80bf278c6cc80271335000603f800103aa1d2c6cc801900bd07560008ec102c906ce1ed8f5c82cb27b403f90ad211600b44f187550e2e35743a887a10dee1c6402b84ab0d12057c0ac81650aea02cc37686e90dd61c6c3968d890dfe07f410e85d50a5227341e485bb0b72051c24b859501d6092c0038273036607522eac9e30eaa1c5c3cc89cc83fb07f47ab45759ef2273203fc00100ae1a2423c847502b2059433e89c7215a278c845874b0eaa1d5c37b87170daa28e42608a771d8227843cc81f70aea1eec37880b30baa01fc0fd82050f1a0cbc51d8a9d14f23cbc5684a7788f211dc01b804b062e2b0a51cc9c713c61d2c36a87550e2e1bdc3ab805708f211dc51c89df14ee00dc0258317158129de255802d141a2b7c4f1874b0eae421251cc68908f211d40ac81650cfa1e640fb85750f761bc405985d503f601fc102878d14720cbc54d8a77050a37045675085894211e423a802f07b6035c6ed8017088e01a41978ace941b0ef485d49c7941a282a000c0af094211e423b8473210a0f0c1e483bd215642b41bd87670ed21b543a68d9900020c5c4fd89c714062a5450350ab815e12ac23c8473217242ac1825085815e12ac84250bb860e387c1cec47508ee164c1ce50b9805a42e4506c4c11419421623c847306f6421418050b9804e26fa85bc47508ee0ef42c990b70611275e01684a1095626c41048f571d223ccc1da83c9156a3d744eb50b79c3e0e72196c47908ea142c1964f3188f211dc79850b580da0cba859c4c500660fc418750b18ae60de2857c47908e62492856c47908e6278c855d08506f5422e23c8473211542a636182f6a14f1adc244474783361d1a852c5bd0b86255a84ec2e30bc61a9a02ac0552139428e27c84f7095142862f08624a10f1b342b090872105427e02d87f8a13b13a419145e98bd2104a762c28d1d89426e251849f0a01421e8439099871a123a84bc5a90485425646c909111993c0e25e8f02a10f369c2b086cd091a162c33a8d1305fa188423d82df210e14042338547143e0a341695093802202940de80f8a12316d446b508f8b56169c353508d8bca1a9c2d58414a117278c8428378a113137c0de5087845608b402684df1bca09d40de437f86fe42163b5874ea1070e342c64e3f8b42167c3534a8d8d8a357a545ca8d15160612672c5df0bba12a2670c1971c7d33466708ce5077a33427b5c5e1085e188a370cf6b0dc23472840c19700b638fe71f80b6870f0e1c2af86cb0b1941fe364808ea0fb1adc0cc8377091541ee2f084129887128c2538c429a1312742508ff51fae310e1d88013064507266848c43039e07245ef502b863e40ac83cc4e50d4d41de3678764a0eb3aa4117856b205541ce46a87f906ea232a67ac19705d9313625285d0983b168c1d54b9d973a33d25b6cb6d189a3072838c8bf05662362814c4a5205141be24e84a30a9d41b6030804500960daa684cc7f1a122fd2027c325009e348a7a9c8591ea621aa835c5130a9d41a634d868f0b0d3e260868a211a6a38a47c450678d361a3c2c5463789f213dc31b44ad895a2992832c6c71a5d418e362858ca0b7137427f50578982128c289872509f9414e0b9817b00f53d1e26c8f469f7b088c5ee4f87929e245415a884c9f032dfc74fc1fb18b13a3e25b8d9497c3)))) (q (q (ReplayFast.packedGroup 6 0x59c08d813f0165051e09382af028d1e068228d468ef7127c25385d28ee30814748476f888e28fa3b6c4a5094214023b5c0a10ecf067478c476186ea2efa02fc19f00bd1cf669380f48e1312f47bb448785b6040438443cd890e0f343bd87908e371abc0948e948dc709f413146c18d9a0bda344c2c521511a1e02a8a208d07068c6ab467d8d9a023a32ac0a11d7e08b40c285690a5d191e24e84a50ba507b60f680752045190e0d780930aaa087c72c80b68c7f07040e18b228bf72c5461a45cb84ea178c31544b98972172a1e0c3c1177117e625184a7048e04222f2d00b1dad048609081931d3917567518086810b00940d586e30109172e01282090bc9167e251849f09f9161669a8d108aeb28847148e5c8aaf178c13044cb9bc6161a23bcb5f18be306c0fd8b8888ab008c0a0808c885b005400680ee884f1b142c543ad8c2a38d21d3c295131d0e8e0c1847b02e21204061880e874301ac369431b87f60c6a1b1c35507f624821b0cc1913c50d7e2e287a6865b164c1d043178d9a161a17ac5e108190aa62e3900e83fb0b942b486a682b3378c2c6403789ba0c7a000c00108f211d44918457006d017e1618e86806f42bc000c159066a07f401b815900be000433384590ba506ce36286bf0b95056601b8475036605641d686cf04e2244a0afc1a305e9056623a8473128600dc3658475128a00dc36781b3000216cc34384750cfa057c20b85fb0fa61cec48981590cfa0bba0afc0370d9e06cc02f800108ea244c15484cb098e057c1968461125d057e00085b30d0e056433e857302bd0aa601b86c1036617bc02f800108c2172a0d9c3ad006e1b1c23a894680bf00dc1af86c10d8e000402f85b30b4a0c5c3678417036610b42e741b38d0e11d40ac867d08ee258c48e8961055206cc7ac405f862e0d8402f42a988ea11dc15182b50552214c683890a86c300dc1af86c10d961b1c18b80010b4612842528d3509f6118400085b30d0e1a0c23a867d125e251c4a2894911ee09b421385fb15ce1f2c2b9865486bf0eb418bc0010b4600dc349868f06de0cd418b42ed9cc60bb218bc36506c2348a01bc35f062e00dc239845912610d7e1d6831788c200dc23a88e0836711d423b8271123904e609c8647053900de0d980370c8506ce22b81b2861f137479541b380be00de01b831682bf0bbc7a885f8806f0d7c19a803708b6115c0c08471000238fc1da815f15ba172c21f84cb098e130c55481b315d1057e1af845b00021a0c0af81590cfa11cc2f08d6908ae16cc22e830e86bf00dc0bd84730d3a0d8c209835f0862234a1afc69d006e05ec1b184150826115c7e64037862e0dbc2ea83170d3600dc19d83a308020d7c2ab8f67000216cc341815f02b219f4239845b061f253c426830f120d0e8e1b790508677115c18b430f855e3ab4723424b8986172a118c567063a0daa01bc00108ea11cc1b7803704621a7412585a3082205ac697894284971a742b183b500023f5c1af824b09963412125c55f000211d44ab84c709860cb40d9824b128908c601b800108ea11c4239836f1a460dac187831d07460cec2928231098616144a181a108ca0dbc24783b508ea244c4258945129203a42b9901913be251c6ed84aa8747132c118433b868e0cb61da8aaf15d20f141db89e11bb62b8201bc36f006e1752187ce3f0b46167c0be8410806f00dc19a81fc849715cc556403780020dbc01b85a312ad07f600084cb098607f40d98aa1061e2ab20d9c1b3065a2b3c4ff8573211506ce3ab874b0ec21da40d989e3141507f600084c714cd00de34e857508220d7c22a4001862e115c23c8473124a0c5c0fe8037000229ac344847102b219f4239836f0c7e190c1d183a71262255c38d840b063a0f7c254833b06d2348c44c818101461a9c40a87671296092c22d894f0b6a253436489151f0e413c67a85250e7a148c6c48e768ecf11c423987cf0d8a253c2da894c8e37255c1b2836b067605ec38cc5e909511bb62af87c08c7f11dc239863f11d111560b9817b11be115231fc31703fa0dbc2ba863f0d3a1a6c1af8eef082118fe1b783170c7e05ec2ea463f86de07f42ba831708221a641b085d5866a348a1b0c17506c211522bac40f081a05ec34e836a895741942f0900c85d73994175431788ea2342118c337095107f618b847508e6250c18b81fd08e6116c4a741fd862e11dc23988e903fa0dbc000863f0aea0dbc0fe863f0dda12ac20385570baa0c5c000815908e61a6c7b3884d120e255c2d8823101d23b0a376c36f000207f418b863f0c8610041d386eb92ae0d92321c47708e623a231fc47908e60c5c46d45e59e6635222abc1390aad175618b847508e623ac22c831708e624c218bc45700be29ac216843108ca11d422b83168aeb0d946918401063a05d4257c3df08a912ae7f3836487bf18fc32184a8873b028c1b541fd88ea11dc0fe893908f211dc2398457066a25620fec1fd14d611d41ef842d07390f7e0fe83ad88ea11cc4a1439d8862119418bc92f129216d44a3430b814636fa0fec47908e6115c19a88da81ef003407b407f89b617942544037861629ac01b807f03fa26b2187c573062d07f61858a6b006e01fc0fe89f686170c2c01b800107c6379c1a1830f0ae60c5c0fe89fe861f25cc0e8899a861729ac25780370ae60c3c23c847306f2) (q (ReplayFast.packedGroup 6 0x29b452485950b263a520bfc47b08fe05e6467841f11a505c60b8817f086a060c0bc863f1cee2a2a31fc47b08fe10dc1f28aca886b27d44c2818302fe11ec23f817102f227444d58a8b07ce10d44e88fc11512007c2f78a7f0c2a0fac548863f150129fe0e88a6493573f0454489f50d2a11ec23f869f082e3ccc4ae86271f3629fc5438a81076e1dc44d54a8786860d3c1a48a85151e26ac25c8a869e670fcc565ca9108f611fc56583cf07ce10f454489d107c617bc2c9904315012b2e0c1817f0d2a11ec23f817102f21a7c3138aca9e63164c7bf90429e3714dc2c54a49949235e45364f198c423792519cf9314653c5e5c382469d5b131c7564f0387ca0fbc5554eef80923d8a761c61704f93b0600a81f29d67002c7594a2587ce28923aec6151f69033e1fd831b0eba033a75fc217042607941674acb81be2a2a4f3c02f01dd03ae0158acb01d5221e4f38a0f13fa27e44ce8a0514121c741fd88869d5b145c338820d0a9d3aae23d847f01bd3a960128f029d430fec49d4e9d897a3eaa4f8c5930b2a27c45024a7b88fe11f453d8d9115c527c67c989f09d2b398c5204e8d883e2502741c1c513dd39de08a81171309374e25d8fd294eb16442c985951ba629d2732c62104f9398e6c88a5c94df164c2ca8aa71f2629ba72fc6bf1d19396629b853f09513926133867d1145391e7148a209c6b249470ec41f1241386e06683bf073d251625f802d077a251205ac0830169385e2f086269c171adc2bc4dfd812636f26fcc4c30ba537ce46788d3083223324e5c4c10a9d014e02989ca9bb3020c6ec4de780f214840f84787856238e239fc1291c3a1cfc3c34dc99c520da402a4dbd86ee066470b45d189860f842d186170ba136ee6c785868f031e0402a8e5c9b6312ec7a785b69b1f1a7434986249abb137c261860f1a6238fc6abc51f0951353e26f84fe9a4f138483c46bb82061aec53b4d258b5611241d94d1d9a62147c1544d058f4236c267dcc59038a30c267ac02915831654781423384661b4a13dc27b11462d7a0bbc1771581338e0c78ce299c31284670411d884a0472570c55515c11d7e25b875e906f0b9c41b4ccf804e0c0a38dc2b50e3529662618f46940f397c66749eb8d92281a4bfc97f13d51c26012870889571b346af4475886212aa000c00114b100f623a803c99d30b6c6dd4145855e0512671c6ad1d4133862529020823b062408e45f584ce17d2669c1891c8d333e28d8d4e98bf17ec5ef8bf5038e2c1a295c4b70a55316e0518d2283f32da40fc8b588167016c05947638ec62ef2625c1c316492fae279857896cb02546704b5b83360dc45f54af596ca2d6c0e18af48ec3065c3b04c1b84de420260cc4570679046e0c8805b023529ae14c816914d60a6a608c4df1ba92f6e2008ea897af12ec78d4bc7832239240594611885e41ea302c6050c221a9a54ec4bf0962301254dc69d0d26188a3eecbc70fba2a6c54e4bc58c8219148514bc38a8e162a406c55f20c506360c7818d03162032473c8e7056a20b23a1c6b90e852f063628e008de71aec379463f8b2630422fdc63f0bf5010e26b80cd00852efe2f182628de71bcc7054bb9833a312a5c4c27311ad2d7e6278bf503f62dc258ac6cb0726162a576c2af1bdd1d862a9876092b325641e183b719c52ba61e18c9c95cf085c10982b903e92b8635c85788c87016c3214adf8bc6189a568c1c31641195e31886af0cad2b3e0418e94959736bc1814ac39806315c0fd8b7c958305e43534abb9806070462049fb8bc6097a3afc3551b2a166e3af8d1c80e301c42cd4837906e27ea55ac6ad0fc92abe1bb8d76955b1b2417b4aa9896e363a550c6990d1e189a54ecbdb077e33ea54dc41717ad2a5621b8f65082925ce4b987650d9209e2549c1911d2d29e612b81bc94ef107c730414381d210940a14a6b8d1e0bea533c633136d294636182bd20063722523c1d7025d28ee1da843e94730abc7554a0d8abe0d92505c0ab1a49281e13a82f6940709d42f1826102d635fa265c49d094a13dc26549ff9a223af241bc2b5106d27ee78b883693ef3af4509822e93db1a9c228828e93c319a433086a693bf0d1c69149d7841a0b524e9c1a31afd27361678216851f423c1d8413382660a3c6d649c78b1616344e0c4dd1bd926fe15f8dfc937711ac21f49b7831e386a4dac6bd0c4a18ac2e284369363147c14681f4935b012c76949a58abe3a0a0d2c1a520c9266e28885130d4d09b6214810104da3b52485c90b05f5265e2a5853b0951264e35e862a8b9b127c2e6499190a6038469a498b8d8e06824c4c107128525e62d183b092eb16f42e184a892e70b0c6de45cb8d92172a4b1c1a5018525865e1896117820f0c5e24961878a0f1c674495b8d863d824accccf0772334a272c4e50bc20c9a4a3c71d004e3a924a2cdf90b71250e2f0841082b31b140ac493987e62652475c51711d5247610686de921705b411749078d7e163247bc6910d3a1632475cfc303de01d411748e99a2a351a470ccbb196a0f0c64d48df814208ba100c2a318b608023e3c7c7180e08145c048db80b61fc2429c5ed1fbd1f3e223900a8b0b16146f9478387b21e0a3e5c21914511ea627c8ce48f4b129425084fa8ef306f43da804d0459002601d83fb00121de41cf47838b46351223cc09508f21d043a286f90de2) (ReplayFast.packedGroup 6 0x1d7c01e8d991402221c3a58f9f073e34843e589e8808301c450780411f9201c42408171000a269c1cd8ee1062605fc0138347007a27f4504863f14020c0c1fd806d06aa1d2c36a8757062a026624a833080830104038c005139e3f245308313134e01c474881fb1462026423d847f090238d204ccf9f090205c400289a707363b840bf8f85149901c67e08313097e269c01383b501320c143aa87171eae352410280711f362a641db8a9680e30ed404c8fc106260bfc1dd8cf91f062a62020c005139100f600283130c7e0edc50440079ab23f1a002c31301e60efc0028f9f068e001c7488a3d099e270a003c03d02460c4c07983bf00560014181874b1a420d1c7cf8397090205c40038ee105fe27a44438a0f133a28a410c839e807b0c4c01580f3077e001418187550e9e1eac3738329007a05fc23d848109aa14c44e284b70081001607980cd06260efc01e848102e2001c770802b02fe11ec23f847d03062b4c4b88ac506aa001418180eb0e96248c490891f124a0ff42348071156a24aa0c1c123062603cc1df848102e2001c770802b06061d2c36a877303062b3455b81170636141c5428a231dde29ca0c1c48102e2001c7708183022e001454186171d55001618980f3077e00ac181874b0ee61d5c36a817f07f60d540028e1a83072984091c75d000d03ce01e8a6d110a2972002c499092e001201ec03d062612ec01583c9060e1d443d087550dee16cc23d847f1e62060a01ec0f30246290418984bb00560f2418387510f421d5437b874b018e001c275817100ae11ec23f847d0b2a032c5eb84b30f1a08e482185b905b63d6c0c486a9007a175c79b8ce312bd048e23f847d1cc503ce23f847d02460924101850d13520c4c25d802b07920c1c3a887a10e96031c3aa800709d6165406584b3208616e438682db0d5206c401e8f3701e5080e0918313097600ac1e483070ea21e843aa86f70e96031c101859501961e3411c85b903121412002c331000a0c62101c24904063e7c292817f06de0c4c17f835084930c4c25d802b07920c1c3a887a10eaa1bdc3a58773000e13ac0b880570b2634e458b8d051c36410c0c486510bad048e18984bb00560f2418387550e2e3de4091852502fe0dbc18982ff13d23e7c1a84203946628d2091c313097600ac1e483070e9e1eac3aa86e7090205fc23d804180d63544101856f0a2a0222003c31300562994757874f0f56001c7cf83470082071418984b102fe27a44ce8123141d01060038347065205fc189802b14ca3abc3a787ab096212b40208aef138a1354091c5731aa101065328249095a001c1a38f9f062600ac757874f0f5612c4091804107460cb427985f115d628dc6a889bc82470c4c0158a651d5e1d443d085f30dfa164c1964041882e001c1a38f9f062600ac5328eaf0e9e1eac0208123065b001c1a3817f062600ac5328eaf0e9a1b5c25883f509ea36c42b9859514f5048e18984b10bde13cc6eb83cf137228d46a88ae28083001c19483130056299475787510f421d5437b874b0ee612c40b88057019a164c69c832d162e386c0c487b70206048a003ca5308e22994741896d02fe0c4c0158a651d5e1d343b487510f421d2c3ab86d509620fd424884ad04920d54508831913e200140038041007e3c9c82185b9065e03ac2798ab506f111c60bf831300562994757874b0eae1b541fa81cf038a1244256824906aa0c640028007008200fc1b0832f01d612640c48129062600ac5328eaf0ea21e840b8805708e229b44b78f270e0914c6577834715a5126e2c9804288873a8c69f43a386260ef42588d1f0eaa1d4437b87a1030505fe0bf898483070c4c1e4802b01ca0bfc23d847d072e34e458b83f71f8905fe0c1817f0b31060e2f783130d2a11ec23f869f0746189c21b83b507ce0f3c0c189dd13ca164c4cc83f1804e35e20c1c31300560c4c17f818287471efc13385ef062611ec23f84370c420ed41f38a6514b60fd4258802b060e1d3436b84f502fe05c402b847b08fe233c72b88d2873f0124725431386260d3c18983490d461a542c58313073e0d241d1439f86260d0c1f883490a622b6c56c8ac715ae12d4285839f09362b521f8c73906250e7e298831306922b6c2c981711f422ae41fd83b911ea299477d83f113b60334221839e91eb105c18983490a622b6c34a847f0d3e13ac2f88623127d126e1a481711f823e4c7d383d713b629d456b8efb14ca0fd424d8f2688ef3c7c6a0408582820814042432b9a92009478f431382e23e8454f86a30d2a11ec24088d311960c4c552835506e22a8c74588d486270c4c5518f9f068e11dc109885c862726bc2988ab302e227e425e848111963e8454f847f119e0c4c23e88d114de0cac386834d0e1e35245584899894a128427f489791f206bc44c441d883a225c0d788f489af135c38645318a6211ec23f817f1e0610dc55545318a6205c64c08171039a25ea4a2c593128925ee0b8897b1356046450449ab92f605c40898fb50bde25ec4e4863f1356299430a83eb142227e44f883bd1ad526ae27580e5073626720b8c17113dd26167da87be82e31efc0b889811f6a188453f47bf82fe2982221c593076a1dcc3df84428c7f28147e089c887770eec31f8ab313ca0edc7e08ae48c7f0eec1e183b913aa3f045534435883e24420c1c47f08fa))) (q (q (ReplayFast.packedGroup 6 0x60e0c189b2930326040f646df8dbe261478e809d024527de672862293eb13d42a749ed8a3e27b24f8c6bf0b0d173626385cd0a9d27be2a485390ad10056008801493db0a340f749e98d8a36ea474c8e91a69279622e864893c308dc0db49dd8d320a2413245eb8cca17aa4edc56902e1275634c828904c1274602681bc939f0a2c0a682d093931af41fe49c5869a123a4e1c56105ca1b146728170937b105c81949b9862606f2071c0e3002d26ce32084a88ecf1d9c16a49af887e428421b4317862e0d3473449ab8d96420a4d4c9751b1d269e2238f9c8cdb036c1d745eb8cda05c22f3c599064515a62f585e7095115962b4856505522a6a4cfc51d02e12676303861302e1266e35e82d493330d34832410f91d608aa00ac015021d263633a82d48f570b9428b82230f55261614580771f8526061458122886b10d448a466b8cc619ac0b8497b8c1a187c0b849718b5a19224b7cd4708792596062818112c902b603a80ac92db3394312495f810620fa49fcd1b1f8524ee2738a788f571eac2a749258d7a19da491c42f1d5121d643a901b107d21d615982b110a11ff62f187a68fc7012c02a89f6885710ac1be47d9821e048a3dcc4c10a2e160432a8ecd03e51eae6728248837f0c4c0df47999ef618a42638ce48f1b035400b4159872214fc29b90a302b11d3e3fe80e90fd11c4e23083708dfb0f7c3a746d798122e0c66546599fc632e22edcfdb11ad126e5ff8b79040a322a1f7c16f0302030a03dc07b002d010e021826700ca0fec1a48d5300621f641f743fba0fe19f428143ef8cb2136c3f188f087c72efc47840459df60f8c1f7804506de010c1338d5300623b4c32c801109b6176c1fd85030c4e1b2447843fb8086099c0188ed30022354c1a7804506de3bec1f1865909b6176c26c84f70f72228a1ebc6910d3a162a022c343069e07dc0218d5307f63bec77083b507de0f5c1a483e3008a008c38986fd0dae30ac5f38c21093630a237ec6fd19651c4e08b8cf68dfb1e6425e85931a0a1c4a1b1c13b0245011608b8b8e80870d3c02183491da601141b180650e4e3bec2358d53008e1eac13b827d0bc61bf43c647ab842e0d8a3c6c277059e3c2c109470784260a2c10b436380ca3bec1f184c51aa6010c76980450692030c0d186fb1df611ac3d58011084e0d3c37e83d706862fc449188750c3a1314761834907f613dc3e5858b0952287413b82d504760d8c5be8f0f191d0d8e7708ed3008e1c1c48083630f19248e281850109b2225e3dc827c80873b8476980470e0e354c1a483fb1df60d3c3ec8c7d08c20d0c02188970cb33bec262865909fe1b143e587e6912f037c27b837080870f5c0218896924307dc36f8b5e8087311c66b8b8519aa33740218cd8893701b428584b5093523d676d8c80912f0fbc1a48cde910f082419546978d421a5c31348858bc23fd23f3c2a901d51f661f18efa87f70fec032442783e2109c84d4363991232341b18c868f97156c78d44278dbe07c481284a3084e13fa3dfcbf110b90fee1a48ed3008a1bec3938efb08d63b8402387070f7e01247598ba90f962ec43ec893b07f60f5c5d747d99c3a0d541a18baa8f9710f43108bbf11e22e8a383cefb098a1844383850107a2136c20a47bf86922eb47698efb08d63aca3d5c0f917de08ba3c6cee11da6011c3838349196a0d2477088cf1df6329c1fd83d719651dd65bc8bff03f631523aec37b04891d3e28e833c88a7114c0bb473d903624ac1b9894e8e7318ec09d472585c22f140b8432b80da0caa021c593096a01b4011850b00851b5e6128c23184e2f9460f83fb019a164c3ba831a86e32354465837111a50cfe0618a2d01c63b9a030c4c50dda00c436b833f070a0db405480608e0f17a483d86588e0b0e7c5468de48dfb11a477d438b87161caa37bc19d06f11b5e1ce906c83d3056c08e413783d204dc739822c8cb3131428043a18982416a11cc2851a2908de028804d0245038607085af1ebd04fe1e48029144e1d443d0874b018e032c2ca8e9d1e4608da01fc4bb004e165406583c91a7e1a7c3a58751031235e409f80c70f4237ec11c85b9020218cc35486590fb21ec41d0803f0e0d1a9e1ec8c1c8d47164c70d469f87921e346d78a268d2b0b9417188971429195626f8c110afe346c25485e702e118fe03b81228c5b302466481d11669181611190348be713046d4906a8baf0b7c50183fd06f6355a029c053023204545ca40539612045c57c4005800a014a2d4c0051ab916660028d268a63001468e4515800a1812282c005212d13d6002899a89ab00144f6428f800a0a3a267c00513c112ce002873c895b001469641ed800a07b224ac0050ca907f600281fc892300148464481800a263223fc005211d11f60028e3e88f700148154471800a415a1fec00521390fd6002899e8777001450f43a3800a18b21cdc0051ed10dee00285a886f3001476440db800a036a198c00519cd0cbe0028cea865b00146e64315800a1f9a189c0051ba10c0e0028d5485ff00143924249800a365a101c0051a6106160028d3c830700146b6417f800a34a20b8c0050d4d048e002818481e726cc60a40eb99ca189a038c00500a60c8a020c6c708620dea01ec4a50b4e393c1324005890205c418982ff02fe00144d3802707363b8403880410a4a27244fe8fc11f92) (ReplayFast.packedGroup 6 0x11481d876b018630446f889f30d8a13dc27c838b0b161f2c770839b0c2a084c79d8f9d050a111c50e439ba0f61f9c6f98aba8617401c81c858a8187281452a80c3008b1dac02289030d8a0e2a061c76b14aa084c5028c1113e60e4481d83d720ce401c18580c31dc23e7422c8447087e10544ae884286171dac52a8213140a30446f8903b1e760a1429080790722401c1eb86c509f21b7c1c589a5143211642238415143a18544f98df31085030e1f780c30616249c2af84dd170e2fd4639850113ce130c1cd8e90917723144be88ba9137090450d824285d71abc17545239bc6148a265c6bf0996161c2ad8975153506be44d81af11f901de03b81f494ab151c3b54a0587222812529c829117e0ad446c49f384f20e444f94a358ed6084c6b1809d13610a3e81c821281b7036c1474a099362084a4f9c0c113e61dac5c38ecd140a011430b84f90c16282434d857b1bc60d4450c844704ee16c481f821694131b145e1876a940b0b643b549f38d8a1dac2a3838a935702f405d8122934718dc17f49a18d8a132a4c2cfcf048117ee2fd8bf493072fdc6258c3692ef158460948f78512090a437c237037521b6144848090872aec63e46f785aa1bdc16647d9882e288434147b9835e215a3b5c0c310b91da6157886c8ecf11f47894759854e21ba38cc883056a207a37ec6fd07f91a0e7f8887c8383285434181c7038225da2d2c5a51bc51a0e50a8983038627ca2eac43d0bda305a289cffd110103c60178b8701e110ae0e681c116350df60d681b90627285418943259c5213747f78324853721c44ec887c83ff05c423f844d108504c672388528187401452e80c3026239bc83840c3818604c40fc8517118e07dc1c8853f03fe15fc2bd87b91be223ac36f8a5283ff04c40618391191615bc057829b190e07fc5fb89e30e9a1da41be8355068e322214dc13101860e442b780af1922322c5fb81ff13c607143a68c370ed23db402a427b852639b210ec0270baa333a0accddf0fb904d614f81350eba0a6a00ac015024504c61c880c10262030c13d8159094a1a0c7668e550262144c1c8827b0d8a383c25287590a260e44061827b0d8a383c48e856f015e0d1c3ba8a3508562fb45fd821d17f904c680280c30a7e14dc2a1827b0d8a144c0fb87190ece25b416a82cd026236cc2358f548ecf1b141c88e0f018614dc2a181f71fd61d9a38cc27b0a261b141c88e0f0186150c0fb858d200e2f7416a82cd04ee298480081588857071421581fb14b62e2a215cc6308563182371c32d0fb109ee1c8827b018103ce0798ede861b124438c4301896239c4180403f8ac22f72000c00116f2326c52a8cbb194e2eb401f8c6a84f7144c06185431fda07dc766827b061a15845ee8de3204a4004169846708d6268a186c3910186144c2a181f71cd20c347ff82d4861b144c13d83911cd209f428989ab0722401c47b8e690dc6030c3b5834706191dae061854303ee393c3b582d484f73b340fb8e4904f61584812827916bd09ee1c890070186150c2898e6904f629844eb45138186160428980c08dbf339439245138a2613dc061857b0afe16040fb8a2d200e0fbc4c28da3011e068c34186df1d9a2e1c310860b00e2010c1988e591de22b0c2098a051be52616061853714ba16041f79007145a144c27b857b0afe1304151852503ee3b345c38ce51cb226140b88a0908fa16ac7e1862f033a3ffc233846b00e20cc4021849117c610dc4878ac31342064c7354a35987a30ec10e8c3093cb0b8409146559b262c9a289c0c30af615fc2c080c1200e0fbc52e86551b46023c1cf8a651a1e28d434c85131ee20dec4f24a65946a030c2c080c10caa368c1cf857f011e297480381f705a6277413c465594ba030c2c090070182195471d839f146a1a64371827a946b030c2c0857f07de28d232ac0c30b02401c32a8a61818607dc0ce876b0dbd195606184c10a2e160406083ef0af607dc16886551be2294a52ec54301870e44061858886ff0dfc6ca4a5b97222d9c2158b8c843b0d541be821d177910ae7e3835508551d660d18e0c80e7143c03983550eb23f1a481ca5b0085210e28e86489073147c0f742a592060a9441c82ad1085296e71080608ad30b8c254856906f60422213c3b90011030e1c881f701822fc406184f9151a3b3421340c383ee0e443e38bf114a6368c6af80a10d7e030c0ce82d494a7030484d8f10840f31c45fa820719011a1e3438852949b037c4de805510a508061008b5c94932fdc64881d1164920f684981ee854b0a94159883c92070ac415b82ab12052906152890883ff0d3c64241f99c7a07e410281ff17d9231e0fb8f1d118d28f66388b71040a2fd23e3c7c717ee2dcc1048c9293472b7421f8ac2918f28bc75889a287370ed41cd8b6c861b01542738f910826037c6548caf196a31f41aa88c72039041e5b7820918dd01ee0b9817b020e042c186807a946f0dec8514a35877637b2519c17b0b1e08ba518c4f90d8a13dc30582490e4a0b32511c0771de9287e76380f88e07115c3814a11833e2af2205c40b02e1148e29184a8941f130416f907f0d92182c27a854f0cc60eec27f4a0989ee1c9412482d08bff1ac42ff49678d661aa44b3488b9fca222a502c47d08fe0fda500c34d018127f646f89f98d3a1a4c31349b389ba17a24c2c2e102e2)) (q (ReplayFast.packedGroup 6 0x8f44814361869e001a16ccd53000d0126608827713f9001e02484e1000e0d441b088430bde019451683ef146a13047668b870ed6342c67284cf0a9e07dc27281a30d92274c83f8a8706621d7430b801905b1139651a806510861384803907b0a4a40dc2a944e186c228d4559905a86c301240328a3506c240dc1b88e2a873f00bc5418fca86c30d44032884300960d8480383ef146a138462d84cf073d13862708a9b1e562afc4a1439f86460e7c0fb906e873f0dc453a43618d3a316c2724049908601941f780af146a2adc65a8c9f16fa32bc013806d00920e7c26f8c0306d23b84654875f13c60d54260875506c21b9c287808918ae07dc3d54049993e2df40138049198212c418287550dce022404381f7027a3b6456182051d5a2a2431489cf0d92266a55bca35156e137c55984fe956f37240329007108641ec81b8a35156e368c2e58d9e956f0d442928553886a2354465855311a52ad651a8370956713041a84a5b84fa296a421ca350a06210c2ed8cfc95630354699484380ca401c1f78a350092372481b884306e232d2421c843137a1a4434c89b8800f32d46018c9f195232bc620800713c52aae3648764954f1b242f18a1a954b0a3c1234aa384f2072254fc6f902352a661478f98952f3b641c5470987fa09da000cbff1936278c3aa8717175a2de42928cbb1f4a1c243ba849b1eea000216ccb4916da0b62269c61309a52a465a482d8861b39141864a8f8d7a25b2539d07b0d051c6638c887093b70b8c4ed49ff93fe25424e7c93b1f7a05c2227c1711356113c6d6444d87de0d441ce8171089a0cf23c1cbf1139e1f1a195ce231b82282a078cc7316e2009c64084b700ca02bc5c388f506162fd41da81ab06561c5463b86e5000604f40788ba3149e0f243c18c82805b00b453945d580623b9c68b85d48f9f1f3c21c437f99022dc46398c7918fe12dc2b9891713b20dfa3e7cd470f9e3b5a545cb87150d1dae251849f09fd19ee33d8cda8e0b1dac1e2870494ff258c04e8702943b0e3c352834108de28747f34a3782e2237c4d8429783ea0b840b8829713550b6616c8e91060e30247a28bf28daf0e3c341410796921c1436b876b1a7e1d443d08efd020e2fca50ec405089626aa37dc8710de61bec43e449796da29fc24b83f185b23a4451b83f0892f2db438286d7092e1daa2ccc59917c5125e821849714392a2634c868f0c452876382876b00561c1436b876b143a35e42dd85950a5231ba43cc87110fa1aec43c4a879dce1c9a3c4cd590f112a16647820b16f901ae5f8806a94df379c5f849a7934e0d4252aced907ad23ce137826b11e5110e4788a5480d734042218b7518a601ac5374a83833a0cc22cccf2d0b32100469244439d222d646048bed1726009c2218f3c949f31cc5d183bf18f5292e5b88c8318e632fc63243f194962d6460483f117f1292e6248b751d4a3292517cc49078a2e4a039ca2f149601cc5274a818942153a532ca65194129fe6028ca1199231b42fac5951ba517c62fa905518fe17c46414a6196fe301474f8a6094f736e41174a7996ea008c5d34a7597fe312464d4a73804e2d622eac6fb0ba927be4f7826494df2dd45d38bf9004611da536c3911892325c64c8c39193601cc6294a65987207145fc4a61994231246024a5d9242295252dcc7d1982073c6014a5598e631245fa4a439a6a402c098405d801e0172102cc0316fa08146474a37981216545f94a35808a01920acc3b502b128762588e71060d134e30384f505510c062698300943709d45e8481d903a21ac15788588e4b1b14392469f856237622d7c02b0d3d00f62d7803c940b129c67049679e0a290a47bc5ad11ed01863588966808701840214137814a04da4f9c38d1a850c4e0d6831288f3064423c449585ca12522a9c55316b526a61588ace934b17b47c444718a2211c24c7cba318e62fd47d28c8292bb2e4c5d081fb16a51e7672081fb19f51dc66388bf516e21dc4639475f96fa327c6618cb519521d7c657476b97f2328c1048b748e0b2e4c5da820916a50f5e6018c49193d0e4e13184a719b50e465fd8bfd17be2ffc0398bec8717327c5d88c031f4a33120eeccc3193e315c0ee8b7c85b332946348bf919ea2e9a131c35108b20cf2022c04507261dac16c876b0a8e401402286cb0716010c02283930d960e2c58a879d013a0d4422b8a18808b1dac2a38fe914aa0e4480383d7008a178c13184f904ca1c140604837906e25724becd1704c1257640b891a8e0f085c38382ce912f1b4c3a5830687af40141c88a5504c6401c02283d704c2099401f889684c70e44131467d84260a3c0fa42638ed6011413186c514aa162c2c484f91bc608ec2ad8a8d0182084c76681f4861731cc7488bf484c70e44131428f84260a1410b4263851e19f452a80450ed6401c06083d70b12098c01f839f1cbe389c72889cc851f295402282e30ed6094c127825104fa37c436681a31b360ae4185828f0afa05c44c789ab14690a3e52a876b008a093c6f8827d0d9a068c6cd82b904a20a3c2c3430b8ed60c2c10949278d8a15ec51b4903859e3b9c6df48fd8b5e3efc68a48f988fe1042421c41720b11f2e47c826912291b7e2ad855d1351111e16081f48737151410b40c381ba048a022d0050ed6011452a8216808b27cc33e80c311460e448038a55140a) (ReplayFast.packedGroup 6 0x269c309858508990c2e64d84bf1976238477e4085866e0e7c1a9806507de28b480382d9146a140c30a876b1d9a0cc40428001067a08747668a3518e6320c5d183c901e20c2c260892120b6254219ec33d08ae0dc21a9c08506a60d7c032907f17110d7e1a98085000231cc5b88c7f004e12c418287550dce01940578da302be0d7c2704353843a0d4a1bfc26f11810d4e03283ef200e28b42998987033a0e24057839f010a000451a8c7318fe2fd41bf8a9d005a0c143aa86e709c20d4c7db8c2d073a071461a8ea917b610bc52788cc873b10fc21e83b5080e1dc433589d686a70d4c4a8839d17ba11da1bfc41706fd14ce10e8065015e02140008a3518e62a7401683050eaa1b9c27083470a4229fc1b844e189c22dc21cfc533073e1ca4032439f873e14ce04284e50a3b08740784519855225d423744e5868e0002270cc4f16be3cf223bcc7317ea31d461a878913c50fee47a898e8263084c2908ae6810b000451a813105be01947668b87145a401c0d18a87130e00c423b83fb09c202141b844e185be401c51681a3130e09e421f843b0d9e17b4187834714fd135618e85d288ef01940988a2d05be068c8038987146a1c4a1fdc06502620b7c8038a2d0346261c1cfca35091e0dc21afcde705723cea18ec70108f90c3e28c899e83ff0a4c0eec1dd17e21a0a098c27704fa178c0328ecd170e28b4803803d063a39940d28a350c2e17bc00083710262010c510839d12a22db4685835f0dea2a5a098c065146a000418e8e6504fa185c76681a504ee178c5c38a2d200e00f41b8861d05c617bc4d6830f20b630b44a184c102e2135423481ff02620a3c43683938f8e2172098cb6d000e04c45488e23051a1f1a1afcb6d000e0d1c33d8a9103ee29ba18ec31d066f0d0c000431d800209f413b82e300ca3b340428b87145a401c51a831d06e2261c0ce833504620cdc1ce90a508dd0cde30986190bc60b8c616899d08fa135469a8ea91e56099424e8f990c7a174a118c335066e028c30c90070bc60b8c1af85c70b7e0aa44ab8231133a0e74754864904ca0d1c4ee8293153207e442e4085834a0e240428c18863b09f413b85e300ca3b345c38a2d200e00f418e8267082e234c4ec88be807b0b8c01e431d84fa09dc2f187a700ca2e1c7668001063a2ad47ff833508dd0c7654d90070bde0fdc1a38393073a0cdc26684971fe60c7433d43938726098c83d84a31ca9021628c851d12f5001e53c802b004e2d4a000ca35000e0004042833180ca140c31083fa810b000416f80651d9a2e1c0578a2d1b46068c5438331003200c41cf8cb716f2326c6568bad17fe12c40368085191611dc48e835088ef2de40368bff0eea11da1cfc00100ca2e1c5438031073e0d42267c46121290e7e0008065170e2a1c01882df200e28b40d189871b463b340038a3506e2369c48e84e113a610c46cf84cf073d1386766800100ca368c6d3891d170e2a1c0188a3511ae23542798a60873f0e443ce8a6c86c306744df42d9970e0e7c032423b935a010a000c21d000e000403280af1cca31e45fa8b7118ee009411d88f519021b841a983551dc231d211dc0070002399451a80651d9a1304685905b09fe010c26f88df14b90006000826706c200c47c781c8800300040329007145a0fbc5c38007146a0d844d680311e9640dc0318ee709420fd44b182d904fa09dc306861f1e1a091c14780311e9612847838417047610dc76b83b10536116c16a87c68477015c217823b0cb221e21b0c00106a10c5632c831480030d3c00042d986e231e2000c2d900021af41b082670cde14e42a4896c86c301948038a2d07de0d845c3839f9b8e0fd44f3436185b2000403280af000e0d8430c867118e62fd45b88c77174631c454e806d01090d865c3806500020b6435e864b07de17bc0038a3506c208ec2328417073e1664270439f921e2764498423b88663dac26784e08003000410ec26f117d00060329007145a0fbc05782d9000e08ec306827700023b345c3803d9f760e7c132400180ca02bc11d8277000e0b6430c90070002258c2188433170e02844668be3007a0eba000c065015e001c16c823b0c32087430f83ef146a000427284e0843b2de464d8cad19762eb418a806d0792126c3ba821d027a275a272cb870b322332000c06505b2001c30c861f146a3dac76684cf0002138681b8370899f3df4795856718b50d8664d8cbb0b762eb2000c00103ee0c5664d8bff19763e945d641fd83fa14cc18a42d984fa2e246398bf516e231dc016806d13c61d5437382d900ca02bc044867514790b665c4827d00ca02bc11dcc7317ea2dc463b802d00da278c3aa86e70112021c0fb8fb11479001e0038065034a28d4281800700ca0694247827d0392019400381a5091e09f44b180a11b3e15d4230842114b5001e0038065047600c4545423b86c2001c4d68043108608ec35e82d9042e133c339862915361c22267c65f15110b6600389ad0086210c11d836100ca401c83d8d5319fa1a0c3e381c90ce61ff413b423d8cba2a2211dc36100ca210c00389ad008608f416c823b04ee072211dc2170062401c2f1826504760a3c78b433f83be0b3a11ec36100ca401c4218007135a41ec018804305b233f43418bf10f8e1bdc16a82cd02a605b40508feb08d6117414284a707560cfa11dc2650476))))) (q (q (q (ReplayFast.packedGroup 6 0x72602980f502f2234c0e48d3480a7014c63e41cf808a1fe2029c0530c5213ac0bc88d30bc2065431386c90d8a1af445f907111aa236429487bd0d020baa029c05301e5072621283d91199014e029804502bd071e69a8d11081a103c273852e82bf37fc3fc405398fa130c44c84ff09be057c0e384dd1816014c0e78f4303923a8460741cf89ba130c17a83e1147e174c22f80668393109420f893d125a14a42e28e8c838f082457a41c1838e10ac0e681cf03822d2a0e3cb0f03a6071c6178be90383130c6a7415f8382130c30786030f8213fc0b884df007a2c4a0a6c4c30406169450141078aea06dc71481b9021617a207ac26b11490126024824681e32e2451e40db894e2a0206cc81711b1030e46888d9117e233c41483990e7d02f6473890e81772e6c5cb4047808e31fa031cb6d1199015e24e8e028097091c38084808093036406140478ae63202021c27d04ee1b1c2f18622807b131c27a865b0a9d00c6109833f042d0006766806500ae2e1c01e8031144a0002018c9e702a6057a000c03d00ae00bc0318b8701ea279c7c78065000228d401881c90ed6010c2e385c50c1e0aa430187c112ce02ec05e804706f2113a021ca350002015c0178f8f170e018c025803d0062279c02381c90ed6010c5df8065017602f41bc869700920cb40fa814903f2110a01ec057170e279c0008065017a00bc031803d05be052c196403d80ae2e1c4f38065005e018c023827d04ee178c0a5803c80af00041a48056810b234c37988be80af00c4032830301b6015c30c808480af0194181803100ae021683f806b843a17da02bc06500020e141c780db060601ac01882670c26185c02b823d119a2954382808480af0dbc02b89d303ba3df414586dd14a9036e181806b006217bc0328001071e0e1407881ff086e036c83f810717c610145c38001146a259c4d5844b076212942508dd509fe0722083c3f9000e23cc6408ba3190631cc184874b0ee61a8c63d8d671495036e035806500020e3c0188303070a07fc21b8f6501e22e1c2f780bd017628d430f827705be0bec148810717c6166420289ab01b6112c0a68a1d057a04ea148c24504821d741438701050a12520ffc0f116da07fc83f88f307f507fe5b680f100020dbc51a805704ce09dc36481ff126624c449690090d6e29da0ffcb6d0bde0a42078c00105c603c421b810d135607fc72e8d4700aa23f476b41ff85c600040788437021a26ac20b85e313a602f405d82670c3e07fc42980551dae036c7de821317e20a6a0ffc2e311fa371476b8359074e179a078c9d300022db40ee81ff06fe03c20ffcb6d13a600041b7805704ce07fa148c5e10c463b840838d6705e90a2e51081ff925a24c435d890e81b7114c06d41dd85c6043469a868711fa26aa035c1dd07ca01ac51a81dd066239940188303076a17bc08380f108d20a2a035c00100ca0c0c0ee8b87006210bc1da85ef017a02ec057810703fe090417086e3052201aa0ffc0310bde0ed41818107000201940ee8433085e274c2f181ff136a03c4145c46b0516085c14782ce85170b543e3827f84de216a0ffc9d305c617bc1da8107082e02ec1b7826704a226ac234846b0e0e1e0c37d41dd876a00c40328001146a2e1c18181dd0ed60a2c30b84c30c1e180c2e282a920fe353c82d87c111be0e3c16c81ff20260a5c5f8844283ff276c4fd8d3b1b5a2a6413f81fe851707741818b87076a00c42f7806500020e140838ee1140a19ec5108244820f001c0838a9083bb0c0c0188065067a00040328337071e0c6c1818b87006202f405d836f1dee184c1a986e3202609dc17d83b508d6116409d81c504fe0a2c0ee435384ce274c52a84350fae234a19bc065060600c419b833da0fe147219bc0310bc20004032838506360c0c05e80bb0c260b64025835900aa1f8c72a84a31dee0f6469a827705f62b9c51b87be863700c4314826706062e1c2f7800100ca0dbc1c78497140a091c1228aa50262274c58e4031806200040328ef9000228d42818065071e0c542ed8cc08617037406c89e5048500c651a8503061600c47c78aa300020c2c5c389ad146a140c03285d5062a33041c789bc86170c0c1da8a350a060c2c18ac8d709e62352185ccc71a010c0e1a68000847b3754181849d094a08f42e942d987b20bd20e2c2df05e20ae41b1413197e20a143e34085945e2992000c3370001009e848886a8003139403281c50e4e02746d180af010a326c0008b79004e2ffc09886e70eaa278a098cb790cb204c479e8de718a908c635e8624838b08740428c9b17fe12fc63c827d04ee178c03290070bde28b45bc802714ae000451a81c51cca187430b830f19762384183874b0eaa1d4436a87170f420c2c6358eef187e08c42608cb91d9a2e1c01e8f79175908c665a905b194e288418d8cb31b2234547f984d91ad107160428065200e31e413e8a2d19360c540e2808517fe17bc52b80010c3232ec16c8bad0792374c748859503ee126c3ba8f2f18d507160428cb717fe019413e82770bde326c0008cb513c61d443d081c5187e093c635830b170e3eec5d683c50462233218ac08518f209dc13e8065200e28b452b800109ca0cf430c82d906290cf632c8bff0bc617bc0578b791936009c4f187550ea238ac37387a1049e022479e8c6b00d2315418585211f7a) (q (ReplayFast.packedGroup 6 0xfee2c9842684871b242eb4145905a23041588452823305145ff4117822e046457f40bb87f602ec0e88b0481bb091412180dd1b85122e1128fea88a336e4116444f81e633c462f440b87b6102a226c6b905de306c3a08161153d0ee60c086a51a450db61118e4a86d33444505836c81530da471480a88717045459640298716008c0148b6087172e640128b5486432c7c5b480b118a90c3645b882f11850c1e1a780598002016214ac34714d908ce1df8c9a844f0b84120420d82f6277a0c5c3b915d1030e71180c2814f41d405380ab064105e6535829f0c820912061c44f00aa12747d1405980b2055c06184670a9a030c02c84c102f2140c36389c51a16353c167827707fa27740b5899882f3030c02c854d02f2185c6d38495093640420bcc0590982030c2a68de51b4e12544c14151981231140e18b34828b32ec64d89451965030e0a882df00b2051430e860b09ea1884061854d0742226468582ff02f21844768816b1d4e19220bcc14500b218842608d4f02f241820a2c50300b1030e02c815105be153426080c3041a0ae416185030c42182c03383a11a1613fc6a7803520c20bfc6f98dad13660bd4300845120a5030e26081f70a06188430b861d0eca0bec1d084ff02d6030c2f48df28187019c1c540618982015c27d40598186018402c838f1af5016606181f700b209d43fc831500b60a5202cc1f70186018483b8da7058a0ae40d386cf0a4a0b7c46c87f911aa229441488b30d562cec1138477005a2a740a283b51d220c1c5838b5917e61d2c02c807d04650516414818b11b223340748144844f3cfc282822713090186061830d0186018416182b9058a0a8c1d2852511b2234c4148a67116501860618061061b0d346bd40618a76152c2a680c304ce01844f586c905f605ac0b688d3089a234c2458425082e110c0bc88cd0aca0c34117448b91a61fe402d848b0d5a38dc452448b92a63f7447f445f88d62b72030c3a500c1113681687f8874b1fe481688d280c3153413387f9089a09e4030841715ba037c4de810d074a265c2748b3a80c30664030848b0f261e5437c86ef00b63b540b08a92889b252c4a6805b09e62cc21d5c3ab0fb9102e23f840a863b363411740c382a2409c0a8854d018614ec2268b3b04fa09dc17186070d8e118471484c70c8e3d540dd817f063a0d1c0268366818714ec2a5854d02a207dc230826708be125c218846708ae030a22fd09508bd1136258820d0546149422644e19d4628aa258c15108ce15345298a4889370ed40338960892f1b1c4fb449588ce294a23bcbf919420744593445f9812312465242a7916622fc153882888b32e7c0a08b6282a328040a840a986ce0d940548e14889b388c226415184ce0542229c8c11d0a238a227ce2300aa1f84814822884a3203c1bc4177a12a3312024c25104a601240bb8122889b232c3fc88bf0ec223521b6ce29036e304c026836c889715543cf406180c21ab435b8968863b0e0418e4443911223543fc88a5086b0644321415191a623543fc88bf06ee1f5a0a5c1510296048a207c275087d102e0ea8449081610d214ac40f162101260918295009110d623f8dca8857016c404441f80b62042186c1ad1a222854209869106190c2e1858244881f31245a0436386c614b2189c1b9062618f40d68a15037206dc4f083130022004c39c42b785560adc484440791a635c445f43fb973a33bc5ea83bd17950fe60088fc2816b066405a42a986d638e415443ef96e6322c0588b2487c301d431f43c19fd6260206ac0d509010e9e43a87188747378c2c5439f8dbe0e8a1cec3b5075e0f021ccc65f0a290dae4af880a85270a4c19e40f586d603d42f186c5143608742fd43898d8a1c9424040f581ea17ea1bfcb07163e07ec579435396060f245a7430986a60c221bccb2d17fe074465b436b971217ea1b1cd4b06090d4e6a5852a865b17042e484a88187030c466431b92b2334203fc9b3095201fc47c427f88fe0eaa11ec4c51bc90696510823c8277131477f404f809e00da029c013027500f6079832d00a60bf401e838f063500f6029850305fa00f40d2827e865b014c02282fd063700f413fc8db04fe2c8a078cb37022a2eea01ec05301e20d4c01e86290cde1184196403d86a6014c078831b0b0200f218dcd0b098213fc26d906f1dd2196c4638202807b014c07883531a160bf4832898b02de0d8c18d803c86c726340fc435f8692123a1a9c05305fa087447a4291915a0a4462e40f181e2014c17e8465067f119c16a433d8a3e192219bc31310dd0cc60228502865b18a47aa877b0f32036a01ec4c10a2e3ebc67286bd0c4e00f41dd89748637145c36284f909ee1ea40e0862685971f1c09882ca838314c40e041ff83fe31f2181c36b0152392a175cbff165a073463c42d9877612a2154c8150106213214dc4df0ef10a5e1fb84591b2104ee008813b046d0a4608c811715f50a2e2628d4e821304243da420996662c1c1048af284d7130c27e423d8a5e104a0ffcb2f039a300a0eece4b002617e20e4cd110a5e41ea0e0c60f0c06092423e8df880a721740298b8900a6176c63e414d8b4219746fc405380a6087436480f50b96178c31385b30392014c10e82df038203d4469814d032a18bc32e8bc511b222cc1568e188393014c10e86c903922a844fc83fd01e9) (ReplayFast.packedGroup 6 0x31e03e86d2812f137c08440398076225a00ec4b50b2a00742748d3f20861944326874b00721d32037c02b079213a201cc5af0312031c72681271bf6165406583c90056045404b82830a1a1c3401c848709a233a201cc03900de1b4a04bc5d905b60404065802b0e6a1cdc399872d0f9a059c34684ef1fa2025c26885710a12086c2ac44558416142c03687a30f5e1152243c4870fa63f4227ecb25022a323a24cc541093213f2324d0630c83188402744e989d2289a2e0c05b0fd916e602785028a8312d42dc8df70e39148e41480e9119912de12a89e084771ac45f540b181622bec11d84b6816302c426284b6816302c425bcbb3096e2e4a28bc0a9101d02c60588d4f1b0d02c60228b5306922eb405887f8896f07440008afa8303262469a824480eb060403a447d80663d2212bc19304ad02b63508516809b013405644278a821702170c199084d0b2e0fb82ca83bb07743da41c58586071209ac2e10269070626181c0867312a419c852288a719b410b43738cc604bc2928e52839f234c465837106e6073a223c9430216178417a8ff51aea3424323849688830f840f841ef83de07cc51983e087730ee442e440791a6377445f43f987ce03da199c4dd06650fbe59880b1196d0ee63fc808310510d9e10b844704250cce25b804e86430fdc6f94319895a0bfc01e42e5886241ea04cc7570daa00ec1aa809906310b8e0bd826113a10b1e3628626856700044bf42ad9de60992112d0310986168c6f1420d844a084a0fac1f51192290443541f58c963d4c15682b3116107666f9840680eb01d42dd41af86ca114c1b340d381a607d2024c37b00910686364827515bd0236081818905be03a472140739a921c54372870f0eae0094285806d0666356c04684411f89013e2a3804500ca068472c84df0a6e428c027803d00e605f434c857f0af606bc6b4906103b2118479a85372146037a0eccfd7084106be72c84df008a14dc2c085430af61924475845d03b106862c0803d00e614dc0be85430af601143b686410342043c0b7827501b228c41f787f8834301cc29b817d0c8215ec2bf847d08fe0d3c2c0804f0a86011441c81d9034211ac0d787dd068e054c50681f910be29d20ecc2b705a607e416341af920a21dc408889503b20c820bec57f098206141dd87a90a0105be84483f9053501ce2a3858102de13dc039817d068e0ee20bece55009d01ce78e834700e505be2c0857f02de34bc52f8a1502fa0b8c1728ded136606bc34a404f809e137472c404f89ba13042808547007a013c4bf84a70af6182c2c0857f098211fc03f820d1fe9013e2bd84dd0b020d1c02746878b3e137c62f4215869a0852340c5031bca03d2263c4c720d63fec4ce85cc8cf7178c11844b78c4237b21b1c4b706c519de68a8ed7113519c611b90888cdb0d340f646638c660abc4db465f898618541f282d90495196e2c985951999190e0368bd30f5e3a0231fc8d704e223022b3c56713e10b66333865d08fa0b621d5cfd7075518be03280f48c2318dc83445d5804a007c57945bb9d8a114c0b8459f800203ca185c6cd1c010126024830a8a9f2fcc5688c3285bf04a471742c787de1fc20b1c16102b6058c088425784de0bba120c001165d07b600080c083cf00046bd40ed9b4e412a025c02f1aca002c0d182df1de639ec4c380ed009607b4364827505f6019c27381e71676188430590610b762fc46ba86110dae03020f3c1a303da1b2417d802f04ea139c02582df1aca00341098ae703ce182c59d41ed80960b7c0178e7b03463bcc4c380bf1aca003402281ed042e084c573854f04f20bcc2cf8257167507b6022850303da068c01780bf1aca003400580451fd63dbc2cf8b3a83db03b4025806708c200bc5f880670a260f9c606404b84820114019805905be00bc73d81a31aca09e40f6802f1aca0b7c73d81a31de6261c00780451b421b0c15e866300960cdc4f74241808a00cc02c802f03461b2413a82fb09ce283c59d40ed85be00bc73d81a31aca00cc02282c7048203b40f6d06f08e221bc59d40ed808a00cc12080ed005e068c16f85d50d92343c0f687be8bab03041c78add087e1752120c0590b9504c65f881311d820902309c7b910a911c623889ca8c0327e470445fba09a2b820f3c51b03ce28da2fcc0650079094e0b882530a0917a66368b2103a22fca2f3c383149917965ac8af303a22dfa28bc237127507b677980bf014207b212bc2570a2d175e46988d91f52233a0cac195032623122eaced910b9172e16182168b93147c0f841bf82e2095c0df45c1899201622ddc9ed140e05c22d2c34907ed16662468b6c880b1014336429386f60a4c0b845858ed221ca2bac7a51e25159e349869b0ced159626689f68aa718a44c985d2864f214c77283268a9f027450445338c7a2492298c5e51a8d1476480851c8a5b24a43e0452b893a313228ec8671bba216a28bcbe102e113f625a8f4c883b0e1418f42b7903a0adc42882ad107506be20e81ae89f7016410944e989761b62273c2df1cf635944f044e588d20b5223cc05b08f112c67c08c04867f19d4247833e893723043eb88e2844f089c3ae41f5829203ba096ce2513a208aa039ca1500e6295a071c54700b101de09680e2802b07d403b8075002902b611080ac89170af44ad44538a36122a213c6b7155d))) (q (ReplayFast.packedGroup 6 0x21a200bcaad0d920bec0b48da7000204e431081b920c2005c14c8179053e370c73e8d6713122f144e58324802f000455681390372260c30586c90a7a005c18c8725121607c4322863d085a272c3e38018802f04e40ac80010372260c36482fb02d214f434d851b053a005c812842d0032342c0984019903e184c22c4017955a04e431086c905f605ac0b4869b053a359c4a181b90c2e182c6d380a5026e2fbc6b3800120c205442f786550316005c1228ab11be5005e2c8823f002e00646bc415983722ab431084eb0d920bec0d18169030e369c008801303e2154434d90250ac20a7475e8245101e12840ac87c710d22c6443341f180021b2418c890b0b9106e6556860b0d920bec0b4800121120044009817919fe0c6439285f3072504e636482fb02d20e1c09c81b9036e128c008801303e205e209cc3870d920bec0d181690a7a369c000813706b20a5c0de801302f233fc0f5832f044e12a409c82510a320d241a684cc852f0d641c386c905f6068c6d3800109c60a5c128d06304a10a5e364834d13420a5a1acc359070d0e161b482bd070a388c099c1b90a8a04cc1be43858a42288c146866a86b327fc1a08368859706e41c340a5814a34da14bcda705f6068c1ca428f811e0bf41ca424f9712099c3628deb043908e6022862e8453040c1ff42078cba199c0b8417f8c6e12b20acc387009e16e43e082fe821304246e78b3d078a2d1a0a2c0e91051042657e8b03076e2c02065c0011661028631080f48113157c0e74087808a140c043869301421884047821c810f0d341c786930142188404780cb06920dbc000810916e22c8c00d834118e62dc46418417015e31dc0438fb91bea081c638813d0ca6190a043cb7100da320c5d18455079234fc63887550dce022404381f7027a13940a24109869a02843108c808143011400080cb13f21dac44c84d91c663bcc1a4869d070a15b46b2827702120284132822309f61efa050c0a113f2093c1148159110a264411c8aa50725056614b81591199042600084d9008a1dac1c2856d1aca09dc1c780a11c0a22647198ef306921a747598359021209943c582cb051e2172084c22317e212dc1eb40cb82fe032c1f98f950ef5032e1c7817f0002011452c80cb095e11ac02280cb0d3a40c452c8001071e1a4c0bf84af1dd6158c288808f021213f475f82d489fb13f45d244af8d26023c3bd846d0ac6146c28884a70d3a19cc22d8e7b042a39f4100905d1fae1a0c28e417f80020114349903109860e3c26c869d0952168c0bf83411c0a39ec25785188967019c0ce84b282ff011405180a102fd175642e88d90a52235217ac2f50b463f5a2b4ce7f0526287a0eec1b903ba15a2295c5d5158112de1098bf10fb10f9641e81f2864b0804341431d89ee13e436283fd07be178c124851f0526428c23f8d35064a3aa418e435b871a2b7219dc153042d037620a835b01b909ce1f286150a560eb2119ccb3175a39d41198d6082b712dc2e7411186ee0664359805b085209cc3978ecb1bc21a2c0b0815b0221045619d8114803b0cec00e41678676059a037cc73190601bc5d146958f1a25f2346c61107f90aa668a8be2831b105c539851282bb10f42fc40b5831a0aa43c3891b101629c405a879102ba3a6a239c94f102a213448a887d0d5e1a7c0ae89a886770cec23988d28d0b09bc48d45ff85fe426a11dc4f304761a142ff4005800a35d2338c4eb070d19ae11b8584896712cc01780be8c1f42545db44b78d7e183a1f0c3e11d890ace15984b683df0acc0f7466385663f621f0c2b307c10b6615982d8898f0acc2634471856611c232fc2b30cbd05f6159817c8ca30acc518464d856619c2129c2b304a501261598048837f0acc0df440585661012149c2b305250056159801488170acc205414b8566052a1c4c2b30711035615980d480ff0acc03f439985660e6213fc2b304fd183e159876687830acc1e0433785660cda029c2b300a5070615981c08bd70acc4fa430f85660c3a2ecc2b3124d16ee15989a28b5f0acc33544d38566134a2d4c2b30bd5161615989b88ae30acc4ce4559856625ea2a2c2b313c108de159823680e30acc03840058566001228ac2b30a291416159850489670acc25944ad856612b2248c2b309211206159848088ff0acc23f447b856611ea1fac2b307e90eee15983ba86f70acc1bd42ff85660bfa124c2b30491080e1598202830b0acc0c2417f856605fa0b8c2b302e1048e15981228a83204443b8083108d142615986bf0c760eea27ac00118bd13be15982230b5113563b6824a848f214c13c40dd82f6410202ec0dd1bd100fe159805d048e120401f8898854b0a9426a44e9866a282a26ac81f0eb2161208bc11716890c66159831883071a640c144d1872a12d62308ff8893319246f240a585661b342b080f9121602942dd43638a160d8a217c42f0a61121e15985610c6e268c25686890bf1112e15984d488830f3c805438780022cea181c65309310186159866f07ca013c1a384c3069a11840f680610c2e183c30185bf09ea12a450b84dd09be0d944078065161901860278060835f25446f381ae85b7157c4a88302850713e437e421b85661102107c5450acd049e2af86cb0e560e1c68989c7068e1db4375411585ba112a084c837074e0a8c10781df03ca39e2065c6172061) (q (ReplayFast.packedGroup 6 0x158406880c7037a04347dd80790132078c2a389f3019e039c54682db04c61f3a073c4df0b060e0c141843c819f0d441f38f288133137c0288e4b0b1e05ec71281bd04ba17dc0c28581127d01e6034807918ee2c8c5fa8c730bee31d400f84bf060a16043a5809905d5032e2c7805101a2031c6a784c10bed031e7dd8e4b098a0fac019803d004a33b423e8600818b13a41ca40bf898613bc2df8450815705240a78122814f36b41dd40a3895a0eec28040238046039c063407f8ae6235203acaf103a22d5a026c6ed06c900fe3108018804b009400081fe804b000407a804d0032009434886cb09be00fc68880a7007a077c474404d8032009434886cb000203d426f80c3007f069406f4025800200940278d5f0032158401f8d370536351c1c6807e807f011401f80ab009a03d201fc04f1abe006407c84df007e00943e4838d00ea31f452681bd08be3aca03ac019171100fe01f8075000200f40fb80191712263a03fc0df03fd01d6000801909861a0201fc04f0692357a012c561004a089c00990890471009600080f5007a013c00c85611bca08f412c825b098605c401281df13aa0842012c8e909022ac421081fe8033158402286c50146013c27b84f9018a00643f380bf0bc60ff4392851f1c4a34dc171803f042600f200cc0c5076a028c0278a8d09f213dc36285ef0ac228cc305861705fe1c940128275000201d409685050032147c0fb90a300fe032c23f80a71d6642242a7906102a214ac5ef8c01019e2fea012c0a309ee13e42b082ff07be182c39286170b7603141da804f0d8a17bc085865103ea1f1c5b98c9517ee043c0128ac103ae319c69b837b1489043e3e38b73192a2fdc628802515820a4c633410b8146158430587250b76013c4e6846b0189032e05185610c2e03140278a8d0d8a428c23f85a4818b158405180c505fe13dc065812d0a3e182c39283e50b7613e41ef810b210e2aac237405380a606f2085c0c504ee032e2b080a3008a031430587250b76013c13a8001019619440fa87c701a7236c59240cb818a028c27b84f90ac20bfc1ef860b0e4a185c2dd8a33009e2a3436280d303c20c742b4808f044209fc065814b00cd032e1a480ca81a7028c027821281971f7446640c5814613e402786c50ac202fc2f1868d07fa0b1c2d085d2817f028c27c84f70ac2011409681c11542270c0f185f88147158483186c502b1023e51081c880eb15f4362819f00be37ac29e8d7f00320312024c411081a042c6ba402d94c60d543b1875a80331b1427c84f7063204b40c1851f07c9005e000808f167613d4310801906be005c04784f500022cec31086c90032182c05f80cb1132012403a90610c2e05442f78655078634640168bf11ace34341fb88768033005c000808f167613d430580bf01961b2402480750c420bc4069822b00022cec830801902f6028c04f8d7517e20632069c0011676226426c8bef01a60d74043839481a7000459d862120c2185c0a8865507862d242f780d30a9e16542fa8b0717be2fb46038d2b0a1a1d2c3a9870b09ae06c45fd89650855034e6b38d0d03020c82024c049017f00040478b3b002e13d4310860b014a426405f80c58c42013c000831913da1efa05fc57d01123602024c08f00022cec27a862120c2185c0a880c5026219541e18049017e0dbc04383951d7a110a05fc38f119a3b3c75e80d28093023c0008b3b002e13d431090610c2e054409886550786031430582f10d9217bc024822f063227b409980bf071e00b6000802d17e2236c08741338b5e11c205fc017011e08bc0008b3b063227b427a800105e202fc00cc001167613ac00c4131818a00040478b3b002e13d431082f109d62fbc1a5822f063202fc4f6835f0031043e5908ac1160d034e1c0852c80332fc400c40c5811e000459d801709ea18840008d81091e0bc406283a4819711c426087c10b5d023e08780d30d92005c04782f10266344400085ef026215bc0228561026e30342c68e0106961fe4469847700b610945948301019504de326813705fd04c63648017011e0bc4098813908da2944332845b02e904e608786c9002e023c1788169026600040c38d83101e0de42388138830f1b241788169026600046b2839482f32fc41f8410f81a61b2400b808f05e204cc843848f069a0e3c087417580a616120b4c1331a220e14195410f88ca04e2069c6c9002e023c1788133026200042f786210c3217a43168595021e04dc2c285590016088c0698169086621745f8895d1f66410c23b4169821e005c364808f05e204cc09b85590ad6000431084e702d104ce099846d062504de0ba81730d360f84116410f802e023c17880010c4234442a284e7021e0cac09b816980021b240e78379072a05661a68e00826f005c04782f10a8a043c11b81bd00021b2433584e7210e04dc236906f027300043fc85d51c0d04de33282d2821f005c04782f1057600042738621021d023e688801700021b246be80f3007a05a40b690890f6a004c0478137050a09147128898811f000407982fd0d9237ac04782d30656121c407828f05d504de3da81370d360a3414d4137854212b2098c8f7050e19aa00bc6c9002e0bec0d1853d0002043e1dc85e4802f005c55686c905f6068c6d386210726013c685816f021e0e9422140198fde215c43388550e42) (ReplayFast.packedGroup 6 0x36f209cc2df0cfe04e20a7c65d08dd052e1f18b8881f3052c42e836f0962013c80f857f000203e44e3814f15e62d640e18b62829f053c5f68c3103862c7a0a7c36f03f60d1c1c8414b86de0114324857b16fe019425883ef0fe1022e105808a8293019c3a78ba50fee1fbc15887e8827f055c2c0834900021f1c0868b0718922c9a086c04511b5042e137810c815b02b40854139883608a2088c4f3022104de2178a20826705cc15941318d72095a072c17b01c904b61da83aa821b064c226410b83fa0cda082c4c305b1023620d808c81cb05ac202406b86d23af2025ca7d056a3a4c669403381520e1a006c105042e3ee4006402f872a0432006c06b020a085c02581f70066003c006802f2136140c13c876d154a09f41798ae71abe421c2f383d6805f01ac08282170426012c0198131005e003c006800b099a2cec13e827912760ae417982550c0a05c473f82210215012e035803301c604c40198217042604cc09b80e503c6012c2b286c902a600c2025c13701ca0064099806b00160cec01882750096019c8448ebd09a21184086c80f00390396035800b01ca187410b8213001a26c41dd81bb02322b9c30584eb0676003c08682a3026200bc03383db0b62428c13b82ad0fd6118409640e5867601ac00580e504ea06dc1c340e5826e04c403581331d7e00cc266849700ce03941ed8d3504ed039613380e50bad04de7dc8216826711b46fa806b0262085c109800b001a00cc09981e30d7a159409b860b001a16a42b5845b143104de01981310d7a084c005800d00d6085c09981e30aca006409b856b041a1194234835109660e5209bc60b0b5104ce10b82c10d7a084c1b389b1206a04640df83868263041449c8216820b0414035412d874a22fc46a85fb111101ae0918213005e003c00580f318be392c1b6908900d60bf406a85030eda0094552896e80d7048c019806a80f301e407a4123805e167c34385471c65046628d851f05fd045e2858d4c821f00fc5e0410d954a129c33e410b836a0f7c0e241058066038a070c4c10d01035636489eb14060ff414480d481af166c38e40cd893a12942ef8552813324dc48788470e3624ba015c197005501ce06f843d18f900ee011907e8073118c7fb402b8d5e0bb432b4029869e038a011c0230002409c46940238046120c4b5877708a60ae416181cf11b220a41b988b28047008c42e4027804e2182011c001004619b40fb81a30f8e3bcc73d8d6505e60f8450383c1066e17fc1c3402383ee00840228503062a12c2010c275002d007e5fb8c9103a23eec592401d803e2eb400e8cb500020e2a00fc10b003a32d40108cb3003e0ed41db8022803f0334859801f1916054c0108cb3005232ec2c98001165a2ffc00e8cb5193604647488d6b1b02192c0fb81c705aa123c7c5401f97fe00a465d84bd004232cc2c98001165a007400f85b70fb632e42f785b8803f2ffc25e801f003a32d43e187c50ea61c5c69581ab19360d3c73a402980020fcc30b85750b9e056c2368d810ac2340c70a402180420f6c00e802911c22332014c3db0275008e09d8c9a80430f6c51f876f195a2afc65c8bff08ae2de432c8072803b0004596802b003a0ed40858039194e00ec06b80e1197600841f58bad069e2de4014834317fe32e432c8f79195a221c387871500da008c7924021805600741da810b01ae038465d8001165a326c01083c9175a02643b685032136376c6a2856f089232b40be8cb90cb20d8a070c615075a13544bc85090a05035e01580e1003a0ed40858039001e035c1d48bad0132426c78a8c9b079232ec112865e81c300741da843b01330004085862105d500e626e84010b3a0c7c00983af094216ac3b686ed0959007608580cd003a2eb401583d50ba2188465d806708da425200ec001165a044c63c810b0c4200ac01c8c9b1b02026465d80f900022ffc6c08e9100562cb465c8e75003a0384635409989be0f4c2d1824b04d6130c0d98535074500e61e880c1083d00ae0008379013200ac65d83ed07d200e45d6402b80022cb45ff81cd18f200ac1bc8d810c4208f2015c5b3013200041f38bad00560de204cc105175a2ffc04c8001165a073463c83791b02188411e802a820b0414085c00106f1041604c8cb319760fac64d83bd119903e62608f18819b000417540998002360404c837880d3119421f4039800200ac30a84c3021500ae64d8cb3077e03340008b2d082e13ac01580e5197612ec2c980f917fe041424f84c1021a329c6b08d6b046600e40fb905f038604fc645806903e60a14635410d99762ffc2c98c9b077e0004596841709d6070c6c08d8b1ad604fc635410580022cb4082810b9bca360207cc0f91659041631080f9822631e2078cb45022e03c2073c3870a2e0de2068c5490a72198433480d113b60d341a3846908ca116c2a6866d0cde342c547815d0a62372472e40d18cea42a4478806e819f019c2918ba280df19bc334806f0a7215244b6846908ca10fc56e8c7c8197019c4138ba280df192c33786690cc20eec260834f1f2e14e4254859100dd031e2e79091176d01e60128e4a80a3000402880450b1e057a028c0510b1e01e4000829080a3137c2c7807900a20eb40de850305162264086810504b217bc1ce8a4a8133137c1d6407989be0144725858f01960094204817b1c4a)))) (q (q (ReplayFast.packedGroup 6 0xd843c088f10109006e1b7838f004600ec52988d31c7222fa004c04119962e045998cbd1956196c661806d00360022020c04116ee2bcc5be8b7516de2dec2838e1f155101060368947194a327c64e8b27192e006c1fd403b80760104011827c80830d0405d803b0c0e16f42e1820712ae02ec23685c500ce0dbc1c780230076099c0208607040e18642de864b024607dc1a683490002116c82e82f51be62c0c5e48bd9022e2f3a020c8d30fae209a01dc123059200ec5c4846900460e3c1b788d301962b74379403b80460e3c09182c9108202ec1b780450b8a03e434e8551024e0104065874309d600ea093c0bb01f2048c011834d0002011433990a51de608445f0814a80771af4315841700761bcc46940f982460b2405d85c500460e3c1b780f90bc623c409388d281f3048c16480bb0b8a1af41c781710c76053a078c41300023bca05dc4690176114c09140bb8176008c07881231146099c0008ef30c7e0b04236806706920e3c07c85ed08722db207cc2a904c103c633280bb04ce008c07c89c911e102ee23480231faa11b41b780bb054604cc13e8141008a245c35b882704ee178c2d480f1082e3eb441f414186de1d1a099c747019502ee2368fd500460dbc23480bb024f1f5c06540bb82460d34234846d1faa008c1b7827d024e1f5c0118067104e02ea093c2c10a65048e7ea836f0246049c13387d6824f049c011821c824f3f54091800106de1bcc20b803c8247008c45f403b8462171423680ca804700ec011859e807700ec1984105803e167a001c4e1000503e60438d8e81e3021c54d4031977200c2075c5e105e9039e2308f1481c713fc00c850081b70f24181405980b2097a068c2a3080d02ee1538ba4816700347844039803e085c01c40a9955a09d400b8aad003e085a052cdf318f9026602b827301ea009404b40578c2e426c261850109b2041402b4033832200ca03dc62700eb178c3da4051849e0142039cb8900e501660288260809f16042be86bf0d1a05fc00c85bb00021ed407a4043803e0342020c06711ca2e8a019c093016500b60a2860e80530e9400e401f8066119400f8029098e007c019802d0d8e00a423880430c1a17ac264804120de013c33680db08ce019446680670175010e0218032809f00cc21984d300872714021402d803e0c1c016801f0b9900b6016801f0cda019428190950c5900b62308032803f00cc2a3854308ce007c0168001009e00e41d38b0a809f151c019802d08ce29a2016c01f069e00cc2a38537210e00b41c3817d13da0162016c04f0065007e019801f210e069c29b85470266086c1c6800102b60d1c6e4801d0bca00b442e404f834e3a1a00fc033071a151c0ad845708c2119c2a1866d0a4a00041d387eb009e01ec04c8075132a007a04cc8711106399c43d407b907e2144733884a80eb1fac03a808306d6206c733881280eb03a403a8b50809f150404c404d869a0072019c34d00660072016c37f0962039c5fe8bfb005a2fb2019c1cf06de00cc026855f101a39a413e404d80660dbc078403381520dbc33684c1009e203c0ab804d068a00ca027c5370666013c0ad864102fa00e40b4843d087e09f405289ed00b20d1403d8c168153109c1b7866d01c6151c1a2880f015201341c3403386de03ac01980f181e2203c1c38347015103c61b781ec80670dbc075800108ce038c0198465074e0cfc52440eb81c60dbc23880590742119433681af101d016668580eb0ed6140c02c89cb0cc20bfa075c5470b02007427580f881cf0dfc0fd834d038630c40e88c590982056c6a740c78c96031a070c3751ae503660d68670816b0e9c2398b1d016a1f5c41f404d87420132019c34d0065018656e8176806700cc4e2804f01b100ce1a689c50066007401183a480670d3c1a680010182039c2478347007a151c29d854b00661b2409180eb00c205341dd8e32806703840788033101d048e364815881cf0d340f3834d024e039c2a380e308d60fcc29d854b0282048c75a414181d6140c0a040eb8d9203aa0a0c0c1091e18a400e85f11031039e093846b08d20d3424783470282008c75b817502e6039a0bac04f08e105ce24780d98d9a03620a0c34d03da17e2093c34d091e019c0a9853d0d922b7410283d681b31634044c0890039012606c88f118e100560248014821b0b14107404b8252012a045c94f085209c44ec403f873600e6022803f009e1f1c04580390d7e1f2442f801d0afa16ec289810d048100e60458039007e013c3e38045024e034e00080d2824f0adc0278045024e15f409f88db0a26090209fc60b0e49049e022801d10be1cac36683a6811700fc02787c7007201146d3800108ca236c1d38b24807f000401f87c7008a236c5998621213604fc01c808b07d60fe482581270e05022e5928afb01162bca01fc13f0c4200fc0ad8169030a050413d82471f19050631089c1027e056c0008039008a07e440f88db164a2bcc0a08afb07d60a5201cc0390c4205ca01cc46d008a013c3e380010072185c46d8b33164a2cd432988828073000402787c7008a236c59780390a2505ce744827c807f00fc0278392807f04fc01f85610d9a12ac0ad890a807f00fc13e40ab81563aca0b4c4db1bd9057675d8eca82b713042bd849881b7036c716415999ca18aa0a8c631011904761bb811d02c2) (q (ReplayFast.packedGroup 6 0x148394029800a00a2065c005213d02d600280b4819300140a440c5800a034a017c005005d030e00280c4818300143f540bb800a170205bc005074902ce0028806815f00143a740ad800a3b8a053c0050351029600287f4814700143fc409f800a1ffa04ec0051005025e0028810811700144054085800a206a040c0050fe101f600287f280eb00143fd4069800a2012032c0050fd1017e0028800808b0874067403f80ea025a00bce131d1d001e00b80070d7e19cc17b40178062411c0038057002e00c418589f117e21f1c15e9014802f00c40038057002e11b44f8855d0ab60cb47fb80671b0a01a45d84017800e015c01886190995001e018803f0ace001c2348994800f00fc01a8349006200fc022810d09160c2c4f890150d7e3bb401a864b000e0d0400b862316da017c234835a80bf00c42b78c9f198632bc62b850f0611005e2468469087e103c00b4045807e0bf401889e90ace28d42348995087e0a4201fc03f058a0004018804510ba427c104403f807e42a2027c1cf003900ce1b78003803a0e34040803304ce1b346f5805f10ba013c02f80030066099c2fc8417003a019442687ed0b821ab472d83831089019600187f900060194041805b15e5013e0198267003a01f45c488d90bc6013c1cf407d916600cc02f801d0006099c2fc80651712217446c8829213e0ee4027867b05562bdc36f839880bf00cc133856f03ee020402f86c10d120ae445988d900061fe441481db11a500ce019808b010a017c001880b0322245402d846d12361ab403e809f016d01f6001880b0322016c04e891902c2024c730807d112502160458033003a000c042880b122a064402d846d12361ab41c1890d1ae6027e37787950911021604f808b010a284405189bb033e00c45108e890576269418585610186426c0f740a38062037c21e8ed8810b021443e409f8116067c13a8abc811702040458275000601940af408b91a6022c42780030fda06642e0809c8117235c045818f0006427c04ecf010f2a1bbc0ae408b80061fe2042c0030fe2144c44088db0d663b2c0b18de0810322fc019c033013a234a03ec417003100ce173821d0fad006e40d8033003a006c3628031008a01f43e4873c80fb065c173868505de1d1437887410df2016c233846110a224dc0748121023602145e384170202250404188ff1106115c4f98a4280670dbc1c1892b012a306a00dc01b08ae022a00dc9490116119c4288129071a1b2c0cb8b8905de1d1437882d7006226a46af889d0126059c1738b89006201142b7806500b600cc040807d00361eb4249827d167102761c6801c8117022c4aa408780ce148c5d2408588363842002c001000901de1a18cb080e318e432282d080db2e244788db707f9018608c90a280b300c46af40498062162a020c067005b173c016403b80623f8201ac589006300c42a381050a7e15ec2bf80a300021a642bd85370a7e007c07a86810bb21c940b7805914060872018c547008a007c2fc4023957a0b3a00dc0fd01fe1b6a006c01f021d00260048b4315fa0f1c59f400996d60d4a001c0030039001606080038006006c01885e109b610741a681230006006c018860b0c12180c2f085e30bba00140fb8349071e00040578035001a3434011831b014a11ac1a080ef0192002463b4023800600c42f1802311e100d6001801b0062182c30486030bc2178c002802306920e3c1fb88f1014900c6198801b8006008c01a80310036167a01ac00500061a7434c869102460d241c780011c0a3bcc229809d013e0afc0a9803500ee141412985e30bda01ca018c34d06921334001803b0246008c0188ebf19c900c6011834d06921334000804504fa113a002c03b0246008c1a680010062000c01180010082001413e8b890092100c083887e809300141c7802304fa01ca002c0050082008c00185e304ee18a42f083cf1e51010600186990d22000419885e30c160df462f401b8c0e09f2002c03b0006169c1ec85cf1bf2181c2cf4003800239ec779801b07ea198c5dc819d0076008c1c7804508d6117400186930d36021c38089291426174c00280ad04ee09f4132862320162a52002c9af0c560182001c01b071e000473d80230006105c03680d102a9000e001801b08ba048c01d8045000a05c40368361014e36ac27f40058036000473d8ef30006048c1c78e05013a0fd401d8023008a1b4430e8005001a1e340a986951a0e0122002c38f0046000c00d819d000239ec7798663000a03c4235836f02aa0a8c0ec400380360e3c22e846b024600ec011834d008a010404286d10676000c805801b033a00042358e7b1de60fd4331802301660154038832704ee0332059c0011cf6006c1c78155054611ac011836f01e20762001c01b071e00042358ef3024604f40fb8349015e10446f98cc116fa327c0018b2e810b010400d8123069a05c4824801b071e000422e846b1cf63bcc3318bb9007601146d5844b15120182020c01b000211742358e7b1de60fd43318123177200ec01180451e423ca4020817100da0d846d58dad08960c8c31282770cee06ec132406d8036048c1a6833a8083006c000846b1e52048c702809d1cf63bcc1fa8bb9069a1a3c020800d0f1a054c059902f09460372020c01b071e00042358f210c3e3ca420b8e7b1de6198c091802306de) (ReplayFast.packedGroup 6 0x1752009c003016d004600180ac801f000c03f400d800601fc602400b897201da003c003005d001606580011665000e002800301350016000800704f22e240434003800e000c11e8001000a00c406585db04122c9c5838b2f14763a42001c239000e09e400586cd020a00140e780028017001c13c800504fa39740394007801600340038275003100363628005020a013c00580a9001a0ae43628007020a13e427b862101c60bc43058275006215f41098061023211fc00a400d80160084003ca3501ea00140058a3500220034003803d0c1200fc7258013071215f40444007807a182405480070d8a158439287d0801b002c00880a9001e1b142f7800503ee2af415c816b02da08e400d856100ea03fc0068069015614141a483b507e1006e55e816d01520ae401887b51c9640f40344011946a03ca007ca3501ea1b14082805480171b140058101001600d41b78083070d002e005800f000a15f4027400f801e0044000801b01e9004613b80330125003e000862101ea1b1400783490091003e27b817f09f212b41ef800f00220014011846f00a22a52011c4f709f212b41ef86090c4205fc392802312e200fc362805906de001423580a70006014a011c4f709f212b41ef86090e4a18840bf80110d8a0014018830f0a3e0d4414d8137004a11ac053802300e20a9410080c48047008c10a4025800a10da007c00109f213dc362847f2146003c31084ad01ea0f7c28f83cf08820a6c0728556801f003c362847f2146004400084f909ee0014018802501ea099c305813f00ae0bfc2dd8061061e0f7c1a8836f03aa04b424d846b016a0b3c10a40258d8a11fc27c84f7011e006c17f83df0766004c07181ba8037000436280250079003e007801a804b0094069807a801f1b1423f90a309f213dc25683d10a3e3c54007806c8037006c00084f902ca0a4200dc6c508fe00c409f85bb00c200b2008c4f909ee002c36280311aea00dc00985e1049205c439283df002211fc20083b1067a0ed468a801b07ba189c016c03904260b3200dc72509ee13e4362817107be092423f833d000217bc0188099081605e2008c055006e000427b80a11109002e3628104800b1b2c082803b09d6002c008846708ca006c0028461171200b448c884f023e24d2016cb890d5200b4487808b107e16d402d8124805b2e2406085fd0b6a2332002c95512361ad4002401b8076002c233838d08ca00c42478461003600b4808400b801600ec31084610089002e84c84610022119c232803b001601e422b909908ce1194046808b1236244441f891300b60542046c4570002119c232803104de31f402b808d017621444248b4d169e1abc3298e30811b047c06780051282252433c808c80230e343658011009101e648780bd04de24b44878847012e247c08182e905ae11e2008c4170076000423084670ab62334008813b0a4602c2008c38d08c2119c0188703002203dc03c805716d9002e1c686cb1a5e05ac22b846100620b9423a8d751886002c00880e70e05026e019803481271b14024404585fa119c022408781962c8a041c00312ed01d6139802480db03e41d84069862e137c36685e307fa280c27c82430b5a114407e4065882e01a40368417000e02dc014846d0546028c41488d300ca116c468406d90ba105c01482c500d303440144065810603c202fc0e91bdd00a6232846d00ba037c492810708d200a4033800101be032c5938b25166a2ccc57d80db15e500a61a4802880bb017433985c508da021a02ec5bd0b8601746f18db908da017c41a882100ca1194419406588da019405d8dfc80bf01b42de85c300ba378c6dc89570aa21a7408685b301d20624049806900ea01f416e809b08ca0dc404e84850d6e1e4c3c783570efe1df43c2831107960e5c22d805f0fca04e407d8415013d024e232818900da16f42e1805d1bc636e44ab8371019223bc447848501261e543778e96819301742e185bd12ae378c1b8810d01d236e42a8867301aa032408588c481ab016c08e40c9911a227c21a8a9311561ba413a8d8905f2087c0b581ad177d01b6086846501b90176339865d0ae2017435e82f680bb197435e81710ce601b42e18ce507fa16f402e81eb021e044c232846d0ce61714064865d0d7a080c28a857107fa043406a8c7d01bb109446940d58b8a11b43e580d506de0ddc48388fa81ab037406a8bb080db197435e81710bc2080c28a8571021a11b41868465117610640368c7c822711b42e28066821f0ff40b8813503ca3392086c5c5119903e601880f8818f0ed406340ed81da172a083c0310c21041601887c8820300c42c3406f803e01ba07fc031095503f626f81dc81f30f7c19c40db8416036a078c1290e21013602680f10702037a078c01d01df007c07780310a4a028c46c80b7117e065c22b88d1092a399a026c04d00620332077c2fd01bd03b606f801f05f9037e01880b70099037646684250f9503560ca80af11a6209c44584850f2a1bcc37781130e9102ae06a80ab2111034e01889a10382084a00cc03113422f04165400d803210dc01886c51c0213e44d08561003212b41ef800d0a620a6c29781e30922428a00dc01b0c42034c7dc80ec81a7399400d40cf80b6021200dc01b0c36000407a84df07ce162c2b08f410375006e1f38ff9087d0016002801a819b))) (q (q (ReplayFast.packedGroup 5 0x429c3cd873b0261001e07688290006004c01088d3031e429c3c78d89005a235c00382190aaa002c00b806500ba008c0d080810c26087a00bc8d3000e000c0c78013214e1adc6bb801711a6063c0018013214e1e4437f813d076a00d4042401791a600b446b80070016000c2aa818f0026429c3ca87b30f221bfc3c9877d0f2e04f41da86b7004200a404080850572019c0578e0b0aee10945d284f109da149c3278653022a0f2c1e68597002e050c74c81d303d100a646980070006063c00990a70d6e35da005c8d3031e000c00990a7027a22fc71c82a300520b84059400791a6063c0018013214e1e6c39d8007001635bc45f400b800e002c010808111a6000c35b805b19e5002e0178007005a235c469800300261adc01187df001609d421280e919e611147d680cf055e2282005c13d076a00b446b802f00ce1f7c011800711a6063c0018013214e1e4437f8aad17460a8c00583730065001e133802f0062001c45f88d3031e000c00990a70f361cec01b8a7d019e047201bc8bf14fa0212003c267006200b446b88d3031e000c00990a70f221bfc01587df155a0a8c0038032806b02940578aec8067017c45e4007800e00ac3ef88d30026388c0eb812f116500c601688d711a6063c0018013214e1e3c3c2802100521af4032805d08b6385c0188023057a219443187d510b100c601688d700520a8c469818f0006004c853879b0e7618d445f402f80fa016c00188d3023a01f2016c02d0bde2e22016c8d30846063c0018013214e1e543d987930f9a08ea015c02110b9009615180288027004c01588d70012009445f402b8146004c2f7846506de236422b88d1005622fc247846708c237d429180c7119900ae23288d905ce119c52984cf005500962338465105223642308457119a012c4684023858a00a2005c0e9104900260d386cf1afa099c004836f091e1884005400988ca115c230846700ce23343678009004a123c1af8381004616642f08d0908ca1dec2e985a3088d0096230826708621884794800a8013007422b846108ce000403388cd091a0d240658109001203ac3534021804a00840264025800a008446c85290005008623480210ce61194012402188ca00b4236802108d20d240338062805b019479c402580860014014843f15ba2a12010c4650041008e18f847b006e191c544400f8c4e18ac2df85c7017e29ea006ce23000d002e005801d00de03ba005c00b003a011c001400b803e001400e800d003e001400e800f0016328400f80051dba3122005c01f000a0074001857316fe002c602402180260072001c00311a9006e00180cc8033000c06140158006) (ReplayFast.packedGroup 4 0x234c53887950dde000c009801d01be00144698199000e000402d80b91ae60d041a48b2b01ae2c9a007c01311a61e5c5388828801b234c001800d1b3a1e6c39d88bf0262000a006c025002e004c016802f0d92178c5018d7f04ea2a9c00e816d001e248c008800d003215ac149402f91ae234c0888002805b001c46640258056000c4698469004a00a6011811111ad009600380030026234c45f849b1592009475c4017800e005c454802908d222ba014c8d30006367400b879b0e761e5437788d3033200ac00180130222016c549813111ae35cc04888bf114e1f7c555856b114208b45238822802f234c0098017117e09a43eb40178056005c014802304f21a22014c8d3000636743ca86ef033200a446e80cf01c100a6001802b0fbe22f44698d9d0f1e1e14035832902560cd44764017805625cc3ef88d3000636743c787850f2a066400b8825005220ac0358329066a04ac41840298dde02ec070401780561f7c46980031b3a1e54377878f0f0a08640038013002e00a445a8095152500a60358329066a1edc45c40179b3a1e443d886ff0f1e1cc40cc86b70c66051c51c812f05020abc5e68db5145208d438f87a10b6e09346ce87930f9a1be435b842904da072c7e840078042001c42e400b81be085a003c8d30006004c00388bf0336)) (q (ReplayFast.packedGroup 3 0x118400240018006001400088bf001211941da80408007001400088bf001211941da85cf00420bf483b801f004e0054665400184de0004001801b01461ae446580cb16c90006002838108ce032c0008461096a004c2918afe800b028c00282a3000d001600288bf11a62b240014007801600aa002c02b000e0b140024007800e001600288d8800f00ac01180070006234c06f821103ae369439187970bb641f2003c005001a00ac00188d300522242002c00f000e0012007c003000a155446986b70026003c39187bb043e03642bc40078056000c46980df058608440eb8da50e461e5c6ce4005801a001c44a90170026) (ReplayFast.packedGroup 0 0x1119a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23313 : (runProg 6 (evenMask 217) (s23313,get4 s23313 0) p23313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u20 := (R (R (R (R (R Z5225 u26 26) u36 36) u84 84) u90 90) u100 100)
  have good : Claims4 f s23313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4821 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1085,(R Z6204 u82 82),Z1085,Z1085⟩,⟨Z2217,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2217,Z2217⟩,Z3097⟩,⟨⟨Z258,(R (R Z5380 u36 36) u100 100),Z258,Z258⟩,⟨Z1470,Z6456,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7510 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5653 u36 36) u100 100),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6742,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7848,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3456⟩,⟨⟨(R u79 Z754 79),(R (R Z5976 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z2058 102),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z2897,Z3726⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5088 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z6260,Z1167,Z1167⟩,⟨(R u12 Z2252 12),(R Z7258 u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3117⟩,⟨⟨(R u79 Z334 79),(R (R Z5509 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1499,Z6539,Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u12 Z589 12),(R (R Z5762 u36 36) u100 100),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6793 u24 24) u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u113 Z2745 113),Z3536⟩,⟨⟨(R u79 Z788 79),(R Z6044 u70 70),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2108 u33 33),(R (R Z7068 u24 24) u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u113 Z2943 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5144,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6352 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2295,(R (R Z7315 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5535 u26 26) u90 90),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1535,Z6591,Z1535,Z1535⟩,⟨(R u113 Z2568 113),(R (R Z7558 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z688,(R (R Z5778 u36 36) u100 100),Z688,Z688⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6845,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,Z2792,Z3616⟩,⟨⟨(R u20 Z972 20),(R Z6095 u70 70),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2146,Z7118,Z2146,Z2146⟩,Z2997,Z3847⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5333 u26 26) u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1390,(R (R Z6384 u24 24) u88 88),Z1390,Z1390⟩,⟨(R u110 (R u102 Z2385 102) 110),Z7458,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,(R u110 Z3211 110)⟩,⟨⟨(R u65 Z452 65),(R (R Z5567 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6667,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z7673,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3372⟩,⟨⟨(R u15 Z735 15),Z5855,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2016,(R (R Z6910 u70 70) u82 82),Z2016,Z2016⟩,(R u127 Z2841 127),Z3663⟩,⟨⟨Z1052,Z6163,Z1052,Z1052⟩,⟨Z2172,(R Z7176 u82 82),Z2172,Z2172⟩,(R u127 Z3050 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4828 u36 36) u100 100),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1095,(R Z6216 u82 82),Z1095,Z1095⟩,⟨Z2224,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2224,Z2224⟩,Z3105⟩,⟨⟨(R Z270 u38 38),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1480,Z6472,Z1480,Z1480⟩,⟨(R Z2478 u46 46),(R (R Z7514 u24 24) u88 88),(R Z2478 u46 46),(R Z2478 u46 46)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5671 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6752 u82 82),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u49 Z2701 49),Z3463⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5999,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2065,(R Z6999 u70 70),Z2065,Z2065⟩,(R Z2908 u88 88),Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1176 u88 88),Z6276,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u12 Z2261 12),(R Z7272 u82 82),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3121⟩,⟨⟨(R u79 Z344 79),(R (R Z5514 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1504,Z6551,Z1504,Z1504⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7534 u24 24) u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5766 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R (R Z6797 u24 24) u88 88),Z1871,Z1871⟩,Z2768,Z3560⟩,⟨⟨(R Z810 u76 76),(R Z6052 u70 70),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2125,(R (R Z7086 u24 24) u88 88),Z2125,Z2125⟩,(R u113 Z2953 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5151 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,(R (R Z6364 u24 24) u88 88),Z1341,Z1341⟩,⟨(R u110 Z2327 110),Z7340,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3175⟩,⟨⟨Z406,(R (R Z5541 u26 26) u90 90),Z406,Z406⟩,⟨Z1546,Z6608,Z1546,Z1546⟩,⟨(R u113 Z2573 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z703,(R (R Z5782 u36 36) u100 100),Z703,Z703⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6873,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R u102 Z2796 102),Z3620⟩,⟨⟨(R u20 Z979 20),(R Z6104 u82 82),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2156,Z7132,Z2156,Z2156⟩,Z3008,Z3858⟩⟩,⟨⟨⟨Z194,(R (R Z5337 u26 26) u90 90),Z194,Z194⟩,⟨(R u12 Z1400 12),(R (R Z6396 u24 24) u88 88),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R (R Z7491 u24 24) u88 88),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,(R u110 Z3217 110)⟩,⟨⟨(R u12 Z472 12),(R (R Z5573 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1627 u24 24),Z6683,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z7696,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3392⟩,⟨⟨(R u79 Z742 79),Z5872,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2027,(R (R (R Z6932 u24 24) u70 70) u88 88),Z2027,Z2027⟩,(R u127 Z2850 127),Z3690⟩,⟨⟨Z1063,(R Z6176 u82 82),Z1063,Z1063⟩,⟨Z2176,(R Z7183 u82 82),Z2176,Z2176⟩,(R u127 Z3061 127),(R (R Z4754 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4861 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z6232 u82 82),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2238,(R Z7235 u82 82),Z2238,Z2238⟩,Z3109⟩,⟨⟨Z300,(R (R Z5430 u26 26) u90 90),Z300,Z300⟩,⟨Z1490,Z6492,Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u12 Z569 12),(R (R Z5711 u36 36) u100 100),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1765,(R Z6761 u82 82),Z1765,Z1765⟩,(R u113 Z2727 113),Z3491⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6019,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u102 Z2072 102),(R Z7019 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z2912,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5110 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R (R Z6296 u24 24) u88 88),Z1235,Z1235⟩,⟨Z2274,(R (R Z7293 u24 24) u88 88),Z2274,Z2274⟩,(R u63 Z3127 63)⟩,⟨⟨Z366,(R (R Z5521 u26 26) u90 90),Z366,Z366⟩,⟨Z1514,Z6564,Z1514,Z1514⟩,⟨(R u49 Z2544 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5770 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z6803 u24 24) u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R Z2778 u38 38),Z3589⟩,⟨⟨(R u20 Z926 20),(R Z6067 u70 70),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2134 u97 97),(R (R Z7090 u24 24) u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z2961,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5156 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R (R Z6371 u24 24) u88 88),Z1370,Z1370⟩,⟨Z2338,(R (R Z7400 u24 24) u88 88),Z2338,Z2338⟩,Z3188⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1550,Z6623,Z1550,Z1550⟩,⟨(R u49 Z2595 49),Z7647,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3316⟩,⟨⟨(R u110 Z710 110),(R (R Z5786 u36 36) u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R (R Z6884 u70 70) u82 82),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,Z2806,Z3637⟩,⟨⟨(R u20 Z986 20),Z6124,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2164,Z7153,Z2164,Z2164⟩,(R Z3015 u90 90),Z3863⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5363 u36 36) u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u12 Z1413 12),Z6416,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2401,(R (R Z7501 u24 24) u88 88),Z2401,Z2401⟩,Z3221⟩,⟨⟨(R Z507 u76 76),(R (R Z5598 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1644,(R Z6713 u70 70),Z1644,Z1644⟩,⟨(R u20 Z2660 20),Z7758,(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3397⟩,⟨⟨(R u79 Z746 79),Z5950,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2038,(R (R (R Z6947 u24 24) u70 70) u88 88),Z2038,Z2038⟩,Z2860,Z3696⟩,⟨⟨(R Z1072 u81 81),(R Z6184 u82 82),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u110 Z2180 110),(R Z7192 u82 82),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3085,(R (R Z4789 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4866 u36 36) u100 100),Z35,Z35⟩,⟨Z1129,Z6244,Z1129,Z1129⟩,⟨Z2243,(R Z7251 u82 82),Z2243,Z2243⟩,Z3113⟩,⟨⟨(R u15 Z318 15),(R (R Z5469 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1494,Z6516,Z1494,Z1494⟩,⟨(R u49 Z2518 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u12 Z585 12),(R (R Z5715 u36 36) u100 100),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6772,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u113 Z2738 113),Z3498⟩,⟨⟨(R u15 Z767 15),(R Z6032 u70 70),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,(R Z7046 u82 82),Z2084,Z2084⟩,(R u49 Z2929 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5127,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6339,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z2291 u76 76),(R (R Z7310 u24 24) u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z379 u24 24),(R (R Z5527 u26 26) u90 90),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1528,Z6576,Z1528,Z1528⟩,⟨(R u49 Z2548 49),(R (R Z7550 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5774 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1905 102),Z6827,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u102 Z2787 102),Z3596⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6080 u70 70),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2139,Z7108,Z2139,Z2139⟩,(R Z2990 u26 26),Z3830⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z5328 u26 26) u90 90),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1381,(R (R Z6375 u24 24) u88 88),Z1381,Z1381⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R Z7408 u24 24) u88 88),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,(R Z3201 u46 46)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6648,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z7667,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3324⟩,⟨⟨(R u15 Z730 15),Z5824,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2009,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z2009,Z2009⟩,Z2829,Z3644⟩,⟨⟨Z1025,Z6136,Z1025,Z1025⟩,⟨(R u110 Z2168 110),Z7165,(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R u63 Z3025 63),Z3873⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5376 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6443,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7505 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5613 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1655,(R Z6731 u82 82),Z1655,Z1655⟩,⟨Z2684,Z7835,Z2684,Z2684⟩,Z3434⟩,⟨⟨(R u79 Z750 79),(R Z5963 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z6952 u24 24) u70 70) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R Z2884 u24 24),Z3706⟩,⟨⟨Z1081,(R Z6196 u82 82),Z1081,Z1081⟩,⟨Z2189,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2189,Z2189⟩,Z3093,(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4822 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1086,(R Z6211 u82 82),Z1086,Z1086⟩,⟨Z2218,(R (R (R Z7210 u24 24) u82 82) u88 88),Z2218,Z2218⟩,Z3099⟩,⟨⟨Z261,(R (R Z5381 u36 36) u100 100),Z261,Z261⟩,⟨Z1471,Z6460,Z1471,Z1471⟩,⟨Z2454,(R (R Z7511 u24 24) u88 88),Z2454,Z2454⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5662,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6743,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R (R Z2698 u84 84) u100 100),Z3458⟩,⟨⟨(R u79 Z755 79),Z5982,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z2059 102),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z2902,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5102 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1168,Z6264,Z1168,Z1168⟩,⟨Z2254,(R Z7266 u82 82),Z2254,Z2254⟩,Z3118⟩,⟨⟨(R u79 Z335 79),(R (R Z5510 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1500,Z6540,Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u12 Z590 12),(R (R Z5763 u36 36) u100 100),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z6794 u24 24) u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2750,Z3542⟩,⟨⟨(R u79 Z792 79),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2110,(R (R Z7083 u24 24) u88 88),Z2110,Z2110⟩,(R u113 Z2946 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5147,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6354 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2318 u46 46),(R (R Z7317 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5536 u26 26) u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1540,Z6595,Z1540,Z1540⟩,⟨(R u113 Z2569 113),(R (R Z7559 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z693 u46 46),(R (R Z5779 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6847,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u102 Z2793 102),Z3617⟩,⟨⟨(R u20 Z973 20),(R Z6096 u70 70),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2150,Z7123,Z2150,Z2150⟩,Z3002,Z3848⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5334 u26 26) u90 90),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1392,(R (R Z6390 u24 24) u88 88),Z1392,Z1392⟩,⟨(R u110 Z2387 110),Z7465,(R u110 Z2387 110),(R u110 Z2387 110)⟩,Z3212⟩,⟨⟨Z455,(R (R Z5568 u26 26) u90 90),Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6668,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z7677,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3375⟩,⟨⟨(R u15 Z736 15),Z5856,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2022,(R (R (R Z6918 u24 24) u70 70) u88 88),Z2022,Z2022⟩,(R u127 Z2846 127),Z3665⟩,⟨⟨Z1053,Z6164,Z1053,Z1053⟩,⟨(R u110 Z2173 110),(R Z7177 u82 82),(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u127 Z3051 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4849 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R Z6223 u82 82),Z1096,Z1096⟩,⟨Z2229,(R Z7229 u82 82),Z2229,Z2229⟩,Z3106⟩,⟨⟨(R Z271 u38 38),(R (R Z5424 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1481,Z6474,Z1481,Z1481⟩,⟨Z2479,(R (R Z7515 u24 24) u88 88),Z2479,Z2479⟩,(R u63 Z3245 63)⟩,⟨⟨(R u79 Z556 79),Z5693,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1755 102),(R Z6753 u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u49 Z2706 49),Z3465⟩,⟨⟨(R u15 Z760 15),Z6007,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2066,(R Z7006 u70 70),Z2066,Z2066⟩,(R Z2909 u88 88),Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5107 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1177 u88 88),Z6288,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2263 u36 36),(R Z7276 u82 82),(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3122⟩,⟨⟨(R u79 Z346 79),(R (R Z5517 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1508,Z6552,Z1508,Z1508⟩,⟨Z2541,(R (R Z7537 u24 24) u88 88),Z2541,Z2541⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5767 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1885,(R (R Z6798 u24 24) u88 88),Z1885,Z1885⟩,(R Z2774 u38 38),Z3572⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R Z6056 u70 70),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R Z2130 u97 97),(R (R Z7087 u24 24) u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u113 Z2955 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5152 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1364,(R (R Z6366 u24 24) u88 88),Z1364,Z1364⟩,⟨(R u110 Z2328 110),Z7341,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3177⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1547 u90 90),Z6611,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2575 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u110 Z704 110),(R (R Z5783 u36 36) u100 100),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u102 Z1962 102),Z6875,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u102 Z2798 102),Z3632⟩,⟨⟨(R u20 Z980 20),Z6108,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2159 u46 46),Z7134,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3012,Z3859⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5339 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z6399 u24 24) u88 88),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R (R Z7494 u24 24) u88 88),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,Z3218⟩,⟨⟨(R Z484 u26 26),(R (R Z5577 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1629,Z6684,Z1629,Z1629⟩,⟨Z2647,Z7726,Z2647,Z2647⟩,Z3393⟩,⟨⟨(R u79 Z743 79),Z5874,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2028,(R Z6935 u70 70),Z2028,Z2028⟩,(R u127 Z2852 127),Z3691⟩,⟨⟨Z1064,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1064,Z1064⟩,⟨Z2177,(R Z7186 u82 82),Z2177,Z2177⟩,(R u127 Z3062 127),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4863 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z6236,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2240,(R Z7236 u82 82),Z2240,Z2240⟩,Z3110⟩,⟨⟨(R u15 Z308 15),(R (R Z5454 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1491,Z6495,Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R (R Z7520 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u12 Z579 12),(R (R Z5712 u36 36) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1782,(R Z6762 u82 82),Z1782,Z1782⟩,(R u113 Z2731 113),Z3493⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z6023,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2076,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2076,Z2076⟩,(R u49 Z2920 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5111 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1247,Z6300,Z1247,Z1247⟩,⟨Z2280,(R (R Z7307 u24 24) u88 88),Z2280,Z2280⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z374 u24 24),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1515,Z6568,Z1515,Z1515⟩,⟨(R u49 Z2545 49),(R (R Z7546 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z5771 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z6804 u24 24) u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R Z2779 u38 38),Z3591⟩,⟨⟨(R Z943 u17 17),(R Z6068 u70 70),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R Z2135 u97 97),(R (R Z7092 u24 24) u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z2965,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5178,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1371,(R (R Z6372 u24 24) u88 88),Z1371,Z1371⟩,⟨Z2340,(R (R Z7401 u24 24) u88 88),Z2340,Z2340⟩,Z3195⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1551 u90 90),Z6628,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2597 49),Z7651,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3317⟩,⟨⟨(R u110 Z716 110),(R (R Z5787 u36 36) u100 100),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1977,(R (R (R Z6887 u24 24) u70 70) u88 88),Z1977,Z1977⟩,(R u63 Z2814 63),Z3639⟩,⟨⟨(R u20 Z990 20),Z6131,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2165,Z7158,Z2165,Z2165⟩,(R Z3016 u90 90),Z3864⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5372,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z6420,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7502 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u110 Z3222 110)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5601,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1645,(R (R (R Z6717 u24 24) u70 70) u88 88),Z1645,Z1645⟩,⟨(R u20 Z2665 20),Z7762,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3417⟩,⟨⟨(R u79 Z747 79),(R Z5955 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2039,(R (R (R Z6948 u24 24) u70 70) u88 88),Z2039,Z2039⟩,Z2871,Z3697⟩,⟨⟨(R Z1074 u81 81),(R Z6186 u82 82),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u110 Z2181 110),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u110 Z2181 110),(R u110 Z2181 110)⟩,Z3086,(R (R Z4803 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4867 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z6248,Z1148,Z1148⟩,⟨(R u12 Z2246 12),(R Z7255 u82 82),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3114⟩,⟨⟨(R u15 Z320 15),(R (R Z5471 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1495,Z6523,Z1495,Z1495⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7524 u24 24) u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u12 Z586 12),(R (R Z5716 u36 36) u100 100),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6774,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u113 Z2739 113),Z3510⟩,⟨⟨(R u15 Z768 15),(R (R Z6035 u70 70) u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2095,(R Z7047 u82 82),Z2095,Z2095⟩,(R u49 Z2930 49),Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5128 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1274,Z6343,Z1274,Z1274⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z7311 u24 24) u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R u127 Z3153 127)⟩,⟨⟨Z386,(R (R Z5528 u26 26) u90 90),Z386,Z386⟩,⟨Z1529,Z6579,Z1529,Z1529⟩,⟨(R u49 Z2549 49),(R (R Z7551 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z669,(R (R Z5775 u36 36) u100 100),Z669,Z669⟩,⟨Z1911,Z6836,Z1911,Z1911⟩,(R u102 Z2789 102),Z3613⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6083 u70 70),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2140,Z7111,Z2140,Z2140⟩,(R Z2991 u26 26),Z3831⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5329 u26 26) u90 90),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1382,(R (R Z6376 u24 24) u88 88),Z1382,Z1382⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R Z7409 u24 24) u88 88),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,Z3208⟩,⟨⟨(R u65 Z447 65),(R (R Z5562 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6652,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z7668,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3325⟩,⟨⟨(R u15 Z731 15),Z5839,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2010,(R (R Z6905 u70 70) u82 82),Z2010,Z2010⟩,(R u127 Z2834 127),Z3645⟩,⟨⟨(R Z1046 u17 17),Z6144,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u110 Z2169 110),Z7166,(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R u63 Z3036 63),Z3874⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5377 u36 36) u100 100),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6444,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7506 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3233 63)⟩,⟨⟨Z512,(R (R Z5614 u36 36) u100 100),Z512,Z512⟩,⟨(R Z1656 u88 88),(R (R Z6734 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2694 u100 100),Z7836,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3437⟩,⟨⟨(R u79 Z751 79),(R Z5964 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z6953 u24 24) u70 70) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z2886,Z3708⟩,⟨⟨Z1082,(R Z6199 u82 82),Z1082,Z1082⟩,⟨Z2191,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2191,Z2191⟩,Z3094,(R (R Z4818 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4823 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,(R Z6212 u82 82),Z1093,Z1093⟩,⟨Z2219,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2219,Z2219⟩,Z3100⟩,⟨⟨Z268,Z5405,Z268,Z268⟩,⟨Z1478,Z6464,Z1478,Z1478⟩,⟨(R Z2476 u46 46),(R (R Z7512 u24 24) u88 88),(R Z2476 u46 46),(R Z2476 u46 46)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5665 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6747,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R (R Z2699 u84 84) u100 100),Z3460⟩,⟨⟨(R u79 Z757 79),Z5984,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z2060 102),(R Z6975 u70 70),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z2906,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5103 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1171,Z6268,Z1171,Z1171⟩,⟨(R u12 Z2255 12),(R Z7267 u82 82),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3119⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1502,Z6544,Z1502,Z1502⟩,⟨(R u113 Z2531 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u12 Z591 12),(R (R Z5764 u36 36) u100 100),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z6795 u24 24) u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2753,Z3553⟩,⟨⟨(R u79 Z793 79),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2112,(R (R Z7084 u24 24) u88 88),Z2112,Z2112⟩,(R u113 Z2947 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5149 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6360 u24 24) u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2319 u46 46),(R (R Z7319 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z404 u88 88),(R (R Z5538 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1541,Z6600,Z1541,Z1541⟩,⟨(R u113 Z2570 113),(R (R Z7560 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z694 u46 46),(R (R Z5780 u36 36) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u102 Z1956 102),Z6864,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2794,Z3618⟩,⟨⟨(R u20 Z974 20),(R Z6100 u70 70),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2151,Z7127,Z2151,Z2151⟩,Z3003,Z3849⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z5335 u26 26) u90 90),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1393,(R (R Z6392 u24 24) u88 88),Z1393,Z1393⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z7489 u24 24) u88 88),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,(R u110 Z3213 110)⟩,⟨⟨Z459,(R (R Z5569 u26 26) u90 90),Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6672,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z7681,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3378⟩,⟨⟨(R u15 Z739 15),Z5858,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2024,(R Z6920 u70 70),Z2024,Z2024⟩,(R u127 Z2847 127),Z3684⟩,⟨⟨Z1058,Z6168,Z1058,Z1058⟩,⟨(R u110 Z2174 110),(R Z7180 u82 82),(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R u127 Z3056 127),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4855,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,(R Z6227 u82 82),Z1111,Z1111⟩,⟨Z2236,(R Z7231 u82 82),Z2236,Z2236⟩,Z3107⟩,⟨⟨(R Z272 u38 38),(R (R Z5427 u26 26) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1482,Z6476,Z1482,Z1482⟩,⟨(R u110 Z2491 110),(R (R Z7516 u24 24) u88 88),(R u110 Z2491 110),(R u110 Z2491 110)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5709 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1756 102),(R Z6757 u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u49 Z2707 49),Z3467⟩,⟨⟨(R u15 Z761 15),Z6008,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z2070 102),(R Z7013 u70 70),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R Z2910 u88 88),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5108 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1179 u88 88),Z6292,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2269,(R Z7282 u82 82),Z2269,Z2269⟩,Z3123⟩,⟨⟨Z349,(R (R Z5519 u26 26) u90 90),Z349,Z349⟩,⟨Z1509,Z6559,Z1509,Z1509⟩,⟨(R u49 Z2542 49),(R (R Z7539 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5768 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z6799 u24 24) u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R Z2776 u38 38),Z3575⟩,⟨⟨Z917,(R Z6063 u70 70),Z917,Z917⟩,⟨(R Z2131 u97 97),(R (R Z7088 u24 24) u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u113 Z2956 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5153 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1366,(R (R Z6368 u24 24) u88 88),Z1366,Z1366⟩,⟨(R u110 Z2329 110),Z7350,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3182⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1548 u90 90),Z6612,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2593 u82 82),Z7621,(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u110 Z707 110),(R (R Z5784 u36 36) u100 100),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6876,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,(R u102 Z2799 102),Z3633⟩,⟨⟨(R u20 Z984 20),(R (R Z6115 u24 24) u88 88),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2162 u46 46),Z7136,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3013 u90 90),Z3860⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5352,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u12 Z1404 12),(R (R Z6400 u24 24) u88 88),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z7498 u24 24) u88 88),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,(R u110 Z3219 110)⟩,⟨⟨Z503,(R (R Z5580 u26 26) u90 90),Z503,Z503⟩,⟨(R Z1630 u24 24),Z6703,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u20 Z2654 20),Z7754,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3394⟩,⟨⟨(R u79 Z744 79),(R Z5886 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,(R Z6936 u70 70),Z2029,Z2029⟩,Z2855,Z3692⟩,⟨⟨(R Z1070 u81 81),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2178,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2178,Z2178⟩,(R u127 Z3063 127),(R (R Z4758 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4864 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z6238 u24 24) u88 88),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2241,(R Z7245 u82 82),Z2241,Z2241⟩,Z3111⟩,⟨⟨(R u15 Z309 15),(R (R Z5466 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1492,Z6500,Z1492,Z1492⟩,⟨(R u49 Z2514 49),(R (R Z7521 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u12 Z580 12),(R (R Z5713 u36 36) u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6765 u24 24) u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u113 Z2732 113),Z3495⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6024,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2081 u100 100),(R Z7041 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u49 Z2921 49),Z3761⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z5112 u26 26) u90 90),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1248,Z6328,Z1248,Z1248⟩,⟨(R Z2289 u100 100),(R (R Z7308 u24 24) u88 88),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z377 u24 24),(R (R Z5524 u26 26) u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1516,Z6571,Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R (R Z7547 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z5772 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1899 102),(R (R Z6805 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2781,Z3593⟩,⟨⟨Z961,(R Z6071 u70 70),Z961,Z961⟩,⟨Z2136,(R (R Z7093 u24 24) u88 88),Z2136,Z2136⟩,Z2977,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5313 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1375,(R (R Z6373 u24 24) u88 88),Z1375,Z1375⟩,⟨Z2347,(R (R Z7404 u24 24) u88 88),Z2347,Z2347⟩,(R Z3198 u46 46)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1552 u90 90),Z6632,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2598 49),Z7653,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3318⟩,⟨⟨(R Z718 u70 70),(R (R Z5788 u36 36) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1978,(R Z6894 u70 70),Z1978,Z1978⟩,(R u63 Z2815 63),Z3641⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z6132,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2166,Z7160,Z2166,Z2166⟩,(R Z3017 u90 90),Z3866⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5374 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1427,Z6428,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7503 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u110 Z3223 110)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5611 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1653 u88 88),(R Z6719 u70 70),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2668 u36 36),Z7767,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3418⟩,⟨⟨(R u79 Z748 79),Z5959,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2040,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2040,Z2040⟩,(R Z2881 u24 24),Z3703⟩,⟨⟨(R Z1075 u81 81),(R Z6188 u82 82),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2182,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2182,Z2182⟩,Z3087,(R (R Z4814 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5074 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),Z6252,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2248,(R Z7256 u82 82),Z2248,Z2248⟩,Z3115⟩,⟨⟨(R u79 Z328 79),(R (R Z5472 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1496,Z6527,Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u12 Z587 12),Z5738,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1808,Z6777,Z1808,Z1808⟩,(R u113 Z2743 113),Z3517⟩,⟨⟨(R u79 Z786 79),(R (R Z6036 u70 70) u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2104 u33 33),(R Z7052 u82 82),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u49 Z2932 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5137,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1277,Z6344,Z1277,Z1277⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z7312 u24 24) u88 88),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u127 Z3154 127)⟩,⟨⟨Z397,(R (R Z5531 u26 26) u90 90),Z397,Z397⟩,⟨Z1530,Z6580,Z1530,Z1530⟩,⟨(R u49 Z2550 49),(R (R Z7555 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z671,(R (R Z5776 u36 36) u100 100),Z671,Z671⟩,⟨(R Z1923 u97 97),Z6842,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2790,Z3614⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6084 u70 70),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2144,Z7112,Z2144,Z2144⟩,Z2992,Z3832⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1387,(R (R Z6380 u24 24) u88 88),Z1387,Z1387⟩,⟨(R u110 (R u102 Z2383 102) 110),Z7442,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,(R u110 Z3209 110)⟩,⟨⟨(R u65 Z449 65),(R (R Z5565 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6656,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z7671,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3326⟩,⟨⟨(R u15 Z732 15),Z5848,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2013,(R (R Z6906 u70 70) u82 82),Z2013,Z2013⟩,(R u127 Z2837 127),Z3647⟩,⟨⟨(R Z1048 u17 17),Z6148,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2170,Z7171,Z2170,Z2170⟩,(R u127 Z3045 127),Z3875⟩⟩,⟨⟨⟨Z249,(R (R Z5378 u36 36) u100 100),Z249,Z249⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6448,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7507 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5615 u36 36) u100 100),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R Z1657 u88 88),Z6738,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2695 u84 84),Z7841,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3439⟩,⟨⟨(R u79 Z752 79),Z5968,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z6954 u24 24) u70 70) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z2891,Z3710⟩,⟨⟨Z1083,(R Z6200 u82 82),Z1083,Z1083⟩,⟨Z2204,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2204,Z2204⟩,Z3095,(R (R Z4819 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4825 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1094,(R Z6215 u82 82),Z1094,Z1094⟩,⟨Z2223,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2223,Z2223⟩,Z3101⟩,⟨⟨(R Z269 u38 38),Z5409,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1479,Z6468,Z1479,Z1479⟩,⟨(R Z2477 u46 46),(R (R Z7513 u24 24) u88 88),(R Z2477 u46 46),(R Z2477 u46 46)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5668 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,Z2700,Z3462⟩,⟨⟨Z758,Z5996,Z758,Z758⟩,⟨Z2064,(R Z6990 u70 70),Z2064,Z2064⟩,(R Z2907 u88 88),Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5104 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1174,Z6272,Z1174,Z1174⟩,⟨(R u12 Z2258 12),(R Z7271 u82 82),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3120⟩,⟨⟨(R u79 Z343 79),(R (R Z5513 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1503,Z6548,Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5765 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1817 u97 97),(R (R Z6796 u24 24) u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2755,Z3559⟩,⟨⟨(R u79 Z794 79),(R (R (R Z6048 u24 24) u70 70) u88 88),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2121,(R (R Z7085 u24 24) u88 88),Z2121,Z2121⟩,(R u113 Z2952 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5150 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z6363 u24 24) u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u110 Z2326 110),Z7336,(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z5540 u26 26) u90 90),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1542,Z6604,Z1542,Z1542⟩,⟨(R u113 Z2572 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z695 u46 46),(R (R Z5781 u36 36) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6869,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,(R u102 Z2795 102),Z3619⟩,⟨⟨(R u20 Z978 20),(R Z6103 u82 82),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2152,Z7131,Z2152,Z2152⟩,Z3005,Z3854⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z5336 u26 26) u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1394,(R (R Z6395 u24 24) u88 88),Z1394,Z1394⟩,⟨(R u110 (R u102 Z2389 102) 110),(R (R Z7490 u24 24) u88 88),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,(R u110 Z3215 110)⟩,⟨⟨Z466,(R (R Z5571 u26 26) u90 90),Z466,Z466⟩,⟨Z1606,Z6679,Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z7692,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3380⟩,⟨⟨(R u15 Z741 15),Z5870,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2025,(R Z6929 u70 70),Z2025,Z2025⟩,(R u127 Z2849 127),Z3689⟩,⟨⟨Z1059,(R Z6172 u82 82),Z1059,Z1059⟩,⟨(R u110 Z2175 110),(R Z7181 u82 82),(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R u127 Z3057 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4860 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6228 u82 82),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2237,(R Z7232 u82 82),Z2237,Z2237⟩,Z3108⟩,⟨⟨(R Z273 u38 38),(R (R Z5428 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1483,Z6488,Z1483,Z1483⟩,⟨Z2505,(R (R Z7517 u24 24) u88 88),Z2505,Z2505⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z5710 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6759 u82 82),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u49 Z2719 49),Z3488⟩,⟨⟨(R u15 Z762 15),Z6012,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z2071 102),(R Z7017 u70 70),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R Z2911 u88 88),Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5109 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1180 u88 88),(R (R Z6294 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2271,(R Z7284 u82 82),Z2271,Z2271⟩,Z3124⟩,⟨⟨Z353,(R (R Z5520 u26 26) u90 90),Z353,Z353⟩,⟨Z1510,Z6563,Z1510,Z1510⟩,⟨(R u49 Z2543 49),(R (R Z7541 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5769 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z6801 u24 24) u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R Z2777 u38 38),Z3578⟩,⟨⟨(R u20 Z922 20),(R Z6064 u70 70),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2133 u97 97),(R (R Z7089 u24 24) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2958 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5155 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R Z6370 u24 24) u88 88),Z1369,Z1369⟩,⟨(R u110 Z2331 110),(R (R Z7399 u24 24) u88 88),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3186⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1549 u90 90),Z6619,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2594,Z7646,Z2594,Z2594⟩,(R u127 Z3300 127)⟩,⟨⟨Z709,(R (R Z5785 u36 36) u100 100),Z709,Z709⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6877,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,Z2801,Z3635⟩,⟨⟨(R u20 Z985 20),(R (R Z6116 u24 24) u88 88),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u110 Z2163 110),Z7147,(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R Z3014 u90 90),Z3861⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5362,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z6412,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u110 Z2397 110),(R (R Z7499 u24 24) u88 88),(R u110 Z2397 110),(R u110 Z2397 110)⟩,(R u110 Z3220 110)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5581 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1631 u24 24),Z6712,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u20 Z2656 20),Z7756,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3395⟩,⟨⟨(R u79 Z745 79),(R (R Z5898 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2030,(R (R (R Z6946 u24 24) u70 70) u88 88),Z2030,Z2030⟩,Z2859,Z3694⟩,⟨⟨(R Z1071 u81 81),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u110 Z2179 110),(R Z7191 u82 82),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3071,(R (R Z4785 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4865 u36 36) u100 100),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z6240 u24 24) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2242,(R Z7246 u82 82),Z2242,Z2242⟩,Z3112⟩,⟨⟨(R u15 Z315 15),(R (R Z5467 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1493,Z6512,Z1493,Z1493⟩,⟨(R u49 Z2515 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u12 Z581 12),(R (R Z5714 u36 36) u100 100),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6768,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u113 Z2733 113),Z3496⟩,⟨⟨(R u15 Z766 15),(R Z6031 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R Z7043 u82 82),Z2083,Z2083⟩,(R u49 Z2926 49),Z3762⟩⟩,⟨⟨⟨Z88,(R (R Z5114 u26 26) u90 90),Z88,Z88⟩,⟨(R (R Z1259 u17 17) u26 26),Z6332,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z7309 u24 24) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z378 u24 24),(R (R Z5526 u26 26) u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1520,Z6572,Z1520,Z1520⟩,⟨(R u49 Z2547 49),(R (R Z7549 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z5773 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1900 102),Z6822,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u102 Z2782 102),Z3595⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6079 u70 70),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2138,(R (R Z7094 u24 24) u88 88),Z2138,Z2138⟩,(R Z2989 u26 26),Z3829⟩⟩,⟨⟨⟨Z141,(R (R Z5327 u26 26) u90 90),Z141,Z141⟩,⟨Z1376,(R (R Z6374 u24 24) u88 88),Z1376,Z1376⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R Z7406 u24 24) u88 88),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,(R Z3200 u46 46)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6636,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z7660,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3320⟩,⟨⟨(R u15 Z727 15),Z5820,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2002,(R Z6898 u70 70),Z2002,Z2002⟩,(R u63 Z2824 63),Z3642⟩,⟨⟨Z1023,Z6135,Z1023,Z1023⟩,⟨(R u110 Z2167 110),Z7162,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R u63 Z3024 63),Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5375 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6439,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7504 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3225⟩,⟨⟨(R Z510 u90 90),(R (R Z5612 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1654 u88 88),(R Z6720 u70 70),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2678,Z7826,Z2678,Z2678⟩,Z3420⟩,⟨⟨(R u79 Z749 79),(R Z5962 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2050,(R (R (R Z6950 u24 24) u70 70) u88 88),Z2050,Z2050⟩,(R Z2883 u24 24),Z3704⟩,⟨⟨Z1076,(R Z6195 u82 82),Z1076,Z1076⟩,⟨Z2186,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2186,Z2186⟩,Z3091,(R (R Z4815 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5078 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),Z6256,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u12 Z2249 12),(R Z7257 u82 82),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3116⟩,⟨⟨(R u79 Z331 79),Z5484,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1497,Z6536,Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R (R Z7526 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u12 Z588 12),(R (R Z5761 u36 36) u100 100),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6779 u24 24) u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u113 Z2744 113),Z3522⟩,⟨⟨(R u79 Z787 79),(R Z6040 u70 70),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2107 u33 33),(R (R Z7054 u24 24) u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u113 Z2940 113),Z3771⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5138 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1280,Z6348,Z1280,Z1280⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z7313 u24 24) u88 88),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1534,Z6584,Z1534,Z1534⟩,⟨(R u49 Z2551 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z676,(R (R Z5777 u36 36) u100 100),Z676,Z676⟩,⟨(R u102 Z1951 102),Z6843,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u102 Z2791 102),Z3615⟩,⟨⟨(R Z969 u81 81),(R Z6091 u70 70),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2145,Z7117,Z2145,Z2145⟩,Z2994,Z3842⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5332 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1389,(R (R Z6382 u24 24) u88 88),Z1389,Z1389⟩,⟨(R u110 Z2384 110),Z7451,(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3210⟩,⟨⟨(R u65 Z450 65),(R (R Z5566 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6663,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z7672,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3327⟩,⟨⟨(R u15 Z734 15),Z5853,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2015,(R (R Z6907 u70 70) u82 82),Z2015,Z2015⟩,(R u127 Z2840 127),Z3661⟩,⟨⟨Z1051,Z6159,Z1051,Z1051⟩,⟨Z2171,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2171,Z2171⟩,(R u127 Z3049 127),Z3879⟩⟩,⟨⟨⟨Z250,(R (R Z5379 u36 36) u100 100),Z250,Z250⟩,⟨Z1447,Z6452,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7509 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5616 u36 36) u100 100),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1712,Z6741,Z1712,Z1712⟩,⟨(R (R Z2696 u84 84) u100 100),Z7842,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3452⟩,⟨⟨(R u79 Z753 79),(R (R Z5974 u24 24) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z6956 u24 24) u70 70) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z2896,Z3719⟩,⟨⟨Z1084,(R Z6203 u82 82),Z1084,Z1084⟩,⟨Z2212,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2212,Z2212⟩,Z3096,(R (R Z4820 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23313 ok23313)
