import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s26036 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 878304193193394216) (lf 155653) (lf 155653)) (node (lf 3825541129) (lf 7896161319033439420456) (lf 3825541129) (lf 3825541129)) (node (lf 990906280788394124) (lf 1004393987374891044) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 66528305913909) (lf 8560172037099036901396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476770955) (lf 117660831105076) (lf 11476770955) (lf 11476770955)) (node (lf 7583686697) (lf 9150548925446248644652) (lf 7583686697) (lf 7583686697)) (node (lf 65426781003799) (lf 1004411580500721714) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249050869) (lf 8560172046994641551398) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537312389) (lf 1135030264486920288) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 136347495825460) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 1099000918181838922) (lf 1827031) (lf 1827031)) (node (lf 3522847) (lf 9002893916859104002108) (lf 3522847) (lf 3522847))) (node (node (lf 1564823) (lf 1008892085954936860) (lf 1564823) (lf 1564823)) (node (lf 4362575929) (lf 936853734980976648) (lf 4362575929) (lf 4362575929)) (node (lf 7584161895) (lf 7748524298456525225992) (lf 7584161895) (lf 7584161895)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 1134999476013858856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841543503883) (lf 9298275998224501112872) (lf 25841543503883) (lf 25841543503883)) (node (lf 7583965263) (lf 990896932388569124) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 11611119757) (lf 1135014320695902262) (lf 11611119757) (lf 11611119757)) (node (lf 133602945163411) (lf 7084369475098456277038) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040033) (lf 122609103093816) (lf 2040033) (lf 2040033)) (node (lf 2105567) (lf 7674737340853250474026) (lf 2105567) (lf 2105567))) (node (node (lf 1237141) (lf 9297915703657241051164) (lf 1237141) (lf 1237141)) (node (lf 9224227824150620029082) (lf 1008911877164236864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 1099000919389798492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227955) (lf 8117459212916736180292) (lf 3227955) (lf 3227955))) (node (node (lf 1351717) (lf 9150359772062875484200) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 860285394758287372) (lf 1613893) (lf 1613893)) (node (lf 13355992209000575352874) (lf 7305649320498383061004) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 1116987276527599660) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 954857684640104492) (lf 3020251173) (lf 3020251173)) (node (lf 8929206034056162730178) (lf 1004411579695415334) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872496543863466164280) (lf 846766893926121508) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14026924173) (lf 107215269527616) (lf 14026924173) (lf 14026924173)) (node (lf 33538930286629) (lf 1116988373153480750) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 1044957721713770556) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 9002902918560800620594) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 819740897712701468) (lf 14698373275) (lf 14698373275)) (node (lf 35738221912093) (lf 9150566961834990714964) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 7674584199774221926408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 9002920943954426413126) (lf 3522881) (lf 3522881))) (node (node (lf 30239724199943) (lf 963862685005807656) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047094343) (lf 1044940126306500620) (lf 7047094343) (lf 7047094343)) (node (lf 7584210991) (lf 7305793435686459179020) (lf 7584210991) (lf 7584210991)) (lf 3441023))) (node (node (node (lf 13356032135) (lf 963877534318641198) (lf 13356032135) (lf 13356032135)) (node (lf 12684992677) (lf 7822284272944942678060) (lf 12684992677) (lf 12684992677)) (node (lf 14832804051) (lf 882810541734133802) (lf 14832804051) (lf 14832804051)) (node (lf 16980599019) (lf 8560172045895129923620) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 1008922877850550356) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1008919572671742004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 1099000917779185732) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 945864778902454328) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730829) (lf 864776897878818844) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 1004379691844468744) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369543845) (lf 945830694041878536) (lf 15369543845) (lf 15369543845)) (node (lf 3162451) (lf 9003002015344788996178) (lf 3162451) (lf 3162451))) (node (node (lf 1384489) (lf 8264979106917989695528) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 882810540257738772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 7305712375291212873748) (lf 7986896979) (lf 7986896979)) (lf 981870486713819164)))) (node (node (node (node (lf 1138821) (lf 927848736896958504) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 9150539916047970631720) (lf 92919941079177) (lf 92919941079177)) (node (lf 43435743043599) (lf 105014366765092) (lf 43435743043599) (lf 43435743043599)) (node (lf 112434676557187076642734132) (lf 8560181044298291658772) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13624369291) (lf 136347495333923) (lf 13624369291) (lf 13624369291)) (node (lf 7583834157) (lf 9150593961442522431532) (lf 7583834157) (lf 7583834157)) (node (lf 12618104422856248573974) (lf 1004418177570586674) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664395965) (lf 9002956955159259398182) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237015) (lf 6346436651858344083484) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 8043735279319965663286) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600452128) (lf 1044957723055947856) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309861) (lf 8560181066288524214332) (lf 3309861) (lf 3309861))) (node (node (lf 999903581216882830) (lf 1134992876326748188) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12953567420) (lf 1004423672310235144) (lf 12953567420) (lf 12953567420)) (node (lf 7584161833) (lf 8560226073697495678984) (lf 7584161833) (lf 7584161833)) (lf 3195235))) (node (node (node (lf 2483101701) (lf 107213926858796) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 7084333445201925619756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712335) (lf 1098983323445657636) (lf 1712335) (lf 1712335)) (node (lf 16712130803) (lf 7305676355290286866468) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 963877535123947578) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 7084387489496965791790) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978131) (lf 127556167467064) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056415) (lf 846774590507515954) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 6862963500321660567580) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 8043735292514105196622) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 6272523563778688778248) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 9002920942854914785348) (lf 3424567) (lf 3424567))) (node (node (lf 88255274378863047984037892) (lf 7084333443002902364200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 860290892316508172) (lf 1630279) (lf 1630279)) (node (lf 1925291) (lf 6936741460621285212172) (lf 1925291) (lf 1925291)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 107214061076526) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1135001672419278892) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 945860936248999974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 990882084149461028) (lf 16712130793) (lf 16712130793))) (node (node (lf 114358739894408) (lf 963883583041880142) (lf 114358739894408) (lf 114358739894408)) (node (lf 64325255864357) (lf 1116992771199516724) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605909) (lf 909834889686761540) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 9003056040948131495986) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237020685) (lf 963856087936040988) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 1117009263874408532) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 8560235114981610897478) (lf 3293509) (lf 3293509))) (node (node (lf 88859811120682653817520134) (lf 1134999473396023336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436383241) (lf 860277698713649172) (lf 5436383241) (lf 5436383241)) (node (lf 16040943823) (lf 738671706507608084) (lf 16040943823) (lf 16040943823)) (lf 756694358065217564))) (node (node (node (lf 1122439) (lf 1008913530592428078) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 864785693971841068) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 945860936517435434) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250171) (lf 8560181053094384680996) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 981902379597906006) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161174) (lf 116555749425204) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 945864786217418822) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 945870276460675128) (lf 3260685) (lf 3260685))) (node (node (lf 990895282651873420) (lf 927827292662120476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401632412) (lf 860278797419986952) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6912794663) (lf 7231970428395444469768) (lf 6912794663) (lf 6912794663)) (lf 3359063)) (node (node (lf 57727112241189) (lf 7822284270745919422504) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810635) (lf 909832138022010900) (lf 1810635) (lf 1810635)) (node (lf 16443662547) (lf 846758097833099284) (lf 16443662547) (lf 16443662547)) (lf 1008913529384468508)))) (node (node (node (node (lf 1138823) (lf 963877533915988008) (lf 1138823) (lf 1138823)) (node (lf 92919873962120) (lf 9298122875837170237480) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405666967751) (lf 882810541331480612) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028053) (lf 8117513229723985657876) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1206988890263601156) (lf 878307492667850806) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 32439284441139) (lf 819750793317351470) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711868629) (lf 1044957721042681906) (lf 16711868629) (lf 16711868629)) (node (lf 1007735) (lf 891806189405798442) (lf 1007735) (lf 1007735))) (node (node (lf 1499287) (lf 6862945485923151052828) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 1116994970223247418) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305041) (lf 1004423677276291154) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 8117513251714218213436) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 6862963506918730334248) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1099000913752653832) (lf 565315) (lf 565315)) (node (lf 136355080093924) (lf 8560280116893024223240) (lf 136355080093924) (lf 136355080093924)) (lf 3441009))) (node (node (node (lf 4630618117) (lf 927848737165393964) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 8264925065921484406828) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033618231379) (lf 1004400584578973734) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 8560054952304818077732) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171595) (lf 1116999922454822970) (lf 1171595) (lf 1171595)) (node (lf 31339638579221) (lf 8043645202929371578414) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 882810542942093372) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023615) (lf 7231970451485188653106) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 7895981168451274506268) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504365) (lf 8265123242996786741326) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892547) (lf 8559919828922833928200) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 8117513256112264724548) (lf 3391803) (lf 3391803))) (node (node (lf 125905692598437) (lf 783718701655769128) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442498) (lf 1004411577950584844) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2072811) (lf 8560054939110678544396) (lf 2072811) (lf 2072811)) (lf 3391869))) (node (node (node (lf 4764803079) (lf 878304193596047406) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 7896026213243641315372) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995624981) (lf 1044940128051331110) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284712) (lf 7305757420083579682852) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1204243) (lf 1117005970372755534) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 1116994970222805044) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555767837) (lf 945863686705791044) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050873) (lf 1098981670956531768) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127537679366701088780) (lf 1116978477548339228) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 1008923971792142422) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443580645) (lf 7674611221371986198536) (lf 16443580645) (lf 16443580645)) (node (lf 3490121) (lf 9003056051943247773766) (lf 3490121) (lf 3490121))) (node (node (lf 100616656707719) (lf 7896026211044618059816) (lf 100616656707719) (lf 100616656707719)) (node (lf 1477237857751433224) (lf 860280997248581652) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16040714415) (lf 7674584206371291693076) (lf 16040714415) (lf 16040714415)) (lf 107212853116956))) (node (node (node (lf 11342520453) (lf 1116999921649516590) (lf 11342520453) (lf 11342520453)) (node (lf 855780147877691534) (lf 927836088755142700) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443482325) (lf 1044940128319766570) (lf 16443482325) (lf 16443482325)) (node (lf 68727329235005) (lf 8560235096289913225252) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182836931262867980292) (lf 1135024766928781398) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 117655261069364) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353181) (lf 1044943978019749958) (lf 16980353181) (lf 16980353181)) (node (lf 3227925) (lf 1098993765584617528) (lf 3227925) (lf 3227925))) (node (node (lf 221207) (lf 954848890426392604) (lf 221207) (lf 221207)) (node (lf 516155) (lf 105012487716872) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 9002857859474782650376) (lf 15638257831) (lf 15638257831)) (lf 3359067)) (node (node (lf 57728185999399) (lf 864783494948585512) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027366541) (lf 1004418175557320724) (lf 14027366541) (lf 14027366541)) (node (lf 16846315699) (lf 945837291111645204) (lf 16846315699) (lf 16846315699)) (lf 774711505823563816)))) (node (node (node (node (lf 1204363) (lf 92369916395560) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 9150593959243499175976) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125265038) (lf 909832139095752740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982863572) (lf 9003001981259928535060) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1155211) (lf 981891933365026870) (lf 1155211) (lf 1155211)) (node (lf 92487031301390908245950482) (lf 95665028235310) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2040023) (lf 107764957872184) (lf 2040023) (lf 2040023)) (node (lf 115457138689183988937637950) (lf 8560136020396645777450) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 8043537106642709839900) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 8265096213702441074752) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 1044956072647655516) (lf 942181) (lf 942181)) (node (lf 3326251) (lf 9003002003250161090620) (lf 3326251) (lf 3326251))) (node (node (lf 1351843) (lf 7895981175048344272936) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1004392886252634124) (lf 1614019) (lf 1614019)) (node (lf 136355080093864) (lf 6272631652368769122316) (lf 136355080093864) (lf 136355080093864)) (lf 3178869))) (node (node (node (lf 9463472261) (lf 1008900885470511148) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 819749693805723692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605092925651) (lf 1004406082137194534) (lf 133605092925651) (lf 133605092925651)) (node (lf 2039929) (lf 7231925407792333471780) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 963877535526600768) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299827) (lf 927837188266770478) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191345281055680184474) (lf 1004413780195098684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 8117450195821876772914) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 9297933718055750565916) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 8043744303011894837332) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 738665109437841416) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 9003002007648207601732) (lf 3408193) (lf 3408193))) (node (node (lf 1026913085091496068) (lf 837761893560385576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 945860934504169484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2072749) (lf 7305757406889440149516) (lf 2072749) (lf 2072749)) (lf 3539325))) (node (node (node (lf 11208351879) (lf 927848737299611694) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059277) (lf 9150404810258172526636) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672045637) (lf 860285396771553322) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 9002857874867945439268) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 981901277938794580) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 105560632983604) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 1004423676336767044) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248821441) (lf 990899676335603768) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 837755300114546716) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 1117015860944175200) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876165) (lf 846751500763332616) (lf 1876165) (lf 1876165)) (node (lf 3359055) (lf 9003056054142271029322) (lf 3359055) (lf 3359055))) (node (node (lf 8486322024707362447522) (lf 9297978760649094119464) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328513094792527882) (lf 105013293023252) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323209296) (lf 7748380189865518874644) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 927848736091652124))) (node (node (node (lf 5033271307) (lf 107214866432052) (lf 5033271307) (lf 5033271307)) (node (lf 3154485289) (lf 8265096202707324796972) (lf 3154485289) (lf 3154485289)) (node (lf 16443416725) (lf 1004406082942500914) (lf 16443416725) (lf 16443416725)) (node (lf 14020102025499227422780) (lf 936839987327336486) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 83418980840616371454885892) (lf 1117012567442522202) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 1135026961187029044) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1004418179181199434) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 7305793462074738245692) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 9298122869240100470812) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 1004410478170505224) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 8117450172732132589576) (lf 16577781927) (lf 16577781927)) (lf 3375457)) (node (node (lf 7046766629) (lf 8265069178910537269288) (lf 7046766629) (lf 7046766629)) (node (lf 1810629) (lf 1044957719029415956) (lf 1810629) (lf 1810629)) (node (lf 68727597867123) (lf 9002857866071852417044) (lf 68727597867123) (lf 68727597867123)) (lf 92369915904040))))) (node (node (node (node (node (lf 286739) (lf 864783498371137576) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 8043735271623384268840) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 860280998322323492) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 9002893894868871446548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624254603) (lf 119859854393396) (lf 13624254603) (lf 13624254603)) (node (lf 7583834159) (lf 8265123224305089069100) (lf 7583834159) (lf 7583834159)) (node (lf 12618104422856248672326) (lf 1004413779524010034) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249050813) (lf 9002893904764476096550) (lf 17249050813) (lf 17249050813))) (node (node (lf 14295474325) (lf 136352529055856) (lf 14295474325) (lf 14295474325)) (node (lf 11511308765289750364200) (lf 1135043453861691444) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827023) (lf 1004418179583852624) (lf 1827023) (lf 1827023)) (node (lf 3178789) (lf 7674737350748855124028) (lf 3178789) (lf 3178789))) (node (node (lf 1826967) (lf 9150593952646429409308) (lf 1826967) (lf 1826967)) (node (lf 4362543137) (lf 1004417075240370184) (lf 4362543137) (lf 4362543137)) (node (lf 8121032807) (lf 8117459179931387346952) (lf 8121032807) (lf 8121032807)) (lf 3514795))) (node (node (node (lf 1089541) (lf 1135014319756378152) (lf 1089541) (lf 1089541)) (node (lf 32438747488267) (lf 783720896652492844) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192783) (lf 1004423674189283364) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 765702100364902436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286285) (lf 878307492936286266) (lf 1286285) (lf 1286285)) (node (lf 837769598262853778) (lf 7822239238048180518958) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354475983060) (lf 122609505796152) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105535) (lf 8560181056392919564330) (lf 2105535) (lf 2105535))) (node (node (lf 1237129) (lf 6420241642551826022428) (lf 1237129) (lf 1237129)) (node (lf 9224227824150619963546) (lf 1116998268758130752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 1099005865245966440) (lf 1892581) (lf 1892581)) (node (lf 3309875) (lf 8560181070686570725444) (lf 3309875) (lf 3309875))) (node (node (lf 29140078370853) (lf 9297933724652820332584) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910645915652) (lf 1004400582834143244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958123) (lf 7674584201973245181964) (lf 1958123) (lf 1958123)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 1116999921515298860) (lf 11074117765) (lf 11074117765)) (node (lf 4094009387) (lf 963864884029063212) (lf 4094009387) (lf 4094009387)) (node (lf 8043744303020015894674) (lf 909832139229970470) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259417144) (lf 891802890870915108) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14026924169) (lf 1116999922857476160) (lf 14026924169) (lf 14026924169)) (node (lf 33538930286613) (lf 837769590141796404) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555817045) (lf 1099000917242314812) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067521) (lf 8560226096787239862322) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 837755296490618908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 9298140914424935563348) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 1008898681950601256) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436399625) (lf 1044957718492545036) (lf 5436399625) (lf 5436399625)) (node (lf 7449960527) (lf 8560172032700990390284) (lf 7449960527) (lf 7449960527)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 981880387217866798) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611185293) (lf 7896071249239915102252) (lf 11611185293) (lf 11611185293)) (node (lf 14295916741) (lf 1004410480452206634) (lf 14295916741) (lf 14295916741)) (node (lf 16980599003) (lf 9002893903664964468772) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 116561319690324) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 113257214492724) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 1004413780866187334) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 990900775847247928) (lf 3293449) (lf 3293449))) (node (node (lf 846763051944411276) (lf 9298023790048298139676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864795044787617948) (lf 1004384089891045384) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 990866690986672136) (lf 1892455) (lf 1892455)) (node (lf 3227987) (lf 9003056058540317540434) (lf 3227987) (lf 3227987))) (node (node (lf 2751782949) (lf 837761897184313384) (lf 2751782949) (lf 2751782949)) (node (lf 1712331) (lf 1004410478975811604) (lf 1712331) (lf 1712331)) (node (lf 7718199347) (lf 7674647256766074994708) (lf 7718199347) (lf 7718199347)) (lf 981874339434151964)))) (node (node (node (node (lf 1204357) (lf 954855490918711336) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 9298113868637915480104) (lf 128104447402149) (lf 128104447402149)) (node (lf 100948774286038799349235726) (lf 122606552809508) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028083) (lf 9002902902068126203924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 136347495456820) (lf 13624500363) (lf 13624500363)) (node (lf 7583834153) (lf 9298167914032467279916) (lf 7583834153) (lf 7583834153)) (node (lf 14430134471) (lf 990896933328093234) (lf 14430134471) (lf 14430134471)) (node (lf 16980353213) (lf 8560280133385698639910) (lf 16980353213) (lf 16980353213))) (node (node (lf 5838921751) (lf 6420223628153316507676) (lf 5838921751) (lf 5838921751)) (node (lf 94902964506261946789871642) (lf 864793390553235514) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695200) (lf 1098992666072973375) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326245) (lf 9002902924058358759484) (lf 3326245) (lf 3326245))) (node (node (lf 4362346525) (lf 6420241649148895789096) (lf 4362346525) (lf 4362346525)) (node (lf 140750441922748) (lf 1044940126038065160) (lf 140750441922748) (lf 140750441922748)) (node (lf 8121032745) (lf 9002947931467330224136) (lf 8121032745) (lf 8121032745)) (lf 3342691))) (node (node (node (lf 4630585349) (lf 878301994438541356) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 7600842279266732589100) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206735) (lf 1099000915631702052) (lf 15101206735) (lf 15101206735)) (node (lf 16712130791) (lf 7674611236765148987428) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723147) (lf 981891933633462330) (lf 5301723147) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 7600923345159537033262) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 127558314950712) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056383) (lf 936846584397103154) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 7084324429206577840156) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 8265096221399022469198) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876131) (lf 6936606350433440595976) (lf 1876131) (lf 1876131)) (node (lf 3178809) (lf 7748569367438147846212) (lf 3178809) (lf 3178809))) (node (node (lf 88255274414891845003001860) (lf 7600842277067709333544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5839118407) (lf 882810539720867852) (lf 5839118407) (lf 5839118407)) (node (lf 16040943787) (lf 7231889365801174908940) (lf 16040943787) (lf 16040943787)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 819750800632234030) (lf 13221798021) (lf 13221798021)) (node (lf 4094009381) (lf 7084369473998944649260) (lf 4094009381) (lf 4094009381)) (node (lf 1744981) (lf 1004418176765280294) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 1044925280483213348) (lf 17249018101) (lf 17249018101))) (node (node (lf 13959807116) (lf 981897981551394894) (lf 13959807116) (lf 13959807116)) (node (lf 64325255864341) (lf 864793387331960884) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398294557) (lf 1004413780731969604) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 882808885621522488) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569877) (lf 981870486713958428) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 8265123247394833252438) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 6936741458422261956616) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 9002956972751445442630) (lf 3342661) (lf 3342661))) (node (node (lf 100617059377319) (lf 6863008542915004121128) (lf 100617059377319) (lf 100617059377319)) (node (lf 7046995977) (lf 1004392886789505044) (lf 7046995977) (lf 7046995977)) (node (lf 16040943791) (lf 6936714443421567451156) (lf 16040943791) (lf 16040943791)) (lf 878296495806578716))) (node (node (node (lf 11342520455) (lf 95668451278894) (lf 11342520455) (lf 11342520455)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 134704470319301) (lf 1004418177033715754) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846119099) (lf 9002902910864219226148) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 1008923977362178134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 1135023662652096564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353237) (lf 1004418178912763974) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 1044949469739221048) (lf 3293453) (lf 3293453))) (node (node (lf 990895282651824268) (lf 7896161312436369653788) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1135011022429847708) (lf 1004393985495842824) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040927463) (lf 7305757404690416893960) (lf 16040927463) (lf 16040927463)) (lf 3408215)) (node (node (lf 3825541159) (lf 7896071247040891846696) (lf 3825541159) (lf 3825541159)) (node (lf 14832722061) (lf 1004413777510744084) (lf 14832722061) (lf 14832722061)) (node (lf 16443662515) (lf 882786895388934164) (lf 16443662515) (lf 16443662515)) (lf 107212853608476)))) (node (node (node (node (lf 1204359) (lf 981891932425502760) (lf 1204359) (lf 1204359)) (node (lf 127554691580068) (lf 8265123222106065813544) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092566125297862) (lf 1004410480049553444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664461525) (lf 8560235087493820203028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1206988891270258698) (lf 927848737836482614) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 63225878470707) (lf 837765192095268910) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761493) (lf 1098983324385181746) (lf 1761493) (lf 1761493)) (node (lf 1007727) (lf 7231970447087142141994) (lf 1007727) (lf 1007727))) (node (node (lf 1761431) (lf 7084306414808068325404) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 8265069192104676802624) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564942032) (lf 1044957723190165586) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162411) (lf 8560235109484052758588) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 7084324435803647606824) (lf 319523) (lf 319523)) (node (lf 581699) (lf 860268902083624972) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 9003001974662858768392) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 954870334929666092) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 783720900679024684) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 105014500982822) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 9002776810074652622884) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171591) (lf 1135014320964337722) (lf 1171591) (lf 1171591)) (node (lf 64325255864371) (lf 8265006131814288850990) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 1004410481660166204) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958111) (lf 7305757427780161077298) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 8043555121041219354652) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 9150566958536455831630) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 8560235113882099269700) (lf 3522875) (lf 3522875))) (node (node (lf 774711505958748292) (lf 9150368779262130241576) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 963883583311200390) (lf 909832137485139980) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925293) (lf 846753699786588172) (lf 1925293) (lf 1925293)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 864786796906020910) (lf 4765048839) (lf 4765048839)) (node (lf 103915460059301) (lf 8043600165833586163756) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327135158341) (lf 1044957720237375526) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 7674692301558441803812) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 1135020368882270286) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 1135009369000722484) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057693) (lf 1004418178778546244) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 891820483057057848) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 1134992876326256668) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 9298167937122211463254) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241477) (lf 8560054936911655288840) (lf 15638241477) (lf 15638241477)) (node (lf 3162443) (lf 9002947967751213940810) (lf 3162443) (lf 3162443))) (node (node (lf 127005875314855) (lf 8264961092519480180776) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 1004396185324437524) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 8560027921910960783380) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 878301993364799516))) (node (node (node (lf 1384585) (lf 1135002774548742190) (lf 1384585) (lf 1384585)) (node (lf 1071961176664260774) (lf 9150512896649229615148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832803989) (lf 1098983323848310826) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227619420) (lf 8560280132286187012132) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182981046450943836164) (lf 1008926174237950042) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 1008926169741606964) (lf 66524279136309) (lf 66524279136309)) (node (lf 9298167940976811344028) (lf 1044957722384859206) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3277077) (lf 1044956066809086008) (lf 3277077) (lf 3277077))) (node (node (lf 188431) (lf 9298113862040845713436) (lf 188431) (lf 188431)) (node (lf 516151) (lf 122604673761288) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 7305793433487435923464) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 57727112241161) (lf 9150449844055423057960) (lf 57727112241161) (lf 57727112241161)) (node (lf 1810641) (lf 990896931314827284) (lf 1810641) (lf 1810641)) (node (lf 16309182643) (lf 1044916484390191124) (lf 16309182643) (lf 16309182643)) (lf 878296496611885096)))) (node (node (node (node (lf 1597579) (lf 107213658914856) (lf 1597579) (lf 1597579)) (node (lf 127554691563656) (lf 9298167911833444024360) (lf 127554691563656) (lf 127554691563656)) (node (lf 8781650092016033906830) (lf 1004413778584485924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004498644) (lf 9003056024455457079316) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537246853) (lf 1008913531129298998) (lf 10537246853) (lf 10537246853)) (node (lf 92487031319405306755432466) (lf 1116988373152989230) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711950549) (lf 122608700391480) (lf 16711950549) (lf 16711950549)) (node (lf 2105595) (lf 7305793452179133595690) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 8264898035527627112476) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 954868681635692608) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 1044957723861254236) (lf 876647) (lf 876647)) (node (lf 3211569) (lf 9003056046445689634876) (lf 3211569) (lf 3211569))) (node (node (lf 1368227) (lf 8043555127638289121320) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 860278797688422412) (lf 1630403) (lf 1630403)) (node (lf 136355080077480) (lf 738667308461096972) (lf 136355080077480) (lf 136355080077480)) (lf 3277173))) (node (node (node (lf 10000343173) (lf 1008913530458210348) (lf 10000343173) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 837764092583641132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410819158163) (lf 882810541465698342) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306077753) (lf 7305712384087305895972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 981891934036115520) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 8043735274921919152174) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 1004418178241675324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 9002893911361545863218) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 783712100559470620) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977645) (lf 8265105231896812109908) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990851) (lf 6936714436824497684488) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 9003056050843736145988) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 864783491727261736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436399685) (lf 1004418175020449804) (lf 5436399685) (lf 5436399685)) (node (lf 138554170441900) (lf 7674692288364302270476) (lf 138554170441900) (lf 138554170441900)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 954858789453594670) (lf 13355835527) (lf 13355835527)) (node (lf 12684992683) (lf 7822257251347178405932) (lf 12684992683) (lf 12684992683)) (node (lf 51132995510293) (lf 105014769418282) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 7305793448880598712356) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 981901280086278228) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796951) (lf 1116998268757737524) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832853205) (lf 1044942878508122180) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 1044942872669356088) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 9297996768450533867548) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557073053) (lf 1135030259722092640) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876133) (lf 882780298319167496) (lf 1876133) (lf 1876133)) (node (lf 3440975) (lf 9002956978249003581520) (lf 3440975) (lf 3440975))) (node (node (lf 8486285992611741450374) (lf 7084387486198430908456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519691862294538) (lf 122605479067668) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 9002758786880050085908) (lf 1990771) (lf 1990771)) (lf 954852741669879836))) (node (node (node (lf 5033517067) (lf 107215269134388) (lf 5033517067) (lf 5033517067)) (node (lf 4362461229) (lf 954857686519414828) (lf 4362461229) (lf 4362461229)) (node (lf 134705007206549) (lf 882810542271004722) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020102025498824769596) (lf 1044926379994841126) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10182981059645553156100) (lf 1135026965952036954) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35737953542185) (lf 123152819290164) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 1004423676739420234) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 7674728343549600366652) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 8265123215508996046876) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 891817738707189768) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 8560172030501967134728) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 31338833158153) (lf 927833889731887144) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832672909) (lf 1098983322371915796) (lf 14832672909) (lf 14832672909)) (node (lf 68727597867109) (lf 7674728321559367811092) (lf 68727597867109) (lf 68727597867109)) (lf 107213658423336))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307491728326696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 8265096200508301541416) (lf 7046766601) (lf 7046766601)) (node (lf 44535523139655) (lf 860285396368900132) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434528969722038816768052) (lf 7674737328758622568468) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11476787339) (lf 123158389325876) (lf 11476787339) (lf 11476787339)) (node (lf 4362444841) (lf 9298140892434703007788) (lf 4362444841) (lf 4362444841)) (node (lf 12617996332616565440534) (lf 1004417078058942514) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549853) (lf 8560181054193896308774) (lf 16980549853) (lf 16980549853))) (node (node (lf 14295408773) (lf 138551552344176) (lf 14295408773) (lf 14295408773)) (node (lf 11511308769138242388008) (lf 7822284278442500816950) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1843297) (lf 1004423677142073424) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 7748524327043827548220) (lf 3227941) (lf 3227941))) (node (node (lf 1564815) (lf 9298167905236374257692) (lf 1564815) (lf 1564815)) (node (lf 8657575993) (lf 1004418174752014344) (lf 8657575993) (lf 8657575993)) (node (lf 8121098345) (lf 8560181037701221892104) (lf 8121098345) (lf 8121098345)) (lf 3539297))) (node (node (node (lf 872488965) (lf 783720904101576748) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 6715398563727063498796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7584096337) (lf 1044940127917113380) (lf 7584096337) (lf 7584096337)) (node (lf 8121147447) (lf 6936741473815424745508) (lf 8121147447) (lf 8121147447))) (node (node (lf 1417357) (lf 927848738104918074) (lf 1417357) (lf 1417357)) (node (lf 1089973376620322978) (lf 819750797209681966) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 122609640030264) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 8560226092389193351210) (lf 2056439) (lf 2056439))) (node (node (lf 1220745) (lf 774704901304713244) (lf 1220745) (lf 1220745)) (node (lf 9224227823600260169882) (lf 1135012667536048192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1099005867393450088) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 9002902928456405270596) (lf 3424565) (lf 3424565))) (node (node (lf 88253503491431971867082756) (lf 783718697629237288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369674949) (lf 105012756152332) (lf 15369674949) (lf 15369674949)) (node (lf 2056427) (lf 8560027917512914272268) (lf 2056427) (lf 2056427)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 1135014320024813612) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 94565516607532) (lf 3020251149) (lf 3020251149)) (node (lf 8929188018558074372242) (lf 1004413778718703654) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710125199416) (lf 936838887815708708) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14026907785) (lf 1135014321366990912) (lf 14026907785) (lf 14026907785)) (node (lf 64325524332597) (lf 864791188308672564) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057755) (lf 891820491177246788) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 8560280139982768406578) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 864776894657495068) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 1008922872280514644) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 9002749773083725561864) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 9002947965552190685254) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952419553314) (lf 92366493351976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047012361) (lf 1098983321835044876) (lf 7047012361) (lf 7047012361)) (node (lf 7449927759) (lf 8560181039900245147660) (lf 7449927759) (lf 7449927759)) (lf 13086654499))) (node (node (node (lf 1122313) (lf 981891932828155950) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 8043645201829859950636) (lf 12684992653) (lf 12684992653)) (node (lf 16443416787) (lf 1004411579963850794) (lf 16443416787) (lf 16443416787)) (node (lf 16980598971) (lf 7674737337554715590692) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 1117009268907638868) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 981901273039798324) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 936857586962661446) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 1044943972181000248) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 8043708243428550230044) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1135012671898730668) (lf 860277697908342792) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047274567) (lf 1044909887320424456) (lf 7047274567) (lf 7047274567)) (node (lf 3277139) (lf 9003056064037875679324) (lf 3277139) (lf 3277139))) (node (node (lf 31338833174565) (lf 9150422822457658785832) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027415693) (lf 891817739512496148) (lf 14027415693) (lf 14027415693)) (node (lf 16577896691) (lf 8560090972305744085012) (lf 16577896691) (lf 16577896691)) (lf 981891931620196380)))) (node (node (node (node (lf 1335429) (lf 954855485616971816) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 8265105207707556298792) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 860290893927120932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576213) (lf 8560226080294565445652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1155085) (lf 138551552344116) (lf 1155085) (lf 1155085)) (node (lf 1369129474180087848) (lf 1116987273641852972) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14430036119) (lf 1004423675128807474) (lf 14430036119) (lf 14430036119)) (node (lf 9445872513900345000124) (lf 9003001991155533185062) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237139) (lf 756690502795198492) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 9298023806540972556346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 1099000918584492112) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162407) (lf 8117477222917199183932) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 774711498374479912) (lf 6509830173) (lf 6509830173)) (node (lf 17181450430) (lf 1044957718224109576) (lf 17181450430) (lf 17181450430)) (node (lf 136904835915945) (lf 8117513223126915891208) (lf 136904835915945) (lf 136904835915945)) (lf 3506539))) (node (node (node (lf 1409392645) (lf 878304193461829676) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 7822203208151649861676) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843409) (lf 860280998456541222) (lf 1843409) (lf 1843409)) (node (lf 16712130775) (lf 7748398213060121411620) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723143) (lf 1008913531397734458) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286643) (lf 7822284274044454305838) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 134153237332024) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 1044932977064607794) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 7600833263271384809500) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 8265105228598277226574) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 7231754255613330292744) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 8560226106682844512324) (lf 3277113) (lf 3277113))) (node (node (lf 88255274414894044026257412) (lf 7822203205952626606120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302181895) (lf 1004410478438940684) (lf 5302181895) (lf 5302181895)) (node (lf 16846250155) (lf 7305676342096147333132) (lf 16846250155) (lf 16846250155)) (lf 3219847))) (node (node (node (lf 1105927) (lf 878301994572759086) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 7600878308063751618604) (lf 3020201997) (lf 3020201997)) (node (lf 51132995625029) (lf 990896932522786854) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114409) (lf 1098968476816965668) (lf 16712114409) (lf 16712114409))) (node (node (lf 13959807112) (lf 1008919579315667022) (lf 13959807112) (lf 13959807112)) (node (lf 33538661720085) (lf 954865381221548084) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605853) (lf 936856487451033668) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 891816085010481208) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569869) (lf 1008892084880834588) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 9150566962934502342742) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 7231889363602151653384) (lf 6778560549) (lf 6778560549)) (node (lf 3424585) (lf 8560280150977884684358) (lf 3424585) (lf 3424585))) (node (node (lf 96218610196615) (lf 7084369471799921393704) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047094281) (lf 860278798225293332) (lf 7047094281) (lf 7047094281)) (node (lf 16040911055) (lf 7231862348601457147924) (lf 16040911055) (lf 16040911055)) (lf 783715955829489692))) (node (node (node (lf 11342520455) (lf 107214061568046) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 9298023798844391161900) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 990896932791222314) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298289549712696230074) (lf 8560226089090658467876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 117660831318102) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 981902372551442484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 990900782491205702) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 1098992666072973368) (lf 3326221) (lf 3326221))) (node (node (lf 270359) (lf 8043735265026314502172) (lf 270359) (lf 270359)) (node (lf 1135012671898615964) (lf 1004396184519131144) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16577798375) (lf 7674692286165279014920) (lf 16577798375) (lf 16577798375)) (lf 3424599)) (node (node (lf 2751782921) (lf 8043645199630836695080) (lf 2751782921) (lf 2751782921)) (node (lf 1663117) (lf 1004417076045676564) (lf 1663117) (lf 1663117)) (node (lf 16577880243) (lf 891794094777892884) (lf 16577880243) (lf 16577880243)) (lf 1116999920441557020)))) (node (node (node (node (lf 1335431) (lf 1008898686447255592) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 981877085260431400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8191291231262545068174) (lf 891817740586237988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298276040563618513108) (lf 9002956945263654748180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9887652997285959254020) (lf 954870335600754742) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92484965266054652776169490) (lf 864786790262145070) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16711950551) (lf 1099000916571226162) (lf 16711950551) (lf 16711950551)) (node (lf 1007679) (lf 7305757423382114566186) (lf 1007679) (lf 1007679))) (node (node (lf 12282159251) (lf 7822176177757792567324) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 927847083871420480) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 1098993770618060882) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 9002956967253887303740) (lf 3195179) (lf 3195179))) (node (node (lf 352291) (lf 7600833269868454576168) (lf 352291) (lf 352291)) (node (lf 614467) (lf 1004384090159480844) (lf 614467) (lf 614467)) (node (lf 128108541542568) (lf 9003056017858387312648) (lf 128108541542568) (lf 128108541542568)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 963877534184423468) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 9150368781461153497132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618214931) (lf 122606687027238) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 801730897383931940) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433743) (lf 927848738507571264) (lf 1433743) (lf 1433743)) (node (lf 33538661834789) (lf 864786793483468846) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855819) (lf 1004411581171810364) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 9002857882564526833714) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 8264916049926136627228) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 9150593980134220103758) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 6272631650169745866760) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 9002956971651933814852) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284316102818) (lf 9297942731852075089960) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1035941177349128326) (lf 936853735249412108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2072805) (lf 1044912086343680012) (lf 2072805) (lf 2072805)) (lf 3441021))) (node (node (node (lf 11208302727) (lf 878307492130979886) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 8264961094718503436332) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1098983323579875366) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 8117414159328276348964) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 963886881576763476) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593222676) (lf 954868679756480564) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725718556701) (lf 990899676335603775) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050817) (lf 936856480001851448) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280076) (lf 7084387479601361141788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399599773) (lf 1008926170815397978) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638241445) (lf 6936777487219280986120) (lf 15638241445) (lf 15638241445)) (node (lf 3244363) (lf 8117513259410799607882) (lf 3244363) (lf 3244363))) (node (node (lf 100617059360903) (lf 819747498674798632) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 860285395295158292) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211049) (lf 9002749779680795328532) (lf 7584211049) (lf 7584211049)) (lf 878304192388087836))) (node (node (node (lf 1138699) (lf 1135014320159031342) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 7896161321232462676012) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416773) (lf 122607492333618) (lf 16443416773) (lf 16443416773)) (node (lf 14020102025499227619388) (lf 9003056033251550101540) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10182981059645553156114) (lf 1008926176385433690) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737953558569) (lf 119854284357684) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 1098987173548294214) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 1098999263142838328) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614215221262) (lf 8043744272225569259548) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516143) (lf 1004406080123928584) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 7674728314962298044424) (lf 16040911015) (lf 16040911015)) (lf 3490139)) (node (node (lf 3825541157) (lf 9298023796645367906344) (lf 3825541157) (lf 3825541157)) (node (lf 14832771213) (lf 1004423673115541524) (lf 14832771213) (lf 14832771213)) (node (lf 9224480056519836713138) (lf 1098959680723943444) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 783718705078321192)))) (node (node (node (node (lf 1335443) (lf 1116985077504344104) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1116985074618597416) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 945860936114782244) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980628) (lf 747687701855387684) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11610988677) (lf 107214598438966) (lf 11610988677) (lf 11610988677)) (node (lf 102816619585683) (lf 1135002771930906670) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843413) (lf 108864469516344) (lf 1843413) (lf 1843413)) (node (lf 2105591) (lf 7674728333653995716650) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 756690506821730332) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 963875880890449984) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1098999263142838335) (lf 942183) (lf 942183)) (node (lf 3162419) (lf 7674737355146901635140) (lf 3162419) (lf 3162419))) (node (node (lf 1400995) (lf 8264916056523206393896) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1004393985764278284) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 6936714439023520940044) (lf 1925227) (lf 1925227)) (lf 3309941))) (node (node (node (lf 11074084997) (lf 94568939651116) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 864785690750517292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 1004410480183771174) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515496) (lf 8560090981101837107236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892968591) (lf 1008913531800387648) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412517) (lf 954858786031042606) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 1004423675799896124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 7674737345251296985138) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 7084333436405832597532) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 8265123246295321624660) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990819) (lf 7231862342004387381256) (lf 1990819) (lf 1990819)) (node (lf 3473729) (lf 7748542346939895201862) (lf 3473729) (lf 3473729))) (node (node (lf 1368103) (lf 927833887449972776) (lf 1368103) (lf 1368103)) (node (lf 7047012421) (lf 990896930777956364) (lf 7047012421) (lf 7047012421)) (node (lf 1957999) (lf 7748479264659274694668) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 954870335063883822) (lf 11208417415) (lf 11208417415)) (node (lf 11611234445) (lf 8264979109117012951084) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045589) (lf 122606955462698) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 7674728330355460833316) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 1008922871206674467) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508531) (lf 1135012667535654964) (lf 65424767508531) (lf 65424767508531)) (node (lf 139103053766869) (lf 1044957722250641476) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 1098986069003108408) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 7822284264148849655836) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472877) (lf 1135043453861691504) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443547845) (lf 891787497708126216) (lf 16443547845) (lf 16443547845)) (node (lf 3457359) (lf 9003056057440805912656) (lf 3457359) (lf 3457359))) (node (node (lf 8486322021408760414342) (lf 7600896320263237877800) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 860290892853379092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 9002776801278559600660) (lf 7852679251) (lf 7852679251)) (lf 954870333855924252))) (node (node (node (lf 9597722763) (lf 113262784528436) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 9150539918246993887276) (lf 7583686701) (lf 7583686701)) (node (lf 134704470204565) (lf 1004410480989077554) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245757) (lf 8560136018197622521894) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537312403) (lf 123158389456992) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023605) (lf 1117015860944044084) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 1044946177043005514) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 8117450201319434911804) (lf 3522845) (lf 3522845))) (node (node (lf 1826971) (lf 9150566931048665137180) (lf 1826971) (lf 1826971)) (node (lf 1564847) (lf 1004411577682149384) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 9002893888271801679880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 57728185999397) (lf 9150512894450206359592) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613965) (lf 1099000914557960212) (lf 1613965) (lf 1613965)) (node (lf 68727597867093) (lf 7748515297854340235284) (lf 68727597867093) (lf 68727597867093)) (lf 819747502097350696))))) (node (node (node (node (node (lf 1106053) (lf 927833893154439208) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 954855487496159272) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 1004400584444756004) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676543674628493180980) (lf 7748524305053594992660) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11476885643) (lf 13087146036) (lf 11476885643) (lf 11476885643)) (node (lf 7583670313) (lf 1008900882047959084) (lf 7583670313) (lf 7583670313)) (node (lf 12618104422856248672278) (lf 945860937054306354) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549821) (lf 8560226090190170095654) (lf 16980549821) (lf 16980549821))) (node (node (lf 954848892909928580) (lf 1135043458626453624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 9150449851752004452406) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695248) (lf 1044949475577888848) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3260709) (lf 8117459208518689669180) (lf 3260709) (lf 3260709))) (node (node (lf 1826959) (lf 1116978477548830748) (lf 1826959) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 990896930509520904) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 9002902895471056437256) (lf 66528037642281) (lf 66528037642281)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 878297596391964716) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622626) (lf 6862972516317008347180) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15101206735) (lf 1044957720103157796) (lf 15101206735) (lf 15101206735)) (node (lf 7986667575) (lf 7231889378995314442276) (lf 7986667575) (lf 7986667575))) (node (node (lf 11611119757) (lf 954870335869190202) (lf 11611119757) (lf 11611119757)) (node (lf 1089971177395601554) (lf 9150404811357684154414) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 122610311200824) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 9003001993354556440618) (lf 2056431) (lf 2056431))) (node (node (lf 10067542152) (lf 6715389547731715719196) (lf 10067542152) (lf 10067542152)) (node (lf 1548349) (lf 7896161339924160348238) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 6051162634893771505672) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 8117477227315245695044) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414894044227608610) (lf 6862972514117985091624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026937276495052932) (lf 122604942196748) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925323) (lf 765688906225369100) (lf 1925323) (lf 1925323)) (lf 3506553))) (node (node (node (lf 11074183301) (lf 95668450787374) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 1116987273641361452) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206032956583854226) (lf 1004417077253636134) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130805) (lf 945846087204667428) (lf 16712130805) (lf 16712130805))) (node (node (lf 9530605704) (lf 954876383787122766) (lf 9530605704) (lf 9530605704)) (node (lf 31339638464533) (lf 954863182198259764) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555816989) (lf 1004411581708681284) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 9003001997752602951730) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 954848888547082268) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 9298167936022699835476) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258149) (lf 747672308692598792) (lf 7047258149) (lf 7047258149)) (node (lf 3260741) (lf 8117513257211776352326) (lf 3260741) (lf 3260741))) (node (node (lf 88859811084653856798556166) (lf 1116985074618105896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094341) (lf 1099000914021089292) (lf 7047094341) (lf 7047094341)) (node (lf 7449731119) (lf 8560226075896518934540) (lf 7449731119) (lf 7449731119)) (lf 107215269134371))) (node (node (node (lf 1188972292462395396) (lf 1008901984982138926) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 846771849111306380) (lf 8265006130714777223212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916693) (lf 1004413778987139114) (lf 14295916693) (lf 14295916693)) (node (lf 16846315707) (lf 8117459195324550135844) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 1135023667417153620) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161190) (lf 1008922871206674484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 1004417079401119814) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 1098987168514752568) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651873428) (lf 8265069172313467502620) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1135012671898730652) (lf 1004392885984198664) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 1098953083654176776) (lf 7047274535) (lf 7047274535)) (lf 3342675)) (node (node (lf 22542605918217) (lf 7600923341861002149928) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663173) (lf 1004411578487455764) (lf 1663173) (lf 1663173)) (node (lf 16846332147) (lf 9002812830075578630164) (lf 16846332147) (lf 16846332147)) (lf 1008895937198424092)))) (node (node (node (node (lf 1597573) (lf 954870334661230632) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 963862686750916648) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 1004406082002976804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 9002947938064399990804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1206980094170578948) (lf 878304194132918326) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466419) (lf 1135001672419770412) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1044940128856637490) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056887) (lf 846770192461004842) (lf 1056887) (lf 1056887))) (node (node (lf 1237127) (lf 6715371533333206204444) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 8043735281518988918842) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450596896) (lf 990907379560972370) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211559) (lf 8560226102284798001212) (lf 3211559) (lf 3211559))) (node (node (lf 6510092321) (lf 6715389554328785485864) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 1098983321566609416) (lf 1597507) (lf 1597507)) (node (lf 136904835899561) (lf 9002956938666584981512) (lf 136904835899561) (lf 136904835899561)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 878307491996762156) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664843) (lf 7895990184446622285868) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 860285396503117862) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 8117333094534983532580) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 107214866874426) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579237) (lf 7896071250339426730030) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 134155384815672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 1098976173398360114) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 7822194192156302082076) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 963883577471844430) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 7305541231908302716936) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 9002947964452679057476) (lf 3359035) (lf 3359035))) (node (node (lf 95119098552453) (lf 8264925063722461151272) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834057990151) (lf 891817738975625228) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 7674611223571009454092) (lf 15772246187) (lf 15772246187)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 837765199141748782) (lf 2617319431) (lf 2617319431)) (node (lf 4094009357) (lf 7822239236948668891180) (lf 4094009357) (lf 4094009357)) (node (lf 64327672045651) (lf 1004423674323501094) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018089) (lf 7231970443788607258660) (lf 17249018089) (lf 17249018089))) (node (node (lf 13959790728) (lf 113262784806990) (lf 13959790728) (lf 13959790728)) (node (lf 64325524299813) (lf 102262098051124) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057749) (lf 1004417079266902084) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 1044938474622779448) (lf 8657838145) (lf 8657838145))) (node (node (lf 85835946946058649289785356) (lf 85769423585308) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187757) (lf 9298140915524447191126) (lf 106115557187757) (lf 106115557187757)) (node (lf 1908965) (lf 7305676339897124077576) (lf 1908965) (lf 1908965)) (node (lf 3457353) (lf 9003002008747719229510) (lf 3457353) (lf 3457353))) (node (node (lf 127005338443943) (lf 7822239234749645635624) (lf 127005338443943) (lf 127005338443943)) (node (lf 1477237857751449608) (lf 1004393986301149204) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040911023) (lf 7305649324896429572116) (lf 16040911023) (lf 16040911023)) (lf 878297595318222876))) (node (node (node (lf 1122437) (lf 1116988376039227438) (lf 1122437) (lf 1122437)) (node (lf 131403384971431) (lf 8265069181109560524844) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804037) (lf 1004423674591936554) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 9002947946860493013028) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 1117010368419266646) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 1008923970718318644) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053717661) (lf 1004423676470984774) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178773) (lf 1044950569250865208) (lf 3178773) (lf 3178773))) (node (node (lf 270351) (lf 8265096193911231774748) (lf 270351) (lf 270351)) (node (lf 532543) (lf 1004400582565707784) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 8560136001704948105224) (lf 15638257863) (lf 15638257863)) (lf 3490135)) (node (node (lf 7046766631) (lf 8265006128515753967656) (lf 7046766631) (lf 7046766631)) (node (lf 1712325) (lf 945860935041040404) (lf 1712325) (lf 1712325)) (node (lf 16846315731) (lf 936830091722686484) (lf 16846315731) (lf 16846315731)) (lf 1135014318951071772)))) (node (node (node (node (lf 1597575) (lf 1008913530189774888) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 1008898683024703528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125297806) (lf 1004411579561197604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135043461982863588) (lf 8560280123490093989908) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11610988683) (lf 963877534855512118) (lf 11610988683) (lf 11610988683)) (node (lf 92487031319406406334308386) (lf 954858784151732270) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1843415) (lf 122608163455032) (lf 1843415) (lf 1843415)) (node (lf 974959) (lf 7674692304856976687146) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 7895963154052764991516) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 8043735284817523802176) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 1099000918718709842) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 8560280145480326545468) (lf 3244331) (lf 3244331))) (node (node (lf 417827) (lf 7822194198753371848744) (lf 417827) (lf 417827)) (node (lf 680003) (lf 860277698176778252) (lf 680003) (lf 680003)) (node (lf 1117020816129425576) (lf 6936642381429482881036) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3506545))) (node (node (node (lf 4630814725) (lf 981891932693938220) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 9297942734051098345516) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 860290894061338662) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 6936777502612443775012) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695887) (lf 954870336271843392) (lf 1695887) (lf 1695887)) (node (lf 33538661834773) (lf 9150449847353957941294) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 909832140706365500) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1827007) (lf 7674728338052042227762) (lf 1827007) (lf 1827007))) (node (node (lf 14698127515) (lf 774704905331245084) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 1117005965339525198) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 6567779555349635563528) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 8560280149878373056580) (lf 3375425) (lf 3375425))) (node (node (lf 8412490009117514285188) (lf 819747494782468136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 1004417075508805644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876141) (lf 7231970430594467725324) (lf 1876141) (lf 1876141)) (lf 3506557))) (node (node (node (lf 13355786375) (lf 927837191689322542) (lf 13355786375) (lf 13355786375)) (node (lf 11611234469) (lf 819749697698054188) (lf 11611234469) (lf 11611234469)) (node (lf 64327135158293) (lf 1099000915765919782) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615723) (lf 8560136017098110894116) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570453523) (lf 981901273039798307) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 963875879145439284) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 990899682979577924) (lf 15101305051) (lf 15101305051)) (node (lf 17249018049) (lf 945863679390810168) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736230924) (lf 8043618171436002656284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 9298167939321234718810) (lf 139100906021037) (lf 139100906021037)) (node (lf 2007269) (lf 9002812823478508863496) (lf 2007269) (lf 2007269)) (node (lf 3342667) (lf 9003002010946742485066) (lf 3342667) (lf 3342667))) (node (node (lf 6715398561535624495238) (lf 9150404808059149271080) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 1004400583371014164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584161873) (lf 7231871355800711905300) (lf 7584161873) (lf 7584161873)) (lf 878307490923020316))) (node (node (node (lf 2885787659) (lf 107214597963828) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 8043735273822407524396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295802005) (lf 860290894866645042) (lf 14295802005) (lf 14295802005)) (node (lf 114852675792889672658288700) (lf 846767993437749286) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981059645083369476) (lf 119859854573658) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 1117012562409111604) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 1099005860212703288) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 8265105201110486532124) (lf 1269911) (lf 1269911)) (node (lf 1581247) (lf 882810539452432392) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 7748515291257270468616) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 2751766537) (lf 7822347321140702724136) (lf 2751766537) (lf 2751766537)) (node (lf 1712269) (lf 1044940126843371540) (lf 1712269) (lf 1712269)) (node (lf 2007157) (lf 8560136008302017871892) (lf 2007157) (lf 2007157)) (lf 878297596123529256)))) (node (node (node (node (lf 1597587) (lf 1116999921246863400) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 1134999473396514856) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223439) (lf 1004418176631062564) (lf 6510223439) (lf 6510223439)) (node (lf 1135043461982748884) (lf 7674593222366639472676) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1155205) (lf 1116999922186387510) (lf 1155205) (lf 1155205)) (node (lf 133603213631667) (lf 6863008546213539004462) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040021) (lf 122608834625592) (lf 2040021) (lf 2040021)) (node (lf 2105583) (lf 8560172049193664806954) (lf 2105583) (lf 2105583))) (node (node (lf 10134659209) (lf 9150341751067296202780) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029098) (lf 981890279399964736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 1098999268176199772) (lf 942187) (lf 942187)) (node (lf 3195187) (lf 7748524331441874059332) (lf 3195187) (lf 3195187))) (node (node (lf 1466531) (lf 774711502401011752) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 860280996711710732) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 7231862344203410636812) (lf 7181262891) (lf 7181262891)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 107213927350316) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 927836086473228332) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 891817740720455718) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 9002812838871671652388) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9597722761) (lf 105564055928896) (lf 9597722761) (lf 9597722761)) (node (lf 64324987412501) (lf 1008901981559586862) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 1044940129527726140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 8117459203021131530290) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 783712104586002460) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 981901274516242516) (lf 68723839311925) (lf 68723839311925)) (node (lf 1597603) (lf 7305649318299359805448) (lf 1597603) (lf 1597603)) (node (lf 3506497) (lf 8117477228414757322822) (lf 3506497) (lf 3506497))) (node (node (lf 30239724216359) (lf 954855485616848936) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294601) (lf 1004423672578670604) (lf 4765294601) (lf 4765294601)) (node (lf 7584211023) (lf 8560136003903971360780) (lf 7584211023) (lf 7584211023)) (lf 3408255))) (node (node (node (lf 13355901063) (lf 963865988708352046) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 7600923344060025405484) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 860290894329774122) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 8117450188125295378468) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 1008922875703066708) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 963883575726948404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 1098986074036666436) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 936857579513495608) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730837) (lf 8043645193033766928412) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 860264503768612872) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547813) (lf 936823494652919816) (lf 16443547813) (lf 16443547813)) (node (lf 3490127) (lf 8560280157574954451026) (lf 3490127) (lf 3490127))) (node (node (lf 8486322024707295297670) (lf 7896044225443127574568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 1004406080929234964) (lf 14698537163) (lf 14698537163)) (node (lf 7852679219) (lf 7231925398996240449556) (lf 7852679219) (lf 7852679219)) (lf 963877533110681628))) (node (node (node (lf 10403029131) (lf 116561319460916) (lf 10403029131) (lf 10403029131)) (node (lf 4362461225) (lf 963864885774172204) (lf 4362461225) (lf 4362461225)) (node (lf 9003002017000365523092) (lf 891817741525762098) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980598973) (lf 7748515307749944885286) (lf 16980598973) (lf 16980598973))) (node (node (lf 14295408787) (lf 1117015865977405536) (lf 14295408787) (lf 14295408787)) (node (lf 66524279119913) (lf 1135030259721961524) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 1044957722653294666) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 8560172059089269456956) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 9298140883638609985564) (lf 1237135) (lf 1237135)) (node (lf 1581121) (lf 1004413776705437704) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 7674737322161552801800) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 57727112224777) (lf 9298086847040151207976) (lf 57727112224777) (lf 57727112224777)) (node (lf 1810573) (lf 860278799299035172) (lf 1810573) (lf 1810573)) (node (lf 68727597867061) (lf 8117450179329202356244) (lf 68727597867061) (lf 68727597867061)) (lf 878301994170105896))))))
set_option maxRecDepth 524288 in
private def p26036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1236fc6df00091b6e36d80048df3063427a850d0ef61ecc37c812b02a61ec432d86770ef21ef439782bf06190c2e1b8830a861b0dc4186430f86e20c3a256c4f70959120e27c8482890f13e4243448589f21212244c4f90911102e27d840a881f13ec20743d7872a0f5a1edc39507b510de1cb84368a1713d4285450789ea141a284c4f50a1137660c78dd8874f0e641d34f9989fe3e62808c19b202140261bc90089ffb028c7fe5015873e40527f1c1991fc53fc62cf8ff09f9317cc7e44fa587223e927d1c19f1f453ed61b88fb4a03b154c7c34f7b89c63dea139c37d04e506e60cc81b8836706640d941b5833206d220dc503083508d60ce82348473067411c4237833a08da25bc4ff096d0f861ce83e0960f067c58344158a061052209c50308251066281841885cf0dec17342eb86f60baa176c37b05d911061cf8440864b0de4192431f86f20c7a18ec379063907760cd81dc83b3066c0ec41df8336077a11dc19d04750a8e0cf82a2854f067c1534449873e1122221c39f0885075e0cd81d6876f0e6c1db448f8a02123a172c37b05c90ba61bd82e88557067c15542a5833e0a92154c19f055108f60ce823c876b0e6c1da43b187360ec21d9c39b0765111e1cf8446897f13fc25f44bb89fe12ea25cc4ff097112f627f84bc8a2713f428943b987360ee280dc55b2039403e1cf900e8a7f14fc80d50478abe3f2a7f6c1991fd93ec60cf8fb09f4f0dec7d35045819a01640ed427583ae07742ba82748deb1ddc37a80f6a08714bc30b476f8f061dba394c7a50e51376e09a81629baf375c6ed50419fca1e7281fc5790ae219421dcc0610af60ee281ec0bb0172008281dc00f0a5206da73fc37b0c5e04441744dd989ea1b3c2854445873e11126ebcdd71bb2117c73f4dd788ae114c6eb503988ae3cc281bc45f08ae3cca81ac13f01620622819c6c709f240b421887710ee61ef43d987790ed6142c0b68486a063153c2cb502f831a1e140a986fd8e861bf2816c12f0cba10c4256450f89ea143a1d3c03f074d40ae28084fd094540a61bd811105c9409e0c684d1204b13d4363850b0c7a408e3be87a38f4a1e8a810c4f5031a13442854e898ae2164a6c6c5611b193a0e70c8f3908aa3d82222c5f30889376e6ed8e8908aa3a0a80fcbfd1a2e11546704f159bf23c5422a8f00888b03a42224dbd9b7a365c22a8db6a03b010c13181b6a03714c400b81dc86430de4190501982ee049a38cc7350e31405e0c18126a02b037c2235013a01a404602a81dca01f13fc2808440a01b15e42ba86b88533065c14c500b873e037c22250098cca0c82803c39f08891b8e3bb86e2a00b04441755003873615bc1da50019e4a3ca42028f2e9fff066c2b881d89ffb0d642788ff886470de41914ffb86f219941914ff9826a05a27fbc6bd0bfe19da7fac0a1019509de1be827687130ddc1c441bb8332157c0dd4225832a01dc11246d98b9e172c2a0438d8db20e327f9c6bf0ced3fc60ca807b04553fbe0cc825f1fc51d263bb87489fdb158402581b89fd7157c30b4fe981aa00cc16984571f3e3f9e7cd80f69fcb1ddc37a4fe3808606ea7f0c5570d0e185a7d7c68908e218626c9c39102923e947d7874b0def1cd437b4d8d809606da6bccd8d1b26114c6bc466d8a5a14bc3364f798af63de27efc0ef02a5197e2a785710cbd3f7636c838a9fb702d40654fd986be3f5e36a838a9fab1b0c1c34fd38e3a1bba7e8c65f0da21ae27e7c39b0a0614041dc4fcd80f608a238ec7ab0e393f2e0cc80470371032605b80c89f9303a422442df86e60b7a7e3c555036d0a860108f7d05420ba27e2c043036d046e280811b004204c40c44fc389ea14340a88fc18ef619863d986f88cbf198432f85409f7f02d406641b7833206da0edc19b03b53de60cd8f789f7b0ddc36b838c9f770ddc1c64fb9825a12ba20bc503017a105a7dbc73f0f031e0c3c04fb58cba04bc1864fb389fe0de433586b89f6317cc07482a69f5f0afc22f80d301f13eb62a381aa9f5707e412081a89f5307e40d44fa78c6e047417447538ea61eac3a2411f823e06227d2c549006a117c1d14fa38be219ac1544fa188ae035407c4f9f8a960b4c0d646ff831a05d428586ff0f7a1de27cec0f91f371c1c379c78f0de53e6633184ba9f2f164406dc6490c9e1ae206cc0db01b2062220bc5d1082d3e561be82749eeb067c7ba4f938a06105a7c8c7ab0ea53e3e08881888e271eac38947658226062236ec6dd0ec93e362b08f828e1f1c3c3d6871e9f171eb4387427186fa09c27c4c70f0f5a1c527c3c4771f091c363d5870c9f0b0e641d347178f3e1c5a7c1c19903753e0606f8467020d3dfe04d81648237045c08d80209efb046408a8020821b043c086802087170ddc1c54f7b8cc604dc25d4f7980c207727bbc72f0f7a1eba583c0dd054d187e03580710041186630f85270c31275e58382fd05de0bec4eb4b079eee2c1c17889f29eef0bcc17f89cc9eeb03742f582a69edf04d40998f709edb05e40b441a9832206a271fc19b0a5e0a7c0ef4e379c7e3db471b8e59055e3ad271fcf6f058a0ab41608e3e9ee71a8c34d8135064138de15982c91c6d3db67b78f6c9ee30374010853b05513dbe7b782b9059e38d27b7ce4d056a3aba7b6ce411d520af47684f6b80b201740c44f698082041a7b3c18f070d) (q (ReplayFast.packedGroup 6 0x123a2f6c5f10bd93bb66f78eed05a6391284fc021207a427a86fc03303494376311863ca11302bc84450db898a1964360818d20fe0d2c85450d9814605a225dc1410cd612ea855c6c12155435e05880b30041422e099813120bb01bc84546d38da6417286ac12b0cb60c327fdc3571ff541e61a6821f20f1434e38586e0a1a3134c50550cf9f5619ea866d0cd040a07dc72550cd9aca07e469c46978efa1dfc3d187930c861a5c2ec50cb8b22086a59bc425166d25a6212841f12d143260c6812d098e05560aa850aa18f063426890258bfa4092862c4c509a624ca861c5851441430608e848ea17f196483040e78c4618fa071c0e701c6062285ec379026a062285dc13506452cd62108b34a173028c0674b37883e2cda850c10b214142de2c88216a16b0204859c5a90471402609a90088b37049410b45998b32148c2cd40bb8176075413b50b181fe041401050a58ba242922d6c5ad04751d763ae877ea15f029c1aa8ff8a15b037415150ab8a1642a67d58676a0c31b0483050a7873e0e7425c50a5817a09da850c62705bd0f7e1ef90a095fb2bf43ad50a382760622850c69b0d3e12f40bc8f928df3134c37c509f845e3e5284ec1790979426e0e5827304e21ab40bf82eaa0d315ec03083b6a00b0d3c8344b01817a401204ec09d1601426605180c8a12f08c419150959f56142a849c1790199424623e8f84a11f02c4065508d807a41de2ad8f8295b71dcc3bd411b8ed21de4287409b8136046a54dc12b20ed291e09881330041271e09c8188813b027456d828b05120a0c4e38a47153641d60529074a0ef0ce483b508b80d20082844c5c7081917b62f686b8a10f011c0dd5085808e3e0a841c73f0f02143a83dc13520f542063a683cea0ff134c3608372a0d30e2c116869b0d3e0c8c0bc9068a0f708b483486a7064541e609590778cb60c3a04ec09d071141b62d48236a0b315747c24daf849a36ba3b2c5010ec93f5633c878f0e713df63a7877e9607040407e802095fb1db4244472b826e416204ecb01013a028c83c809d06b6291c7ea80a304fa41da273c6d309ce412204ecb010e56291c1448adb013a3eea57bc27104ee172c11d409d8e56291c04e86d505122b6a568c70b0e9525460399071111705fc09348899efa0baa395c09d06ba41ec5804657815e103a04ecb0312a241b457e8ad1148e0db41b5809d1601195633584be813b109419384d306ee1b040c683730efa1dec3bf87290f1e1e4c33c867b0d221a4c32b86590caa176457b827d09fe050454d80b5031204242a1837f111622242c087010e560274564c277060b1a7c7dd409d9faa07840de81cb15920c141704097813a025c0104ad195a22c0283ec3ab0c4e042c2444ad192a22c0c8368afd15a241ee052907995b63f541419077953641d605a907180e6031a568cfd5069e2b4483880a520e701cc06750718cb6134c360818d064e1074830506f82220ba2836cb0120da0e341b6506d871a2b6c21680a5019602d41418a9aa0d7002c1535069845a3e5237ec6fd0f71419e05b80cc895f04bc2574ff5816a3fd2832c05503b5418e1f68f92a0c33eb41b9505f8ae2076a82ec4e70a2506d62ad81b4a0b704dc25e50358cb212ba7eac9c7160240d47ea505987be12f27eacb01138e3f545815057814e41560818164a0a702940654fd58d7e0a1c1458281148e2b6c54d80b5014a0d6c0658951083a10b457e84d3031a3f541b95051816e032a827c0b51f29413601e81b882ab3f040aa504b8b7e0eac2075049885a144a7b7c03d1edd40d6145828715b60d74523503387560f3a7cfc42d1f3d40b60968659086212b2809c52709ae1102802c5d11f293fa601e855b03713f563bd878f064e0d3c5688fcd8cb619e236ec6dd0e8d3f0e1a782a89f731df43b684869f5b19e47d5c78f0ef50e361bb838c9f3f13a428947198e321b827b8c0471edf15540dc4f678f0e1de26c9c03d03651cce18787330f091f0e07485f305510a861bd82a08dff13d437f4275833609d23e0c62320651efe1bd90048f7b066c80947bb831a3f0a3d9c19f1edd1ec60cf8f708f5b13fc81a47ab89ee40b232fc19b0cbd1e961b78fd48f3f06447f4479b806a364a3cac59f1f991e0e27b8fb88eef00cc7cf477583223eb2286c5471f550a560cb8294834b06440d24227832a089a115c195045508a60ca822887bb0e541ee437389ea1432170c37305c107260c981c8838b064c0e241c78326071a1ecc39507b106ae0c881aa834f06440d341ad832206b214dc19705350a5e0cb82968e870dbc7b3438786de0e1a1d1c391074512be27b84ae881b13ec20641758e8605d23a0c7430e811cce3a187328df71e0c37d475f8f061d7a3a8c7830ee91cd63c18750800b1cd4002470b8e6a1c2a376c7350dd91b7e3bb86de8dd71ddc37547938f2a1e4a3aec7950eb91d3e3ca874e8e4b1e94392476d8f4a1db23a6c7a50e991e3e3d987b08ee71ecc3b947318f661cc23c3c7bd0f0d1dc63de87708ed31ef43b447598f7a1d62397c7bd0e5d1c9e3de87268f1b1e3c3cd472d8f1e1cb23aac79f0ea91b9e3cf86e68e371eb438d47018f561c0236dc7ab0db51d863d587608d331efc34c478b8f861a623c4c7c10d311e1e3dd86988b431e342d045218f121482380c7870a411b863c5852082eb1c040ba40058dc2) (ReplayFast.packedGroup 6 0x32641bb912f028a024c5d5815d014e32c41c08a3c812744ac0494b8f80da0dec1be85711ffe083467a8ff1171d33d6036857121220efc7f88cf4a2670efc1e48ce496cb0efc5b25131806e00ac5b2512f88f2041a7f8c5511fe144b611f824120823182895c07700f231848868cc8a253099c2d4823c9fe319342c84c5b847e09048208c5a8e33167c38c8ff0a24742446629121224508ae389822aa24f0ef41e58b7aa22f445c647504186f20dec1be8237208208d2892c25705b5448e1e28b76a24308248734c25984a151c2a28c10984b336c2a68c24a23f194488ec63b013931fe88b8c7f182231ec1578c9898ff424463f9113984a0ef460a4c9d8bd2037c236900698ff424463f9113055e32a41de8c9ca2372e2c1de8b7aa20f0de41bb81f9197e2fdc34391070c39444e88b90912236444a63fd11721220af463f911b877a323a88cc2bd18f543e61bc837b06fa075c0ec801321f1445e1bc837b06fa0a94151852f0026077a88ac37906f6337c6268c7aa2270de41bd8c7f189a33d2888c0810479443e03b8090a21b0de41be910b8b5e022c11e51098db61c0c0d550f98a5e0aaa879c24d03510b7606982bb05b942461bd837d20ef15ec03081dea0db00cc16382dca08314b400881de98ab122c621c057076d30ee3a483a2986705143378368985f0de41bd80e90be60aaa5ffc04920392f360d28b9b8e0a02423bac37906fa1dd2569c04b0ac315847c242db86f20df4836422581ee4104302406d86f20dec16d806d17fe08940118ad3188606c483b8b9b006200b461d8bcd215a30cc61782b32122315283bc06d185a2ffa621c225004601b483b8bfe986f05741b14ad395a60894011806d17fe156c7c18261188630da569c37906f60ddc5658ad321e642b461750f3844a008c0368bff0ab63e0c12b826121e508961128ad2a1eb06040934ad380da2ffc1bc837715a643d41308364a1eb2b4c0368bff185a2e6c5e6837902f60ddc61b8163028e2da41bc837b21e92b4e5e6806d17fe0de41bd8c49186e2b4c87ac2d1056e31546178c4d8bd60a92569c06d17fe30b45cd8bcd189230dc0a3817b02c60ddc5698944989330b41bc817b06ee09843458c4895a701b45ff8c2d179a05ec1be8c3715a6058c49d8283129d30b62ad82631fc52b4e0368bff06f2051c19683411736098c51d4989865a2b4a112c06d17fe011c83b822518aa0dec1bc90ad185e01b45ff8377131230b41308c3705720c245658c43870230ca4c4c06d04ae2ffa112c06d17fe011c2af8f8304c62e6c12b8c2d00ee089411f8090844b01b45ff80470abe3e0c11f837b06f242b4617817b06ee1b9438990f5186e095c1318c2d17360c247f8822518860fa46268169029a250c4aa8283067e16e44c450f580da2ffc02390ef8abe3ec61308f828e0b1b9c382406d9f6230bc877806ca1e3012487c45538aa63e12628c5e90d0a1872624c16506c52da64a28943065e254a3bac08104690b7607b8f9b0ee901b60d082db03c230cc0368c3b16d2027462482dd18a2085c31d90f49893112c231847508ee312462a8bcd01aa43c261fc03321d92da65b4849f05bb154c0c082dc96d31a8c358865121fa085a036c2db03c206042a6803703561c247f29109179a049c5b4806d01ee112c22f845b08aa31546268c490bd2442c24c864d088231441de8c3f076e148c26f861ca21744245e6803705b607842a681ab0e123f945b480f708be315422a8c490bd2112c0d0861b0aa2084a884c2db03420494108510782060d9a87ec55d08ea0e9a87cc55d21213ec616d81e106f20dec15282a31f6242b42f580d118922f3462a845705a643c6019854b21db3f9c0d550e98f1a1c1a16dd0e917fe43c41bd82db06ee2b144db837d21f943a616d837b06fa0ddc87690e8a1e730dc1848c2ca1d343e46178fed18760b6c62a90f3179a2da401a845f21d2177c37ac2990dea1c8a87cc37906f60a941518527001606e2874d0e9057e30ba879cc5506f20dec85690f921e630ba882c47d220701247c250eda1da2b144db90fd84fe2a4287dc52f206143d662a90478aba0e9a7dcc68706c92da61bc837b01a2034c1518c2e85b743ec0c086a30d6243f4328849f05b630ec2a982dd9f0a43fc024812685b70ddc87a8c3321f643f424f91010942126462a904717fe0de41bd845f08a611645e690ad024a30bc5b482db05ba07ec4dd89c11f72270a880c9bf05ea2b5287fc553074d43f6619904717fe07d4619837b06f243f48568c2f05ba0b6c1bb90f5137643ec3268125093212846288b691382270c0c786cf078a0f3408d8488a1fb43d41bb8c33208e2ffc87d8181179a049c3268499093e128462881fd137627044df89c30c4e042c03790fd20b230ea87ec45b08aa3ee67dc8dd8a08f060487f90470abe43f287fd0f521f243ec0c086a30d6219442aa90fd837200f409350fba1ea0ddc04e8c3305ee0be44dd50f998aa011c0dc855518a243dc04e863b186543de35186b10ca143d68748c2f21e22ffc8768c5521e70acc61950f1a1d230bc877c2af186543b68748c2f208e2f341588c32a1d700f42af81b8a1d30de41bd82a5054642b429385eb00162f340dc8c5505a62ffa873c37b06fa439602a81d6a1c70cfc3d250e186e2196c3c3443f8a5e0ed421f4273833a066c139443f887e))) (q (q (ReplayFast.packedGroup 6 0x2f265e48bd508be324c22a8c870bd2116c6458c198d0a30562ab861c97932f24602845508be116c0ec8c7318d231b42ab8c50980b07645e84bc9856a019c1bc837d161d2e5e3a087a8961f0c241358a928c231adc608861118112b0e132836295470de41bb8aba953b152401a8a9d0e960e8a54ec0d30e471bdc07b4611972e0de41bb8611153a2a8c3918c1d08aa2f240ae83668e472a8c54e837906ee1c8c1b3816118412a8e5518c04953b301454e8aa3981a0ab403382d906f60ddc1c08ac4953b30145518c1d00ce0b641bc837b06fa0ddc3918c210d12058461483630566096454e472388b62f2402087229547114c2268c290d1230824a0c37906f60ddc5618ac5065a2502391c15d1f011846602806705b22e5c39185491852184455146f581a600d437a4611856218445e44aa383b2300c1bc837715460c246068abb8d0e2aea551c37906f62b0a391cc05161e2e5c5e487230c23019c16c837906f60df41bb82ad05663034614815d06ce0d8c12c8c0304d62a8455182fd0c222a9a391cbc900ce0b6439180d7183a119c60a47239792019c16c8c190e4630a423c8c148e47019c16c85df0e4530660929130982b0dec5634b0f961e2e5a5c5c56f18a92e060e2851d05312c3e60282b100ce0b641bd837d03b22a766018a9184d62a42391c29918761c8a35bcb8117162e5c617837906f60df41bb82a3215a0a9400c85350bd608f46018a9d0d6e2aee13283648d6f30746088bc908aa0de435b837d06ee09941b181611ef6308423f83ed1832129c5878abb043e29da54ec3790a6a0df411e8c03185230746088bc908aa019c60682d104d60de41be8377152e2a4c54a847f065e0cb454e84ef12752e2e6128b8117162ed46168c151749312638681c6982b0de41bb8c1504c231241b24c1597260b2c8928b9f00ce0df41bb8ba904d60e0454a4bc18de61d1c7d24b8b985230b45e24b81851e2e042a6854b22292e065da8bc1170232fc5e08bb517022e4c6178bb9006e333460a4b81971630bc5c0845508be309468a4b81806e33346478ccd006e2e041bc837b058e31c2666c1e300cd2e2e1bc837b054a30bc5f78c2517f6114c29a8b8b17a200dc03381e3048231fa65fcc251789323e16981ab0e121d247d24c7f8d5606a2638cc4d195930561698c150355316e2a78590984b0de41bd8c4c97832ed45d58bc117c1305622b80d51fcd2f360f290ec97832f040ec8c609783019c0f18033051e30bc6688bc1047e06a4383878d0e123f9438187610e2603540c9826b0f2a33245e682d308ae17747d08607086e13341f58cd6979b0a3c88a4bc18eea3184120879f22292ed61bc837b21592e6e0f181aa97170de41be911097031aac0d54b718c761812371c45507451aae61d870887b309ac63041d986f20df42d4911080db01e425383da80cf019c1fe8067030a2d92033c6e300da0f64033823f208207641208b9e83b30934371418197560924630406783b2019c1ec81d90dc606042a3806d21220dec1be87090e922dc41d19127078e0ef402a8ce503be14bc225806d21221aac0bd83e307e612f4676844d08b633a480a8be496e31c243758cf487b30604036909116e20f646624b71830201b484883c7077a0fdc67240678dc606042a381a100ce01b463f81ac83b301b40c086e3005e00dc84881d9198a2eac1ecc3f7078233320ecc06d03021b8c017909107fa0fbc5d783c1176906061ec81d903010f66033806d19521b8c157911683b31b8c0338037005e336c1fe8bc083030764036818121ce0784033909119e21b8c0d283d917820ff41fb8cdb0776341a1ecc06707b231c403b86e3005e07645cd43d983b201b41bd837d030201540ef852d00ce32a487381e10dc60de4820825b047a097465f807517820b040178bcc83b3019c03686e3047e09045b8418180ce01b48488b8b03020ff41fb913319b506060338b8b07b2019c5e08b81171607642ce8c1518e2167c67e83e70302336a60acb810dc600a41bc837d047a01d40fb8b87973606a25c0c6e300ce01b411f824916e3410463843d980ce01b48488cf10dc6068461283ef0786341a0ecc06717821b8c5c58029034201b41bd837d07b206a40d681e118fe076487c85590a5e323c15e82b50576441c69143d980ce01b48488cf10e063e440c08cdb07de0f9c6838cfd080a01e41ec4b5f96be00ac0128baa96bf2ddc0188b5e8dc7019c03686e316e22e041fe912319b52e061fe8c1096e32dc4036912116f706140634b718dc606146088b6587de032a371c06700da4244371912122251b8e033806d2122446c0c0c06700da42441e583bf19e1024e06a80f680cf0dec036837d1ffe08340c0812706f601b41be8fff03c20834105909101262d942a58c1500ce2ddc5bd8b7122620b240d587090e920e8c1dd845917020fcc5c3406781262d942a5837b00da0df47ff81e10052019c0d581a90592316a033cb65005201b41bd837d0ae2077c0268fff03c21c24371806699eb2eac8958090982b01b41bd837d0ae2077c003901c96cb01b41bd837d0ae2077c0038fff041a082c8488c1516ca4074608409386f601b41be857103be001c80e8092971f0de41be912881272e3c036837b06fa15c40ef8013000e3ffc0f0820d041630445bb8c9919be00a48968f7518f60abc0d287090dd6) (ReplayFast.packedGroup 6 0xf824a4c03718fd184e6168c2686af2c3c4b58cab09fa140427f8d1b15da2fe41ab8b4b0c2625dc0a484cd02962f0c5a98cc10b6a3fbc57782c7184d184e4b5817d0c250d5e4b5817d06ae184e051905486af25ac576901717f20d5c68d460d948211fa1abc9791956060c357894905860b2c16382b1198234946138c910c261834826803d037608241ab82eb05492bb668d8cab02062e4c4bc894915da11e46924aed8d521a842fb8b8e9293140427f8aed098e25224bccb810a0213fc4bc4b938206346c65586a90d4213f428084ff169625dc57784cd16a611e46928b8f8d1a0b244bac717184d25ae27e850109fe25ac5878d1b12ea2d2c5c78a911a26129c2268cff07ce33725c7cbf9202e117422d8d25208e33724bacd1b0a0213fc26184d112ea028c2808d1b098613fc268897502fa059454881011a2611342278cdd20b23492587c3f3161d25ae5c784ff0a022ce427e8b3b02fa346c263896b17262e6c67f84a71a262a441fb816497370f8c5c9c50109fa2cec2818b4f164d2e3e2808503164e13f459d83f3169f107c6844979969e131c4bc4b818a0213fc26284d312e92d8622f84551a4a2a4c6894b51814a41c2597c3f720e12cb60b6850e961f342427e85010a062c3c596842116a12c3e68484250a02140c20f8b2e8dc31b845e14ac381be112255dc55b1f952a8e28084ff01a203540698bbb174617cc2244a918a0213fc5484a938bd2403a548c0df088529061cf8fc892831a2c3abc15f09e51c865d883b917391c5e130870f8ab64212370c5010a060f2c1de8b6117621b7602b83b28c2313144b6451981a6177c15f80f71fa60a6a25fc307047512c602981c687b309441ec44a58b3e01dc12483db0eae1bb4048440385a2051c7d043eb8cc612da1ecc2cd028e3e740d64247847214b40ed422780f20242111c137097d076631b90c083831b741d141618e121d2401b854d074503e630886b702c203e40e081d9044e0ad415d8bdc83b3153401b844b17aa31dc1668222838303e40b086110d6e07640e0822683b3153401b837906ee2aec0ec42278a9a00dc225822283b3112c0338ba117262e9406982bb179907064a08bd505a6324a07cc1610896184435b8c7b17562f8407c80d30576019c13281c319be177c0f181c083870de41bb8fb881f331ec0338be101f2034c15d80331962070c61085170a32076463082470612437c14d81bf0e421c5c11341c398f62f8406982bb0066112c7f340f980ce078c06982bb006612c466f81c3196203e461481a481f3034c22587030e121c747f2829901f2178c0a58cd108d2335a0e1c0330576034c03383d90805058630886b700ce070c0b08c7b17562f8454980330576034c63083eb094a09ac20144b18a96177c0d582990e3a1c0a252c06703ca3262201c4030e0606ac28c851505321c3c0e244038e1a1c745c043eb8d6e31ec03383dd85b232621ecca9307b10a56630826b00cd0706019854b161e06aa0b0c1c30c221adc03380370a9a05845d08b930576034c0e08b9f174a0b640f281ab0e061c3438e82990a3a176c2f181c9177201340298baf06f20df424583b7200e14b400c823c8447019c3558b9a8383034c15d822300ce0de41bd837d158e2b340e08a968447034c15d854d006e115422d845f17722ef45e285e9174a019c16c81e503561c0c386871d1f220a6414a851f0a3a07140e48223009a014c5d7848b0766110420184a509620f745d941618dc20fac5ea845b08be322c0b08c9287d71b845208aa307d6116c22c844d17ee2fec5618bee87d71b845208aa307d6115422f8a911a3e34646878ac38aa217a4326861a9523117c15d8a4102c2019c1bd837d195a0b6454843eb80ce2fcc0b0894117f6078c2298bef0a9a00dc03381ab07d61c0c28d85630ad23e445f2848b07620edc2018013088612942588be900f60f72551caa315850fae2a680370722019c0c985df057a06ac38187010b3e0fac5f44ac380ce159c0f4854d006e2f6416c82af03561c0c386826b03892a8e03381e90a9a00dc15d80d303561c247f28aa3028a03c2551c37906ee2b0a520ca9317a2116c22f8c6d02c231ca370ca930dc22f445498c5905762a8c5204b0f86f20ddc38487071fca1e3407c8c330c0d29061be837715aa2a5c13d8a4095472a4c62c82bb0a9a00dc60e4a9384b21dd2370c6e100ce2a8c5ea8c9305a60df41358a968dc32a8c4a0854d006e1b820e0c2230381250615e82bb17f507062a680370722064c0df81c122111b86355824103590a4e06b829282c30de41bb81610d120d9a149c5e3086d070e30886b7038632c45d48bdd006e153463b82bb18421c0c0ec8c5f0e26019c0c9824104d61e541f68cb68387184435b817b161e2eac5d08b9302c600dc2a682b5179206b438187090e163f940698391128230ec62882930612070c5cf42938722019c0c9837906fa2a4c0e086db00ea2e3a0e1c06703260de41be837705260cb454a81c303821b8436d859d00ea08f2628c0d301e130ee1bc8377147628f41968924979308fc12382db173d2c3e30886b717922c3a614c23f048e1dd46304b0f8d6e31ec15a806706f20df40ec8b0f18c130865cd8066983b08fc602c6ab03592f261bc8bc9183a2f5415a8acd0612301260ec37906ee0b345668ad506560cb452080a7128d)) (q (ReplayFast.packedGroup 6 0x234055817d09fe023c1d78169196605344b643af89fe140459c88d70a062ca42ab8079072a1c5c3438c130c3a00bc29785eb18fa1bc406b8767000a01341d78fcf198d023e05580790a8a00c41d1874b0dda023c149c4fd09fe2cf40a2814d0eaa134c2d7823f0d0e421c1268c0e81572a4c0468cf919f6332c2a28031089a0e8c3a287610aae10040558293190617ac30e86870f12053465c40ab883a33ec5498cf9089a00c42a283a30e8a0e5c27e85010a0612a43cd8b3b165623742198435015624cc6718565075e1c0436d85c300ee10343af85a09267140428183b300ae1f861e58b7e8f3733ec2ab808d02fa1314263878912e605a438b8c1b15d618742f58c83055e32823c4c08d02fa16e4343908702d232e460d8251125d1d8e2ae91028eab13f427f86e9167a29dc26985b916851ba627e84ff09a2135454185b916ad1436549808d02fa13fc5fa8beb02ca2fc425386e90a1a25b2374cbeb17ea2a4c5f884a709fa13fc0a68bdf0dd22cf4269868716851ba65498bf10a1b11345f184a58aba0e9c80b446b811a000c0be844b08f22fd45f5816500f21d54252846b17c6151401883a30e8a1d2c376870b012a05345ef86e904b609845e9850d179512965fa808d02fa059427f8bf1094e1e243b18bcb094a2f7c0a6894b05822f6a252c02f04b612945e9478989fa13fc4998a83029a43145ef868715091d8e35486a102fa13fc130825717be0c8c1c5814d12ae257c194894a8eaf151c01781ac8eab11e45f587890e8a2fd4046817d02ca1e6c343823f0aae112c1b5846517e21d545eb8311048a2f4a3aac4a7047e0a4c3b1875500da145c3ab8f830046012c1d18be28f131e243cdc24f17bd1e2611f808d02fa05945f586e917e91d5e1268bca8de3129c14946e98d0e1d847c8844b06d611945f884a700da0a4c2cf8bd706222f4a373c257210d1a1631e87a30f11184e8118642886f119c548425f84be25e2201c52504750f5e02b8fce86af110c80782978016149c7c240df88d62a4a056c5010a061b72001c0031786037c14b80ad0896000c5e1847917f200d41ab83a30a9a184a1abc0ad052e1194689896b19fe11c468d84a708f22fe401a80d5093e112c3a2874b0ec21bdc21b80f30bb6052c7f08cc0852f000c5e1835709823494056844b00062f0c1fe8cdd0a920f5c6168c27006e0e8c3a2874b0e8e1c74385878d0dd2000c5e180ad185a309c081844b12d633fc27e84ff035a06ac11f8297192225dc68985dd094e181c4a584d315e50a5e2ef86050c0e19bc3388cc106d60c1c14b82f919550f5e66e8d250896140427f8bf908fe00d47d2839f1f921d2c64886f701a60afc07b40ad80062f0c28084ff015a344c221900f002614bc7e78cf307fa0fdc66e83bb1a110d5e1ff8d1a815b000c5e183ff1a36000c5e1896b19fe129c056844d01bf0ff466e40ad80062f0c27e84ff0a062cf459483f7169d000e4b58cff0306140435784ff0a06000c06f8d1b080633740568a931a26129c1eb844d17f204946558b8d077e33cc1dc8c5305d63dd458482d9192102b605684651a2502b606f840308f2346c4b58cff094e02340be9055089633740188079072a0d5c28084ff0a062fe40a480d50fc2259407986ef07561b6c0568cf2880711d406f8d1b0aae25ac67f8a931a260f5c8818bf887af02340be84ff01da05240b284a708a225b206fc0df07ae2fe42018471183217ac64882b11955100e1eb8bf90d0a11c4016896b19fe01e427e84ff09e62d840a280fb0de21b9c04743d787f233741f98d09024a0f245c640039a4a000c68d83d708061d5c374c6e919551d5e5488d1307f23374229879b184e152c01783a3005e152c5488d130bba13f427f874b0e8e1c2c3c681ad0c0e0944337875719811e6e5488d130bba25ac67f807909fa13fc2ad83f919ba00c42a4845307461d2c3a386ed0f1a181c33784f3028a421411f80948eef194481546e985920b144ba440388e60f5e69283d717f21ddc01683f919ba3e943a586f70dd10f5e5fc802d0f36344c20186f30e8e0f5a201c0d50eee00b427e84ff01e6100c0a28cc10d1613ca3cdc7770a0213fc1cf8fc90886324406882bf07f203dc5e08cdc8eef117c06f46e988c2344c65580d5059603da1ebcfa501bf0fe466e40039a4a25ac67f807907ae037c3cd8bf90292117404a86e90dda1bac379874b0e1203cc00187768f370f5c06f896b19fe349403c8b4719ba152422c83a30e961bb43858095029a330438b8c27035a0b2465543d7805a00c45fc8b4719b9037e11f8d250a0213fc3cd8b4707ae344c06f84490a4e42145a943d79a4a337422c854907461d143b08f9112d633fc03c83570bba129c1eb8437052603446488b81075633ca5c0c1830a021abc28183b907620bac29782a6968f15640248f868f3708fc5fc879b19ba15645a38b53849a309a3cdc45d02921e6c7d28c910e9625dc37b8d1301aa03ca5a3c04b1f051dde01681491f4a117407d877719ba0b4461385591982012c7d847238e461d2a2d7c4fd09fe25cc5a184c7168d022e27f8503011616bc1f04b4b8d1213ca587c5eb055125d64ba8cc092d70f8c1f38d0919ba0eec4b540ad809a0eca055c0ab015a1b6a576c7a30c8525e62af8fe292ef140427f8a4092d733cc28084ff0a060ec41d9852d0022) (ReplayFast.packedGroup 6 0x338c1cb87010b3e3194040802101a2037414d85828acb12fc60b84a90d421abc2bf82d3223e25aa2b1c5430e06158c01982d3035607f44b545638f321c0c2a183d70a4615fc46b81f90076147c0d58037198e25ac31d860508963e1228fc2c912d512fe62083d70a46082482643d78d421abc2bf83d7188225ac25f8c170f36250425486510a1b0b2c88e44bf897e160c4b583d70afe14344b682c90582053446b84a9196a1c8406e815d08f23da2286c96b07ae1a84357857f0a1a331c3bb86f28a1b25ac0fe8547006e06ac3848749006e151c25f858312ee25cc1d18455024a143225fc3d7188201540c186af051e0ba403981dc8537022c6718395051e065c040851f04b21c740cb87010536167425f451f8102022c67183950d5205f465a83210496069c38187010b3a097411d4293942e107c4fd40278ace1594013857f0ac6159c2b285a112ea0f5c594879b0a3e235c149896b15860b042548cb50bd6255a594c5670aca16844ba8293188225b428f894109520b2c4b5496d858e25aa4a0c20921d5160e28085030b0516864a083cb0b41250603285650ace158c4b6896b158612a423a851d052615942b3857f029a1e6c46b87210a3e0abc1608c81128232d2561c2930afe0b241658ac2964f43a40d54ac38f36147a542c03301ed2a0e65a83b91871160e64083b918610a4e149851d0b0525ce280850318960ee467545839506159c2b2896b052625d410389730a2a15fc3cd88d70a3e3dd401482d703561c1c396858306052a0e2b3856512d61a84357857f0de7447c254451d81da405a149c97312ee15940568ceb024a0a4c5618a8301aa159c4b585150afe03dc3798fe50e8e1e7428e84a9150a1dde23a87768a3b145428e8b708eef1a8435790470eed2b0e2b285670896115422b85a1208e12a2541ca830066147a541c5670aca02b4620857f0f36082401680350e4216840528d8c92e7159c2b280278ac6060c35782e912e60a4c5618c41150600cc013851f16fa2c2610490109587158c4b64a8392e62a0a542c3a30b412a0e14981830d5e0ba42b285670ac61a842bf9017015a3104640901103c2082428f82dd089640ac3288a93208e33ac22a85a092e7159c2b285630afe03b40a68721024a25d44b683cb079a25cc2d049758a02140c5be83b916d525ce1f88ce692db140428183b092d714042818c9f077230d2390c5010a061c8228fc5010a06147a4afc0810471255e2ab868708f21872370c14d0dc22efa4a0c0dd02ba3da2499c933055e0b0463c4933992e0ad463a446d88da2a4246ec1f90005235e0a68003172a14341fe8be28fc313fc281808307c11b8637083f917591e6e0a6879b185a1b845d683ef176d1e6e20e8187185a032a0a6c02307c60532234c46915251e260928b7c8ecf07847f6450d8a1a0ef45f34763805e000c01184ff0a0609343ab87090dd6169c1f08075012102560a280948ec313f427f89408eaf00bc2a3824d1f511d561f98cce8ea7057c27e84ff08f62d2a376c5a904751ba61e583bd078e339c0568b828a3f159c2b2835798020ee460b402380460fcc0a6c08d030e032a011c003004605345f1835717ce143605683cb16c50d5e1de8be28527140428185670aca2f3c1dc8be6829b000c1f78bed07822f9c05683cd16c501b628084ff08c60d5a012c00b1f09008e012802308ee1032011c023004a000c21b850d07221514018829300da33e4680844d0bba0e8c3a2814d0e0206440ca8c1b07b6319a0a6c5010a06159c2b28c450772338a036c0030a8a01b41e5814c80db00c4226806d0ea60e8a0a6c43702990a4e01180250a1a000c21b82930046009428680030a3e04943f0451f8046009428680030a3e0f2c2e1c1251721147e28f8025004614342268031000615141d187470f1a170c09286e90c0a0b2437380028dd318ec373c3cb16e5170e092802500461434001859f07962db41ed8b668a1b000c6658ce10a1a18ec64d45a18a02140c2b385650ac330f41dc8cc68a1b338421b8cd3089e129c35086af0ca2140427f850316662d045a683ab01fe331c04e8c9b17020acc63e44a98a02140c62b83b919ed11ae28084ff1585023e21b8d10804700940118477011e000a21acb89009b02b46774023809a008c018802f19b21584611404d9a420134001440d8d421abc3bb404d809a336402483af8ab23e12026c40d152234442ee83af0a8633ec03c839509fe114c1d187450e961bb438587010b3e013463783db184610d41268a76886b13fc11f85b904b602543ab8b43069632f2026ca911a220e542808503009a0f54593440d832206546118c6f07b7156c12b9084875f140428185670aca02ae62783b919dd0096001846b0a1a1d8c012808f99b204941e58b88809b10d436d804d19de01440928b88809b0134280850307650096055808f07b60ebc22684a9024a1ba45bc8025089a12a403c840d012912a611f9087049a304a206c44d0dca1bac7c8870900da145c2cf8c630dce304c87981fd19350ebe54983ae87b72a4c25383af99a60a4e1e5814d824a2e12047c0ab00f22a4c04784a719a6151401883a30e961bb41498095028a05342668cbb0d0e16ba149c23f210e0eba047c0ab00f22a4c0478cd30a8a00c41d187450e963e4437683db0b3e0a4c63580950dce0ebe1268c1e811f)))) (q (q (ReplayFast.packedGroup 6 0xa0c145898a9773264c1408a28976f189431f4ba1831e2e825d9c2fd1f7629a25cacb95175f05fc0634ba9819a02dc2e94ba59bb23edc3a14ba18d9e420c3a14b9f94d60a2c4d04b9d8cba3d9a309c6130a1d2e6e0e587be972b149429186b516d6031c2b080b50ba52e4e312864295db18945764b8f80ae400a5c6d0230a1d2e0e05180c697030fd40634271816a09c25bfc77f0f2617625b8cb71164609ec5604b71851209f455b4b6d943a0a244f94b4f969e267a491c923050624aa5b5c179018d2d8e02b83b496c317443904b5393ea0d344894b4f8b0a26825a6c04703651c661ca8718969709cc84f42a18a760a825a3c54316e111b6261846c8dc700d43714b43898a42fa16ec03305b919ee35f867a8df30cd437c47bda1ce1ef23aac56b0ea9147e0c6851e8a3b153428e4437806610da018c03107452d061aa907a967710848254b39899640b24b6c20d12d92cce214909896570ce486a4b29831a41fa395c4e10e551e560ca87948e871b3c3a14799807a1e621efc42707bd2c2612e90b495f703b43cd4af58496090474c4af182f2032a563c24b04823a5a561c3c1078e396a541d0cd03ea080c6a1497595ee08d24b9c0d9020d25b62a8864d1d1125ae2b5856d0d71255e31282de928308442aa82188fc3020403e8f948f33083c7e347778a6214a42c847678b16161440c476380be0eca21fc17702c9045e0098117087d1d562d1854f0a811c862b983b48de7016c0c4459d840243322c1c45908be385a2b3c6f30ace16741e285828acf1bcc2b38d75078235ea379c7210b3a1bcc2c147218ace35ca379c59d079a3c722c1c5831e5916761e4859c8d570ef41e38e648d0f1a1c1de83bb1eb91a1e7a883c71e8917a62f482bd0576382a2f4cde105a63b022d0c5a11d920b4c6f245a1857a0aec70d459d87960efc7a14583879a0f0c79145678ace36241de8d7e8acf0f1c1dd8d848acb083c7b745638bda0aa22b0c503016e062228fc4c70a150d761ae8fd687bf135c1ef85128a3b00dc60244a9810208ea252c7ad20ba13fc851446d8f562b6c28443d98d8e039a14cc5df05310f5e16982bf180d081e06a80d31911074e28084ff0bd21122078c0230afe09441eb80f111ae0f140928b7881e30f5c12880f11826151c0e98cd3040e009406a803308da2eb41ec8cb30d0e129425482c7193512fe2f58616895300cc7ce81aa894b13f427f81450292336423884f288db09441eb802307ee0f0466743d788ea15742bf83d708d7440c46b43d788ea03b425240f18afe1e6c076846501e10a5e4fb8a050846281a078c251052e008c4a080f0840f094414b82070ece25041028b78840f094410383d688cb11d4252420783fa081c60990fd16cd10de16381aa88671c042ce87e0881b1b1c86443d7852e08140fc8b731282302a1abd101158d0a5e011829707de008c1e08c46852f0ef461e40f1878a2de2012c023077a112c0788a93004a008c669845119b20f043aa40f181e200941288ce105a6338435086af0afe194488e8c9a84a30ef401140f1804a094407882971826117c6154297889603b40c185010d5e13fc1ab8c3d052e334a1abc44b01da060c28086af09fe117c80f8c57052f0e7c7e4900f202e0ba42978b0881e309442258a93183e03c46254251804a115422b8c13187a3384078c9410a3900962ac844b074e112c011850109fe0094076844b078a2e1422b84a51721009601284428047008c2bf80f1034e14743cd41a78a02140c1ab40f1834e03c42bf840c834f03c4254802312ea00a40ff85470afe112c1e583d708ee235c0d382d321d903c6011897503fe15fc14b814d11ae094439081a108f225ac10d80f1137d0a5e14b897301da10cc2258455094a0f5a219c02312ea07fc0d3906d12d50a5e0118975005207fc28084ff0afe0e7c7e48583052e12a4549846d08960b7446b42978a0213fc1cf8fc90b0610cc21b844b08be110c807829707ad10de011897503fe00a416e44338afe10dc46b43d78a02140c2b040f180820b0415780f10b06057414dc0dd020d094601189750a02140c12883b905360f2c663429b8afe053439088d708962a444b985030a0209441dc829b0082416214dc4a9089e114c67783fb198d09462bf844b081a15fc46b814d0e420104011897504a20f2c61e4251889641620e9c4651525069e06a80d3053625cc2f9858281e314042818a8280773e6c5424023815a03c460b85470076339c2bf83f707e60fbc1f1872119de331c011802d0eae116c35540f1815a12fa01dc0ad03a632d42eb857f188200ec1eb852d004e250460b854701e207e412587210fc2338c0d388d7059a09420d3c3950322140427f850308da25cc2358ae315e22bd40d383d50866434a235c2c112d5074e05685d70afe310401d83d70a5a13fc4a08c1703f211ac0a688d70e4211b43a987e112e633bc67184a7142a2bd40e98f7512d60abc2c1446b815a00ec6208941182e25b4128c5d709fa140c57181ad883e2bea078c3d70a5e15fc2a3876305360b340198251028e06b43848fe501e10a6e28084ff01a20354224897280770f5c29884a9053602b401d429b8a0213fc2ee85df12e63f242c1403b897e305c0c88c4100aa12a42a183d70a6614c4297852d004e15fc2b18565029a235c0fc8721007611ac28f87e112e6) (q (ReplayFast.packedGroup 6 0x1db43d1875917522f14088829f150610e45e48999081e188c6344a83823a128a243c3050c8a172c2e784bd15061504145882e85db135c25b411d823a0a7c0ec85f31f4d0a7e2e585cf0ba21ab45b083b504e20bb4008829f0475042e313810b0d4e1ab43b68729090d343e73483bf1cc134262168f429a0f1a3c3008640887307641cf84390db11a3e2c2858b133d19160ce819b04e1121e24390a1085e0a3c2fa46418c8a1a3c3204d018d121862541c7f10fe61b622cec59d150533fe1d5849914c508e64af8239010a41c267ec6010bfe282a67cc41d0a0d33d63be877b0f461e3c31f86911fed33ce042823894df29bc65f82411d4933c60578afd82162bf237ec6770dfa054a676c60301390f4e1e9908899d342547e646758f461e3c2ff867495fb0eac3138afc99cf0cfc5d24ce583f2078c6a44ce39dd63b7c1de8ed499af0cfc64946878d0e3cec1e08f24998341948224c6783f207bc70f4205840a07b40fb8e2089c7138c82d4c359d4a0f2c74e4c278d8e17fc5b144bd860a12f25f4c10b090d19ee1a3867a96c7134c594834b219d19ee2ff867a963b40bc1b945a18b42309c58e8e748ceb19d4348863e96a72d4c6cd82411b4d2d4e12682451c452c7e1228d9e963b0afc1698e3c962b0eec7304a31884a330225eca31177202d434f8b53162a148c25e8a31177217445b180b517d2153c2ab852b0d3e16f43568b1d050a27ec50b8293031e1b3c6338a0f0756143c3be87790eda1d6420781731776188c61a4b1d962a148c25e8a31177217445b180b517d201942ad852b133e29c4543818f0d9e107c6338a7f0756143c3be874d079e080c0fc8e42962b148c25e8a31177217445b180b517d2153c2ab869f13e22c5458e8b5316412c762958c67163a107c032852b0a521ad4359869f0d5a048c3288189094a2c8c8458b1f0b161b1c4b0851f1efa40ca57ecafd081d32fe2ac8e6c98b3134c1a28ba497d3153c2ab869f0d5a19445f4828914622ee42e8828b132a108405a869f0b7a2e7c6738b5313392fa65188bb9016a174425e8be9050e279c032854f0aae14ac291869f0b7a1ab45b18c6713d61cd461ac65116d91cd621086c50b0a176439a903297d3153c2ab869f0d5a194452f8421132616242918b6300ca14ac2de8b9f0d8a17643c8874d18ce2f541e74ba985ee2e4a5a9cc5707fe4122537c55904823a841de8e9c946301cc25e49ed884a28c42e8842114dd1aae3438f2e8ab31aac72e44bd975227b42ac8c5919ae2d4c1428a17031e174405a86a705262fa448e8341019a16d41fb83e307e6287c5b584bd168628525a9c54f0aae1a7c35686510ab2316466b899f13da2a3418085d114e232fc54349ed9752156466b89f118b2174458a8a691642107c2a7855b13da2c843538be912c216d41fb83e307e606345a949ed93da08140fc8d4096a72dac25e8b25163e0d345a14559975215641448cd718b217441458995133a108c2a785570d3e16f43568ce70ca22e7a2accba918b217442918ce30ab212641d849ed9cda07dc6c4455999ae31642e885590a9e1a9c2de8be919ca0a1c2b38c3513de244c0c685b507ee0f8c1f989f516a62dac5a184bd13d9339e2c2818f190d338e66b8c590ba216f45f48ce5050e2db461a89ef122616146714ce59326297c533892b0b121084671c18d190d337619d8ba099af156c2a7821a99a31b2c2874ccf8d96141a613c5a11ba517a62f48c26999b37741208dd4998316146434cbf97d2107c5d08937068a16d45474cbd94720cf44934cbb867a2e82656c173081d31666568bb998b22fbc5dc8a6904fe28ca65cc3cb078a396a656c5230a4a32b42e94cb79a8239741e58e6c995b02dc597cb2f019932ae1fb80cc9927107c5d04c91806e0e8a589c4211625323e18d818899170a2413e8585156d321e3658b7f0a1d320e0728188810702dc03f80830ac20edc20a4c7f867a2e9263bca67050628c2639c42920cd31c608e82ea98db34a46d683c51b6106ae01b81aa9893312438147358e6a1e5a258c569096131ae39382e098d305cc2444c678a52149c35a86b30d5a044c252848f0926038c2234c6589da415262ccbef1772267a62bc42d0195314e211899c8e0b00bc8878705035130d61448c3498a33ef42cc4bdd81322f72625c7af0ce919ee2698b291f5619ea0abc4d316523f040ab46f98d821be25b0cc1d00c22d82622c1390c3d30ee4f882f713a930e610181eb1c4130d64f3842313dd10365908961081a2c7a619c05d03b930c66188d6503de351a618c20503da39ea614c20103d634ca5b6cb6d050a0a1c5914c279cd6373c15f8e3a97df2fbc144827d050e26a2610c3c51b412fbe5f789f104f626c260ec06103b5306e69981ef1a85301658a841f164130061c38b970c852fee6c38d95077a35f25fcc141026e0daa1dbc05f091a0eda5fbcb2104f62afa5f9cad904f62a625f7c28504f22ad25f5ce010b06386a5f4c0a317292f9635e85ff0c7d2f7604f8020838f3e240e34411882201841da4bd9a1021d6a51aca6b050628d25eacbc90516297c1d58a6297932f244ca4bd39efa143a5e8c42d1f7d2ea621685250a463efc5d44bcd8f421ea4393874105c205b41c34bc9875626625e2ca4b0516263a5e1c2f305fa292a5e0c18f0c252ef60c6861297770eac2444bb99772) (ReplayFast.packedGroup 6 0x1b240c580ef067a0e1c39d872505aa068410d49238336066410847bb883e141a098c10f00c61a7c5468a8714f63eec5dc8a6900e61eec49b8a8d14f620fc41e8a4505fa20ec54780a30262033c193841d174120ee2678ce68f771a7c7dd8a6909a2291430fc2fd18fd04ce29785350ba504c605184f121b204cc098861f16d51e5e7e281b7007a033a173c2e7124a0cb451d472b867a1f2a173c33d065224a208cc2e905ce04640ed46fd82fe0332217c17f01950426084848e87cb135437e42e18d7a28da087c10f09421a7c087842f097a1a7c0878063060a20e47cf82e087a7086c7f1908512a10b8651a858509ce0f9451a82e10c02248c41d836d0c320d2c78d410f821e127c0878063060a0f4c0818bb900e612f44a88fe31072086a1e9c30500c60b84031830518ee248c0c68425146a33443be86cb177201cc25e86b50d4e1acc34f86ad14be0c145e18a24821f018c1828c7707ca299452882e100c60c145dc8499124e10943658073097a1a9c34f85bd0d5a043c491872b07a615fc3cb85d8821f1b2c0318305177201cc25e86b50d660634268902101de1de43bd87590cc228ac838808d1fc61eec10881291f1e043a515c0a9016e2cec5154a5194ca018c1828c7714a20b820a8c1130945043e35a86a70d661a7c80681df00b2043c8388189024e023409480ed02a128963d18063060a2894312892a94a3018c18283e5146a1b2c5dc80730d4e18045398a5107a61e9c5338063060a2ee403984bd15031ad435386b30d3e1ab452f43d38d961e043af850f199e063c1e94a7380c60c141f28a350c021b2c5dc8073097a1ad435386b30d3e1ab449190210efa1e8c52f8a67944a2f0c5db4a65897a293252fc1110f7e049c8069085219528de0c68a36945728ac52f4a638a6e174a395c65104363f8c7c1908516d6058c3448f7e87a728a42618a650e56138c1e98a5e94bb04ac1998fde94ab02dc0518a538852032a512ca250506292a528c41d217129362d185ba94570a0c5154a438336067c1734a3f8b56257a51bc34b09a617fc517ccf50a1527b627c8b390cb224b63b98698925716143214927945e0a0c53148418ad6164a41dca6d050628da41cc56b0b210f96516828314c10b8651e82831445047620e810a80c70474170806307c91da621680cc80c720fc41e806287cb0b8408e80b5097a20f441f86d90d3e1ab4546876914fe3eec5cd807314d2295c066841d02160f94543410b831e042a3b4c0b5097a0b8441e883f0db204742e785d10d6a1ab483880730eca01fc2c88117090e027c0e6802089cb3e7c49b410b8d9e0bdc287810b0ef9121635e85fd0c7d10e61a5892a885f139482442e1823a0b841f2c42d00e63efa085c7a3021617dc07342e1823a12f418282e1107220ec53383e500c702d42e785d10d6a1acc838807309320ec404c809f021a049c06c8021039a018a1f2c5cf0b222a2405a86cd107620e435a86b30d5a41c45cd8073090e29545c181bd039a2a0c31282f7126a026404f8bcd065a043401089c714b90b86134830513da047425e884100e61ab42e8876907ca063c668877d0eda02d45c1849905c241f451f842f12590b8617082ef148510be1778cba87cb01cc0c78cd10ef21d643be876d0ba202d45c184990d961a9c21c8a4d124e294465e9071019a2cec1d5808d07ca05cc24290c907ea10bc25b8a52887302d40e5843904211da605a8a5f173601cc24c8a4b1706298c495907d031a1da43bc8cd09083191405a86cb04d227b408e85cb0b9e174425e86b50d4e1acc35685911082063c668877d0eda1e8c5b08a8314e6210c100807320e241f42438a81039a045c5ee4b618b22191405a8b610a762e6c52c907100e6161404c809f021a062424381cd0042045c07180e514a217d42fb90dc96c315045cd882a950716145d44931873e0e6c41a81d91055210605a8305023a16f45359071014624ac0c68a30890f3f8c10a44399fc6031a170ca63126232ec521429f833e0e7c2f9854084032104421854082df20e441d8540823b12f4182811d14d205bc543820109422a32100c5d1023a29c418284bd14d205bc543849714fe0eac2e783b1133e165434783011dc905be322883f0db2174453885cf0b2a1a7c2de86ad083e1b3c0c7816f14fe0eac287877d0ef21db43ac907d081e295c0b98bbb0c462d84546416f831e1b3c2e88a71083e191441f86d9133e044c24c8a8d0d1e0c0428786130efa18943d18a57053e10e453d8d071489047618284bd0b9e16542e8811d092e0ec40b78bd50516162452f84211a1105be2e785d1060a047424b83b1097a16542508bc9132a10845cf868f1a11047625e85cf0b2a0c142e88a830516162452f811d14d633fc24c83b104023b9208ec5d1060a2a0c1458a5f14ce162413489ed097a173c2ca811d0762298c5ea816f040307d41008e691b0a00f40db416f8c461b2c309864302de1e9c3af8b3a823b0c14541828b14ce1b2c2c4826913da121c05a86b50d66044c3b2811d178a0be43128b930c261e840b6818d0e4e24ac17090bd026606f457b4a83860a09a44f68487097a173c2ca85d10d3e1ab44c9899d132a063c5418499133233443be876d20fa2f145b0ce7f0bd61942541c99d060a264c0c786cd0ba2265413489ed090e12f432285bd173e1a3c668877d0ef2))) (q (q (ReplayFast.packedGroup 6 0x30721acc35920112f4e7758e7903d2391258cce8703ca39b258bc8ed11ee10c4471495d963225742638b1697a316246434bcd87760f1c7844b3b80aa2cea5dbcbb7133d2f167b184551c352f0e13f828b15792f0605a80c696432c8413f828b157d2c4e58989ee86e71b2c5bf83728ad715ac2aa8594977b264c4d082f7131d2ede629899497670fcc3464ba9831e06344894b9f9a5e0ef46984b4987960efc7a84a5b8b1616245a4432d94c224bc1968a5a973b38cc71384531c592e5e22c844d1b1d2e562618918971b04340934b83935a27a41418a0696db152473a4b6185020a2c4294a4b9bd637d42298df0840b0c0417c8a4a83ff08146728c1a83cf07fc0f38e7a96a7207c3ff82f710092cee2ba81da966f2cdc22f84551de12cde76e84571dad181e2ee8606966b062c311830110812cbe2b58b2d8a9e1652590cb2105022aca589ca17050626ba3fbc7f716262304140885496270a2c13f886c8fef206c3fb828310092c2e37e9093019a158402d4afd89462bde089848e959f30ec50e4ac79daa357c1e58eea95432a846a68d53078e3542550cc35079a2a82533ca671ade35a41e38d6c94cf299c1e683cb1df5299e77f83c91e1d17ce2f98a66956b10a409940c9885203220a8c151024d2abe67183c707823b4a221c0e308852aae70884531bfd2aa6602842516252a961df8dc495430f2474f470584921c12241c62309052a3e0528c5695132cdc59a8b5892af1b1c5c683d8861b255c0b8c17106192a1e2fe84cf21552a0e0ce819904cd1f0e3e181d89503014c0e44a7f86660cd44b1468785fa1a1a539cde91d520aec7204a71831e143a534c6c70c46184a533c0e9088d298e6b383bf1db9297e31282f71081295e3648bc094a71b1c20f8bbc94a3062c19e8840948b0ef46f541af80e606ba51dc29d06cd28de07481d8946b134c6744a33816e294a50ac13d188910ae05b842b01950f3e5e983ce8ba714cc29c85d292b717ac1534959816e10523adc75b15b22c2c1998960929f1b1c3648b2090831b2460046b58a461ad241cc87b118617fc46247b186520cf419f895a8ed302940674157831a055a35ac5250ba506be03880a5035d08e61358dd6835f01c4356907102fe02cc05880b7172a20e410d8199035e1ad4010823920de0a743d881268eb71c944a7832d159d1c9619e832912b108e683880b3172a20e411c82188d6b14c453142398d6a1a9c359869f047116ae1928366881f16146c88f4d077e3cda14fc5eb1fd5068e1d5840f0eb61d643b68779165a2eea03ec07f00fa0622085c0e506260a8a02dc05b076901c60388063097a1ad435986ad03460dfc14282890b5601bc03481b70e4a174405a864513f61c845b6811d0db20a7c0658769141e0eac085849d0246281c0c484a500fe285482e82a10862038c61d8ee082170a1414485d113f60eac3568a170526042c73289d504823a8413787be8ed31ad43568765022e01fc82e429f897a1914031837f023a1b643648289050a17444fd80b50b96173c03781b70b7a1074062829f141e10b450b818f0a1e1df43bc876d0eb20b5214fc11d00d21c8435a86ad02261d9408b848f20ba0a7c0438b5320de30ea16ac623075632b424441a380e2018c25e86b50d4e1acc34f86ad03460b5403780690e4a02d43228305023a1b6462b8123031201fc01082a102721ef457b47358b1627c216ac1a300e212f439a88410ed202cc05b80c10e420b5239ac42d019d068e03881a300c60a1c2d587250ba202d4322830516da04744f389ef00ca1ad42de8a310e6a06344f5891321161d920d1c071097a16ac03781b7060a01c40318b6d097a21044f88ad90b160bfc0d18e4a8b571c9405a85aa8e4b01c434f8fbb177116ae06683f7018d121e06383d3816a2ee2054c087031101c6054807317a212f403980a910721c9421686b50d4e1acc34f8071019a08540598239a01a077a054c23900c602a414480730d3e3eec25e8bf71502018c144827b15822a9417b807315320cec66e8c93083a419c55c40a980e612f454083d30d3e3eec0548ab7047302d48388073195502a603980a9016a2cba054c3d300e61a7c7dd8ab318e61a7c7dd8aab0152168c2e940a98d3e3eec5508a95156a08e40398063097a1a9c297856b0aea08542438f8320e22dac00580a9054e0c9455482910b562abc2498c8b155a186c3008ec88b57108c2de8afc847316ac11c43d380e612f42d18c7304d2174c2b583d2945f2b1c72982431c5501c67c18fe300e2033a515c4f5173a147a512c5ff0d8e28ba37fc4c7025a1bfa49bc39f097623ea494c6a70d3e0ffc346475d972e1d0a08ec11d11820a1440d411d850e0a24402410f898211fa031c11d021e018c5198fbd17721d742508a868ebb126453f80731f7a29a42de818f0d9e17246398a70882315cc20845c9883e0eac2e4850e826315ac2ca411d821e2a34098849d023917263ae8656802b00541da411d860a04c40878063097a28cc5438bb914d201cc41c872514ae04742498a7e823b20fc41e85bd124e29c42e685c9016e150408e80cc924f02bc20f8afc8e4b0444355c127210a086a098c10f02622a32343c18b067a0e1a272c6870d550b561fe8566826304c40878063097a1a7c1c68bb914d220e453d8073148a2ecc16a84e487a701cc1e942d58c02) (ReplayFast.packedGroup 6 0xc9c0bd837d012a095c1318c61052a2eac0c08c7b184a2ed466f8be102c60b440a3893a8303019c1bc837b06fa0c241ee8a9e812b025414a825d175608fc0338c1103c600bc0278c990582069438486eb06f20df414a910b044e332204acc11009e0df41bb8c9907020b0454a404f80ce32c40df8c61052a02545bb804f03da060411f826504c22eac5af82291821060665881bf18c2070c12081811821070e033809516ee07b40278cb1037e0a5463081c319be0604608802904d608a407c418186f205ec1bb871706ca0d8c6168ce6812b32c40df829518c2019c1be809503021e6460881e3048201cc4c54181837e0a546308067047e09941308bab1822060401781e319921e5438a87131f161c0c0d485150a9607141ee9114812b32c466d81c7047e09941308bab182200bc3ab87090dd616e45d5912b06f20ddc04a8366838f32c40df8295038e423465881bf052a0df463082451822070c66f826b17c20b4c511426b86f20dec1be8a23215a44620e3c37906ee2eac0e38c3701f1071e35b8c7b1756336c03386a306f61ac41be89791932194466f82d90c762a9a0dfc25b05b50606886808d18220604017912b00ce071c02981bf1989071e6308067052a078c0e341bf80e615bc59640918b8e33c2026c6c70b160be40df8b930c261e840b68c6a804b013420e80251846061c0488003011e33bc1e18b89041e406c0654091809a0f041e68434809b34141f78cd90122000c593804d1711037e12b81b281af065403b86da81230fbc66c80251846159404840ab8c9a128a047c5010a061052012c08f19b20ff4012408f811e02465938b88809b0ef4026408f804a03143744025977e02445c480ab19b2023c393802511ba078406b85950aa2348428e82c9194d035e01280d711b902ae05580de81af15c40f18c4e8157061c20e80ca804b02ac66c802507ce33ea012c091171202ac66c80250a9643f46904025977e01e40488b89015633640568cef072600bc393819103521c24135851b0dbe014c01290fd01ae3482012c44b004a43fc001426b97ea2ffc0a640df87de341206bc51b05a630fa055c09117122efc01787270a9a06a438487490746023e27e86af0a06112c0478d211526344422a814d171e193457e408f88be114c0478bf481232efc0488d210a9602ac67d81f701161c1463740ab812234842a58bbf03ee01e40178727170d02465df802f0e4e06440fb80d719de0e4c1e280030aa2037c67d8079164e336404880ab0dca1b6c28d910517e9037e0458c6f0e0a15341f38cd881af07dc055802f0e4e140428183b9189e035c67d808b18de09ac11440d781ae2c9c66c40d780f20e5428185010772313c1cd81f7015600bc393819101be344404886e50e261b6c68a851b01ae31bc5fa814d191a16a423e856f0bd63492055c5010a06013c02880aa964f140428183cb077e000c20a8cee8dd3140c68286e907760f240018cef171e2e22393c727048231ba393c6b3030e1404281824d177e2c2413b83fd07ee0ee466c8d05077633ba33ac54b164e181a28dc0d501a632344bb8d108a2f1b0c17e87a50e7619d439c422980ee071e28d85170a2a071c114451b83521c9c381851b0e2608a2393cc4903510c3617982910cb61af42ff8c4b0e4e1cbc1864d3197aa02f40304d2f89a60634855477389921eaa3b5c7730ed505560c68154882b15bc1d8413f827e1052694c56f188534962ae8f85001a150220ac13b00410e1e7ea83868827104c20a86ad02fe123a691c413082a1a9c84e46558282195226fc4df096d347e05b8f929a3702dc20c46318ada18c42a04045808a3e125a3c2cb168d34660fe84369a2b01dc382826b0a2e08a2025c04b1f19344e826852320c901860308d129a1f3dac0ef4d099a120b4c15e8dde99733a6c74f83c51a9916b62d68cb91a1d344e2bd83b48b5b350c69e83bd1a7d0c6618c85ac9a13373415f8e3899db33b447389070c022232676cced11ca17fc43f4ced8bfa33b254dc57103b9179e35e865b15363ddc33b45e58bce179435c4d078abe187267fc665064933f632c84c90ce533d636084cf0c06196c85485068c5318ac314854099d3058c673c68b02c9154e022855299c715dc35c45a792d616421f0c5a707c1282667e8a08807f00fc1d74cbd8146315c27480a302f232f40b24cdd843608442b88c5a99a30ebc2004cbd814610b409280ce94c7298c7734cbb889a11647b14cad80e2413a649c09d0b16324a139c273004240f402a827694432f1481b8bea9413027450486031441324e2c289c49917078c0fa8e7a98ff3d647b284a71ec531de0888126987730ec7064c73833614cc2958199216d31c6297861a98d314dc29485ba9257188c4954bc5978a3cea00ac53300292eee3118bba98a7148c29685ba988b10c41d58f04940f13242fe8e8285bf28242c28a0682e316942dd40fb8e761cdc394872f02e20b7a07ac0f10005000607d800101e9244e485891d0506244a61dcdfb077a381261ac91313ea0ce44ed4c1d9642282c2628a02964b1b2c3608b24972b284c50d84cd12352c862688b9496272c845894c1b83d6080c73e4aaf99c62abc76d83bb1dc930160f582031d0d30064d9828313e51f0626187c0929f1b144a746578b8e195a08bc631022d138e33184e297bb18dc6384bd58af6)) (q (ReplayFast.packedGroup 6 0x1a7c12c904e82eb14a40078f8302ea3ef41eac0730eee086a0bac38f209e02d413b8175002e14c40ee895506220e221c7cfbd00e105d600d853706d608ec3cc838a82132c84331828d0fae139c45e818d017a22d405a8109083e23042df8bd1100a0ffc8384109851a1f5c27388bd017a22d409684c7031a13ec1cc839b073e107c28487790f0a0e3c2dc882f118216fc3658c87023a0f547988cd51e4212ac20483ab0f0e05d445c862102110f56263839b07960ef40398d82871f131c0c685090ef21dc41cc839b073a3c9c79f8783077a1a4c64388c0851b0a342dc8b92851b2e245c980b51682228c7fa841d047e02f445a84fb0f8e09a41c788c50cb623042df86bf0ba222ec0978415117a131428387790ef61dfc3b890e10f1e1e4c25784ad0ce617641ea85e10a8616042c485210e360a325c9cb89172602d40519070972704744174b8991ba006c29b8fbd07120d4411d8cac84bb0d4412e4b8785522556088895505d12dde34e848e96db0e741cf812d025620dc32a882c96d3226c0ec88ea96bf1b1c2834b43968623fc365890296871b1436388fc965b1f4c0ec87de964f1a6c1c543eb873a0e7c1f54ac58cb62b12590c6d51f752c3658684d509a62382586c7dd099e1fa2448c39b073e1894311889103b222e2560c49911712a9e24e88b687cb03bc30183e489b313641ac46639176137e1ce839f0cc6137a2e8c4e106b102f62e880bc9467228c32c8655117502f61cd839d017a106a513cef30796358a3dcc49911d50d6609b90a681f70d643dc8833014603ec09b88db026a229c1cc839d080216e420e88e7144e0e2445b4a27831e0cbc5a147b98a5214dc11f87b9116e3f642dd47b98512238a053c0a718d109767b9838a81f703ec43f4169912a076446a40fb82d203ec473825d0692029c419425d84ba0d6665e88e084bb14ec29480fb0c3a239c85388db098a3c6467686c1098a196461686791caa1ee416487410e8608d445b40fb8a7614a407d861b06b2199485d8ff90d1a097436a883311c60a2445b43598a5214ec07d861b003e0aa40b48c2d1c6d03ee85388db0a76007c5138895054e0d64453865d052208d424c88b709422354177832911c2189c07d8742944f14ec00f862f046a22dc73f82a90cca42ec7fc825d161220cc5cd8285101d147e095818d0d8e147c3be87790ef61e8c39786611f6a054c15882bf01cd28864c989a105fa2632503c3450a3526264c48e710406391a4c4c1f903ea3bba3d8c51b0f6226223b2c32f150d0f3e83490a50db90a4e1498057079e02d439043cfa0d23de41e7829300c22c04698819b00ae0e6c3b249fd96422e523b2c37d00de1d940438a2720dd1c86852872104ed1cd603381eb03c6302236bc2fd1741195e1aa8dda8c6f04442ebc2eb079f15dc31b8c42852f364c393404d8c4a013208fc11f02c90a4e1498429052d0ea64888921052a243a14bc2930e6a2f5405b80cb052e02dc0658fbb0d3e418a0aac4d102a90a5e0528a2285270f3c586873517aa015c03283a9076a148c14b86d717aa1b7402b83b505260e6c00a806f21ae05e42978113024a122c7dd8bdd071203ac36a82a5069e314a149c057076a2c345ea82930a460a5e82687268527015c1da852f0a461b740898015079e01bc586873500ca0ea41cd86d706ee1d942528a47092e04942458493074e3eec35d86d50c2a13cc14982971432284c50d8a0714090a5e60e865685270a4c14b85d71441195e28387790eb22cb41328a211d0618ec4d9865713f926a60c684c716391b5e4f889a9164e279c36b842108572f6432b43cf8e6a0dfc5ea8a23079e029421584970db90f3e1bf873517aa01941d48a231626063c36780a5154e2b04593850f079e1de42c287591362195c51989fa954f10748288aa6965b27dc32b89ac964f300450e4ac18d9e063c145827f1582162c1e74b0d8e6a15bc8184ac589a606348304735958a126421486dc8e4f1c9c61c8734958b3ef456280b720a62ee2562c4990db9070e68481c29497292c4dd4aa79626107c5548425157209fc1494a9f90321fd414188029497271414189a49453168c2d286b89447288c5dc4a2781ca0082511c0710e25271e2db85b30a8125e627981c484db09b44e386ec92ab1a747dd42e385c6323a49dc5a30b52413a307c60b0c1e150246ec35b07111f0e1a58b0c8f331a7c827479597862ab41408b1a8eaf299413b474984b642ca39ac7271c3a07bc725472783f2322a38ac1ef1cf11c4e05a82768dd716a412e84a88dd30be456246d78b0a1cd235bc1111865070e0e18e628d63157c0db45f39fca00022c7c58f05760b3475a458f9bf20ad46f34551839609da28ec7c31f4d146e5b487b114fe255228ac37902f60ddc130836319ce0d92220c0350e45046e08d907c886b10f42474415816a2a3a112c5dd01aa089209dc13b087612e21eecc5320610ee636a835307150e56291852f0c390a5619a830c846b1b5c1c540a9846a0214054426b89661102132cb371495098e2f981d884531ab459d82ea844f3bfc77d83c11df1071e2c6858f0a8107161f08400838706846848ebb0576380a0dfc54516d9069629685250b2104561bd8115190618bc17441818c5e1efa04aca4702c5013e1bc837d06ee013c04a82db18c20a541218a29144e0ca45114095809e) (ReplayFast.packedGroup 6 0x1f2c3ea87cf025e1974198821f061e1cc434c85bd0b8e0f543ec44dd8d8e063426e851f10ca17242e2c34b1195147e19984c70a3d13760c688510b92120e1a588a487d7063c17e895687ab0e6c1ce8770851b0dc41ba8850834713741f5417387360e7c311828c821f0d4418e40af815e2234483853b0a52185c0b9810f05e622842058845015e14ec2948617120e223408782ff1046003c11f8f8307a9043e24988f10c460e641cf849d12021b1c07381a310f6190c3f7810f0f4d068e2c2890482e722340ba82fd0d92124c478862307320e6c24e8901031e039c5d089570c260cf416887ef020629146f640e7884a2412057c53b0a52185c634817301ce124c24e84830d8202bc0d188ef0c4e227c2058175031e17242fc41a38926188c31288970b8a068c3c287410bf6102c0ba45fb867e0bf43a145c587360e7420e841f12b21f5a057cc6902e6039c249849d09061b0429d85290c2e02bc2ff85c50f4e1e040d1841d07320e6c3bb84e483471b041cc839f14e2141c5948175098211fc081838908160d3c20440af82e6039c249849d09061b0447785e10bf2171c05781a28bf30d2c46845e187360e7420e841f12b223422e2c5ff17ca18f417e82f302ea1ec4205c53b003e102a241c37511fe23ac41c86bd0bfe13e424181cb0f4218f428bc58511f9120e37f88fc83970e741cf878721c2196438d40e782e631a429d85290c2e0e641cd839f092612740e584830d7a17fc28b810910c221a43bb80e705c213943d387cf083a043e3c08103021e141a28bc5ff0d7a0cfc28b80bd10c221a43ae80e68a2f145c41c88eb119a2f943d387a90ede1d045dd816d21c5145e19f818f0a2d120e43888ff017a042466b88d0839714ec00f848310e2042417d82ef103e072c44f44838a76007c17e82f3021205d4426840b92aa3f0c1c4417398d214ec2948617003e027435e8493093a220444285f9109202f4084887d031e107c287877d0eda41f443b81730602072c3fd4173817a21f41d58109031e1af420f850f0ef21d643be876d177605cc205866f09f222dc33c87870b8a120c3c287410f461f1411f839b0f4a255c2f0832f0bf621e438c822d1d2117e6249888109f2127444288b70cde1af433c85f90fa2134c0c6850b0ef222d43c348b7873a0e7c32d865910f2195444148b58b82221a337c39b073e188c312866e8bf3040c1cc839f0bf122a617b887691470e741cf878721c21964428865510c9224e13d828910d91f1e29d85290a6e14c410087c7107d224603981268b93171c2e4487b831a188c1cd839d14a629a4469841d12b1215605e87f68d0b20e439586ff0b0a1a1241cc39b073e188c3128b68905f13e427b88e8900b10b4402434b87360e741a5480587320e7420080a518d11f5e1cd839f1126076446447c7904e0dd42e0878b0c46189449845f989da11fa2f0c5e10bf218fa1ecc6c707360e7c31f83d9051b189414647b18b0a22723ccc39b073e188c3128b2c8f073f640ba46f18de221a23b8c0b708351cae1b78375021221a238dc8f50caa22b237fc5bf0b82233405e886886e7063421185bf06e51bc614188fc8d97170446746bf91521954474422b8cb21b0c33b402f80f200bc2a682490b3e0e8c11587448cf30dbc1ba8109109119be43b81d91101070601b854d03821bc20d5c54d0355198e084885c863b04d418e45e98a5214c42ca45818a9a2522290c72b1051136e50387b0895f3ef40ba44ad8b7220da11ac327070208d40ba44ab8506221a240c5c10b7e234405e887087cb15a454043598a76007c0e5c1cb213640a411682a8851b22840ec88f082eb042442a8175118a23042dc827d105d071626f801b073213c405181c482eb230414681750fae028c08490730fed0a361f9828d117a0f9433781750fae0a3445e83591176131436084810a5214dc2dd90af114621ec28383351f590f961cd839d083a108c4ac88b4851b05d465e87d682eb1204084885506ea0e641ce81751186224435e828d07ca22f42558339095a1e1c34c87af0e6241e4417842d014a10042608678895b13dc27d88bb07be22d2255c39f073a228c32a88bb02ea230c35e8891021221541ba828d07ca22f424b88b913da2a9a240c39d073e196c51943e5851a05d446186bd1122042442a8375073a0e7c27a818d09a6142c3bc87810f164384519428d821212ac42a417587ca128445e86c109a605d414688bb0cb204b424888b9031a13d4084885506ea142c37f87790ee212b424087870957170446043e5821221541cd839d015e22d41a5c42912b10a360ba84a1117a0e6c1ce839f0caa136c25b90a70d4e05e420d88b511460ce426981450cde0e6c1ce887b06ce1be478384051e1905d625088bd031a1b041ce839f116e05d432a88a302560ce432d83e510f505d645b84a1117a22ec56084d3031a1b0459c8adb0a150426146810902ea21ec084828d02ea02f445a84af117a107c146810902ea1f5c1cf839d0956195445d812d118a196425788bd0d820d2c0c683e5116e436c24f8838895f02d4547810918d112ae08485290a6e12ac20a85ba89570a340848175114623143eb80bd116a22f437c8423118110263ea87ef052a1f4a0bac53b003e05d480282a9016a005c29889550812077456441c38bd2070c1de85a0881302d47dd838920e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1854183801f003614dc1cc839d073e17f426782391d06088c08482ab047a3b1c75383091e3219dc0ae87b708021e0467c412f8982068c07386bd0cb60dc40578223025e05a4470889509ea05cc1a58109118e21742e3878b0f021eea097c4c109c204bc0d180e707360e7c0b682010c422bda100c4c1040213d42fe86bd0cb60dc43c387af0ce5080611c8175021217f426086bd0cb60e6c1ce839f0b7a0804209841b083a05fc283848f0ef61a743c78677064e0e2a100c2010d96216211cc65b031e1d920b9c32f05ee2e920b6c0e70346088c44d8295110904be11180e7034604bc0b688eb107223d444d82850ed61dca0b6c0e70346088c0978173112e0a54440412f905e068c07386bd0cb60dc4057816911c2236c46a8895069604bc463816d0e7e1e2c2e3885d02120cbc176416d8f021dbc3a8850b0a0e40d40b684050911088e1cd839f03b202bc2514173905e039c0d187c102e60cd444141738f82188c2fe86bd0cb62a1c33b818f0f5e0424870834b10ca171c46540e781f6087c3f7835901f6087c3f78223034605cc05788e706e213d4363835f11f6130c07387790f0e0f5446980bd04710f562df890486bf03ec10f85d10fdd0d6665e890085db0bdc3a1423986b221d2073c6c701ce141a111c39d073e194c32e822311f5087e10f80fb03460bb4480818d0d8e02bc47382390a161dec3308a5d11190d662e0890485db068c07d821f05da0d64362890485db0e741cf86530cba0bb447d435983460dc407d821f015e239c11c817307360e741cf835f11a602f421383df10ea2414209882f11f617041ac88f086bf03ec10f890509f6068c1b880fb043e02bc473823902e616fc3c58751100a135c47d87ab061b125c4784239898213444028900843f051407d80af043e13044028b0c843f0ce40d186bd0cb603ec18380af0a76007c10f816919da0aa443f8677061a1ed444a87a30c7e0bf44aa8174843f02bc29d852901f6185432d81a3067217f42f38d2f028a0c1c00b83990a620e7c10f8f1506ce0dac1bf810908160e340ef823910d1087e0578145043d03ee26f80fa835f115c0d740fb89ce03ea1acc92d0f5505a60d180af07360e7c0b440fb834602bc1cd839f168603ec47188fd11ee1f0426188ed03b222741ac835f021221b42e3834b119d0d7e17b8ba5065616e441f435987360e7c3e088ed03b22274312865d09ea130c1b8839d14561e1c3f587790a0e107420981c481f72d0c05780fb11b623d41ac87e5031a1344810877b0cc2297444143598f060a2425640fb8cba03ec27b8b43034602bc4708685051b1804442428588622fa207dcb43034602bc1a580fb0b7e170446388590f82130c08487d705ee37643be85d515d903ee5a181a3015e0e6c1cf828d08460a1407d81698c4618940b440fb8cba13dc1b8878714561de43ee8a7109e203ec1af8174850b2d0c14684230cba13dc1b884c30a0e0a143bc428d8696197427b8371034602bc46387c109861f5c312878714561de43ec8507083a0712100c5bf0b8e21b20d1c1a311fe13d414687791686240c240835904020a163c38621015e0e6c1cf8afc84030f54084828511f2196448389030a7614a429b8531051216e410043d5920621c41ea828302e90f5614288f90cba22c432c83b9120d0d661b78375021221c2146c1a311fe02bc472828511f2130c5a189030a0e108c2fc4285850a17443f64285834623fc26f8907073e0e7432a88b11686063419c8a34843f007c0078106835f0e641cf8f2b08be3d6a0d1c1a3071a05d20d1c90303460a2442141a3920610541418870815f0a3405781a311f2127447f85e1035e04240ba8871013a0d747ec884307721fb4458818d025a131c1a3865d043e1ccc28441af8a6e14a429d828d0a620a14100849d11fe17843678a710efa1db40c7849311de06bc40f828b120506be1ac8871035e17241ea88d086b302f41ac83ea850b0a3424e88ff0bc21b3c538877d0eda124c477823f050a09ec038881f10e20f5405a855107d7234483e889e851b1374146849d07d6124c27580af034623a436384f900e631dc07681030fbe22040c6812d098e2c7430f83271fae05d227cc81109f20a2c47644f98a76007c0ba895507720aa226ec28d093a0fac24984eb112e189426e80731022162c02682f910c2295c08444dd851a12741f58493112e1374275c42511d91376249828d0c4a02bc0d188e9093a0fac1cc839b11da1ddc2c284eb081e220426382f30fbe295c3c144ab8c7e190431287b087d70a3424988ea851b12741cd839d051a10744ac830f0663107c21288ce861f233421088fc851b0a3424e830f0662221417e86230fd2145c5284331815e2c840ba430f851a02bc19885f7093a22143c186230d920bf431f87a70ede1d7c47e86ff05aa1bc405e88cc851b02bc363828d031e29c43be87790eda1e8c3ac830f07d61f442558331109217dc05e80b521ba255c43e858b05ee0b543fd88770b7a15421f5c6c714e21df43d180af05fa0fac49585f70fd60cc61cc839f020613bc23f430f8d8e29c43c2874103460c3c3438882861f1b1c53887790eb21df43b684c70c3e12ac42480bd10fa0b542df8886851b1b1c31180af034604240ba835d07720a347ec830f11061f4443c8849116a28aa187c28d0d8e188c27c84dd0fca) (q (ReplayFast.packedGroup 6 0x2124430885d05de21341bd8e7f022231dc15481070f6619541aa856110ca311442c4173814e127c2508499070a0e0c00f8017001e0a0c44382ef11fa23b444e85c906f639fc0888c77119e041c3d9856082db12bc0534169885a1da2084c39b073a1074210842512b2233207dc83f0506209a073c3cb1d4502be31782ea814f0d2c0b481090346029c5a188fd061e1bfc2c285d90346042441c80af11c21e443d1828d0c79029e1a5816d014e039c2dc883101f6233a0b6c109015e0e6c1cf8afd014e107c0b683b907360e7c05781090946076434e8621014e1ddc0d186c70cca05d4538877d0f0a1e8c3a081730bee06bc1f9868d064e1d0c17e88a8835f05d40d183990736159c0398aaf06022d4a0b9c4ab0c7a0bdc3d8416d8696042407388ad0faa22940c680e7021222b40d188af0b7e28c20b4c109014e039c0d180af073a138c1a581c51ffa107445388ad115622bc4528b430986333c2c285bf16fd042627380a781ce068c1cd839d073e05a40d780a71166195447d810911e210c448287770b0a0eac7a44109814e080424b8900814f05a40738173014e135411e810902e6029c0b484d5197a1f92053c10902e605a40d185fd014e14ec29480af0c2a08e424b82d48213068c0d784fb0d7a196429d8529015e185405381690bfa05cc264825d19fa1ebc11c816d080e1e1c31286230212088c24b889682e705a40d185fd0d7a08040d784fb014e14ec29480af0c2a039c1cd839d073e22b439588390caa23d42648cfd043e1ebc0e5840702e60fcc7a9423d873a0e7c32a84d90fa9042629d8529015e18540538169034617f40848239092e0b5432c823c85ab06bc07383ab073a0e7c35f423d821214ec29480af0c2a029c0b481a30bfa09740b681af0472101c35e84fb0cee1ebc11e878684bb34742888d0a847b05a4053853b0a5202bc30a81a3003e0e64007839f197a19bc08387991d0603bc2888e0e84730e6c7a785111e8904260b481a30bfa1af410081af09f6039c1ce839f115a1cac41c865511ea196433b87b50f5e1e8c0e584850b8e21a408482fd1109088e111832704723f740ba4239867e0d1465e87d0843f3d3c1f98f44840308e40d180a702d208042678b5f0ef61e3c10f86c7116e19ca11cc1a3014e05a410084cf16be1e143a0877d0f46087c073853b003e0e741cf85fb02ea08e4153823d111e195444c90db04ba1f4a11ec62505e6121211cc1a3014e05a410084cf16be1e143a085fb02ea14ec00f839d073e08e432a8b868473068c05381690402133c5af87850e8217ec0ba81090ef61e3c3c08779043e1b1c0d784fb04721a4434986950cb2228c20588f704fa20da11cc6770692102c3e34201843e14140b480a70a7614a4057861501ce068c1cd839d073e22cc32a88fb09862d7c3be87a307b2223417982fd114205d40ec838911e20d4421884f31ec106be0b481a3035e17f411e41af869606bc0b480a701ce068c1ce839f11a6229446686bd0caa133c5af88cb0ef61e3c67e41af840205a4053853b0a5202bc30a839907361ddc2b384e5024a06bc61d420182d214ec29480af0c2a039c0d1839d073e109c467877711a622942c285fd0caa232c2888c7e82d302bc0b4834b118d05a605380af11ce08e40b485bf11c505a60578201073e0e7407388a70caa236c32c84f703461af40b4878b0ede1d7c16a849711a908e6057820111ce0e7c1ce80e7114e195446d865909ee068c35e8169014e23842628b5f0ef21e143a087870b8e217408485fb10fd08061b783750cc5029e05780a7083a0e6c1ce820112b2231a100c0af0842238a053c53b0a5202bc30a80a705da08e41dd84550736080211cc0a707360bb429d8529015e185411c42ed814e0e6c1cf845308be0eec1e48e07024a3602155c4531e8d08e61cf83bb1e9508061e48e0b024a361a053c0af19da14ec29480af0c2a0e6410080a7073a10741cd900109d20d2c19888cc814f080420e8399073a029c20042018402107429d8529015e18540d1839907360e741cf823905560bb418485fd0fde24dc2658f311e4210c420288f10826234a184c399073e3ce479a84a70fca135449b42ed8a7614a4057861501ce068c1cc88b3115617f42648f38855714ec29480af0c2a039c0d1839907360e741cf86551a4622cc45285fd200108e6100853b0a5202bc30a81a307320e6c1cf82391e6a3c7c2fe8405047b0d2c4694239883a14ec29480af0c2a039c1cc839b073a0e7c11c9001047a13cc32a8482847b0e6429d8529015e185411c839d083a0e6c80084d7092e08f421885c4847b0e641ce841d073640041a588c8847302bc07381a3073a0e7c2fe88b30caa23ec27984310619080629d8529015e18541cc839d040233b4794421f815e33b2100c39b073a0e7c100845307763cf2100c53b0a5202bc30a839b073a0eec7a0417387320e741cf8f271eaa114c7ab416d873a3d4c2888f56825f3bf42298f1081f70a2413e810902ea0ee442840e781ce32f409740e781ce068c057821f0fba17f429d852901f61854183801f0732003c1cf810705521f4419a84091e2a25541b3412f81ce087c07d8307034602bc29d801f025e1fa43ee823902ea0aa43e88955081104be0b6812f01ce068c05781730446225414a887e82e7068c07386bd0cb614ec29480af01f6) (ReplayFast.packedGroup 6 0x3e007860e86df003c4e341c7801e071a1afc00f0c6104fe007813e812b003c04a4273801e09ca04dc00f01350d660078a4686ab003c314434b801e2222199c00f17190cc60078a14865f003c2524329801e1d5218fc00f20b90c76007908a8633003c5a5430f801e435a186c00f16050c2e00790b08613003c36c42fd801e197a177c00f1fa10436007810c8043003c01042ed801e150216ac2d5048236ba16ace2b048a368a150cf9906cd0a4620084b708c63342147c19903361c9a11ac18d046902f60c680bc838311340e0428d86fe136a142cc2d0a29079e0f38ce4844714f411141a38272068a135c6cf14e109762f7826a837f15340df42598a8e3462104c2091a25095e3678b24847b43c423241af810206ba11cc18d163908d63608a34845b1b045b1422b95861562111c6330541079e0fd81e6843f0ca453f421d801a09ec13e88be8427084c0cc819b00e60842109c3890403084c10088bf001a09a45b04213801a09a454f420184fe00320e5c19f033640a20a9c52b0a661652006c6450019053e81487fc828b33fc1b14137826e06640cd8bd30332066c58c41378332066c633412d825a23cc3f384cb11bd04b609687e309861f6a096c4c709a22362087c76b0f55029e6ce82451c490076120824d1b51003600e8825001a214c144886a803b16e409b800d10a621cc0e587cd03160d14423810f0e7e1cdc37d872f025a218c053884f06ce2cac0a780ed057e0072096c00d10a6062c08787390f1e1cfc37d873b0e5208041a2819b025a133432c81451fee054c43782bf0302126442590a110bd053e0068853068a062c095814f011a2a0a0e5c1cb108e0806006885303360bf4177886f0302212a0e5c1cb0e7a1e4c006885310d61b340cc819b05161fd452a88570b7e10842ec857f0425072e439800d10a6072c427832f0e8632f4433413790d616e429e852b0c2e187409b849b10cd0516266822a826f00344298873108e0cfc295853d0c3a17dc0c781450f9a072c427865b021e1ce43c78ff309821314431813720ad043e0068853067e067c0cd87a505de043a0e5c19f033a0d5418e414590e6211c0a2884f014e218c21290da828b02940a2800d060e0d9c541400d833e066c006810fa052212a006cfbd0396043c006884f0a7a067c437884705220bcc7578fe11d51072e006884f108e0ccc19a88731fb21f32087c10f164221ca087cfbd10de17fc423400d833e06740068b27063d00760cf81990b1e3962006c34f104a0d4c4398847033e067408787cd0a7a00740cc852b001a072c42d861d020e03bc3018ccc8397072c24e886683970d4c43981cb0bfe127c43741cb86a621cc0cf819d021e1f34053886321b6109443540a78282029a04bc00f039601a482e8097211d072e00780cf019a02cc04b41a3853a0c920b7c571041a40420b6c6470c961ae20aad0690c6d0476315857c8237132c26a84d116ad042619c8adc814f067c0ce866b0649006e502891513d231645054017802e35a41e28efe802f0efc1de8d6e801f006c00b8829001e029c145816c814f029c257800f0506005c3fd90751091005e00b801b801e029c14484ae802f029c00b84a10212003a00bc0170236055400d80a707320e6c0928aaf0c9a1594776411b80360e640d183bf1da9005e05384a1014e005c08d849f11c1046e00d80a70a7614a41cc839b073a0e7c225811b01de1fa424c88eb166e193430e84e311ea10c4770811d1dad046e05387b90036029c1cc839b073e046c09282651bda37ac32683bd1be5046e225801b0a7614a41cc839b023610c447a84df120218743018a62803f0f14769401782da1074007801b17420a0c19f833d0652005c2dc88750fde22cc05a8b40802f14844228ffd1059003e05384af001e006c053839d073e221c24c84a1093e01cc47e88e3023620ec58b89050caa05bc2718724801f007c40d80170a620774294800f0b2a06e4393415580360e641cd8d5b02aa35720e2c5c7124d06be12c83188347006c1cc839b1da60f2476f41759aba0ef46b24173877e0f2c77241558776357a00fc15507360e7c0ec801f0036029c1cc839b073e127c09288e3162e09947708ed70c9a04761de8eee803f029c73f853b003e0e741cf811c82df006c1cd839d17422e9420e83310982348a0aac0a71cfe0e6c1cf81d90a76007c1ce849f02362c5c08ec6550551046e00d839907360e7c7708ed7077e358207dc627050902f62688a5c8037029c257837f017a1fdc05384a1016a0dfc05e8385014e08d429d85290a6e14c424f811d0036107406580a3011a02940aa401b86fe02f407d80a7023a127c29d85290036413c356869f00c619442dc861c80370dfc05e80fb10aa029c24c811d093e02d41be8385070608d410e811b003620444048817101e2004287846d0efa1de4409876d0e5e13fc83e87ff1cfe0444147818902520c2a00dc01b0a6e08ec05e8257014e14ec00f87270a7e0aa473f411b873a0e7c32a822d106e40ec3f98833106a10c44c440fb8bd202f61c28383014e14a40078173093201cc2508f830436192407d8b9b017a02d4066841d02360a2441582ef1051046e08d88ce81f7224c07d415582de20cc3e58b6d02a9046e44e88fd023623b20b9c07320ea029c24f839f093208d429d801f002e003c1cd839d02e6))) (q (q (ReplayFast.packedGroup 6 0x3f94014879b00da112c28084ff032e2f1c0a4802d01e6023c06a8c951482345a0cbc0ad19ee00a400183f107823432096c0290d5e1a8432880f78f36143400140d380f600ac014800300da112c5b38c0b182643f461583fd03e62e640a68149168e0b2c2f9879c80f700ac014800300f600d43cd80d280f700a4001802b00f6034e5b380ad077a305a03dc02900060944014879b15f6000c2a2806d08960e8c3a586f7074213040de807b08fe25dc80b80ad011e0ef4640408f80da112c06980f705620afc657407b8d5e060c17580290f36000c2a2806d08960e8c3a586f7005601d40a4814b002601ec06980f7077a0ac45b980ad193d01ee63c825f1745004e2af86af03060bac0cc802900da1acc280817d0a0617ac15382a50016004c0dd83b30afa0bb41188ffb093e12fa03ac0f301a2034c06a81d312b63222028c2d907c900ae014802b11ae000c036847700a20f2c64d405180da00a401588d700a211dc3cd8075000601ec04782c90796304a047c0290056235c036847700ea04b4001407b8052000c04e863b025901d623c806c80a300a403686a10d5e11e4328402b83060194076812680530e6c028812500562de4036805108f233842338cd31936112c27e84ff020601d46098029059207ec33a837f09a613144a5407580a2061c2aa908516a23f2a015c051024a01b40288479005607240cb802b00ea0efc5b3407580ea01ec036805108f2130435486a1011e0c9c338838b0d1a0e0456e408f811e0e6438b805080eb065c03d805103c20b1403a8b670e2e2dd20f2c55504163f2a0f0c06d00a211e40e4802a832f01ec036805108f200ac225854d032e06ac164812503930efc5c8419783ea01ee0288075024a2dca03ac3bf00550146015806d0982083c23f897700a2405c03a807b0aca0e1203dc075006a25dc036844b00f632540cb83a30a9a1594615419781a61c8a03dc97700da112c28084ff0a923e943a3878d153a01ec06884490a5e176c29386050c72165c1dc81e10356301a03dc06d089602aa03ac1830d5e25dc174816f00da112c5ed8bfd17ae2f3c2a482b305b201d4648840680eb177c28084ff0e8a1d1c386871d0f1a0f9414c860503c2034431c90fb089101460c186af00da1304107847f12ee0ba40158393089613fc2818c9b17c6338463e82cb032e034c0f281c916f2014428c80f7060e1bbc36d807507c2332c03c807b175a1bac63141c981a6326c165802b02de30f42b4805305b20a6438f8f8b03d607220f2cbe300660792203c565179507960f28c12880b2a1406882a7040d083e326820f202d0fae1f5840517b60b045ef4405858e0b3464b43eb98162f2c1618c0e841f01cc2cc41e583061594093402b811e01b40f28c17005611e43269017041e1662015c08f03ca305c6638c9f00da112c2608cf7005611fc5f3897705962a74640402b8a92023c036844b08ce33ac1f5802b07461d1c3c687170c0e19c465a402b811e00ac3c443eb993e0b1438b8cb483cb023c6638c9f00da112c2a6803707461d2c38581e5086e06ac5f382c908f233da0f2c08f193e01b426081830a021abc27f81e503f631045be896d02de0ba4092860c87bf0b2460343d985660abc61543b9841e164a1cec2c703550e6e0c383fd16c9069e0d38b67077e304a1cccb75077e32d2045cccb0116318a0f9c5dd0bbe07cc60f41ab99222b440d5421780da112c1698aa3187d07ce4bb8c06825b0f2c670411b8b0a162448f40ab88823e92036c06d077203d40de800303e607c4055811b15f6166a08dc06d077203d40de86af023613f427f8399025a1acc2809017015a15f425185b1001d07ce1cd8c9b0772000c37383b900060e6c64d80ad077a327a0b0c161035502ae055839909fa13fc48a8a05098e280a055c06d09fa1404055806d03e615741ce845108d507ce1ce844d08a201b40c186af17c6326c0928b790772000c07a879b03e606f460982eb042e3dd463e82d9055e26da1dcc39f00d90e760368a930736334c22d8bf1024a2e141ce83cb00050e6e11e806c82370e6408d839b0b5d046e27e84ff02360ee426184c913090ee627f84fd023625fc267897a80db0e6427e84ff077201b41ef83d907d610142688b54880b13f427f841f12f50fae26184cb13010f661ec84cb09fa13fc281896509a22cc21efc3b900da13f427f850307be132c268842116610f7e1dc806d073210841ecc4fd09fe140c4b384c312c901b61f583d915220f7c22e806c87bf2ff4686845b07bd0fae227844d1a1a0f7e1f78ce087b3345c681845907de334a1dcc3990d4213f427f839b0b5e16e41dc897107b224ba1dcc6a107320e6c2d785b909fa13fc1dc84c714ee2cfc1ecc2891f7625721dcc399073616bc27e8b450b7229e427f8289077225721cdc39909fa13fc1cd861112dd0e6e27e84ff09a6133459e4399898205f41cc839a87af2904652406d97fa113c22c8bf100da2f8a1eac5db0bba177c8078c8887330e640ae8187024a031a1dcc6a11f750e7e326902a873b2a44815864d17fe345c22c8cd28737028c0b24399898205f486c438587ae325415d8c2a870725dc63e437f929a1334579414f833e066c0a7405f80be1bca1bac0a309da0d661ac816486e32f5420b806086c31ab434f865082d70d840b5410f8ae6338a07dc10f01f5) (ReplayFast.packedGroup 6 0xc601580030a06140401486dd077a00bc46b800500020094225847108c233dc0188cea804f009c0178bed0002009402984611a0603540098d0d0056117c00280aa80a700ac0178bed0052004c686845f0a9200d4651800503061abc8158639044a340c4bb8c8505d20f5437a816f05b2311a028c055041a417a015c001004a0fe4015402f824a00a2015c029015a331c01783ab0056338464d80530aca304c002850300e607d44de402f8056338464d8053005202b46638051005d014e00286a10d5e447c00140518a0614040028adf083e00a403286a10afe0f443a7877f04d63eec56b40378a5e149c2ca402b847a00ac0198bac805700040128471047a00dc1cf814d005a00aa01bc07900ee022a015c001004a11a411e8cd301aa00a40568cc7073e03d40298c9b000607c40c981bd072e1b6c36f87030e2209641f28c1305b2157c63e85eb0056186a014c18700520332018c0d5015500be00284fd0a02140c57083ab15dd00a60008025030e2e02013c00107e60092011c5450dc5001601180050d52060c0be86af18ea01446578027192e0b3c1688c0b17b61e6c0f282eb215a0f6c19140278d423eec002802918ba00040128051195e009c60582d317b6057c34583e90ec20fe401983671942112c64d8ba7060e00ba014c00500a232bc0138c0b05a62f6c0118c7506220004012815f0d423eec12d8362804f009c2aa8fef0aca00a2013c00509fe14040118c75148232940288caf0bba0e5c00080250006009c2a18075006e01b4605879b1fde115c5d3807b18ba06541f482611942012c2cf8c9b0e021d14018407b8d42094c1888fbb06c901b6002805100da32ba03ac55b000a01446578c0b00db0b4c0a68033174d0146002802318ea000401281830d5e004c07a81bd05d63dd402883eb0d12155c2f58001004a11c430e4051800a008c63a85eb0d5e060c00980f5037a0bac153800b054a000c0cf855f1f0606e402886b30a021abc281806d05da086436e857c80db1aa40be90968047008c15b82b5000a0ae46578c0b0f362f6c000802508f60e7a011c005192e008c15f8005195e01b4009800280db001415f8caf0576302c028c0f100a200f48774051837a15fc0028b730796326c10c8fec804700140118bdb000a014438b8c0a80a30af400080250ea60014657403780021a2c012403380020ffc0124023992e001600280230aca30b4014c187018d008e00280030f360b2c161802901ea008c661826100960ef46704029800a1e6c16580290586330c1308afb211a405a014c0050f360ac4161855f000606f4000802508e200a40158c7904c23e0c025803d18fa0f2c5b7402b80020094238855f0d5e060c17581990d661aa40be85eb1a0e0a9c152868900160c8c7c181b90462003c10c80ad023900a600080251a02186c2f58c78802700040148024800b000401280050056004c01980dd006e30ac1628c0f02be11cc09281070092069a01bc02b00260b241608cc300020094239876080670f641ef8c9480570014000802501ea00a6238839e800b00141f58001004a004c3448faf08e2193446b82c70562301c2f58c148027004c61582cb1795004e16382c917f900163578183037a0bac0008025000a11cc00982c905821d846614013800a00040128c2b058a1d846074005800200947ba87531266301c1568c0e800301b40008475006e01b422580130052000c00080f503d2014416e8c7501da06842a384ff0a02290465280d5187e0fac3578183037a0bac2f582a5062231741cb803300562dcc0c88c9b192202b43a2874b193e1c343858053096206a4110800480a300dc35781830052000407a81bd05d6000c00985470322009c036844b0a02235c0a6847d193a3dd45d38c9b194a31d41c88c910382178c3a28433194100de014800100da00dc23c88d6806f1abc0c18029000203d40de82eb0006004c0f4854700da112c21b82c7187e1c240688fe503a6081c2f58404800300a400180130a8e01b422584c1000200dc0fe805101da0b1c16e847f03560e0a028c037002600ac01488d700a20b242e140518052000c009803703fa000435786a10ca2151c036844b035644746704037805200ac5b98037024a235a01bc0290006004c2a3806d0896000464d8c910e961bdc01b84c101da023c23f897718e9000602880ad032e00a403a88d700da000c0098547089607f416382590e123f940008149025a0ff410b407588ee01b2028c0290d5e1a8432880130056000c5b98b9105924472009c0290306034c57d8127005203cc07a800300f6034c3cd80f7029243f464d81f100da112c3578183037a0bac01680750dde1c340568013198e014463e40f781e643f401480f301a61e6c57d807b09821a840be8c9b175a097c1c5816719660b0c0a58381128903ce01480d30f3601ec00186a10d5e19440798c9b0a1a3382079c0f3037600a435786a10ca203dc096c3fd178d03de01480f681e706ec07980ad00da00a435786a10ca21e6c57d80030896130427e817d09fe02340a4816507de04b42a1863b059625f44c184c50c1104b667b812d1a1906ee0568197993e04b41f78ca2825b00a41e0800281e702b4014879b00061e747f28197025a327c0798ba707e20f0465140f380da112c28084ff029200b4079808f01aa0f5c63a41978f3a)) (q (ReplayFast.packedGroup 6 0x33fa0f0c6350c660bb20e9ce31048a36920e4c67f0d06004a0ddc1bb039235ac1dd8d6883930f0c1e48ef8803b08fc00e81c90369073e13e8a948393007411f81c90e1e25420e4cc2d003907061be810d01ed06e66ac8ecb077e3b320cbc1850199039e13d893e815b089c5e68f0f077a3c0a053ccb9014e039c6a740a7877a0efc6a940858242001200bc01703823be2041d06b1f0501ae09c8004803b0074035823f010a00741fb80a7003a01ac11f808301590366352869b0ca102b63f0803904e60df4109823f015a413a053c0a70ae2153c00e806b06fa08fc04180d9004904fe65b813f1a7a0f34730413f878e0f246a140a7803a0ff403583ed082e01842b34085816a065a041c213097a01c42d180a6804f06446e8401d839201ac05a801d010a16a4109823f03a6009c04183ef027e367c0dc83cb1a4d06e600e823f010a16a40e483ef027e367c109806b016a074c013808306fa0ef46d08293079e12340e78004827f08fc00e80850b5207241f7821300d602d40e980270106093c09f81b91c9d074e109875704ee1a7c35380710b9e003c5d9413f803a093c0e483ef1c9e01ac05a808506fa084c11f83bd027e39440028293039f021c19886ec83933f6c035405780ae018439040278a9e16a401341c19e120f2c6b540a99da20b4c6f4401d803a16a40358213047e02d405481970382153c013c0270b75065e1098196838302a41fb806b04960074054826f07fa02041be8213047e299c01c8273015b043405640a980d602d400e85a9042608fc054854f0b76009c13b9071165d009e1be826f0ae2009a054c06b016a09341258213047e36fc054875704ee1a7c35384bd00e20c24305868d07e60fe46dd83c71b6d02a6125824d015236fa0ddcf031ada0efc77d41978eae09dc2da80710612182c49440278b220d5401340a9849a092c03580a91b6e0fbc1f38dbb082e01841e08db8815301ac05481cf0742151c0fc824d04960ef41e58db91a56049462a8d971b6636f41ce40a9849a092c1de83cb1b720a4c695401d8496090400e83fd1d2601ac58083f7145e0f1c57a83c90776352c5c78e94814f29342ba800f125102160538243049e3662041ce57049e3692035c083161202140cb8389010601ac11f80cf07de393c054819700d602140dccd3b0796395a0d6c133065104fe1de813f1ca1065e0418b09010a0e24041823f032e02a6054821117dd065e035824d010a033c1f78db71a560f2c6df413f8af60eda054c571042642cc2d4854f0022021c11b82ed1c7e199c190409b85963962041c06b035a020c71282451b3a0ff472780850436084469d85710a9e303411f80d907920efc729809b1ca1021603981ac810706b40358241003a020c1fe8e93010a08446a585710a9e317c11f80d907920efc74b8e9501371044012408580d6090400e8083018a28bc06283fd1d26153c62f823f07763a545c7856f1a52316c316864f0c9a02a41f685bb1252347a041c06b04823a64120801d07fa3a4c1e383f71d2d01ae0cb82130496090c1c0824f010a36641c481ad037206ec1fb83fd1c4e16346018e2b07920eec69a8e29017e00e40358b8f171634a41db864d01061584248849501362e741ff813f12ba38ba0ddce310436031471583fd078e389a0dcc243049602141278d990372153c1fe85911c4e15bc1fb8e29077638aa0dcc1a7035b0e245f74085871208fc8598085161241c45f741ab956e09f459141a9824600120d3c0730435065e0cb824b0486093c7118b091b35068606e8020832f3904120824d1d1e2c246d9403b8076437a0cac67f0065064e0c280ca83230b1c1658e6e815f02bc175856d0b2105f60be805c831326544cc81c51315061e72281e31cf1035e88780d70dc9060e0f581f51c3d05f65548b1304fe0a2c0b8c41f157100c601882a682db108420f8b5a82cf10844b3415982b210840d6415995c61094570414da1fe127c2cc414b82960b1c1578de2829737bc15d8eaa826b366c72481491b9104b60658af1023f03ac187411d827a04e4010411580d20c7400280b1017e0c340b2410f86f6044400240f7816a001202ec05d084a108468d89f880bb285c20f8d1b13f5016602e8059000900f601e86b081eb00d40ac800481e703cc07a8e1508b237f207ac44d089e380a079caab1c31024e06181111cfe0014197807d01260c74043814281e30c5c04386ec81c7196c19c8d2e81b704d41a8816281b3153c17e817080bf275c4db809d05ee26ea000c00100bd0356000810e81a700040b640ad800209b2055c001023d02a60008a2881270004171408f8002036a045c001015101f6000811480f7000422140798002158a03bc0010b4d01d6000807c80db00042f240538002343a01ac00112e500ce000896a806300042f6402f8002038a015c001201900a600087bc804f0004177402580023e5a011c00101b1004e00086b8800b00040c440038002017c1da40018a0600a40018001029a2e3c0158023005e0eec5f340018066000c011802b0052000428186e1171e0eec5d84003805600d40118029000a140427f850307760f1c36e8003002633dc22f8fa5153a1d2c64086f71482024c6754023804e00bc281850100521b7401580050002009435086af11ae000c01a83bd006240ac328846919d6115406a87230045) (ReplayFast.packedGroup 6 0x83479a4243865e0332120d04d225108f60fc8eea846f290c1a542359db23b8c1df8d628467094c2d540e581ca0012118ca0113ee273c0e289ac8457084c187422580be082c5d089f3139a276c4fa82951375087e73b81ef1d9d087638a8eea842f062c52f88410c462742107c3bb1d09082e4e98a1b1386286414a89e0840f062c10341178546045c15242078d860e1a084c1091595081610f87c283ef3a0c105903901e507b61468c3483c7289c76c41e1818600120edc1bd00ce01548498058835729240d58a3c834f069c21c8a6c83a70ce411a41cf839a34e40f68e1c839b078c0fb81f51a8d070617f81ad14d5061e18a82a48307060c0c341b580b2076a0d7c31306d506b617d8301013906ae1a28924834f0cfc19e8938832b00bc223413982720c7a0a2c14506d902260878089063d06461028a6b05ea296208ec379023900e65ea85d6801300e40048020823b04740d44171a1a224520aec07f128a0d0c4a94141866e2512096c32b0682250a083c42f025903d626884cf1241017e4eb805e81cf010401a409f958e027c1e683c91db502e65a68126813f356c1e38d64811727044db89a5138607144de405f80be027418086e880ff0cec1a3834912c5009e01381910592383a03bc1e105d101ae0f0906e80670d7c57e4025825608e200ed01918ee01c2007c0710421000e001801d047e003c2a780251f7a2fbc1be893b0b761a0c33f80330b2900962a783dd1d121a0c5118377004900c6043823a8057222c063402587ba0654818400f8006007411f800f06ee3ef40354011813e0264199400f801e41c4058821d0166004418680b7016a01cc5bd8003003a08fc1b683630cca008c10885710a9e06b401240238aaa4212008c951001f08740398003003a01dc020800f042206f40338011039a02d4011802100fe0212008c073003a000c03b800f042206f4033815d008208fc090836d06c61994008849f0062193c07a8107034605e40154011847e06f40338041003a0574090808d01ce01d41b684e701720d8c0e780ed064e2dc44a78011083a088409481410dae08940d54011837a019c0018571043a15fc066909301660c3c029830b01ba41bc00886210c02409a03bc073111632aa038c57100a501ae2a78c5b18a61a0c33f807680631dd40d78a3f011d003e2aa8fee801304340354003834e003c5f7838d0006002406281a7052602fc11f800f17de3ef4038841916120ff46c98a6f00ba0a1c13c8171157d00260d3823f0006364c149800f003a048c00490b301e20b6c058800480130024045803107820fbc16a40d5a07e194431781de81732fdc144827d156500c60048031077a022e1078241049a36b2041c22b197e2c54734404b8a7214ac2dd4031842e09041268daa8013074c120824d1b61001e29180528007002400380cf16d6031c21480b100623f6400140318012001c06380b3019e10a45d78377001e007411f8031010602e4025808a817308fc0da408b8012033c21480c701622dac001c3ef0012001c1bb800f003a08fc3a48c530006081a041c0070012031c5d7801d047e086c118804718ed00c600480cf085a10a411f8031036a001c5908009019e10a42168031000e031c0598b6b001e007411f836b1f76086434d81df0172148c2978083064900c60048007018e02cc067841d175e0ddc007801d047e086c0eb81ff0062012e36a83530116070433f80d4806300c41198fbd009627541798a1c846700c47de801d064e012c50b891d143a287c0c684d3144908c67dd869d0daa290c174836b053a0c3a004c3fd185a001c1bb83f70011089e02c81d6809709f44d9890b135e19ec4da4031934a09f44e24009844e003c11f813f16160904296895f1541001e11f8007009608c2003c00f046600c4118837b019e007411f855b047a3e0c33f8683000e0024859842901aa081a018c23f0062012c007823316d62fbc11f821520ee070405c80c68063003c1198b6b019e2fbc00e823f046e090c2ad8717050a3e0c674800900160d8c8598cff00622ad41534243801e2fbc1198237003a08fc11ecb6b019e0fcc38b816506d908de007821520ee16b41268012844b0074193828904fa089455989a9156108ce6168231801e086c5f74227801e16b41208b09014d00ae01580528023004458d827b1579039e11280e712c10896144827d127906ae00e8327081a06aa05cd041017108860608004839f2fcc14481ce817333cc296805280230a2413e8aac801f02e4008823f001e413a103c0a7048a004a0e0c207049a09140e9820f078a34d205cc011047e299482740ab9c9a38d415f8dc8802708845cf83cb1549000600083b2801f173c0074011803a089433f8683047e16a40d385b501560d4c376801101720e3c134800d06fa004c13b81e10af20772055c225003a1a2c11f80f106fa02d40e080a30156031a0e0c23f016a00740788269001a0d8c11981c1013e01bc0634225847e02d43ab801d01e20df400281a718a61ada110cdc11b860f146964217963e389a107cda1048a38a2106c45b01e5082e079845f1d05081e636824103a6308469341fd8b4a199c17641fb860a413a007c269001a01c42e5800f06c107ce017900683d30fc437e41e587e605920d3c1a70ab600747f7871712a1035606a83b480630d8c1b686830062)))) (q (q (ReplayFast.packedGroup 6 0x5de4ff89b50b9228420b6c07318a207ec0bd817700ee124c09286dd08fe05b44aa80550e4e070a025c04b03a507a65b5807303d216e40fc41e980e607a41b1417386c6080408e401f803e05cc2d680a70492004a00cc01f0b5a0b2400c421580e63fa208dc11b042a16242c58b5d16221be45ac421584160adc37c82e113c907e61b381e9840204e20e9c13906d507260cc828c829308540cd828c82772dec5b58000826b270c48689c1031a29a203bc077014601dc081813500d201bc039809502760d6c081846f04020d6209dc077026a01cc0378069020611bc0068358826b040c173846f087d01de1fe81e900e60e94826847503d207242378493093a127c23b83ef024601cc0a6806f00ee067c0658af10326025c05a80b700020f9c2dc813b03a608f40ac816715120bfc09a81f91de637cc0a48db483a709f4114829d004f017401381d284fb022c013805d027a059c544869f0bfe0a547dd805f1de901de23a81e90392124c24e847708c60fbc09183a500e6053403783e70b6609f403b895901962bc40c98107016a089c2e9872700ba009c045408786f6043c07080868157168410181f901550ad602f821683930fbc24e81e908ea124c24f847708c62bc409181930002032c05b80b500e6053400182b50e4e08f459d906502b215e462981c901350bae006811c83d30bac0f482e6833b06740cf814504250bae5d782e6854312ec15042e788ee049a12fcaf118c9050e5d0825e810f021c0a142bd9ce63d9415e8ec485c73afc73382bd1e9d0b1612f833d02350ad65a78bc9056902464d78a0d13a602444fc4217842e2ea45d082c485a33efc5dc42c593d627cc12f8a68842f286448d89ef142e161410b42ab85563c6a161c00313190b0607b8bb8856b3d447a48e090f3e39a2157cc2f02d900c603990e52022015407b852d006105b60cf8a4108761eb418f413d82da27fa09cc13d02710a5626684d3142509e64cd899d098a268a0aec27902b90a164c889a3131e0a544d0412d825a26fa11ec28504790ab63568f94855737dc72b879f1e250a9615a82ae85230fcc1f184b883e307c41528aff09922bca028c291055e0f1479082ab1e9d0076028801c82d713bc0b542a98142195a0d0c19f034105f620e817c80130de400440938126060200ed0f50039087e60d821e84cb0ddc01a41f185522b9a0e7c09b160e38da0a0c265032207c46eb412d95ce251c574818d0d8e073a054c12d1596050451e409b81520ab4160809b1b950b0616282c31ba902a6054824b849639341688dc8855b0b1c16082c91bf10a461568d7882770a4409d8fa283fb07f41b742b99e0e3c5c1de8efc837f0ae40df8e630a863982000c56100010b761418a9682e327f40b842cb9e023c2c1df8d70840b0b2c10283c70792365216dc3a9123d0b4e48689c313922b144dc424d92222454490824d12350a9e07a8170849f093c15341cf839e143a167c68100da186a0b1c17902c50a3618780c6840b35f41e68f3a8213042428d828d0409042614681090a3505ae081816a85973d7479783cb1b150aee05880b30615056e0ad8004857306fc2a585471e750ade8618a1e856b32ec799844f1e750abe7b28f3708a63d7a097c12f1e310ab65cb8d77089e35f2154caeb098a2b92153cae7128e134c2dc8aea854b130c2678af882e305c4502424f849e134426785b912a5093e4a684d50b722bfa0e7c587049d07064878917123203ec48841ad835a28820dbc30d024d06465e290371c26114c700401997f62d2479283c51e75002e0058019080606da0bac003032105ce0e081cf013a0be451c401f803e05cc0ba40d38cfa034a00fcedb003e356a151c2a305920acc69b42a39aae0abc6a2419183222ef214cc58915190a0603082808513274c50c82f31385055e0ab89a2838326844c782f3131906b60d681c11479073e17f82f114b107360e781cd18510a065ee83b10ec615dc17541438636050a02cc05920bd02a60548e4084eb0384154420d9d7a3adc1de8ec2840f397c79c82bd1d7107de56a8acd15d62b9c4a3828d0cb6134c103400d80060032099cbb900c61c4a072c523208501e6154813300f1003600687f1050220f2070c0e101c903ce0fb80f308ba08320e1c1c30115074e4dc81d31385096612c8a4a84bf097c13a427f9be6392c15d8eac84e30154138425984fe0a2c1408a94834f2fac12c81a6850f1874036c13300d90976031904f177103ae12e80ea83a727240e9890c850b080c0fa8e6c83fb07f42fa427f95b209fc54c427d8dba310c2e68d1e84e71094139427b921a26f44e28373138509e61a6834115b908f611e8e4484ef276c14189a684bf162c12f8b2284eb097c4f8425997d6160c22d8f6484a30964128828b122509ce50789fb142e17244d8426f8a5a14942ca426d8f2a2e0a02ec41d00b9096612c896084d7277c4ee85c9134d059e4b481671301046e08d89870b162472134c4b50966100205dc0bb0631097e2c4858513e50966489827f127d094648982811279069e79d845d1e6d0156873805521ca02d413a409584260252096c12d05cd01fe03f81a6825b0cec09641878be2061a07bc37d01ed03c612d80f0849f1b1434b424d866a33d2031c00300c5092e16682cf1be9009e0138eec848b07ac6eb407780ee066c172420d88a2) (q (ReplayFast.packedGroup 6 0x1a7434d8327006a03347df9093016602dc44580ed0082021411381cd000624244ce8bb702ad00d60158013001203041c6815100820992015c01105a2004400985990b3a0fc400189090012265c4d08133133e10b41fa8429133a0184268840e8023004c00480350aa6004406681971f7e424c05980b71116400c0208023053608440388fa712aa06942518cf30da6051401581ba802300d400885551fc6004a008c211037a019c00980c1124600240738010806b086c01a80cd0e1e222a01ac42d043206f403380130436010c00484a302a2044c03a80351f7e424c0ed81a100a63f8a01ac0130436010c10c81bd00ce00240a880c10069007e1fb801380263ef42438013018e02dc05a80b3175e2dec0938923003e193c011858d0422077c73f80dd00f238fc0e3866900c6023a00fcbaf024e031c05a80b30162086c10c809f008e148c0d08e7f03bd004e067842d001202742cc8baf018e02e42ce8127016e02d40098cf30a5a149429a805b2206186c001804a8027002425180cf013a16645d780c70172167405a8b7b07de007c1f981bf00060394009899709160a92026c997009a29e204fcbaf0d550276067842d018e02d405980b1175e2dac5bd809d024e33740118047210a08640d080538a463e9c0294087810e13442678938813b002425140879516135449a4081941a246c4e98a1313c2132c07d407f8d6a04c2026ca2d149e013453e407797ba0604251404b8032263201dc231140900862918c70803f002430c855701920b3a005c09d1926069c09640098012007c050825f001601cc24f859902461274004801f00d2040c03780a1012a0d6c19382a902d610740618021004f080418e4021821e001402f822500ce07bc654401f801601cc006800b00d20024081806f06e9002e00580a30011002e0048b6b18c9002600f802706f6044403a804b00d201bc03980bf018a127c2cc803b0332008400480e100160ba415681a280170954005405580e604ca01dc04b004e124c0aa8125093a007c06280bf00e601bc034811106f601d416b80770896020c557800303ea053c01080d101c20ba4356805d1876052c01d404b803e0294025800d00fe03fc0828027061e043c02a8955164206bc1c44055803e012c03f802702220dec03a8055061501fe63b802680ab04cc0ea8bb88097009c088801f06f601d444881cb0616074410c8941015d009e00f80a5003e009c05f806f00d2012c109805501020024086807e80ab012c013838900e60154099407f806225d2015c07f005501ae142898c804f012c1098027020a03fc187806a8097012c092801f014a029c025801f00ee112c24e849f024211cc23c8087169a16641bb809f04422c842ce810b17f2000c16180e504f20af204fc5990ace04fc102809f1ef2079c1648289192627140b084251e5903c617182a3077e081a053c49300960c9c03b849d010e2d3424f859901e2017c04f4087803e012c07f810512460c3c655404b803e0294025801f004e2c8403980bf00de01a4175836a804f007c052801f026a127c24e888b0926007c0538599019a167420e801108521914013404b8096021a09ac199002103c62cc841d0b3a05d410b40a7893e007c6398010810f021c039801f017e01bc0348172810f007c80c819d002101ae655801e8097029400f4027800602440c4898e803f007c109802702fe02c405980b50616049c44880c3063e0e2402581a3053a3fa48948bb88097009c0bf801f042602cc058830b1122127c09380b709261b741c480c300ee046a015c15d0355009e01380c700de007c109807300d204740918125093e12742498fe90712032c133841d0b5200ac1bd832f010e16dc035402b80be00ac04d8c4d0b3229cc162827e8057166404e8c931be636d47678135028e1d6c1458944804f127c06380730b3201bc00f821300d2047409281b30712000c07281ad1be63b3c72582cd0151007e24e801f009600ac05380b7018602d4058818502fe0984039806f00d201dc249849f024a00042cc80f10452088c0d1819f055e0c3c14e8fe108fe1a2c013823d1512056417f8aae83470b941748579198105b60cf8a3b061d03c62cc825b04c20154393811b06ba0d3c7dd86bb0d3e0174078411b8b32017c55740a78056098400f80730096043c065841d064e124c24f81a906ee1cd415a402b80560ddc00f807300de01a4032804b0926127c09181a90002166407b81e10ac202c45908fbb0d3a1a6c34f808503ae364c859872700ba0b54072811a810b02c40e587bf061e091c0d1836a8057007c039804b02460b0200fc49d0926012c00f8bc102da09845d780cf018e2dec0938561083a02c4059849f020a0c2c0d08599033616e40ff90291042022c40a87c9184e207200fc16d0056127c2cc8493009601dc08280ff169a04840e180f706ee021400080b1061e42cc0e5801e802716b40098705014d070e07f8105033a0a320b6c951018e248c15d404b893a012a08dc98b132a2f2421540e581ca2d3a025c04b042a2daa08cc11b1dee37cc15f8eac81e3082c04582db031a09ac37c89ff13b226d40e28a1081cb1a3c14c404b83d22dac19380f115e22c84025834f083a10a41f985b71f761a7435d8b211f7a01cc62881fb092605b42fb80e5097e419408c872704160b4c16d822d031a) (ReplayFast.packedGroup 6 0x1c08e832f004316e4597836f0cda023a009c005051e0044061806f00d2002c007811d0042002c24c801101860024091832f00f6003c00281251f7a43941f7872721d6050413640058022030c037800b001e001c0028013004601f459780ba80470044034800f15362cbc38940138012002c24c80110186003c002803703e6193487f8429024a128400e818100760fcc079400580163ef400782010022002c061806f00d2003c08e8005002609c47ca807d1cfe006e5878360802700440618123065e01bc034800f023a002c7de84a1000e00241f783f30b72096c0f681710035001600584990022030c0048123065e01ec0378069001e04740028129024a3ef425080070026008673f818120ca14bc13a40138852107401d808117520fbc00984c1038214243bd808b0cc23f7c05e833d13b5004e01d80f30c9601b42dc8c148023002c7de84a10932003c0038009014a2ebc5e08b6b16f604ec09383ef002239fc0c08445053601640da80470b3a16e41f9829102e20e54028826c8023001c00780a516f60044004800b08522f045b58baf093204ec09383ef1f7a12841f98012803f09dc4f1401380262aec0e640138116004c01b864d1ee2402c58381cf0b720a840b880f10469004e2db85b915760064325828680232f045b582268017001c00780a50852002421684a30026044c2cc800b003e0dec03b82811f4e07640cd801101d21eb418f859d02a2011c146401f800e003c0528429001210b425180130016166400f90e51fd21c9a00fc007001e00242518013022616642ce8b6b018e2dec0a88047044e30c47c08fcb00be148c7dd805b16ed004e089800906fa2f0405a8645065e015c0088271045e0c7c017848f0d3a1a9435680290e25002e004842d0946044c007801f0186002c16b837b0072053c19780108017007c092806f00d2002421684a30226001c00783f321ca10b42cc841d00160ddc1ae838903c218641a7810b04160a9c0118119141238641588ec68017030c0058199023a004a00dc2930571004e20e842d0b7207b4112400b885a10741f785b90b32017c30c801b0016069c1258012803f002421684a30852001c052800f0b322dac0638b7b02a202c4059801f00ee0a047d381b50342008402380490032093c649827a803f0fcc0078007014a031c05981d7001210b40a880ed094610a420e801f06ba3eec1c486bb0c320c9c1a7811704160a9c011824d141208e477a8e8d1d8e04ac16c89ca8047166464989b71de63a2c16c8ec4803f10b42cc800907de16e41368b1301ea017c0f1401786ae0bec1788b048027050c589400f8046004c0078009016e02d40c28007002e192c03685b91a0d005e03980070046004c05980b102fe049c007804703423e04004818502f212640008fbd094202d405280cf03622b4c49180170c92163413083f3052216e40fe810903720b2c01882b303e204bc00f40319d6235541df8eb2802f086406c80d50da208cc1908109002d003e03980070046248c009817f0166049c05b80b5030a05e410d8211001e193c2c68e7f01ba01e471f836e8047004c05b80b5016602c40bf800700e6002409381691246128c66e8047036206847c08fa70046086480181a50065008e0ef80610af22bf200fcad505ba2ba2009cb51000f001c0398d930046001c0398013016a3ef45dc4013800e01cc00f81530026032c003806f003e008c039826f1f7a01a408e84a904b9007e00980cb011a008c7de8003094212640038125024601cc03780690012010c08e803d01f201d4121831f00fa00c4393899f133a109400f403d800e01bc03480730006010c08e80130196008c7de8009008a0264292823b04b9008e003807300820e341e9800700e61664001804301ca01041c6849700260494037806900120474011804d007a36343cb81912026069a021c19b0085008e02080130196001c0378123024a023401180f90da601cc00180e5071a125c2cc806900120474121804d00f618640c840238082004c065800700e6000c072838d0b320494091806f00d200241fd80450da6144c293852b0d46008c08e836921fa026c05482aa809b29f4196899714c224bc59a8a748097296c16f4041800e01cc2cc801302460024251803500ee000c072813316423eec34f871300820a5c04389a1121226744c789a3031a1894812404383321c9c3f84041809a29e42128a7a806b01cc037819b006a02d41878d3121ca28dc0d1403580e6439c0cd8069065e00d40ee8f790a5e15e4011848e806b01cc873819b00123e9c00880e101120dc2015cdef1daa11547744013800e01cc6c980128047002419781948027001c03980130b32314402a819b21ce008c0b74013800e030c091807300de01a40098fbd0266066c873811d0062008e049825c803f264c4cb899d133226444cd818f08d9004e00380c3018a315c003807300260ddc8738132802710a400380730006039400484a30246004c3938077026626844cb8909133a263c5908625218e268a009c1e1018600240cd806102720cbc018801184c63e9a003c01300223ef400f80cd032e3efc84980b10166222c02081a11cfe0b4400780231fc6001c10c400f801e086a008c011005600d437e80b8806b10b4008802b00122d340a8402b8022004c046802b06ee0e345908fbb0712))) (q (q (ReplayFast.packedGroup 5 0x4394010caaf040607ac1078e80803f002456983a70e4e148c6604017801e166400380a5000a032c05880cf024a01bc2178009094600d45ee872703322b4c04b801b087a16e4083829f028209b41c4834f022d004e0078599000e029400280cf00de032c217823d026e025c009838d09ce005c0d1829d02da0424104821e802f1664872801080270024002800f0b32001c052842f019e128c01a8011980a0872005c007014a00142178af10ac2003c00b849909423ef400581671552062c2dc813d0d8609cc589400b800e0294002842f15e2158400b849900023ef425080cf024a01bc0078009075e16e400588210a6614ac0cc87c9102a200c62c85950021002e00380050012003c05280cf00de10bc5788561019602c400b83af094216e424c80011f7a049404b800b0346060414e816d041244a2005c01b00ca02445d482570a1e1df43a6800b0afe192432783d1002601fc7d9400b8016022c61d80ef04a1005e0078017003e20642108806803f007c00b8007014a001406580b1019e01bc217800f0012025c0108023071a139c01281a3053a05b4014cfe9225100962cc8aaf159e10844d5828313cd008e052842f0946017400d86ad0869008600380a5000a033c0078292803f001c0528005019e01bc00483ae802f003c2cc8007014a0014067806f00120a4c1d780170336067c40e814f041a1d9c55782d91d0d005e003800f000a029406781250012032c149806f075e005c2178097003e0e3427380210b32068c14e816d03da02b2010c009000e003c00280a5019e01bc09283af0526005c00f838d0235007e0028007012e002400780a5019e032c0928293016210bc251803500ee006c21e8afd00561a747dd805e803716e44bc40178b32029411f80090096202c406891513ee371c7068f431e5a025c0a3802d075a160406880ad01ae39b41298ea4802318e411f8c3b01060b1c86f87070e5a0c0c16b808a801728144fb89e9135a28045d486cf0b910016008800b1f7a128424c841d001e001c0048429000a0df41bd837907de013c00b801b0aca1cd200dc5b9002700ec0f680131626094400f845908be095c0124017802e43dc8758734802f43dc2fb842906f20df42dc80139626094400f8ba904ae038c0bb40058022002c061812300de01a400780070026191408e832f000a00dc01040058016126400880c30012048c00380130c8a0cbc03d806f00d2003c08e8005024a12841f7801700fa39fc00d80ba802f1914061806f1f7a0024138822f063e03842dc83f301be1c9c808839501e602ac00b81f68027003c00981530016004c00780370022048c061806f00d2) (ReplayFast.packedGroup 4 0x2401f800500e600346c9800100162bc421780cb00de00240088fd901b63ef41c6800f0946000c01a851d0e4e01aa008c00500e60f4a006c00100162bc40b280cb016e02d4002806900de0254004800d1f5e192c0368c18801b0014039800b0196000446e80b50019003e05b80b50dba00e400a848b022e047a006c29304b22abc27282c91fd2020a005c0050002030c039800b001a0c740d4400b8002001446e80c300e6009c0d440058002028c067800b0002003c08080fd00120014881852b051900160028001001e03f408081210022000400480c7051a02d405b8f6d0a5614f42e9861d01a6186a002c001001e03f40808b33018e0c3c002819b0332005439380190ff100460af822b02b5003e0008b6b03c9002e0518000800f061c075400583920522000c005000e02947ed8193000e0294002800f0012033c2178af1019604942b080b10016004c24c84a11f7a000400b801b0b72004400f802100fe05f200fcfbd019602c4067806f085e066c66090e5012e148c0d1829d02da0902008c0110c9a01640c1856b011e09a413682450055004611e82090021005e0a6801e8027002c00380a5000a032c058842f15e21584067806f001e16640098017071a125c2738001003e008c0d1816d004a067c04b4025853a00a2011c599019e)) (q (ReplayFast.packedGroup 2 0x28c000800302f605941f98192800b00040518b7b000700040518001000a000c0a9800b063a00240378599024604940d484990c92045407b856102c60074058830f046e01fc003808e8017000c00281530002031c5d780b1016606da002c0730002031c05880b312a2248c18640038002028c0028125000a) (ReplayFast.packedGroup 0 0x2049400240018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26036 : (runProg 6 (evenMask 217) (s26036,get4 s26036 0) p26036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h88 h90 h92 h100 h102 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26036 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4208,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z987 24),Z5292,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1972 102),Z6172,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2981,Z7134,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z226 65),(R Z4400 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1189 24),Z5406,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2205,Z6416,Z2205,Z2205⟩,⟨(R u118 Z3214 118),Z7359,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4720,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1412,(R (R Z5584 u90 90) u120 120),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6628,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3467,Z7696,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z752 79),(R Z5187 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u24 Z1617 24),Z6002,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u36 Z2653 36),Z6850,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4250,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1026,Z5312,Z1026,Z1026⟩,⟨(R u36 Z2036 36),Z6218,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3018,Z7185,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z287 72),Z4468,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1277,Z5432,Z1277,Z1277⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6464 u92 92),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3251 127),Z7454,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5072,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1496,(R Z5747 u120 120),Z1496,Z1496⟩,⟨(R u49 Z2524 49),Z6700,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3557,Z7737,Z3557,Z3557⟩⟩,⟨⟨Z864,Z5206,Z864,Z864⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨(R Z2724 u54 54),Z6908,(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4306,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1077 24),(R Z5333 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2130,Z6260,Z2130,Z2130⟩,⟨(R Z3095 u44 44),(R Z7227 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4544 u120 120),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1299,(R Z5506 u120 120),Z1299,Z1299⟩,⟨Z2348,Z6524,Z2348,Z2348⟩,⟨(R u63 Z3267 63),Z7604,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5102 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1514,Z5845,Z1514,Z1514⟩,⟨(R u113 Z2540 113),Z6757,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3619,Z7775,Z3619,Z3619⟩⟩,⟨⟨Z934,(R Z5229 u90 90),Z934,Z934⟩,⟨(R u36 Z1824 36),Z6090,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2815 63),Z6992,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4348,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 Z1120 118),Z5366,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u108 Z2163 108),Z6310,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3152 127),Z7254,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4660,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R Z5562 u90 90),Z1366,Z1366⟩,⟨(R u102 Z2383 102),Z6568,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3327,(R Z7654 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z717,(R Z5145 u120 120),Z717,Z717⟩,⟨Z1546,Z5956,Z1546,Z1546⟩,⟨(R u113 Z2577 113),(R Z6823 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3697,Z7839,Z3697,Z3697⟩⟩,⟨⟨Z970,Z5254,Z970,Z970⟩,⟨Z1923,Z6130,Z1923,Z1923⟩,⟨(R u49 Z2926 49),Z7098,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4224,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5296,Z999,Z999⟩,⟨Z1990,(R Z6186 u92 92),Z1990,Z1990⟩,⟨Z2991,Z7142,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z238 65),(R Z4413 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1197 24),Z5413,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2214 u44 44),Z6428,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3222,Z7387,Z3222,Z3222⟩⟩,⟨⟨Z512,Z5057,Z512,Z512⟩,⟨Z1452,Z5633,Z1452,Z1452⟩,⟨(R Z2476 u44 44),Z6644,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3495,Z7702,Z3495,Z3495⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z5191 u120 120),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z6016,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u36 Z2666 36),Z6866,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4260 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5316,Z1046,Z1046⟩,⟨(R u102 (R u72 Z2060 72) 102),Z6230,(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,⟨(R u127 Z3045 127),Z7193,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4492,Z300,Z300⟩,⟨(R Z1286 u90 90),Z5443,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2301,(R Z6482 u92 92),Z2301,Z2301⟩,⟨(R u127 Z3255 127),(R Z7567 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,Z5076,Z618,Z618⟩,⟨Z1501,Z5818,Z1501,Z1501⟩,⟨(R u113 Z2528 113),Z6716,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3575,Z7747,Z3575,Z3575⟩⟩,⟨⟨Z887,Z5211,Z887,Z887⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6935,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4316 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5339 u90 90),Z1082,Z1082⟩,⟨Z2135,Z6270,Z2135,Z2135⟩,⟨(R u108 Z3105 108),(R Z7234 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4628,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1303,(R Z5519 u90 90),Z1303,Z1303⟩,⟨Z2354,Z6538,Z2354,Z2354⟩,⟨(R u63 Z3271 63),Z7631,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z689,(R Z5109 u90 90),Z689,Z689⟩,⟨Z1518,(R Z5850 u120 120),Z1518,Z1518⟩,⟨(R u49 Z2549 49),Z6776,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3639,Z7784,Z3639,Z3639⟩⟩,⟨⟨Z941,(R Z5234 u90 90),Z941,Z941⟩,⟨(R u36 Z1831 36),Z6102,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2846 127),(R Z7041 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4122⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4356,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1129,(R Z5370 u120 120),Z1129,Z1129⟩,⟨Z2168,Z6326,Z2168,Z2168⟩,⟨(R u127 Z3165 127),Z7262,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4676,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1390 u92 92),(R (R Z5569 u90 90) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2389 102),Z6578,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3376,(R Z7667 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R Z721 u80 80),(R Z5169 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1550,Z5966,Z1550,Z1550⟩,⟨(R u49 Z2610 49),Z6829,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3716⟩,⟨⟨Z974,Z5261,Z974,Z974⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6138,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u113 Z2946 113),(R Z7107 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4232,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5302,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2009,Z6194,Z2009,Z2009⟩,⟨Z3003,Z7159,Z3003,Z3003⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4428,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1236,(R Z5418 u90 90),Z1236,Z1236⟩,⟨(R u108 Z2271 108),Z6440,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3237 63),(R Z7425 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5061,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R Z5705 u120 120),Z1478,Z1478⟩,⟨(R u108 Z2491 108),Z6660,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3505,Z7719,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5196,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6028,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6878,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4284,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,Z5323,Z1058,Z1058⟩,⟨Z2084,Z6244,Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z7199,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4508,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1291,Z5459,Z1291,Z1291⟩,⟨Z2326,Z6494,Z2326,Z2326⟩,⟨(R u127 Z3259 127),Z7578,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5082,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1505,Z5828,Z1505,Z1505⟩,⟨(R u113 Z2532 113),Z6728,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3591,Z7755,Z3591,Z3591⟩⟩,⟨⟨Z903,(R Z5219 u120 120),Z903,Z903⟩,⟨(R Z1812 u100 100),Z6068,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6943,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4324,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1093,Z5346,Z1093,Z1093⟩,⟨Z2143,Z6282,Z2143,Z2143⟩,⟨(R Z3119 u92 92),Z7239,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z406,Z4644,Z406,Z406⟩,⟨Z1307,(R Z5530 u90 90),Z1307,Z1307⟩,⟨Z2361,Z6546,Z2361,Z2361⟩,⟨(R u127 Z3291 127),(R Z7642 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z693,(R Z5113 u90 90),Z693,Z693⟩,⟨Z1529,(R Z5857 u120 120),Z1529,Z1529⟩,⟨(R u113 Z2569 113),Z6786,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3658,Z7795,Z3658,Z3658⟩⟩,⟨⟨Z951,Z5241,Z951,Z951⟩,⟨(R (R u36 Z1844 36) u44 44),Z6110,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u127 Z2852 127),Z7046,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4364,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1176 u88 88),(R Z5394 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2174 108),Z6338,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3196,Z7280,Z3196,Z3196⟩⟩,⟨⟨(R Z480 u12 12),Z4692,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1396,(R (R Z5574 u90 90) u120 120),Z1396,Z1396⟩,⟨(R u102 Z2394 102),Z6590,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3415,(R Z7677 u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z731 15),(R Z5175 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5982 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6838,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3733⟩,⟨⟨Z979,(R Z5265 u120 120),Z979,Z979⟩,⟨(R u102 Z1963 102),Z6148,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2956 113),(R Z7112 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4242 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5308,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2028,Z6202,Z2028,Z2028⟩,⟨(R Z3014 u90 90),Z7169,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4452,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1259,(R (R Z5428 u90 90) u120 120),Z1259,Z1259⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6454 u92 92),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3247 63),Z7441,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5068,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z5734,Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z6690,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3525,Z7729,Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5202,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6036,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6902,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4298,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R Z5327 u90 90),Z1072,Z1072⟩,⟨Z2112,Z6252,Z2112,Z2112⟩,⟨Z3071,Z7217,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),Z4532,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1295,(R Z5485 u120 120),Z1295,Z1295⟩,⟨Z2343,Z6504,Z2343,Z2343⟩,⟨(R u127 Z3263 127),Z7593,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5087,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,Z5838,Z1510,Z1510⟩,⟨(R u113 Z2536 113),(R Z6752 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3615,Z7765,Z3615,Z3615⟩⟩,⟨⟨(R Z914 u90 90),(R Z5223 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1817,Z6078,Z1817,Z1817⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6983,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4340,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1110,Z5350,Z1110,Z1110⟩,⟨Z2153,Z6298,Z2153,Z2153⟩,⟨(R u63 Z3127 63),Z7247,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4654,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5539 u90 90) u120 120),Z1343,Z1343⟩,⟨Z2378,Z6556,Z2378,Z2378⟩,⟨(R u127 Z3300 127),(R Z7648 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z702,(R Z5135 u120 120),Z702,Z702⟩,⟨Z1536,(R Z5869 u120 120),Z1536,Z1536⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6818 u92 92),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3680,Z7816,Z3680,Z3680⟩⟩,⟨⟨Z965,Z5246,Z965,Z965⟩,⟨(R Z1894 u38 38),(R Z6122 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2880 u54 54),Z7062,(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4376 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1183 24),Z5399,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2178 108),Z6408,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3201 u54 54),(R Z7336 u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z484,Z4704,Z484,Z484⟩,⟨Z1403,(R Z5580 u90 90),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6608,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,Z7688,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),Z5182,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5992,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6844,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3758⟩,⟨⟨(R u24 Z983 24),Z5288,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6160,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨Z2966,Z7127,Z2966,Z2966⟩,(R Z4198 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4210,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z988 24),Z5293,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1977,Z6174,Z1977,Z1977⟩,⟨Z2984,Z7136,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z227 65),(R Z4404 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1191 24),Z5408,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2210 u44 44),Z6420,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u118 Z3218 118),Z7361,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4724 u120 120),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1418 u12 12),(R Z5586 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6632,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3488,Z7698,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z753 79),Z5188,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u24 Z1623 24),Z6004,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u36 Z2655 36),Z6852,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4252,Z35,Z35⟩,⟨Z1037,(R Z5313 u90 90),Z1037,Z1037⟩,⟨Z2038,Z6220,Z2038,Z2038⟩,⟨(R u63 Z3024 63),(R Z7190 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4472,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1282 u90 90),Z5436,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6468 u92 92),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3252 127),Z7458,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5073,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1497,(R Z5750 u120 120),Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6706,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3560,Z7738,Z3560,Z3560⟩⟩,⟨⟨Z875,Z5207,Z875,Z875⟩,⟨(R Z1737 u38 38),Z6052,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6910,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4308,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1078 24),(R Z5334 u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2131,Z6262,Z2131,Z2131⟩,⟨(R Z3096 u44 44),(R Z7229 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u72 Z386 72),Z4548,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1300,(R Z5509 u90 90),Z1300,Z1300⟩,⟨Z2349,Z6532,Z2349,Z2349⟩,⟨(R u63 Z3268 63),Z7615,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,(R Z5103 u90 90),Z669,Z669⟩,⟨Z1515,Z5846,Z1515,Z1515⟩,⟨(R u49 Z2543 49),Z6761,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3620,Z7779,Z3620,Z3620⟩⟩,⟨⟨Z935,(R Z5231 u90 90),Z935,Z935⟩,⟨(R u36 Z1825 36),Z6092,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2820 63),Z6998,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3885⟩⟩,⟨⟨⟨Z139,Z4350,Z139,Z139⟩,⟨(R u118 Z1121 118),Z5367,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u108 Z2164 108),Z6312,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3153 127),Z7256,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4664 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5563 u90 90) u120 120),Z1381,Z1381⟩,⟨Z2384,Z6572,Z2384,Z2384⟩,⟨Z3357,(R Z7656 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z718 u80 80),Z5147,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1547 u90 90),Z5960,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2594,(R Z6825 u92 92),Z2594,Z2594⟩,⟨Z3701,Z7841,Z3701,Z3701⟩⟩,⟨⟨(R u24 Z971 24),(R Z5255 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z6132,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u49 Z2932 49),Z7100,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4226,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z5297,Z1000,Z1000⟩,⟨Z1999,(R Z6188 u92 92),Z1999,Z1999⟩,⟨Z2992,Z7144,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),(R Z4415 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1200 24),Z5414,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 Z2217 108),Z6434,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u118 Z3223 118),Z7392,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z531 15),Z5058,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1468,(R Z5660 u120 120),Z1468,Z1468⟩,⟨(R Z2477 u44 44),Z6649,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3496,Z7704,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z761 15),Z5193,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6018,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u36 Z2667 36),Z6868,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4264,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1048,Z5319,Z1048,Z1048⟩,⟨(R u72 Z2065 72),Z6232,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u127 Z3049 127),Z7195,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4496,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1287,Z5456,Z1287,Z1287⟩,⟨Z2312,(R Z6484 u92 92),Z2312,Z2312⟩,⟨(R u127 Z3256 127),(R Z7571 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5077,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1502,Z5819,Z1502,Z1502⟩,⟨(R u113 Z2529 113),Z6720,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3581,Z7748,Z3581,Z3581⟩⟩,⟨⟨Z888,Z5214,Z888,Z888⟩,⟨(R u36 Z1770 36),Z6062,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2739 113),Z6936,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1087 24),Z5341,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u108 Z3109 108),(R Z7235 u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4632,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1304,(R Z5521 u90 90),Z1304,Z1304⟩,⟨Z2355,Z6540,Z2355,Z2355⟩,⟨(R u63 Z3272 63),(R Z7633 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z690,(R Z5110 u90 90),Z690,Z690⟩,⟨Z1519,Z5853,Z1519,Z1519⟩,⟨(R u49 Z2550 49),Z6782,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3641,Z7786,Z3641,Z3641⟩⟩,⟨⟨Z948,Z5235,Z948,Z948⟩,⟨(R u36 Z1834 36),Z6104,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2847 127),Z7042,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4128⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4358 u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1130 24),Z5371,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2170,Z6328,Z2170,Z2170⟩,⟨(R u127 Z3166 127),Z7264,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,Z4680,Z455,Z455⟩,⟨(R Z1392 u92 92),(R Z5571 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2391 102),Z6580,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3378,(R Z7670 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z723 u80 80),Z5172,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1551 u90 90),Z5968,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2621 113),Z6830,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3718⟩,⟨⟨(R u24 Z975 24),Z5262,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1959 102),Z6140,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2947 113),(R Z7108 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4180 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5303,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2024,Z6196,Z2024,Z2024⟩,⟨Z3008,Z7160,Z3008,Z3008⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4440,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1248,(R Z5419 u90 90),Z1248,Z1248⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6446,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 Z3238 63),Z7434,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5062,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,Z5728,Z1479,Z1479⟩,⟨(R Z2504 u80 80),Z6664,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3517,Z7720,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5197,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6030,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u120 120),Z6880,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4288,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,(R Z5324 u120 120),Z1063,Z1063⟩,⟨Z2095,(R Z6246 u92 92),Z2095,Z2095⟩,⟨(R u127 Z3057 127),Z7201,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4512,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1292,Z5460,Z1292,Z1292⟩,⟨Z2327,Z6496,Z2327,Z2327⟩,⟨(R u127 Z3260 127),Z7579,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5083,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,Z5830,Z1506,Z1506⟩,⟨(R u113 Z2533 113),Z6748,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3596,Z7756,Z3596,Z3596⟩⟩,⟨⟨(R Z911 u90 90),Z5220,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1813 u100 100),Z6070,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z6971 u92 92),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4326,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,Z5347,Z1107,Z1107⟩,⟨Z2144,Z6284,Z2144,Z2144⟩,⟨Z3124,Z7241,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4648,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1308,(R Z5531 u90 90),Z1308,Z1308⟩,⟨Z2364,Z6548,Z2364,Z2364⟩,⟨(R u127 Z3293 127),(R Z7643 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,(R Z5114 u90 90),Z694,Z694⟩,⟨Z1530,Z5859,Z1530,Z1530⟩,⟨(R u113 Z2570 113),Z6790,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3661,Z7802,Z3661,Z3661⟩⟩,⟨⟨Z952,Z5243,Z952,Z952⟩,⟨Z1871,Z6112,Z1871,Z1871⟩,⟨(R Z2855 u120 120),Z7050,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z4140⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4366,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1177 u88 88),Z5395,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2175 108),Z6346,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3198 u54 54),Z7287,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z481 u12 12),Z4694,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1398,(R Z5577 u90 90),Z1398,Z1398⟩,⟨Z2397,Z6592,Z2397,Z2397⟩,⟨Z3417,(R Z7682 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z735 15),Z5177,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5984 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6839,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3735⟩,⟨⟨Z980,Z5266,Z980,Z980⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6154,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u113 Z2958 113),(R Z7115 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4244 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5309,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2029,Z6204,Z2029,Z2029⟩,⟨(R Z3015 u90 90),Z7171,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u72 Z284 72),Z4456,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1260,(R Z5429 u90 90),Z1260,Z1260⟩,⟨(R u108 Z2280 108),(R Z6456 u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3248 127),Z7444,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5069,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5735 u120 120),Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z6692,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3546,Z7731,Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5203,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6038,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6905 u92 92),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4300,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1074,(R Z5328 u90 90),Z1074,Z1074⟩,⟨Z2116,Z6254,Z2116,Z2116⟩,⟨Z3086,Z7218,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4536,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1296,Z5489,Z1296,Z1296⟩,⟨Z2344,Z6512,Z2344,Z2344⟩,⟨Z3264,Z7596,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R Z5088 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1511,Z5839,Z1511,Z1511⟩,⟨(R u113 Z2537 113),Z6753,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3616,Z7767,Z3616,Z3616⟩⟩,⟨⟨(R Z915 u90 90),(R Z5224 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1819 36),Z6080,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R u118 Z2801 118) u120 120),Z6985,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4342,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1111 118),Z5356,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2154,(R Z6302 u92 92),Z2154,Z2154⟩,⟨(R u63 Z3128 63),Z7248,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4656,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1344,(R Z5540 u90 90),Z1344,Z1344⟩,⟨(R u102 Z2379 102),Z6558,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3317,(R Z7649 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z704,Z5137,Z704,Z704⟩,⟨Z1540,(R Z5870 u120 120),Z1540,Z1540⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6819 u92 92),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3683,Z7822,Z3683,Z3683⟩⟩,⟨⟨Z966,Z5247,Z966,Z966⟩,⟨(R Z1896 u38 38),(R Z6124 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z7067,Z2912,Z2912⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4380 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1184 24),(R Z5400 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2181,Z6410,Z2181,Z2181⟩,⟨(R Z3203 u54 54),(R Z7340 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z485 u12 12),Z4708,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1405,(R (R Z5581 u90 90) u120 120),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6616,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,Z7690,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),Z5183,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5994,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6845,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3759⟩,⟨⟨Z984,(R Z5289 u120 120),Z984,Z984⟩,⟨(R u102 Z1968 102),Z6166,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2976,Z7130,Z2976,Z2976⟩,(R Z4200 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4212,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z989 24),Z5294,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1978,Z6182,Z1978,Z1978⟩,⟨Z2989,Z7138,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z232 65),(R Z4408 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1193 24),Z5411,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2211 u44 44),Z6424,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u118 Z3220 118),Z7367,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4728 u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1420 u12 12),Z5601,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2454,Z6640,Z2454,Z2454⟩,⟨Z3491,Z7699,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z754 79),Z5189,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u24 Z1624 24),Z6008,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u36 Z2664 36),Z6853,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z5314,Z1044,Z1044⟩,⟨(R u36 Z2047 36),Z6222,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3025 63),Z7191,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4484,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R Z1283 u90 90),(R Z5440 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,(R Z6472 u92 92),Z2295,Z2295⟩,⟨(R u127 Z3253 127),Z7471,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5074 u90 90),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1499,(R Z5751 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6708,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3566,Z7740,Z3566,Z3566⟩⟩,⟨⟨Z885,(R Z5208 u90 90),Z885,Z885⟩,⟨(R u102 Z1755 102),(R Z6054 u92 92),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6914,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4312,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1079 24),(R (R Z5337 u90 90) u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2133,Z6264,Z2133,Z2133⟩,⟨(R Z3097 u44 44),(R Z7231 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u72 Z392 72),Z4552,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1301,(R Z5510 u90 90),Z1301,Z1301⟩,⟨Z2351,Z6534,Z2351,Z2351⟩,⟨(R u63 Z3269 63),Z7627,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R Z5104 u90 90),Z671,Z671⟩,⟨Z1516,(R Z5847 u120 120),Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6763,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3632,Z7781,Z3632,Z3632⟩⟩,⟨⟨Z939,(R (R Z5232 u90 90) u120 120),Z939,Z939⟩,⟨(R u36 Z1828 36),Z6098,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2823 63),Z7006,(R u63 Z2823 63),(R u63 Z2823 63)⟩,(R Z3918 u90 90)⟩⟩,⟨⟨⟨Z141,Z4352,Z141,Z141⟩,⟨(R u118 Z1122 118),Z5368,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u108 Z2165 108),Z6316,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3154 127),Z7258,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4668,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1388 u92 92),(R Z5567 u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2385 102),Z6574,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3372,(R Z7657 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z719 u80 80),Z5167,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1548 u90 90),Z5962,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2597 49),(R Z6826 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3703,Z7850,Z3703,Z3703⟩⟩,⟨⟨Z972,Z5256,Z972,Z972⟩,⟨(R u102 Z1954 102),Z6134,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2940 113),Z7104,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z5299,Z1006,Z1006⟩,⟨Z2001,Z6190,Z2001,Z2001⟩,⟨Z2997,Z7155,Z2997,Z2997⟩⟩,⟨⟨Z247,(R Z4420 u90 90),Z247,Z247⟩,⟨(R u24 (R Z1203 u8 8) 24),(R Z5415 u120 120),(R u24 (R Z1203 u8 8) 24),(R u24 (R Z1203 u8 8) 24)⟩,⟨(R u108 Z2224 108),Z6436,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3226,Z7394,Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5059 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨Z2478,Z6652,Z2478,Z2478⟩,⟨Z3498,Z7708,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z762 15),(R Z5194 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z6020,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨Z2682,Z6870,Z2682,Z2682⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4268,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,Z5320,Z1051,Z1051⟩,⟨(R u102 (R u72 Z2071 72) 102),Z6234,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R u127 Z3050 127),Z7196,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4500,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1289,Z5457,Z1289,Z1289⟩,⟨Z2318,(R Z6490 u92 92),Z2318,Z2318⟩,⟨(R u127 Z3257 127),(R Z7575 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5080,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z5824,Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6721,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3585,Z7751,Z3585,Z3585⟩⟩,⟨⟨Z889,Z5215,Z889,Z889⟩,⟨(R u36 Z1772 36),Z6064,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2744 113),Z6937,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4320,Z88,Z88⟩,⟨(R u24 Z1088 24),Z5344,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2141,Z6278,Z2141,Z2141⟩,⟨(R u108 Z3111 108),(R Z7237 u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4636,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1305,(R Z5525 u90 90),Z1305,Z1305⟩,⟨Z2358,Z6542,Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R Z7634 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z691,(R Z5111 u90 90),Z691,Z691⟩,⟨Z1520,Z5855,Z1520,Z1520⟩,⟨(R u49 Z2551 49),Z6783,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3654,Z7791,Z3654,Z3654⟩⟩,⟨⟨Z949,Z5236,Z949,Z949⟩,⟨(R u36 Z1837 36),Z6106,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2849 127),Z7043,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4130⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4360 u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1167,Z5372,Z1167,Z1167⟩,⟨Z2172,Z6334,Z2172,Z2172⟩,⟨Z3175,Z7275,Z3175,Z3175⟩⟩,⟨⟨Z459,(R Z4684 u120 120),Z459,Z459⟩,⟨Z1393,(R Z5572 u90 90),Z1393,Z1393⟩,⟨(R u102 Z2392 102),Z6586,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3380,(R Z7672 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z727 15),Z5173,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1552 u90 90),Z5972,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2622 113),Z6832,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3719⟩,⟨⟨(R u24 Z976 24),Z5263,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6144,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u113 Z2953 113),(R Z7109 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4238,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1019 u88 88),(R Z5304 u120 120),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2025,Z6198,Z2025,Z2025⟩,⟨Z3012,Z7162,Z3012,Z3012⟩⟩,⟨⟨(R Z272 u38 38),Z4444,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1256,(R Z5420 u90 90),Z1256,Z1256⟩,⟨(R u108 Z2274 108),Z6448,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3240 63),Z7435,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5066,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R Z5729 u120 120),Z1480,Z1480⟩,⟨(R u49 Z2509 49),Z6670,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3519,Z7722,Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5200,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6032,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6882,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4292,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,Z5325,Z1070,Z1070⟩,⟨Z2096,(R Z6248 u92 92),Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z7215 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4524,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1293,(R Z5461 u120 120),Z1293,Z1293⟩,⟨Z2338,Z6500,Z2338,Z2338⟩,⟨(R u127 Z3261 127),Z7587,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5084,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,Z5833,Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z6749,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3613,Z7758,Z3613,Z3613⟩⟩,⟨⟨(R Z912 u90 90),Z5221,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1814 u100 100),Z6074,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6979 u92 92),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z5348,Z1108,Z1108⟩,⟨Z2145,Z6290,Z2145,Z2145⟩,⟨(R u63 Z3125 63),Z7244,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4652,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1314,(R Z5535 u90 90),Z1314,Z1314⟩,⟨Z2367,Z6553,Z2367,Z2367⟩,⟨(R u127 Z3294 127),(R Z7645 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z695,Z5127,Z695,Z695⟩,⟨Z1534,(R Z5863 u120 120),Z1534,Z1534⟩,⟨(R u113 Z2571 113),Z6807,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3665,Z7804,Z3665,Z3665⟩⟩,⟨⟨Z960,(R Z5244 u120 120),Z960,Z960⟩,⟨Z1885,Z6118,Z1885,Z1885⟩,⟨(R u24 Z2866 24),Z7052,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z4144⟩⟩,⟨⟨⟨Z194,Z4368,Z194,Z194⟩,⟨(R Z1179 u88 88),Z5397,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2176 108),(R Z6404 u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3199 u54 54),Z7291,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z482 u12 12),Z4696,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1399,(R (R Z5578 u90 90) u120 120),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6598,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,(R Z7684 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z741 15),Z5178,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5988,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6841,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3739⟩,⟨⟨(R u24 Z981 24),Z5267,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1965 102),Z6156,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2961,(R Z7117 u92 92),Z2961,Z2961⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5310 u120 120),Z1023,Z1023⟩,⟨Z2030,Z6210,Z2030,Z2030⟩,⟨(R Z3016 u90 90),(R Z7176 u92 92),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4460 u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1273,(R Z5430 u90 90),Z1273,Z1273⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6458 u92 92),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3249 127),Z7446,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5070 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R Z5740 u120 120),Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6697,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3553,Z7734,Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5204,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6906,Z2700,Z2700⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4302 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,(R Z5329 u90 90),Z1075,Z1075⟩,⟨Z2122,Z6256,Z2122,Z2122⟩,⟨(R Z3092 u44 44),Z7224,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4540,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1297,(R Z5491 u120 120),Z1297,Z1297⟩,⟨Z2345,Z6520,Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z7598,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5091,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,Z5843,Z1512,Z1512⟩,⟨(R u113 Z2538 113),Z6754,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3617,Z7770,Z3617,Z3617⟩⟩,⟨⟨Z917,(R Z5227 u90 90),Z917,Z917⟩,⟨(R u36 Z1821 36),Z6086,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2806,Z6986,Z2806,Z2806⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4344,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u118 Z1112 118),Z5359,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2155,(R Z6304 u92 92),Z2155,Z2155⟩,⟨(R u63 Z3140 63),Z7250,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4657,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R Z5541 u90 90),Z1345,Z1345⟩,⟨Z2380,Z6560,Z2380,Z2380⟩,⟨Z3324,(R Z7651 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z714,Z5141,Z714,Z714⟩,⟨Z1541,(R Z5872 u120 120),Z1541,Z1541⟩,⟨(R u113 Z2575 113),(R Z6820 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3684,Z7831,Z3684,Z3684⟩⟩,⟨⟨Z967,Z5250,Z967,Z967⟩,⟨Z1897,Z6126,Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z7081,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4392 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1186 24),Z5401,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2182,Z6412,Z2182,Z2182⟩,⟨Z3210,Z7350,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z486 76),(R Z4712 u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1407,(R Z5582 u90 90),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6618,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3458,Z7693,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z750 79),Z5185,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5996,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z6847,Z2645,Z2645⟩,Z3760⟩,⟨⟨Z985,Z5290,Z985,Z985⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6168,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨Z2977,Z7131,Z2977,Z2977⟩,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4222,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R Z5295 u120 120),Z990,Z990⟩,⟨Z1989,Z6184,Z1989,Z1989⟩,⟨Z2990,Z7139,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4412 u90 90) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1195 24),(R Z5412 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2212 u44 44),Z6426,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u118 Z3221 118),Z7380,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R Z510 u90 90),Z4732,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1447,Z5606,Z1447,Z1447⟩,⟨(R Z2475 u44 44),Z6642,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3493,Z7701,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z755 79),(R Z5190 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1629,Z6014,Z1629,Z1629⟩,⟨Z2665,Z6855,Z2665,Z2665⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4256,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1045,Z5315,Z1045,Z1045⟩,⟨(R u102 Z2058 102),Z6224,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z3037 63),Z7192,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4488,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1285 u90 90),Z5441,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,(R Z6480 u92 92),Z2300,Z2300⟩,⟨(R u127 Z3254 127),Z7485,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z5075,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1500,Z5817,Z1500,Z1500⟩,⟨(R u113 Z2527 113),Z6714,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3572,Z7744,Z3572,Z3572⟩⟩,⟨⟨Z886,Z5210,Z886,Z886⟩,⟨(R Z1762 u100 100),(R Z6056 u92 92),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6934 u92 92),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4314 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1081,(R Z5338 u90 90),Z1081,Z1081⟩,⟨Z2134,Z6268,Z2134,Z2134⟩,⟨(R u108 Z3100 108),(R Z7232 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4624,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1302,(R Z5514 u90 90),Z1302,Z1302⟩,⟨Z2352,Z6536,Z2352,Z2352⟩,⟨(R u63 Z3270 63),Z7629,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,(R Z5108 u90 90),Z688,Z688⟩,⟨Z1517,Z5849,Z1517,Z1517⟩,⟨(R u49 Z2545 49),(R Z6767 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3637,Z7783,Z3637,Z3637⟩⟩,⟨⟨Z940,(R Z5233 u90 90),Z940,Z940⟩,⟨(R u36 Z1830 36),Z6100,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2826 63),Z7019,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3930⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4354,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1123 u88 88),Z5369,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2166 108),Z6320,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3163 127),Z7261,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4672,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1389 u92 92),(R Z5568 u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2388 102),Z6576,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3375,(R Z7659 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z720 u80 80),Z5168,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1549 u90 90),Z5964,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2598 49),(R Z6828 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3706⟩,⟨⟨Z973,Z5260,Z973,Z973⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6136,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u113 Z2943 113),Z7106,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4228,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1012,(R Z5300 u120 120),Z1012,Z1012⟩,⟨Z2002,Z6192,Z2002,Z2002⟩,⟨Z3002,Z7157,Z3002,Z3002⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4424,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1235,(R Z5416 u120 120),Z1235,Z1235⟩,⟨Z2241,Z6438,Z2241,Z2241⟩,⟨(R u63 Z3233 63),(R Z7423 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5060,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,Z5688,Z1471,Z1471⟩,⟨(R Z2479 u44 44),Z6658,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3500,Z7715,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z768 15),Z5195,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1659,Z6026,Z1659,Z1659⟩,⟨Z2688,Z6873,Z2688,Z2688⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4272,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1052,Z5321,Z1052,Z1052⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z7198,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4504 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1290,Z5458,Z1290,Z1290⟩,⟨Z2319,(R Z6492 u92 92),Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R Z7577 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5081,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R Z5825 u120 120),Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6722,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3589,Z7753,Z3589,Z3589⟩⟩,⟨⟨Z902,Z5218,Z902,Z902⟩,⟨Z1783,Z6066,Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6939,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1090 24),Z5345,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2142,Z6280,Z2142,Z2142⟩,⟨(R u108 Z3114 108),Z7238,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4640 u120 120),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1306,(R (R Z5529 u90 90) u120 120),Z1306,Z1306⟩,⟨Z2360,Z6544,Z2360,Z2360⟩,⟨(R u63 Z3274 63),(R Z7640 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z692,(R (R Z5112 u90 90) u120 120),Z692,Z692⟩,⟨Z1528,Z5856,Z1528,Z1528⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6784,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3656,Z7793,Z3656,Z3656⟩⟩,⟨⟨Z950,Z5240,Z950,Z950⟩,⟨(R (R u36 Z1843 36) u44 44),Z6108,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u127 Z2850 127),Z7044,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4362,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1168,Z5393,Z1168,Z1168⟩,⟨(R u108 Z2173 108),Z6336,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3177,Z7277,Z3177,Z3177⟩⟩,⟨⟨Z478,Z4688,Z478,Z478⟩,⟨Z1395,(R Z5573 u90 90),Z1395,Z1395⟩,⟨Z2393,Z6588,Z2393,Z2393⟩,⟨Z3412,(R Z7675 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z728 15),Z5174,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5980,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6836,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3722⟩,⟨⟨(R u24 Z977 24),Z5264,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z6146,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u113 Z2955 113),(R Z7111 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4240,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1020 u92 92),(R Z5307 u120 120),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2027,Z6200,Z2027,Z2027⟩,⟨(R Z3013 u90 90),Z7167,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u72 Z276 72),Z4448,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1257,(R Z5424 u90 90),Z1257,Z1257⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6452 u92 92),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3241 63),Z7437,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5067,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,Z5733,Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z6672,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5201,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6034,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2697 u100 100),Z6890,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4296,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1071,Z5326,Z1071,Z1071⟩,⟨Z2108,Z6250,Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z7216,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4528,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1294,Z5462,Z1294,Z1294⟩,⟨Z2342,Z6502,Z2342,Z2342⟩,⟨(R u127 Z3262 127),Z7590,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5085 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,(R Z5835 u120 120),Z1508,Z1508⟩,⟨(R u113 Z2535 113),Z6751,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3614,Z7763,Z3614,Z3614⟩⟩,⟨⟨Z913,(R Z5222 u90 90),Z913,Z913⟩,⟨(R Z1815 u100 100),Z6076,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6982,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4338,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1109 118),(R Z5349 u120 120),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2146,Z6292,Z2146,Z2146⟩,⟨(R u63 Z3126 63),Z7245,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4653,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z5536 u90 90),Z1341,Z1341⟩,⟨(R u102 Z2376 102),Z6554,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3297 127),(R Z7646 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z697,Z5133,Z697,Z697⟩,⟨Z1535,Z5865,Z1535,Z1535⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6817,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3670,Z7814,Z3670,Z3670⟩⟩,⟨⟨Z964,Z5245,Z964,Z964⟩,⟨(R Z1893 u38 38),Z6120,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2878 24),Z7058,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4372 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),Z5398,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2177 108),Z6406,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3200,(R Z7332 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R Z483 u12 12),(R Z4700 u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1401,(R Z5579 u90 90),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z7686 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),Z5179,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5990,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6842,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3756⟩,⟨⟨(R u24 Z982 24),Z5285,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6158,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨Z2965,Z7125,Z2965,Z2965⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R Z5311 u120 120),Z1025,Z1025⟩,⟨(R u36 Z2035 36),Z6212,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z3017 u90 90),Z7181,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4464,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1274,Z5431,Z1274,Z1274⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6460 u92 92),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3250 127),Z7450,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z593 76),Z5071,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1495,(R Z5744 u120 120),Z1495,Z1495⟩,⟨(R u49 Z2518 49),Z6698,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3555,Z7735,Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5205 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6042,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6907,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4304 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5332 u90 90),Z1076,Z1076⟩,⟨Z2125,Z6258,Z2125,Z2125⟩,⟨(R Z3094 u44 44),Z7226,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4542 u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1298,(R Z5503 u120 120),Z1298,Z1298⟩,⟨Z2347,Z6522,Z2347,Z2347⟩,⟨(R u63 Z3266 63),Z7601,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5099 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,(R Z5844 u120 120),Z1513,Z1513⟩,⟨(R u113 Z2539 113),Z6755,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3618,Z7772,Z3618,Z3618⟩⟩,⟨⟨Z922,(R Z5228 u90 90),Z922,Z922⟩,⟨(R u36 Z1822 36),Z6088,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2814 63),Z6989,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4346,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1119,Z5365,Z1119,Z1119⟩,⟨Z2156,Z6306,Z2156,Z2156⟩,⟨(R u127 Z3151 127),Z7253,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4658,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R Z5560 u90 90),Z1364,Z1364⟩,⟨(R u102 Z2382 102),Z6566,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3325,(R Z7653 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z716,Z5143,Z716,Z716⟩,⟨Z1542,Z5954,Z1542,Z1542⟩,⟨(R u113 Z2576 113),(R Z6822 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3686,Z7837,Z3686,Z3686⟩⟩,⟨⟨Z969,Z5252,Z969,Z969⟩,⟨(R u102 Z1899 102),Z6128,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2921 49),Z7097,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4396 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1187 24),(R Z5405 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,⟨(R u118 Z3212 118),Z7356,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u76 Z489 76),Z4716,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1409,(R Z5583 u90 90),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6620,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z7694,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),Z5186,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨Z2647,Z6849,Z2647,Z2647⟩,Z3761⟩,⟨⟨Z986,Z5291,Z986,Z986⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6170,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z2978,Z7133,Z2978,Z2978⟩,Z4204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26036 ok26036)
