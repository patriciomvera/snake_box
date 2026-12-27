import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37328 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 846758097832935444) (lf 57349)) (node (lf 8191210140627507527822) (lf 136349106503696) (lf 909830485801779260) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 9298276008120105762874) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 1099000916034355242) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3293529) (lf 9003001981259928535060) (lf 5033517067)) (node (lf 1433647) (lf 837755296490553372) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 136355548954736) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867061) (lf 1062972120223285308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 89619861700624) (lf 134148204068900) (lf 12013723795)) (node (lf 134702859460787) (lf 864793387331960876) (lf 134702859460787) (lf 134702859460787)) (node (lf 103367511432038939215052822) (lf 81370236092436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 1098993770618060882) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 1080966176089964602) (lf 8117414167024857743410) (lf 10537361555)) (node (lf 35738221977645) (lf 864790089602433076) (lf 35738221977645) (lf 35738221977645)) (node (lf 876647) (lf 12818645028) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 76972793577484) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204359) (lf 3440955) (lf 765693304271880212) (lf 1204359)) (node (lf 303139) (lf 900803493190008856) (lf 8707773037675025088580) (lf 303139)) (node (lf 8486466154191170060422) (lf 138551351017536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 105015306682418) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957888517) (lf 3211625) (lf 990885382684229668) (lf 24740957888517)) (node (lf 1581201) (lf 7084369465202851627036) (lf 1581201) (lf 1581201)) (node (lf 7583948877) (lf 860268902083624972) (lf 7583948877) (lf 7583948877)) (node (lf 16712114405) (lf 1004423676336767044) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321931657363) (lf 864780748853870616) (lf 5906038822) (lf 86321931657363)) (node (lf 135801968418967) (lf 1117002666804314156) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691900403601495359512) (lf 909832138022010900) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852675792889672121417788) (lf 122610311299164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 14362894422) (lf 891816085010481208) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 131953475846196) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 105015977410598) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 7231925394598193938444) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 3260741) (lf 846758097833099284) (lf 1613957)) (node (lf 10847144912193109418018) (lf 7084369463003828371480) (lf 990902974870650954) (lf 10847144912193109418018)) (node (lf 50033081294923) (lf 9150666034429723279432) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 122609103093816) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3539313) (lf 5906038820) (lf 5301739535)) (node (lf 133602945179827) (lf 927827290380402716) (lf 133602945179827) (lf 133602945179827)) (node (lf 50033618214931) (lf 122604942196748) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 990900776048754758) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 100066497314860) (lf 846770192461004842) (lf 3691192343)) (node (lf 11511308769138242404404) (lf 16643981356) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 120410684874907) (lf 1098983322371915796) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131228) (lf 6272559594774731063308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730837) (lf 7084234350616960499728) (lf 1062958370958917688) (lf 121508719730837)) (node (lf 1581247) (lf 9150485880549023481910) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 129755190755366) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 7748479264659274694668) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253511) (lf 3244369) (lf 8707709960891962720276) (lf 1253511)) (node (lf 1053937981793255562) (lf 900803493458673688) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5167996997) (lf 1117024657037197388) (lf 5167996997) (lf 5167996997)) (node (lf 7852679219) (lf 1004410481660166204) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956877) (lf 3187075) (lf 107759119400996) (lf 9731956877)) (node (lf 29140480991253) (lf 864786790262095916) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443400389) (lf 105012756414476) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445145505848) (lf 122609103339594) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759301653) (lf 837768497676632116) (lf 8117477213021594533930) (lf 31337759301653)) (node (lf 7010609527555859234970) (lf 131953073193006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1567320846287601692) (lf 122608700391460) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 2105583) (lf 846753699786424332) (lf 2105583) (lf 2105583))) (node (node (lf 778255) (lf 98965710602256) (lf 1098999263142838328) (lf 778255)) (node (lf 680003) (lf 864793388137316410) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820872) (lf 1004410480452206634) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260709) (lf 8117477196528920117260) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548869) (lf 3309875) (lf 81369766330388) (lf 548869)) (node (lf 4362346525) (lf 6715317487938654404632) (lf 1062952873400926268) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 9150485886046581620800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 1004406082942500914) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3195229) (lf 93461307244580) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 10469343260) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 122604942254092) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681396) (lf 891820484734795844) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161436819) (lf 864780748316999696) (lf 846770192460890150) (lf 14161436819)) (node (lf 134153036538034) (lf 1116994970222805036) (lf 134153036538034) (lf 134153036538034)) (node (lf 1108007568553951430) (lf 860280997248581652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 120952655151192) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 12885450816) (lf 8707746006181656166450) (lf 12550627475)) (node (lf 68723839311917) (lf 9298023803242437673012) (lf 68723839311917) (lf 68723839311917)) (node (lf 942115) (lf 129749620613156) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 765688906225369100) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3277117) (lf 9002776801278559600660) (lf 1597579)) (node (lf 1400995) (lf 1134990677302935576) (lf 1098986069003272260) (lf 1400995)) (node (lf 48933166964805) (lf 981894675969966152) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957302051044) (lf 1062972119552196658) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 81000834017453136196747268) (lf 3342697) (lf 97860293378084) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 7379535384781250838556) (lf 1466419) (lf 1466419)) (node (lf 7583948817) (lf 76972189581324) (lf 7583948817) (lf 7583948817)) (node (lf 139104664461493) (lf 1062957277017636932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925139) (lf 89620667007004) (lf 891816085010481190) (lf 12147925139)) (node (lf 135252682399894) (lf 119852807847980) (lf 135252682399894) (lf 135252682399894)) (node (lf 67626206978123) (lf 1004418175557320724) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245757) (lf 1099000919389798492) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 1135026963804553306) (lf 990895278289027128) (lf 103914386186389)) (node (lf 139100905971869) (lf 7084387493895012302902) (lf 139100905971869) (lf 139100905971869)) (node (lf 8929278100447367282850) (lf 122608834625574) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 846753699786588172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3211591) (lf 81369766494228) (lf 1105927)) (node (lf 32438747504683) (lf 8855256894083166552088) (lf 990902975675990090) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 1080977167783411788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 14965997624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723143) (lf 3228021) (lf 134148203675684) (lf 5301723143)) (node (lf 8929061901273753084066) (lf 1134992876326453276) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470512453668770955282) (lf 882810539720867852) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 1062958370959122502) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 105564055535660) (lf 990885382684344362) (lf 5838921751)) (node (lf 32439015923739) (lf 7084360467899201519662) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 14965588004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9335178535360133824700) (lf 7231790286609372577804) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939732) (lf 7379400270195359711248) (lf 111057654333496) (lf 8117414157133615939732)) (node (lf 1581121) (lf 1080963973643862070) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 134148203995174) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 8707709956493916209164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490069637) (lf 3162451) (lf 8117450179329202356244) (lf 13490069637)) (node (lf 24741897609229) (lf 10201169944) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688581) (lf 119860592590926) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 1004413780195098684) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187981) (lf 3416479) (lf 1062958370958917668) (lf 1187981)) (node (lf 33538930286613) (lf 900818886352863276) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832672917) (lf 990868890211549196) (lf 14832672917) (lf 14832672917)) (node (lf 16712122612) (lf 1098989367538212938) (lf 16712122612) (lf 16712122612))) (node (node (lf 48932092846101) (lf 1135006073083625524) (lf 1062942977796407338) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 7379517383576880857140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 111063492804644) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 945832893064970252) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 105562780467216) (lf 7453367414664683094076) (lf 1319055)) (node (lf 1728707) (lf 900822185156345914) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044872) (lf 1004413778987139114) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3211559) (lf 990868890010189836) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 1098959680723779604) (lf 155659)) (node (lf 10805813401) (lf 85772107743256) (lf 9003002003250161090620) (lf 10805813401)) (node (lf 127008023060679) (lf 1135012667535753280) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722466349) (lf 1004413779524010034) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624369291) (lf 3342685) (lf 6979633188) (lf 13624369291)) (node (lf 131403384971407) (lf 6715425576528734748700) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 105015977697340) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 1004413780731969604) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004497941) (lf 10939924496) (lf 882803388063301670) (lf 29139004497941)) (node (lf 1499191) (lf 12885426220) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 122605479067668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558125) (lf 14966128728) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698373275) (lf 13423370312) (lf 9002956961756329164850) (lf 14698373275)) (node (lf 68723570810909) (lf 9298059832039456702516) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 134155384815652) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 7453250294686092181516) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 7305712375291212873748) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 6715425574329711493144) (lf 9003074065242245660740) (lf 10773348927599370608674)) (node (lf 57730333745223) (lf 7896134315027861192776) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 105015977410616) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3260781) (lf 990889780730806308) (lf 702640716170477700)) (node (lf 32439284424723) (lf 7379562406379015110684) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583899665) (lf 860280996711710732) (lf 7583899665) (lf 7583899665)) (node (lf 2023543) (lf 1098986069003329604) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 864780749122306076) (lf 1062964968028782630) (lf 99516071190661)) (node (lf 35737953558553) (lf 138546787221548) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 990896931314827284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 134153237332072) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521223348365) (lf 16643981379) (lf 891820483057057848) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 864791189114060854) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 122609640030246) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 945832893065134092) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 1098959680723943444) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 102264782405656) (lf 9003074072938827055186) (lf 90068884478223274941366282)) (node (lf 120410416439435) (lf 1080981565829988428) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194665) (lf 129755190755384) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706443) (lf 3252619) (lf 990895278289027108) (lf 13892706443)) (node (lf 1482805) (lf 119857237147676) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 891789698409218060) (lf 14430134419) (lf 14430134419)) (node (lf 66528440295481) (lf 1004418179181199434) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429659287) (lf 119857706909740) (lf 7231970447087142141994) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 100067235512366) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398229021) (lf 122607492284452) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056863) (lf 8117234002149041668108) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 900799095143497744) (lf 115455700910136) (lf 270363)) (node (lf 11806492703664705601568) (lf 117659958689846) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449927719) (lf 1004400584847409194) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 882782498684698636) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1253521) (lf 3293523) (lf 9002902902068126203924) (lf 1253521)) (node (lf 59926403964941) (lf 119856968712216) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458688525) (lf 119861129461846) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 103360469073980) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 3383707) (lf 115454627168292) (lf 3422724115)) (node (lf 64325255864341) (lf 1135006070465789996) (lf 64325255864341) (lf 64325255864341)) (node (lf 120960373522580) (lf 122604942589964) (lf 120960373522580) (lf 120960373522580)) (node (lf 8389615707) (lf 122609640079442) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893333) (lf 900819991971561526) (lf 945853783786061874) (lf 10268893333)) (node (lf 35738222026781) (lf 9150404814656219037748) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 115455096930340) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 1062926485121433612) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 9150485859658302554128) (lf 882808888037507132) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 113262180548666) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742795) (lf 122606955724842) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 990868890815528972) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 882786895388786708) (lf 1138821)) (node (lf 12953329817) (lf 810731499300421656) (lf 891820485338775620) (lf 12953329817)) (node (lf 127007486173319) (lf 9298122889031309770816) (lf 127007486173319) (lf 127007486173319)) (node (lf 110016382146554406048989228) (lf 122607492595762) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740152582155) (lf 3195235) (lf 846770192460890148) (lf 24740152582155)) (node (lf 1974447) (lf 810733699934355484) (lf 1974447) (lf 1974447)) (node (lf 999912930287337614) (lf 122610311200831) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664576181) (lf 107764958036036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182836931263069331474) (lf 1134996725959720976) (lf 103358120001574) (lf 10182836931263069331474)) (node (lf 30239992635415) (lf 109956263641132) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426767385) (lf 882786897200971796) (lf 66526426767385) (lf 66526426767385)) (node (lf 68726792364093) (lf 134153237332056) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 131952334995532) (lf 1062947375842918450) (lf 33537050976269)) (node (lf 106115557187741) (lf 1135006070465986612) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 105015306240038) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 8707628891700623392780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8117369114535909539860) (lf 4630683653)) (node (lf 30239724199943) (lf 98966247473176) (lf 1062958370959196230) (lf 30239724199943)) (node (lf 7047159881) (lf 119860189937736) (lf 7047159881) (lf 7047159881)) (node (lf 16175194347) (lf 122608700391480) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771571798148) (lf 3375473) (lf 103358120001572) (lf 85771571798148)) (node (lf 92487031301390908245950482) (lf 7896107269240841109532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513271052682723344) (lf 801717705861644300) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16712130803) (lf 945864779774967878) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147990677) (lf 1116982328255512604) (lf 801734195918815274) (lf 12147990677)) (node (lf 66524816023605) (lf 1135024762163740716) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439131) (lf 122605479460884) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527069) (lf 1099008059235991647) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682637) (lf 1135043456478969976) (lf 107759119401016) (lf 121506840682637)) (node (lf 532543) (lf 9298023804341949300790) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 122610311200806) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 1062926485121597452) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1630343) (lf 3260747) (lf 7748479269057321205780) (lf 1630343)) (node (lf 129204361715851) (lf 105563317338136) (lf 1099008059235991656) (lf 129204361715851)) (node (lf 981897982089117834) (lf 1117012562409111628) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541484) (lf 134148203995192) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 891820483057057828) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 9150666010240467468316) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056095482002) (lf 1004413776973873164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621024313) (lf 990902975072010314) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429642887) (lf 136350381572140) (lf 846770195413827626) (lf 14429642887)) (node (lf 103916399583387) (lf 109962840309806) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567303803656044572) (lf 103360468844580) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 909407) (lf 76968364376076) (lf 909407) (lf 909407))) (node (node (lf 221207) (lf 1116971880478507024) (lf 129749620555832) (lf 221207)) (node (lf 1153027620231151776) (lf 136351656640566) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 860290894329774122) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 891789697939456012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900803498022584452) (lf 3178841) (lf 990873288056700948) (lf 900803498022584452)) (node (lf 59927477723149) (lf 9150666008041444212760) (lf 59927477723149) (lf 59927477723149)) (node (lf 5167947789) (lf 138552827412566) (lf 5167947789) (lf 5167947789)) (node (lf 16309182643) (lf 105015977771068) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 89619861889040) (lf 134148203937828) (lf 10134659219)) (node (lf 64324987297813) (lf 100060658843692) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184144532) (lf 1098983321835044876) (lf 134155184144532) (lf 134155184144532)) (node (lf 8255135803) (lf 115455701016658) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 1135007172595253302) (lf 1062947375842525234) (lf 3959660571)) (node (lf 68723570860085) (lf 7896044232040197341236) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 14965997604) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 76969572352012) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 117657408552976) (lf 8117459208518689669180) (lf 1564823)) (node (lf 13490495621) (lf 119859250413626) (lf 13490495621) (lf 13490495621)) (node (lf 16846266603) (lf 93465468461098) (lf 16846266603) (lf 16846266603)) (node (lf 3457325) (lf 9003074034455920082956) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 882786895388770324) (lf 90117)) (node (lf 1318945) (lf 138548129792016) (lf 8117513251714218213436) (lf 1318945)) (node (lf 47834057990151) (lf 900825483691229248) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 105015306289202) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3391835) (lf 1062930883168501780) (lf 9597722763)) (node (lf 25841409253391) (lf 900805692213264412) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458639373) (lf 138554572243056) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329300533) (lf 1098983325056270396) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161207443) (lf 810737552788455440) (lf 1099008059235991588) (lf 14161207443)) (node (lf 134702322573461) (lf 900822184887795756) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 122605478903828) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 1098993765584724050) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 1116994973108994106) (lf 846774593460338738) (lf 10537361547)) (node (lf 35738221977629) (lf 105565196386356) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 6980100132) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 1062926485121449996) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335431) (lf 3473723) (lf 6936741465019331723284) (lf 1335431)) (node (lf 319523) (lf 83567984345112) (lf 990899676335767620) (lf 319523)) (node (lf 8486466157489704943750) (lf 9150666030031676768320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 97863514972210) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42334217805837) (lf 3228009) (lf 93465468026916) (lf 42334217805837)) (node (lf 1974465) (lf 819740899189112860) (lf 1974465) (lf 1974465)) (node (lf 5302231057) (lf 666609717040283660) (lf 5302231057) (lf 5302231057)) (node (lf 136905641205941) (lf 107764958167108) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516071190675) (lf 10939990040) (lf 6979780646) (lf 99516071190675)) (node (lf 104465887019158) (lf 1135017065582231596) (lf 104465887019158) (lf 104465887019158)) (node (lf 1794139) (lf 909808494965243924) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 1062970465587028060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280084) (lf 14631067738) (lf 909830483788398648) (lf 85837127663781805736280084)) (node (lf 106115557138589) (lf 136351522422836) (lf 106115557138589) (lf 106115557138589)) (node (lf 1925283) (lf 122608163455014) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 801717705391882252) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 882786895388934164) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 7379517368183718068248) (lf 111057654448202) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 9298239987019668127816) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 122609640030264) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239499) (lf 3424627) (lf 120952453529636) (lf 3154239499)) (node (lf 133603213615283) (lf 963856087936237596) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668972421186) (lf 860290892316508172) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 1004423676470984774) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 100060054863916) (lf 882798990016839722) (lf 5838675991)) (node (lf 11511308765289750364184) (lf 16912449580) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224371956933029675210) (lf 1098959680724262932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131196) (lf 6567707499954620760076) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730829) (lf 7895891089861657165840) (lf 1098987168514752568) (lf 121508719730829)) (node (lf 1564859) (lf 963870381587398710) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 129749620613158) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 846753701665669132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490135175) (lf 3260753) (lf 9002857866071852417044) (lf 13490135175)) (node (lf 1053944578863022218) (lf 109961363914776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241755211) (lf 1135043453861691468) (lf 6241755211) (lf 6241755211)) (node (lf 7986896947) (lf 891816086688284732) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956877) (lf 3219847) (lf 1062957271447273508) (lf 9731956877)) (node (lf 64324987412517) (lf 819754091852234796) (lf 64324987412517) (lf 64324987412517)) (node (lf 14161584277) (lf 76972190007308) (lf 14161584277) (lf 14161584277)) (node (lf 140754200477940) (lf 1062960569982378058) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48929945346069) (lf 98961147322420) (lf 8707773023381373927466) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 136351119769646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 108864469516324) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 882782497342259212) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 7084369458605781860368) (lf 129749620686904) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 891817740988891178) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 909804097522712588) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3326259) (lf 990873288056274964) (lf 90119)) (node (lf 2214797329) (lf 7084252369413516525592) (lf 1098981670956761148) (lf 2214797329)) (node (lf 118211393167559) (lf 9298059838636526469184) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3244381) (lf 3758407716) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 1116978477548273692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302214727) (lf 105012756471820) (lf 5302214727) (lf 5302214727)) (node (lf 13724918087124272316468) (lf 1004411581708681284) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7748434236364146507923) (lf 89619861962768) (lf 1062942977795899430) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 1135009369000722476) (lf 134152566751380) (lf 134152566751380)) (node (lf 999917328870719638) (lf 1004396185324437524) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 122610311200856) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 1116998271643877440) (lf 9002893911361545863218) (lf 14698111123)) (node (lf 68723839311901) (lf 900818886621462580) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 129757338239012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 6936741460621285212172) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3350935) (lf 801722101290909716) (lf 1335443)) (node (lf 1466531) (lf 7084333434206809341976) (lf 8707854102468317904964) (lf 1466531)) (node (lf 57729259987013) (lf 13422395464) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573168874) (lf 1098983324385181746) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321394720907) (lf 3178861) (lf 846774590507466788) (lf 86321394720907)) (node (lf 32439284441139) (lf 837755297698627612) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583932489) (lf 122604942032908) (lf 7583932489) (lf 7583932489)) (node (lf 16980549813) (lf 1062957271447494724) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321931657349) (lf 810737553593761820) (lf 990895278289027110) (lf 86321931657349)) (node (lf 35737953558581) (lf 622636) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626072694859) (lf 105013293285396) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180253) (lf 129755190755432) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186381) (lf 16107462768) (lf 103361072824376) (lf 103914386186381)) (node (lf 864795044787683484) (lf 102266795671606) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876069) (lf 111063492804646) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 882782497342423052) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 990873288056438804) (lf 2617368583)) (node (lf 25841543503883) (lf 9150404799263056248856) (lf 1062960569982451786) (lf 25841543503883)) (node (lf 99740291233316286277107722) (lf 1117005965339246668) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 122610311200824) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3277173) (lf 882808885621522468) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 113260167282716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438020456222074355730) (lf 882782499154460684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 1062972120894373958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893331) (lf 109962102112300) (lf 93465468141610) (lf 10268893331)) (node (lf 67623924949035) (lf 98967723868206) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 105014769303588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872510601273245884) (lf 7305577262904345001996) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939724) (lf 85771570872336) (lf 1062960569982206008) (lf 8117414157133615939724)) (node (lf 11806208975238779568160) (lf 1116992771199696950) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 134155384815654) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 9002857861673805905932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1253509) (lf 3195219) (lf 882786897804951572) (lf 1253509)) (node (lf 59926403964965) (lf 1116976278525280280) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 131955220676686) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 945859282216828988) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715085) (lf 3506557) (lf 990902974870536228) (lf 10805715085)) (node (lf 64325524332597) (lf 98961147199532) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443482261) (lf 1004423672578670604) (lf 16443482261) (lf 16443482261)) (node (lf 17181909238) (lf 1099000918181838922) (lf 17181909238) (lf 17181909238))) (node (node (lf 10330428900450345598996) (lf 1135006070465912884) (lf 9003074050948594499626) (lf 10330428900450345598996)) (node (lf 1548349) (lf 819754093328646196) (lf 1548349) (lf 1548349)) (node (lf 138553297944732) (lf 111057050353700) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 76971719819276) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 9150449830861283524624) (lf 7748515319844572790844) (lf 1564833)) (node (lf 1613893) (lf 109963645616186) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028488) (lf 1004418177033715754) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3309863) (lf 76972793987084) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 801722100888158228) (lf 286731)) (node (lf 10805813393) (lf 8855139800492854706200) (lf 1062952873401057340) (lf 10805813393)) (node (lf 118210990497927) (lf 113262583201856) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792233005) (lf 945860937054306354) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 3318163) (lf 129749620146212) (lf 13624500363)) (node (lf 1071961176664260750) (lf 6862999529118679597084) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 113813078204559) (lf 107764958093380) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114419) (lf 945863686705791044) (lf 16712114419) (lf 16712114419))) (node (node (lf 29138736029701) (lf 13087408144) (lf 990889780730806310) (lf 29138736029701)) (node (lf 31339772796967) (lf 1080969471201902636) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882121) (lf 860290892853379092) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329366109) (lf 129755190755416) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 622627) (lf 1062947375842787378) (lf 1286173)) (node (lf 68723570745373) (lf 981883680853688372) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 105014769303590) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 765688908372852748) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 7453286327881157722132) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 7084360455804573614104) (lf 108858631192646) (lf 10773348923200854310916)) (node (lf 5973286981) (lf 113263120072776) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 122608163455032) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174300680324) (lf 3309933) (lf 97863514603556) (lf 79174300680324)) (node (lf 63225878470707) (lf 105563585773596) (lf 63225878470707) (lf 63225878470707)) (node (lf 1513271052682756168) (lf 765688908842614796) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 8121147479) (lf 1099000917779185732) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876933) (lf 89620667269148) (lf 129749620686886) (lf 10268876933)) (node (lf 66524816023607) (lf 13825065004) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825607806998102042) (lf 1004423673115541524) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719037) (lf 134148204068959) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 16912769148) (lf 909834881834975288) (lf 103914654638229)) (node (lf 1135011022429913244) (lf 105565330604086) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047258149) (lf 12818513958) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 76971719983116) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 7231970434992514236436) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 9297996766251510611992) (lf 1062970465587003480) (lf 90068884532266470469812234)) (node (lf 129206509461643) (lf 1117010363385823308) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242088) (lf 129749620613176) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3375481) (lf 103361072824356) (lf 11745222791)) (node (lf 33538930286643) (lf 131951865233436) (lf 33538930286643) (lf 33538930286643)) (node (lf 16309248211) (lf 1004411577950584844) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077785) (lf 111063492919370) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159251) (lf 1335340) (lf 7453331375972059414570) (lf 12282159251)) (node (lf 103916399648939) (lf 105564793733166) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 12818251812) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 666609717644263436) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 79169937834000) (lf 1062964968028782648) (lf 270359)) (node (lf 11806492703664705568800) (lf 119858981978166) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 105014769418282) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 8117450174931155845132) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13490135185) (lf 3342675) (lf 909808495569223700) (lf 13490135185)) (node (lf 33538124849165) (lf 131951596797976) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710733) (lf 9150566962934502342742) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 122608163684412) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 3408255) (lf 115455700910116) (lf 5570207763)) (node (lf 33538661720085) (lf 837769590141796396) (lf 33538661720085) (lf 33538661720085)) (node (lf 134155184259220) (lf 1062954524816015372) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615675) (lf 990907373118521426) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780629) (lf 12215148598) (lf 97862440910898) (lf 10805780629)) (node (lf 68723839311931) (lf 9297978767246163886132) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 122609640030244) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 1098955282677268492) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 9664299024) (lf 8707746011679214305340) (lf 1564827)) (node (lf 11953940559313576148996) (lf 117660227125306) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 990896932791222314) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 8707854071681992327180) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1062930883167961108) (lf 1204357)) (node (lf 12953329809) (lf 819738698689380376) (lf 909834882774548548) (lf 12953329809)) (node (lf 8486466157489772093634) (lf 119859653066816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110016824881924623630434348) (lf 990896933328093234) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 24740957921293) (lf 3260771) (lf 882798990016725028) (lf 24740957921293)) (node (lf 12953444497) (lf 8043591149838238384156) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998050958) (lf 14966128703) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662517) (lf 107758515585092) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836929063844724740) (lf 89620398571544) (lf 107756703383590) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 963880277192015916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248486510664) (lf 1004410478975811604) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 114852675792889672658419804) (lf 134148203995224) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 13825761358) (lf 1098976173398753330) (lf 51129237020685)) (node (lf 139101174472891) (lf 113261777895476) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 122607492284454) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 9002776796880513089548) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 801722104512135188) (lf 4630814725)) (node (lf 56628540203047) (lf 8855247886883911794712) (lf 1098987168515031110) (lf 56628540203047)) (node (lf 13490512069) (lf 131954818023496) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 108864469516344) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3457393) (lf 107756703383588) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 109961632350236) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1513271052548505616) (lf 1004400582834143244) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16712130791) (lf 1004418178912763974) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 1134996726765027356) (lf 6936777505910978658346) (lf 12147925125)) (node (lf 66524279119897) (lf 14630469676) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139083) (lf 1062954525352886292) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527037) (lf 1099008066416705644) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719763613) (lf 684626311150501904) (lf 1062957271447273528) (lf 121508719763613)) (node (lf 516155) (lf 900819986133090358) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 12818645030) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 1098955282677432332) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 846758099712180244) (lf 13355835527)) (node (lf 129205167022219) (lf 8855301930079440338968) (lf 129205167022219) (lf 129205167022219)) (node (lf 1053955576127045770) (lf 16107044940) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 134155384815672) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3473785) (lf 909834881834975268) (lf 1187857)) (node (lf 33538661834789) (lf 810743593928343596) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832787653) (lf 945860934504169484) (lf 14832787653) (lf 14832787653)) (node (lf 66527500640313) (lf 1004423676739420234) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 136352529055788) (lf 8707709972986590625834) (lf 14429905047)) (node (lf 138001394393259) (lf 11677564974) (lf 138001394393259) (lf 138001394393259)) (node (lf 1567320846287716380) (lf 122608163455012) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 115457138689183988937637950) (lf 765688905285795852) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 95667175669776) (lf 134148203937848) (lf 221199)) (node (lf 565315) (lf 138550679928886) (lf 565315) (lf 565315)) (node (lf 135255904018630) (lf 1004406082405629994) (lf 135255904018630) (lf 135255904018630)) (node (lf 3178789) (lf 891789699013197836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3211609) (lf 81370840498196) (lf 1138699)) (node (lf 11068532865973856059428) (lf 9298275989428408090648) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7315628109) (lf 131956025983066) (lf 7315628109) (lf 7315628109)) (node (lf 9224480056519836713138) (lf 103361073111100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 10939293740) (lf 1062970465587003428) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 12214255660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1098955282677751820) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 122609640210514) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 864793393975787578) (lf 1098976173398360114) (lf 6107144219)) (node (lf 33539064438813) (lf 102266661453876) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 120959097602084) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 846753699786440716) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 9150548910053085855760) (lf 891816087292264508) (lf 1826967)) (node (lf 1026930679425286276) (lf 131953878499386) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 122606955855914) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 765693303332306964) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 891794094777729044) (lf 155653)) (node (lf 2214830105) (lf 702645107706527768) (lf 990895278289256508) (lf 2214830105)) (node (lf 98531217821735768226848834) (lf 109964048269376) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250155) (lf 122607492333618) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3490139) (lf 1098959680724336660) (lf 10403029131)) (node (lf 61026049810471) (lf 85767007600668) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 138555109113976) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936103172250681444) (lf 1098981670956818492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 819744752043212816) (lf 801734195516096550) (lf 12013756563)) (node (lf 134702859460757) (lf 102259682132012) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 105013292875796) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 1099000918718709842) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 1135009371618508858) (lf 9002857882564526833714) (lf 12550643867)) (node (lf 68723839311925) (lf 8855301945472603127860) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 14966128676) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 1098955282677284876) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1204363) (lf 3506491) (lf 7231889370199221420052) (lf 1204363)) (node (lf 352291) (lf 10200907800) (lf 107759119564868) (lf 352291)) (node (lf 1646665) (lf 9298276011418640646208) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 122607492726834) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 80999653353768227677749252) (lf 3260777) (lf 1062942977795899428) (lf 80999653353768227677749252)) (node (lf 1974417) (lf 100066027552796) (lf 1974417) (lf 1974417)) (node (lf 7583948873) (lf 1004384090159480844) (lf 7583948873) (lf 7583948873)) (node (lf 16712114357) (lf 107759119622212) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876947) (lf 1116982327987077144) (lf 129749620293670) (lf 10268876947)) (node (lf 135252682399922) (lf 113254932774956) (lf 135252682399922) (lf 135252682399922)) (node (lf 51133398278219) (lf 1004413777510744084) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 1062972122370768988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280076) (lf 14631329882) (lf 945859281344233528) (lf 85837127663781805736280076)) (node (lf 139101174472885) (lf 138550545711156) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990851) (lf 107764957872166) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 801717706465624076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 891794094777892884) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 819738700165857304) (lf 1062960569982320714) (lf 10847144912192639614982)) (node (lf 99740291233317385855918146) (lf 981897974504865868) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911023) (lf 12818513976) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723147) (lf 3178869) (lf 6979780644) (lf 5301723147)) (node (lf 102816619585683) (lf 981870486714155036) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470404365078690807826) (lf 846753702135431180) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 108858631249990) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 102265520603180) (lf 909820588183715882) (lf 3691175955)) (node (lf 1531963) (lf 1117024657037197356) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 1099000914557960212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 666609714423037964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6936696433977169445004) (lf 83572547584016) (lf 111056580591672) (lf 6936696433977169445004)) (node (lf 1564855) (lf 981884780365316150) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 129757338239014) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 8117414146134136815628) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1646727) (lf 3293521) (lf 7453367392674450538516) (lf 1646727)) (node (lf 8633913991695749628042) (lf 8855337958876459368472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315497035) (lf 117661569302606) (lf 7315497035) (lf 7315497035)) (node (lf 7718199347) (lf 1004411581171810364) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187983) (lf 3375485) (lf 108857557303332) (lf 1187983)) (node (lf 64324987412501) (lf 837768490630152236) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443400341) (lf 122604942458892) (lf 16443400341) (lf 16443400341)) (node (lf 140754200477940) (lf 1062972121162809418) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 31338296188949) (lf 12080930868) (lf 1062942977796276266) (lf 31338296188949)) (node (lf 9224227824150620029082) (lf 6863008549512073887796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 108858027065380) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 891789696731217932) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 100065222246416) (lf 1099008059235991608) (lf 1319067)) (node (lf 1630403) (lf 9150449853951027707962) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040712) (lf 909832139498405930) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 8707773006888699510796) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 81370840072212) (lf 155655)) (node (lf 4362346521) (lf 7379400274593406222360) (lf 990895279094595644) (lf 4362346521)) (node (lf 127007486189767) (lf 12885524544) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930637) (lf 1004410480989077554) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3277149) (lf 103358119854116) (lf 13624270987)) (node (lf 11745452175) (lf 783712102170083356) (lf 11745452175) (lf 11745452175)) (node (lf 7449731147) (lf 14965792804) (lf 7449731147) (lf 7449731147)) (node (lf 13724936101522781798452) (lf 909834889686761540) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1220629) (lf 963859940119330832) (lf 97860293378086) (lf 1220629)) (node (lf 1098981675319574676) (lf 900825483422728236) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553951382) (lf 860285395295158292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 12818645080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 1135012670153392192) (lf 9002902918560800620594) (lf 12550627467)) (node (lf 33538661785629) (lf 109963242962996) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 134153237332004) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 7231889365801174908940) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 6936777493816350752788) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 7379481339386699038744) (lf 1062957271447568452) (lf 29140078338053)) (node (lf 5973286983) (lf 1080973869248512072) (lf 5973286983) (lf 5973286983)) (node (lf 138554371817700) (lf 1098976173398679602) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321394720901) (lf 3195245) (lf 882803388063301668) (lf 86321394720901)) (node (lf 32439150206995) (lf 102265050841116) (lf 32439150206995) (lf 32439150206995)) (node (lf 5167980561) (lf 105012756004876) (lf 5167980561) (lf 5167980561)) (node (lf 16443547829) (lf 1062972120760156228) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 819744752848519196) (lf 1062952873400696870) (lf 99516339658901)) (node (lf 31339772813337) (lf 131948912148524) (lf 31339772813337) (lf 31339772813337)) (node (lf 50033349713947) (lf 81370236518420) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180221) (lf 129749620686943) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230797) (lf 16107724912) (lf 1062952873400696888) (lf 121506572230797)) (node (lf 1135012671898730676) (lf 9150422830154240180278) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7315726437) (lf 122609103093798) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 891789696731381772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 81370840236052) (lf 4764852231)) (node (lf 58827026571307) (lf 9297978751853001097240) (lf 1098989367538286666) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 981902372551442508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 12818645048) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 3309941) (lf 945859281344233508) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 117658213859356) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14698602707) (lf 1004410478438940684) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 1098987168514957382) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 10939367468) (lf 1062942977796014122) (lf 10268893319)) (node (lf 94905178124558541550665770) (lf 9297969756748374245422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 122606955348004) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 7748299120674179547148) (lf 1056891) (lf 1056891))) (node (node (lf 8117414155484147122316) (lf 819734300642869264) (lf 1098989367538040888) (lf 8117414155484147122316)) (node (lf 11806492703664705601592) (lf 1135007169977614390) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 860285396771553322) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 7305793435686459179020) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490135173) (lf 3227987) (lf 8707745989688981749780) (lf 13490135173)) (node (lf 33538124898317) (lf 113259898847256) (lf 33538124898317) (lf 33538124898317)) (node (lf 42336231399437) (lf 136353267253326) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 1004418178241675324) (lf 16443662547) (lf 16443662547))) (node (node (lf 1319057) (lf 3539325) (lf 111057654333476) (lf 1319057)) (node (lf 31339638464533) (lf 12080021548) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 105012756545548) (lf 16443285653) (lf 16443285653)) (node (lf 17181909236) (lf 115461539430482) (lf 17181909236) (lf 17181909236))) (node (node (lf 84628054252200188107210772) (lf 837769597188259894) (lf 846774590507515954) (lf 84628054252200188107210772)) (node (lf 35738222026805) (lf 100067638165556) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 122609103093796) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 990868890009763852) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 900799095412162576) (lf 882808886963765308) (lf 1826977)) (node (lf 11953940561512800755778) (lf 12482871354) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925227) (lf 105014769680426) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 1062926485121859596) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 81367618863124) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 9150287705672744402968) (lf 1098981670956892220) (lf 12953329821)) (node (lf 127008023109831) (lf 117660629778496) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630988) (lf 1004418177570586674) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 801734195516096548) (lf 7453250302387237781643)) (node (lf 1581231) (lf 7084360458003596869660) (lf 1581231) (lf 1581231)) (node (lf 131405532717199) (lf 122609103093823) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641320629) (lf 945863680263340100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83417800140907063963435012) (lf 1080953530431176720) (lf 1062947375842476070) (lf 83417800140907063963435012)) (node (lf 31339772796951) (lf 1116998268757737516) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106505241) (lf 1004406080929234964) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329366077) (lf 129749620613208) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944730714125) (lf 1335372) (lf 1098976173398622258) (lf 15944730714125)) (node (lf 95509714816837451367415836) (lf 12080218164) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876131) (lf 93464864047142) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281792) (lf 8117333081340843999244) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 7748434233061047418900) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 7379508360984463310872) (lf 1062958370959065158) (lf 10773348927598900822020)) (node (lf 7047028805) (lf 117661166649416) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 107764957872184) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798154) (lf 3342701) (lf 1062947375842476068) (lf 85771571798154)) (node (lf 92484965266054652776169490) (lf 9150449837458353291292) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1513252360850833424) (lf 1004396184787566604) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 8121147447) (lf 909835982755938374) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147957909) (lf 10940022812) (lf 134148204068902) (lf 12147957909)) (node (lf 66524279136281) (lf 1117005965339246636) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439179) (lf 105013293416468) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653533) (lf 134155384815720) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 1117024659922944112) (lf 107758045659192) (lf 121506840682645)) (node (lf 1135012671898681500) (lf 8855301946572114755638) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7852630117) (lf 14965997606) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 990868890009927692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1171591) (lf 3195211) (lf 7305757411287486660628) (lf 1171591)) (node (lf 102816082649227) (lf 7379562404179991855128) (lf 129749620686936) (lf 102816082649227)) (node (lf 129207314768011) (lf 1135024762163740748) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194349) (lf 129757338239032) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706439) (lf 3408249) (lf 1062952873400696868) (lf 13892706439)) (node (lf 31339638579237) (lf 136349911810076) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 909832137485139980) (lf 14698569875) (lf 14698569875)) (node (lf 66528306077753) (lf 111057050468426) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 1597484) (lf 846770194340085802) (lf 14429642899)) (node (lf 103916399648923) (lf 9298023799943902789678) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718491165) (lf 14965735460) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007711) (lf 8707529812508821061644) (lf 1007711) (lf 1007711))) (node (node (lf 270351) (lf 9664036880) (lf 120952453791800) (lf 270351)) (node (lf 12953559201) (lf 9150566945342316298294) (lf 12953559201) (lf 12953559201)) (node (lf 6912794663) (lf 93464864161834) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 882782499758440460) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1646737) (lf 3424599) (lf 9002920916466635718676) (lf 1646737)) (node (lf 59927477723173) (lf 136349643374616) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241755205) (lf 131955757547606) (lf 6241755205) (lf 6241755205)) (node (lf 16846315731) (lf 990895278490615868) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422740499) (lf 3506559) (lf 6980042788) (lf 3422740499)) (node (lf 64325524299813) (lf 864791188308672556) (lf 64325524299813) (lf 64325524299813)) (node (lf 134154513055892) (lf 1062926485121916940) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255332443) (lf 1004423677276291154) (lf 8255332443) (lf 8255332443))) (node (node (lf 87971199107220) (lf 1080963977066709046) (lf 990889780730855474) (lf 87971199107220)) (node (lf 33539064504365) (lf 7084387492795500675124) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827035) (lf 12818513956) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 765688905285812236) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 1116971880478769168) (lf 9002893916859104002108) (lf 1826971)) (node (lf 11953940561512599404548) (lf 9150548933142830039098) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 1004423674591936554) (lf 7181262891) (lf 7181262891)) (node (lf 3375405) (lf 1062926485121990668) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1098959680723795988) (lf 1335429)) (node (lf 864779649611399312) (lf 837753097467297816) (lf 8117477227315245695044) (lf 864779649611399312)) (node (lf 7896134315035445444742) (lf 131954281152576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110016824868412175078228012) (lf 990889780932476978) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42333143965709) (lf 3342691) (lf 891806189405683748) (lf 42333143965709)) (node (lf 16174817455) (lf 98966515908636) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770998018190) (lf 12818645087) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582645) (lf 122608700555332) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931262867980292) (lf 819744752580083736) (lf 108856349229094) (lf 10182836931262867980292)) (node (lf 93696104730989123407855638) (lf 13422362668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854838808) (lf 891794096455729172) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 114852675792889672658419772) (lf 134155384815704) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 13826023502) (lf 9003074055346641010738) (lf 51131384569877)) (node (lf 103916399665309) (lf 117659824472116) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892515) (lf 12818251814) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 801717703244398604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155205) (lf 3195205) (lf 8707664924895688933396) (lf 1155205)) (node (lf 56628003266567) (lf 9150395792063801491480) (lf 9003074066341757288518) (lf 56628003266567)) (node (lf 13490503876) (lf 136352864600136) (lf 13490503876) (lf 13490503876)) (node (lf 16175194319) (lf 122608834625592) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973575) (lf 3482023) (lf 108856349229092) (lf 1140973575)) (node (lf 102816619602099) (lf 9150485866255372320796) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728595) (lf 105012756152332) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 108858027212870) (lf 16712130775) (lf 16712130775))) (node (node (lf 6641530511650192507012) (lf 98966985670700) (lf 8707664936990316838954) (lf 6641530511650192507012)) (node (lf 66524816023577) (lf 1117012562409111596) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 1062930883168428052) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 666609713080860684) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386137229) (lf 6641512492847125954576) (lf 108857557303352) (lf 103914386137229)) (node (lf 516151) (lf 109963377180726) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 6980100134) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 7231970430594467725324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 8117414150532183326740) (lf 13355901063)) (node (lf 837765199679471754) (lf 9150449835259330035736) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1053962173196812426) (lf 16643981388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255348851) (lf 882810542942093372) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973581) (lf 3506553) (lf 107758045659172) (lf 1140973581)) (node (lf 33538661834773) (lf 819750793317302316) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443482323) (lf 945832893937762316) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445950943288) (lf 111063493050442) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7896026202252887867526) (lf 138549404860460) (lf 8707746001783609655338) (lf 7896026202252887867526)) (node (lf 138001394393243) (lf 113261375242286) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788972978204) (lf 107764957872164) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105595) (lf 801717702841630732) (lf 2105595) (lf 2105595))) (node (node (lf 778267) (lf 6715425569931664982032) (lf 120953259130936) (lf 778267)) (node (lf 581699) (lf 9150666024534118629430) (lf 581699) (lf 581699)) (node (lf 66527500755017) (lf 882810541734133802) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195173) (lf 8707754992490189996044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2885787659) (lf 3227993) (lf 1062930883168370708) (lf 2885787659)) (node (lf 11068532865973856059404) (lf 810733698323677212) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6241755149) (lf 136354072559706) (lf 6241755149) (lf 6241755149)) (node (lf 2007157) (lf 122608163815484) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 734170311808974864) (lf 1098999263142838308) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1116992771199516716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 1099000914021089292) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 1062964968028889170) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644179) (lf 900822190994817082) (lf 7231970451485188653106) (lf 3959644179)) (node (lf 68723570860077) (lf 9297996781644673400884) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 120952655151140) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 945832893064986636) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 119856431841296) (lf 909830484728037436) (lf 1564815)) (node (lf 1630279) (lf 136351925076026) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1062972119015325738) (lf 15906726059) (lf 15906726059)) (node (lf 3408175) (lf 801722100888141844) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 945837291111481364) (lf 286725)) (node (lf 2214830097) (lf 6641530511643681980440) (lf 103361073053756) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 8855337980866691924032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 860290894866645042) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3178845) (lf 9003074038853966594068) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 981870486713892892) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59929625468941) (lf 9298276037806919712880) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676557187077582389300) (lf 1099000917242314812) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 93462246801446) (lf 14161240211)) (node (lf 103366241173652) (lf 12482723884) (lf 103366241173652) (lf 103366241173652)) (node (lf 135804116066455) (lf 122605478920212) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 120959097602136) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 12886237248) (lf 882803390479368242) (lf 14698127515)) (node (lf 35738221912093) (lf 9150449850652492824628) (lf 35738221912093) (lf 35738221912093)) (node (lf 942147) (lf 129755190755364) (lf 942147) (lf 942147)) (node (lf 8657969217) (lf 6567806579146423091212) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335435) (lf 3522875) (lf 8707628896098669903892) (lf 1335435)) (node (lf 417827) (lf 1116976278525018136) (lf 1062957271447437380) (lf 417827)) (node (lf 4899528773) (lf 963880277192048712) (lf 4899528773) (lf 4899528773)) (node (lf 1135039063399416036) (lf 1062954527366152242) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 1098971775351734308) (lf 81000834017446539126980612)) (node (lf 131954281660560) (lf 9150404801462079504412) (lf 131954281660560) (lf 131954281660560)) (node (lf 5302198289) (lf 105012755988492) (lf 5302198289) (lf 5302198289)) (node (lf 16980549861) (lf 122608700686404) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312403) (lf 1134996726496591896) (lf 882808885621522470) (lf 10537312403)) (node (lf 1107989974220161174) (lf 117653516156972) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 67626206978131) (lf 945837291984273428) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067245789) (lf 1098999263142862940) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 103359999082552) (lf 86322065875085)) (node (lf 139101174472861) (lf 9298239976024551850036) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 122608700391462) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 9002812825677532119052) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 909808493555810324) (lf 13221666949)) (node (lf 1400875) (lf 100065759117336) (lf 1098989367538155594) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 13825065036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 6376063032) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239495) (lf 3195253) (lf 129749620293668) (lf 3154239495)) (node (lf 6863008549520194945170) (lf 10469605404) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512451469747699730) (lf 1004406080392364044) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 122608834904134) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 102259078152236) (lf 93464394399786) (lf 5838659591)) (node (lf 33539064487979) (lf 1135043453861691436) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 12818104356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 6936642381429482881036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117288054694580748428) (lf 9150269686876188377104) (lf 990902974870536248) (lf 8117288054694580748428)) (node (lf 1564847) (lf 12214435894) (lf 1564847) (lf 1564847)) (node (lf 134156258156740) (lf 134153237332006) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490073) (lf 846753702739410956) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1187973) (lf 3342673) (lf 882786896731209748) (lf 1187973)) (node (lf 33538124898341) (lf 9150485864056349065240) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167996941) (lf 9150548944137946316878) (lf 5167996941) (lf 5167996941)) (node (lf 111830139851395719213236274) (lf 909830485197799484) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10805715085) (lf 3391869) (lf 108858631045156) (lf 10805715085)) (node (lf 33538930286629) (lf 864790088797028396) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443482309) (lf 990896930777956364) (lf 16443482309) (lf 16443482309)) (node (lf 140754200477940) (lf 1098989372571549770) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48930482233365) (lf 1080962877555081268) (lf 8707854088174666743850) (lf 48930482233365)) (node (lf 9224227824150619963546) (lf 7084369478396991160372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766813) (lf 122608834625572) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 909804095509135372) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 9150404794865009737744) (lf 7305793462074738245692) (lf 1319063)) (node (lf 1663171) (lf 9298023806540972556346) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 909820589593149482) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162407) (lf 945832894541742092) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 1062930883167944724) (lf 548871)) (node (lf 4362346513) (lf 7895909108658213191704) (lf 8707854098070271393852) (lf 4362346513)) (node (lf 113812943986823) (lf 1116998268757835840) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930605) (lf 891810589130145842) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 3293533) (lf 5905891364) (lf 11476885643)) (node (lf 16040452267) (lf 95667980976156) (lf 16040452267) (lf 16040452267)) (node (lf 43435743043599) (lf 12818571300) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250566708) (lf 909834883244310596) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 29138736029715) (lf 981874338628845584) (lf 846774590507466790) (lf 29138736029715)) (node (lf 134153036538004) (lf 105558217064492) (lf 134153036538004) (lf 134153036538004)) (node (lf 1108007568553853078) (lf 1004400583371014164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 6980100184) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 13423108168) (lf 9002920932959310135346) (lf 14698111115)) (node (lf 68723570810925) (lf 8855337974269622157364) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 134148203995172) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 7305676342096147333132) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1089541) (lf 3408193) (lf 7231925398996240449556) (lf 1089541)) (node (lf 10773132750418740527108) (lf 95667712540696) (lf 1098986069003403332) (lf 10773132750418740527108)) (node (lf 7047028807) (lf 1117002666804346952) (lf 7047028807) (lf 7047028807)) (node (lf 138554573168868) (lf 1099000916571226162) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 702640716170477700) (lf 3244397) (lf 97862440861732) (lf 702640716170477700)) (node (lf 63225878454323) (lf 9150422815860589019164) (lf 63225878454323) (lf 63225878454323)) (node (lf 7583932433) (lf 122604942049292) (lf 7583932433) (lf 7583932433)) (node (lf 9298276040563618513076) (lf 1098986074036666436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537345173) (lf 837759151358033948) (lf 107758045659174) (lf 10537345173)) (node (lf 66524279136309) (lf 136347495530540) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 122605479329812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719085) (lf 129757338239080) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730843) (lf 16644333688) (lf 1098981670956531768) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 7379562420672666271798) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852597349) (lf 115461539381286) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 909804095509299212) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 1062930883168108564) (lf 2617434119)) (node (lf 58827831894059) (lf 8043618169236979400728) (lf 1098993765584797778) (lf 58827831894059)) (node (lf 129207314800843) (lf 14362001484) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211049) (lf 14966128696) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222795) (lf 3342709) (lf 103359999082532) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 9150548916650155622428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309215443) (lf 891817738975625228) (lf 16309215443) (lf 16309215443)) (node (lf 66528440295513) (lf 1099000917913403462) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282175639) (lf 117658683621420) (lf 1098971775351849002) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 7084369475098456277038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 105015306240036) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056879) (lf 666609716570521612) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615890572) (lf 864770297587662864) (lf 115454627168312) (lf 8117414157133615890572)) (node (lf 96718788228421268288241696) (lf 113261912113206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 801734198536060970) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 7453367388276404027404) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646725) (lf 3277139) (lf 9002893894868871446548) (lf 1646725)) (node (lf 59927477723179) (lf 117657945423896) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625469003) (lf 138552290541646) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 105015977639996) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3359103) (lf 1062960569982205988) (lf 1204243)) (node (lf 64325255864357) (lf 1080962874132037676) (lf 64325255864357) (lf 64325255864357)) (node (lf 134155184259268) (lf 76972794044428) (lf 134155184259268) (lf 134155184259268)) (node (lf 2056315) (lf 115455096979538) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774806) (lf 864791194952532022) (lf 909824986230226994) (lf 10330573028833030774806)) (node (lf 35738222026797) (lf 8855256909476329340980) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 115461539381284) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 76972793561100) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 109960827043856) (lf 8117450201319434911804) (lf 1269911)) (node (lf 11953832472922519257092) (lf 1135009369000869946) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449976939) (lf 93464864423978) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 1098955282677694476) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 846758097832951828) (lf 1106053)) (node (lf 10805780625) (lf 9297861658262689251352) (lf 891820484265033796) (lf 10805780625)) (node (lf 118211393151111) (lf 9150548936441364922432) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630956) (lf 105015306551346) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3162467) (lf 93462246801444) (lf 1155085)) (node (lf 1433745) (lf 7379508363183486566428) (lf 1433745) (lf 1433745)) (node (lf 1071978770998051014) (lf 12818571352) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549875) (lf 1004418178778546244) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182728842672787832836) (lf 1116982327450206224) (lf 1098976173398310950) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 1135012667535654956) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882073) (lf 882810540257738772) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329235005) (lf 129757338239064) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143888187405) (lf 622659) (lf 9003001997752602951730) (lf 18143888187405)) (node (lf 106115557187765) (lf 1080962874132234292) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925351) (lf 122606955348006) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 765688909446594572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 801722103438393364) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 810731500911099928) (lf 1098987168514900038) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 9150548940839411433544) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449731119) (lf 107758515421240) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 3285391) (lf 1098976173398310948) (lf 85771370446980)) (node (lf 92487031319406406334308386) (lf 900805692481929244) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12396716463577138528272) (lf 860285394758287372) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7986667575) (lf 1004413780866187334) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 1080953531236483100) (lf 1099008059235991590) (lf 10537312389)) (node (lf 35737953542169) (lf 14362001452) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139091) (lf 81370840555540) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653501) (lf 1099008064269221996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 1135039058432458864) (lf 990899676335603768) (lf 103914654638221)) (node (lf 1564735) (lf 9150449851752004452406) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 120959097602086) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 76972793724940) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1237127) (lf 3244363) (lf 7453331363877431509012) (lf 1237127)) (node (lf 129205167055019) (lf 864774696439644184) (lf 1099008059235991640) (lf 129205167055019)) (node (lf 1053962173398212802) (lf 14630469708) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952557) (lf 134153237332024) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892968591) (lf 3424633) (lf 1098981670956531748) (lf 13892968591)) (node (lf 31339638579221) (lf 138548935098396) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 909804096918732812) (lf 16309182611) (lf 16309182611)) (node (lf 66528305946681) (lf 122609103208522) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159239) (lf 131952334995500) (lf 8117414162626811232298) (lf 12282159239)) (node (lf 138001394393267) (lf 900815588086579246) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567320846287716428) (lf 105015977410596) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 974943) (lf 9002677717688710758412) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 1080943082922672144) (lf 6980042808) (lf 778273)) (node (lf 17248559293) (lf 131953610063926) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 122606955462698) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 8707745985290935238668) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646745) (lf 3490135) (lf 9002956945263654748180) (lf 1646745)) (node (lf 59926403915789) (lf 138548666662936) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315497029) (lf 136353804124246) (lf 7315497029) (lf 7315497029)) (node (lf 16846315699) (lf 1004423675799896124) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 3539327) (lf 129749620555812) (lf 5570453523)) (node (lf 64325524299797) (lf 900819985864507436) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269451923604) (lf 1062972117002059788) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8255332411) (lf 115461539561554) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 1116992774085738550) (lf 97863514652722) (lf 1269787)) (node (lf 33539064504349) (lf 837768491838160948) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 6376063012) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 801717702841647116) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 113259361976336) (lf 891816086218522684) (lf 1237135)) (node (lf 15369576645) (lf 9298122885732774887482) (lf 15369576645) (lf 15369576645)) (node (lf 16040960235) (lf 105014769811498) (lf 16040960235) (lf 16040960235)) (node (lf 3391789) (lf 1098955282677825548) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 6567806583544469602324) (lf 1138823)) (node (lf 1335331) (lf 864774695634173976) (lf 909834883848290372) (lf 1335331)) (node (lf 8486430125394151096454) (lf 136352327729216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623227781164) (lf 1004423675128807474) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217707533) (lf 3178857) (lf 93464394285092) (lf 42334217707533)) (node (lf 16174669969) (lf 9297969746852769595420) (lf 16174669969) (lf 16174669969)) (node (lf 5302231113) (lf 129755190755423) (lf 5302231113) (lf 5302231113)) (node (lf 139104933028021) (lf 990899676537126980) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182836931263069331460) (lf 837759151089598488) (lf 115454224302118) (lf 10182836931263069331460)) (node (lf 93696104730989123407757334) (lf 1080973869248479276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900403601495359512) (lf 1004411578487455764) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852675792889672658288700) (lf 120953259155548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 14362632278) (lf 882808885621522488) (lf 51131384569869)) (node (lf 139100906021045) (lf 119858847760436) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990891) (lf 14965735462) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 6936777489418304241676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1220741) (lf 3227973) (lf 9002812830075578630164) (lf 1220741)) (node (lf 56628540137479) (lf 9297969744653746339864) (lf 945866979402203210) (lf 56628540137479)) (node (lf 1663051) (lf 138551887888456) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 111063492804664) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3506545) (lf 111055640920100) (lf 3154255887)) (node (lf 100617462112403) (lf 9298059818845317169180) (lf 100617462112403) (lf 100617462112403)) (node (lf 63228026216531) (lf 76972189745164) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 122608834773062) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 98960543219756) (lf 9002812842170206535722) (lf 1237015)) (node (lf 11511056563710617616408) (lf 16107044908) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 138003407855819) (lf 1062972117538930708) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104127525053) (lf 666609713215078412) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572181645) (lf 6715299469142098378768) (lf 108858631045176) (lf 121506572181645)) (node (lf 516143) (lf 8855337975369133785142) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 14966128678) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 7453331359479384997900) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187975) (lf 3211601) (lf 846758100785922068) (lf 1187975)) (node (lf 1053944579064422562) (lf 9298023787849274884120) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478159274122) (lf 16912449612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 882808887433527356) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 3539321) (lf 990899676335603748) (lf 1224996691971784716)) (node (lf 64325524299827) (lf 837765192095219756) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832787605) (lf 1004418175020449804) (lf 14832787605) (lf 14832787605)) (node (lf 113643749955258445950812216) (lf 111057654505546) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 11678277678) (lf 8707755008982864412714) (lf 1253401)) (node (lf 102816351084699) (lf 117659421818926) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492372788972978204) (lf 107758515421220) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105591) (lf 76969572335628) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 7084360451406527102992) (lf 1062970465587003448) (lf 778263)) (node (lf 614467) (lf 7379562422871689527354) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 882798991828877354) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 909804096448970764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3277145) (lf 1098959680724205588) (lf 5033271307)) (node (lf 11068532865973856010252) (lf 819740897712635932) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7315496973) (lf 138553095848026) (lf 7315496973) (lf 7315496973)) (node (lf 68727329415221) (lf 1062954528037240892) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 129749620686884) (lf 14161191059)) (node (lf 103915996995733) (lf 1135007169977434156) (lf 103915996995733) (lf 103915996995733)) (node (lf 103366625961301253300994070) (lf 105013292859412) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599003) (lf 1062972121699680338) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 12483584058) (lf 846774592386596914) (lf 6107389979)) (node (lf 68723570860061) (lf 7379562419573154644020) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 122610311200804) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 76971719835660) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 131951059927056) (lf 8117477222917199183932) (lf 1826959)) (node (lf 47833655336967) (lf 138550948364346) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943819) (lf 1098983323848310826) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 81367618846740) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p37328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4482940c5ab2566476c07085c3236a4b1443788430f4a1f8c860822125ce00942ca85912502451c932823504e60b4417191a7259645ca940c8430f4a1f8c86085c3257e46d24b1c173040121be1ed83ec8467430430580e1256616ac11092c30b8e08cc1ef85f1005210ec8de84650ca2173430c87a18b1622ac4708896805317c423280288467471489080e101123ecc0198093228e17cc30592b30b8e4b0c110807b004a476c2d585950b22173c93287db0f321f9c3f7889704a6162c1a2800f07c209148e78311059e45cc17184e308fe0c2c4b140e1a566476c2d585950b26163c94090c104424c0c97e91b50b8601048ec802d01c2412401b930b2242173c11987db0fc21e643d0889710de0f7c2f8858a90df21bc8e2530b8cbe19848e7810922e54c1e389868c90df21bc22e40e1a566476c94090c1260616542c992fd236a010401680fd22e619842d585c323b24c1c1108e451c924c247d9823104ea03848d35309844200cc13b8236a60f1f843d088cb0d1a1c4c27491d4a60b17c430c53038b2a164c17c82e3209245cc980c03f01fa00b297ed2fd0fc61e9442190c100760f6c2d5843507e54bfe7d9846d23894bf6860803b044216ac11a52fb807a4baa97cc22105ea099c11b52f787b60fd297ac5f304e21862976c21902e94b76108817481c34bbc0de929501c202ba940d2dd218200cc7d992e723b24a0497691a6a5cf170c860803b23694a06973914725ba01648de85cd2242012401090c104de17cc00182232566476c2d585950b220bd411887db0f321f9c3f78801048a094c9408311068a0b3c8b952e7a5ba448411192b323b616ac860803b05ea46d42e191d925ce09d411852f387e21874978c83f25d3234445752dda5d2448411991b525ba4302976c05700aa005c7228e4925d94bbe0db9296a5db03a405781b70356080296ed1210446015c02a8021002e4acc8ed85ab0b2a16447228e49046a0b4417c82f505c641248d39173059a0d4c1aa914704024afc0b981b325323eca119c2232566476c2d585950b1e170c86091d9046608d4135827505c64b748a352e9a18200840248059237a4ba48da85c323b21f6c3cc88970fde1f9c89082230b9a0f7400b92b323b616ac2ca8591048a0c4497391470be609ac2c5866122e60b3c1a2825300fa3ecc975c0e901654ba63f187a510860f742d5842b07e54b9e2c7859500b246f42e691210fb61e643f380490446090c1408260a5cb0bd496bc7150d194ace2e091d9256643042e291b5007616ac96b9264a5c7084410c83aaa5af4b5c86085c5236a00ec11085c123b216ac2ca858f04ee09ac13a8fb3228e469c131835322e608d4170904925c3010c0de92df81d202ba96ec263234e0d4c8b952d7a18217148da803b07b617048ec85ab25ae4b7496283f0a5bb43042e091d9258617148da803b0b564b6e42187a525b31f8c93252d788d6121496ad1c501123eca959c7e30f4a210c86085c5236a00ec1ed85ab08ee0fd2437c86f11964acc346871323a94b4e3d088cb0d194b462d59264a59f094c3f7879910760fd2966c6c902b60c9a965c35305994b2613490c0a58f214c470883aa58b10d48eb527d859a45ca014c5c323b2430496191d70b56163403d83df0ca200a430c927d08914b0e1358277228e021c7d940298052007c244848b083e46f2960c85311c21f6a95fc035044a09a42df8232a57b05cc0b88200a57716ec01c83f4a57303cc08e52b78b7a0be411b52b58d92056c28652b38a4614d48e792b187c2197c07984c8a55f0474956c7e10f7b22dc3de52ab83c6220c47487d2a553029c2548618a54f01141fd52a582861acc951c16f0dc223763e3889511b94a7e37f85468c3f021c057461b87ce4a7a2bec61f0afa186a950c5f108de187294fc6070126116a94ec68b0b06179a94dc5810bc94a6609e8025252a4a5e07580aea52b03ec07c8200a51b141c365527f8b9e4a3c2f3928d0fcd126e323849a8e9709bc85047498e921d743a5527984560c0c93c40098012000c93f47ed8af2126a3d4c7a90fd94a4e3f5884f9126213a948c8e110a5211e3cc8846a51f001c00085cf04854a06003800505be4a02946c8e1113d4a2e47087eea513212442a528782a20802942c7a110dd4a0e2e684069143179c3cec79d11414a061a386610575201e3d0880690931e74424527f8be211223f4c7e911c6200a93ec85311c222aa93dc8e30fd1206647087e6900b1f9c47088188fe3201446887f08c5f173c2f3415982aa0564016462b8c5e163c315414d82ae054c016414b829a052c0164bb78dfe061c2a343d187720f4252ec05f00ce00b2525c09b01bd29065258a5d06760cbc5204a5d94962edc1968a5c94970ce41958337149549e607e866f059549de0f381ef039549d693a91b708da471a93ac471090646ca939c183030e1172938d271239612148d9527188e611b48dd526f83d207c40e5526da3c20bd48615267887247c2932c2210465498e932926724c549ae7cf8f6105c63f2a933d26721ae0b548c25265a4ca0bac16982e7216d49a63b2875d030a0d92933c2d905de42aa931d26324cb499416f82f52151499686482db22f5498e85c916d05c646ba930c4a5188d497e256849f13ed497625584a118650fbe1ed83eea4b7496c7f6848324a5496e24284811fd1) (ReplayFast.packedGroup 6 0x2344430485791a2215a3d6c8d10f5921ee471887a90bf238c42f47d991c21f623cbc8e10f2d21a647088688eb723dc3ad489d91e61d6a44dc8f50eb52266477875a8ccf230c333458b9136162a44bc8990b151f6644b858a8faf22742c541e38fae078a3eac7d903c51f463ea81e28f4f1f440f140158f4e00523d1c7a300291e6e3cd80148f2f1e5c00a4799844216d43cc434f87760d3a1a8c3bb06a114ce2b785328a5f15bc29744ff8ae213fa280c5710a0149862559260888f0f7c223444b87be112a222c3df088913261f084c8a69f08a49a753498aea4d229a1c3c326854a7e2ba929ea6730f0499c53298aee4ca25f2c22917c94cee1e1933aa64717d499152d587ce4b52973c3e725cd4bfe33c92fea5870f9c96152bb87b64aea984c5b9261149f61dd927ca5970f9c965479f87ba1e7a3f7c3e30fdd4a9e1f192a6a56715d49594bb78ace2eda149c3c705250976114825c84c308a4130425f8452097a1fdc3e307f5150e2ba854288bf0f9c22f445987ce116222bc3e708ad12662bc8498892f15e424b449d8af21272192c3c506490ca61e2832886d30f0c1b4436387860d8a1b0c3c306c1098e1148262858f08ac16342cb84560b2a26cc3e909b110861f284208a2315dc288450f8aee143a286c5770a190c8e1e28322864f0f1419342cf84560b3a164c22b05910b3611582cc84cb08a4132442387ca108a20fc3e5083d106e1f2841a883b0f9420e445b87ce116a22ec3e708b914262bb85088a1715dc28543d987820f622a5c5750a95151e2ba85468a8b15d42a245498aea1522939c3e724e54cce1149332a56b15dc95a41cf8456073a966c3c525994d5615c931102391f1646c87c48fa71f4c0f153538b321aba43bc89510ed204e46c8812a6a31a2c1f9884311994d3e146808b04c14d363df88cca697188431185a8a693063c94f40d381a6033c01643f387b60fca9a3c6ff0ace1d129a2c20906e205e40d147cf90721f3a9a1c70106c54d0631d86390b514cfe1e2814f0645235e46c88d69613200441d4aaf87b600e408d931d07e52a2e5848ab5155e0dbc5454c178aee1b14208850e97eb305c1b88bf497cb0f9c30385a896132f9458a837116114cf6021861e86cb0f0c1b247f390561fca15cc22705712f961bd838717c94cee3808364915f1e2c45753398f1a0f621b3c3c306cd4cde1e1870106cd4cd60c281caa667181c0498262a6631df4340871ea65f16c42f3532d8c8a19042d452cf89fa147a90ec22500fa094a55bc9ed156e026c58c4b8784e24b3a5b8c519186928f628b8515187928ce23e847908ce4872518ca41146228cc5b3833d16e128ce1988335170d28c65208a3d14620ccc519532b8ece1d74375532982a21432993c47108da48aa992c03507e94c8e112808104a50fd62db83f4a59f12142db85f307b6089403e8035259d210e4498842a64303cc01b82f9256e4ab408d47bf91261efa98fc5c10e761aba98ec8450f8320ac3e0470d8b1e1644386531b8f1a1d1a98cc635077e02fc14453178f020f3a98ac5b50e2a1872989d28b0fb54c4640087baa61f0f942bc8577084520064708800a61b4c34307861118bd4c36595860d16854c2e2d486910c494bfe08484d8863b0ef418e52e78112116296ac187030611623fdc8f10ff51f2e47487caa5a31bf437d85a8817317fc32440b5816a006405c52cb8112116a964c17b0a61126e2bc80d709354b0e044845ca5671c0c2698546a503010c94a802ca4fb1be40bf834e92c70f0c38488af8c721de2429c57507861c2c3bc47ef808e0fea0e7c67902120b2a0e6c1cd03ca073a3f3c2e501e204723d2c5b304691e7e2ea805308111e6617a8275046d00a601491d68ddb20ec1f946e98e021de22c4c6ed0ebe1ba22c3c78b0e810fb606d80b284674ba43ef40e18e26121c30e4029a566476c2ca85930b22163472280e1003e009403d82330b0616142c4865f0cc2473c8b983ed236a170c86091d9258600a48e280930112451c7d9803325a21f6c3cc87e70fde094c1a29121059e0c441228053237a10ec21085050a060ca2014c0e107da46d42e191d907ee00a21f6d2b323b608cc33091730cbe473c2c3858501c201ec01280190b56164c2c88e451c920fac3cf91d525aa4b141f6883b10861e643d288530fc622bc7d98089010a020c04391c5228e112c965852325ce136486084f925f2469c0de82ff253205444b148af8f3e475407092d507d64a04965479f8466161c2c280e10b5649f48e280930112451c7d992c908f210d494083ed23b220fc328879f115e186297ec847107549f623080e124fa3ecc04391472566476c119865f239e00642d592c510de210c3d287e309be412401c90c125f2469c0e180e901714b2e95985c6a4fb0fac959846d2502171a119c0e1046647642e191b5259649f48a3808701264bfa96ac48308d24b5293ed2cb0466476486082210b8646d497380e100f6009400c92b323b616ac2ca859125fa469c13392f90fb61e643f7930b1f66022407491c5017211a42fa91d504a606fc1a28347061e49f2985d2cb046647642e1847923694bf697e84791f654c0e39f862aa5fb006404480e9238a02e423481c323a94b2e11991d90b8646d41ed90c1044203842d592c510de20ec3cc889725023ecc0448087238a451c2fa858b0b9e)) (q (ReplayFast.packedGroup 6 0x4fcc33780ef1a0a371c17c80370b7a08d43f187e10f7e22dc08d946f02be1b345188d9ca8f308dca3bc68b28eb22dc3f054739b8209dc65654718e760eb2a37c3c3078a0b2432d866f0d16371aa36c3c3078a03bc07882c71b3151ae09a8174a8d30e14470546787761bcc44c5465901e20b2a31c8370eb5518661d8c33095227baa2fc03b25b621ba9d0c6772741517601b822ea8b7027410381a4a8b3171495354578ebe143aa2ac1ef0a95514e942858aa8a31214833544f886e4cbaa26c1910e16151aa25c78928931a743735327a64e0f4aa23c1790de60d3aa22c81f1139510e3f287d6a88316fc1f947cf86fe1f3aa1fc14d005a0afc1935281810e08a4940543da87a4c3459f431f866a050435a831ea87b4c34641861318b550eea1d91e30dae4962a1dc6d30db64792a1ccb7114ea298c2898a6e96e328f45b88c76a86f2d0458e8519144950d60ce819f1e9d041e0c081c48207041c0818200a86718443068b46a8631334284542f825200b2a16c1390389496e92d9222978705040a18bc2a85728042518c6ca7231e04378854f27214efe06a863d277d50a60c28366a84f085499c53c784c218fc9e3542580ea5046a088c5ca847320450084a918d9508632380d709391ade0a486b6a6ef0dbc1249376a83f126c06b864726660a4aa0ec1b32529506e16893f324c550661a883d1103e20baa0bc0872825505610a83a726714f469e883f0a82717f413047f58c6a0dbc124827d0fea1fe43fd8833051207549ab5411990212ac61e53af87424ebaa07c2e3229d1d3e124836f04fa1fd43fc87fb10660a243a783d0a817502c500540d830a4ceaa05cc81095e3172a04c32b13cd4f761a893dd034904ce09281330059501e01e80aea80b133428654038b821abaa00d3dd03454ffe56a855518b94ff601f8078a7f7054c19153f9875a07229fbc3230d860b329fac2ab24f94fce07e82c6a7e3056c28753ef82a2143a9f6c4cd0ece151a9f5c66f263d4fa60c281c88d6f1adc18e530780c201ac0a59306a7cf008409e47c38f8606829f2c1490d6e4bba9f1c75d0ec24f862a493df83e21fb29eec7cd10491f3e0bc86f30f9e06923e8c7c50fa14f6e1548326a7b307c42a453d78f3a225a9eac4cd25694f4e05387b310894f462f393cf8f3a20f29d1c3c327454f3601f92f300594f2e2058496a79312f427853c78c0e1fb29e2c5d908414f0e0a78174a7830a9431553bf881e12729dec40b08794eee1e881a527731f3441a53b7a70a0fca9dac6730d954ece0c0818314b94ec60c0818300594ebe0c29336a75b060409381c8a7571d7c3b38746a75302a430e93a78f6622d29d2c6c10ef14e8e3828365274319cc3bc539f8c6e0a2299ac21526694e762f3939b8f3a1f729ccc70906cd4e5e3b3850ca72b05e41b881a4a6d70e2c9b553938bfa097a943c577250d4e461e887210257230c417412182560484016538f84920d429c6c79d11594e2e0f8929ea71305bc3e287b6a70f08d49c2c7e510894e0e1e793818f8e05ba9bfc14d06514df6385854aa6f713342a55379808602c23e7c7210f9e23b29bbc17f0df20d429bacf9304ee45929b9c6970e814dc61628322a6df053c194536da64e0f429b5c78107a14da60c38548a6cf1cec27c536584ee4c249b1c2330c394d86108812f038d4c5e45c87fb103a4c5c144535f83221c2c2a4535d881612629adc40b093a1dbc287535984124d5e3c383d0a64f1ee441a427f87a209fc3fc8832a64b022405b53218dfe15223a6c74d07a1230641b88c08f971e5c41d47c38f961f0a3e3c7c710694c5e0ed8350a6174a14420452f8de214ba983c02d024a05d297cc08b01261fb2979c05500ae0802977c1e311354b9631e849ca59316ec9a852b789be4ad2952c63d0cb14a66205850ea507042433c82cc94971fdc13d472391861c8a376c5bb0dd923de021929891eb170498548f387b64bca478c517254923be2da930691d316f497240e18b6a0382473c2071495238e2399326915f121499246fd8dfa22ba470c3b9262d2366110932087eb0f6c1fa48d18ade4b22465c3dd250522f601b92b6912b16f497c47a584421e92449c03d25dd1f9e01c87e6910b1aec37142b5844e0ad2117c221045d0f4e1dc83d285130efc1444253844a094a128c22504a111361ef844c880b0f74202440987ba102218fc3bd063d091611182448483088c12042438446090a145c3bf051511261ef844886370ef418d434d87760d32143c3bf050d08d61108234846308841184237844208da15dc22705750ade11382b6879f0ee41e743cd87720f321e5c3b907950fc61ed83f0907300e41f744c787c2131a203c3dd080d130e1f084c289970f8426544c587c21312298c56f0a611f5641c87d4906f20e441b48279072209a40bc839102d078e44a81e28f9b22543e6482b912a22123dcc8950f711f1e44a87c6802b20ac00a47e590561f923d9c82b0f65202e415880a8f47224c3d1488f9126223a440c8931101219644988648f63224c3d84871912621c245dc8bd11751fe645e87f88ccf2364333487591b221d2461c8e911cd220e4748882903f23a440f47f791d21fda44cc8f111311e9e47887a6903b23c440e480f91e2203a45bc8b71195223645b888c90ff22dc43f4829916e20a240dc8b71035222e468888a90c3) (q (ReplayFast.packedGroup 6 0x1efc421811b07e6057c2128078aa8f006c01280b2aa8b17cc30c5543803e02caa5bc03d296d550600d953f804a02c272bc3c3078a0b4417682c90cde395aa9ed2f725e21862a9dc7e310864bdaa9cc66f06020b22a9bcee701d233b2a86c0ef2a1954d600d8025016d197619a833d0cba0dfc5d4465d8cfa52ac15483c3078a0f0419a833d175205e427b854d034a1f2440e834f288e1974346553388663912478c2f911e154c67738ea291e308d432f80f30fb61f8c3f088690f7e22dc26392b902361a2c34682050efa23c2a7dc2f929c14b5e32f92d691d33b9c4748ea29b7708ec12787d891d30f141e193f305a200ec4748dbb119d23a61e283c327e60bfca7c92791e6239e432d82d10d1a1c3c4748f2b29bb16442cf862c9e030f0c1e394dc9dcf0f0c1e294fb00763b9c9f982d11e0152b636a868a9dcf53ec7738ca1007632b42e7843507e620f43ce95310bc93b9ea7d8ee71e6f00ec780c7a50fc6210ca564ee7a9f600ec65685cf29560f0c1e283c707820b4417c82f3058e0b2407780250cb6167c337826519f237fc7808e831dce499413583ad1e6e1cfc27b4ee787b632b411187db10d21f6426485f30bea148c79b8d051dcd53ee15483c3078a53ec16893f329c20be468b54fba9563a4c1f08cc9195a173c11183c3078a0f1ca7d82c727e60b2407780251a2e196c2cf803704ca1e946ee87db10d21f6426485f30bea148c7548d051d1953ee66495330f4a08c401b8d17293e0bfca7d553399921f743ce8cad0b9e54c42f284391d3154c6325952f878e0f0407482a6aa5b0f0c1e385fd29b954ae13b926481c317cc07055298a4a112aa93c43507e1549616887a4846708cc30c54d7a9ae22d2a8fc5cd0ca2547aa91c0a90aa64a82a90c3c707820a9aa8fc42f0bc9547666482691bb9546e36d85e69dbb17cc2f88df729a63b72a8cc89f0bc9545e65894d319a954562e685e4a71b16b42e6842f0ca217949c68618a5134a2422454b98e3252e24e6c3311399544e11a9511a70a0fc2a87cbaf066a3022a86c0f307860f14a5582cf0cde3c02a85c0f101e6353ca558d6eaa1301f403f8ddd29a63a32a83c2ef0469541619a833d15e9540e2cb862caa0354042d985b11ab9540675185bf1b0153fe3258628a9fb16342cb8628a9f737741338e5ca9f30f0c1e294f781fa0b3aa7ac64b0bc953ce38b868ca9e317ec96554ef81e2046aa76c59f0d5d53ae39d948ea9d34e6c2f154e7807653969db8234a9c709ac93254e187860f1475794951c15537e1808e5ca9bb021c13254db80fa029aa6cc79d0bc9535e3f29264a9ab4edc93254d387860f1ca68c6070126099243bc8771135533e2328618a7af4f5c2f354cda7361792a65c5f30fb151d634594750f495306a608c4ea9931efc08e54c78bea1122a62ca6b297f52fc5e554c38fb608d2a60cc5d0a2e29a2562c525158952fe1988335181d36ae2d782e51b5551b620484c7273b4a144264dc78b664e743d24dc18a2e27e26dbc5730196078a3cdc8490f3526fe4df8333138136ce07882e128d936ae3308b4e9b4b1e8c3f14d99a4be30cc25189ee9b271db40f984e109ce151a6a3cd471b263c6436a8f0c9b271b6c36b8f309a8f391472686d31cad34162fd92c2995b1db40f98d991a0a364c6db8d471b4a36cc23d847d08c637046568dab011217ec22e84e30a8d36ce6cc8d051a8e369427687651b8e07e43b9813509c636cc2868c4f297b29a428b94bb8dc63172a5cc5b9046e08cc95054b780f2526e00f80b09a8f364c6db84751a8e00ec2df8dc705a24e1c97b4dbb8fca08d26c9cd471b8e0b446c9949b1b4a16fc01d82370fc6210c6dd949b1b4a3664682847908c232b46d594b1808606fc992549b9b3213a468252a98fb61f8c3ef92910f624ba495484489b770fc421a8dbaa8e74edc11b44058b9a10126d0c5352585367602c84209b33351c01b8d991b8e0b446ce94b09b27351c1e183c1293651cc6d08d9304d609a46e08cad296b1cfca59c1c3076152c66a380372962351c2d98dbaa963351c6e38daf85a208d26cec7e30f7e36746d7811aa95f070c1e183c10e7a0ec2a56c43507e52d3e369868a94570f141e383c1169e0cd451554739a8e527ca4c94729b5f05a46d94d9981e603c46d78d9929570f0c1e294a9821219e416754a780820feaa52c23525a61f82a51c22f0f5b1eb405347f18006001412987f1057552863878624a937351c13a82672935527e1e183c72901527658a833115f9526e6e08d9329330f0c1e39392a92f06f41d554958cde0b226e3cdc71a8d524e03e80a8a8df0d1c2f9921c9b8f51bc6cc8dc705aa36723d6c7ad0fbd52460e28199152a2a4c1b98a9ea91f0f0c1e083aca90f1b4c5d15481810e0972a36c11b255a1e926e3d48128da3694a438dc71745523601b811b29174ab411a4dc79b3a07e40f58db302ea1b5c2768dc6a90f07e43b281eb0ee605d427686e6a8db52040af85bf007608d43f187bf290e3414a36811aa91310ac2e6932ea90f51bc6cc85bf007608d43ed88690fc6210ca43544180765102a43cd9d0eca1dcc6d994871b8e1b9c36b8ba2a90f36cca3f8ba309ca0fcc6d78513290b199407b84c6a90705a408d5481878a0f046ce8a3128ff1d943b986eaa8fb1d943b986e6a8f751dc11a546f87860f141e082c9058e) (ReplayFast.packedGroup 6 0xf041868d3b19420acc7038ee7046a1f8c3df8b7b11d323a45b28b67039215a41b98b7296f732c470383c116f634261b88b8296f734341e0811f16f62e0a658c3c315c92dee1988e02856716fc01d83db078632c46a08e8301e208d43ed87e30fca1efc08e8b7b032623a41a382b31bfd32c66e686610b7e00ec65680f1196208d43ed880105720c4c7184cb181e219842df803b1a1208d2650cd3b0b7e00ec65b8ca1198632c467c80f1046e1984684c7db0fc61f8440087bf116e0aec3f3837f0d1922ce74c88090cba22cc1858d3b2a621f8445b87e30f7e16fc01d83c3078a0f046f983ab075a064c387811d023e03c40af8e2b1c0628c4366868e916716fc01d83c3078252d4a4f88b305a252cca388d08916716fc01d95310fc6210c97b88b3295e34c4aa884692a6e3482459c03b2a621f8c3df949f07860f04a858e032a92064c45983aaaa93047c0b48e16aa6316fc01d8234aa1703c42df803b195a1f6c3f188010f7e210c08d83f32a660c4c0788cad078a1fa415a950b0a322f643528b6caa170f146f6824915f552d665b8ca1197a03c417082350fc61efc08d816919c128ae3f188431455389e1e183c1296937ce69d8dcd9e6e34d269dd5491a1a0be47154d099a1234ec1708e269a1316fc01d8df325ee21143f28dcd1a1209aca984dcd85c2554c6e64df3aaa237cc170950aaaa709aca8555519a62120469d4df384d612046f94e99901219747058e991a2d553e1898e349d333a6401b82e101e2540411a87e30f7e046c0b48e34aa9b16f4330954b846a0ae4464c8010fb51fa646487db046a15fc2bd82b90fd20902464c819100223229ddc20927753cde2df8f36aa930b8c1708d40aa6f1cec72b531581ee4c52a98c5bf00764992a85c5bf0076386c24094c9a5b64bdaa59c3c30782070c9aac73d075d4c5633284c8969311ac2f8861c84cb32b411183c3078e0992159ccad04460f0c1e383c105660dc45a48265847608e43eb87970bda01ec132531187860f045728ae706e229f2658c26704ea32c4a4c8cf29e030c4c1a14ee784ce527c6e64e578b8236362fd862c9af70dcc5734d6f906e237a404c65d1aba20246a94cff916e22c2405c2bb10161f5a5d6c7850dbe237c41b83d296131e141e94a9183260eaa515c47525ed23c618283ae91d30f0c1e283c116ca2d9c1b88a909013353c6568313194e1db40f988e90afe16dc2dd8d871b1a2c244788a2b175a33fc2728d6f09d603dc6bd8547057234144048d6910e214942644bad81e200e408d8ba9a6220ae2515d52d1a9632b418983c3078a0f040af833d14562ea41248af496130b5c72b8cfe91e354b46a583c3078223c41a38d570e760eb41d88305032633fc078803926a923c61e183c516ca1a945d648e99a9e23a46538cff1cae32b41898b09195a0c4c2728d6f01ee23c272bc3c307820b4416994971aad2c266c68765078a1dcc6ba86e70dae2f62478c4e509d635bc6bd8d750cca11d421982b9161221ba474cd4f01e20b5c4748aaf086635d2464c2410b060ae2459c6ab076119761e183c50cba23c46ae8ca71cae0b444598d8d060619bc1808cff059e543400d802525be23242e08cff007207ac0f981930392047439c87bd10824bdc31685fb08c235a2464ccff1aae527c6a58d870be609bc23b803907860f0497b8845107e1f04974811d0c3a0e2c1bf8be291671974a558d6f0cbe23c46538e5705a2357445994f919fe0f0c1e282cf003603bc01280391e023b9c6c38d050a46132443987c111913b9e32e94ab1ade197c4788ca71cae0b446ae88b329f233fc1e183c5059e006c07780251dce1a3438783c125ae23bca594f019ad23c04420846125753c0601c87bd11913b9e01c88cd0f7e232608e8193016d22cea558d6f0cbe0b441ed859f1e02352c4598d871dce4c5434688c510d2132429192c31ad217d44644ee79166361ca55950b19fe167c6b7865f05a20f6c773868d262b1c3ca6e4ee7918a010c7808d4b0eda07cc46485f51ad202246828547037e02da464ccad04461f642e78d809167167c7808d4b0be62324002950b19fe0bfc6ab871504de22cc421847725ed23262cf8f011a9617cca558d6f0cbe0b44a648cff05fe355c38a826f0d1a22cc464887125d213247739314a993167ca558d6f0cbe0b44a6488cd0d1a1c3ca9854c98cbe5322a98c3c307821c5438994b39aae52cc6bd4e57a9560f0c1e282c727e60b2400d80ef004a19bc72b83c307820eac0e184f6916722cc23b861ca99321c442184c925763b9e291846b258635a272bcd8d1ade357467f80390cb6355c17b8ee71cae53746c34ee78e1e1a3446680b70f7e064c95c4e5780720f0c1e082f70e2a4b5c5be8b89119a0dc4a6448f18cba35742d88d8091d305a46ba465d855219742df85bd0b723324a708eaf1d520b4418083032a5a38d472e8d171bba00dca86826728ba1f8c3df811b02d23a6232ed4ab07860f1477388e92a6200eca9b954919b63284079865d1cae33e232ed53111d23b9ca9b9549194252ac66d80f300760f0c1e283c105f2197c11a88f10fc61f843df88b702360474345868d040a1972aa4d4ab1a6a3bdcaa482f901e600ec11a87e30f7e210c08d811d07e6057c0c98425296d5526a558ef701e600ec1e183c51e62395e33782cf1cae006c01082350fc6)))) (q (q (ReplayFast.packedGroup 6 0x3a9c01a959b1dc256ec790847100fe0f7cac185770aea4f2477d83e925fe13947128d39044e03c40cd81170f761ef43cb884107de55941ff8ec6a79356ecae28ea7006a566c7708f2108e2560c0fd87710a4a4f2478884fd1d8e5594ac7c3ef107621a498a958eab8b560c2bb857909c23bec78884fd1d8e570e02c843b083956ee27580c9291707ec0f6817497ef3cbca458bf71e41569623692f697ef2fdc79a959b1dc201fcac184e909be3a9c77d8f1108da00d42dd92f71076568c26095baab4715e42bb958309fa3b1c6df82232b363b841ef80c90f2e012403b841c97ef3cd42bb85751a7200c4ad195c307d24bfc26d95a51c4a3a9c0788bf72575570e77d84f52b83560c2e18f1109fa529cadfc43b1d8d568eacd84671dc1522ea458031006a34e4adf8ea6a9173cd406487630aee1dc42ba948b2b7e570477d83e925fe389409a8f110dc6361417195a3174557062a684bd09dd56feacd8ee108e2138c77d95bd8a4a56ee2ba8c56a91734e40cd8d850b7a0be4a45811eab734bdc9c288c8ab37566cadbd5b51df5038613880e0ab6b15dc2ba857908b2115c012859f09b12fde5fb8844ab6721143e0811b2b630b846c2558b8aee15e47888b672b1556be2ba85792b5b024c303845eab5719bc16655a984d23612acdc0c92b063c4427e8ec700ee566aad3c2f91b0956962bb857525fe137c71282e51a71568e36b8e4eaacb15dc2bc9564819329a4064956b1dc215e4ad140c98eea1d8c32c80c914d2128453940c98af229b2062c0c501921e5aad1d5a3088229b2ad1c57514e152f63b18771297a3c42095c12b0e3956861a983acab3f522c08a559d8aee15d4ab8559b8aee15d42bc841b083a165c00f845eab33009401080fd261e38942cb931508be1494770559786a60eaaa64c03b2991565624192f6ab271aac3a2534da69a1a32ac8c1390391563e712958d865249e2ac5c4fd1d8d560e2bb958314dd5626abf8ee0ab0f07ec0f684e902e95616065939eaac315dc2ba8c710af2319462792e72ac1560e0fd81ed02ea04d47278577173a07ec3b185770ee21bac63b832f06522f4228ec51d2b0321ec41e557f8aea15e4973956b19e2121479755778aee27e42bb857918ca128c627557589d60fcc2dd8f34a7eb1be4a2293f4aadb15dc2bc8c6518ea12942548c3500e627e2ab3c787079955862208ee0a91333c467295752aee55b467895670b625224453884310de55acab084eb19d555b66728cf119fa1b4cab6557d81fe1362ab6d5670b62522445388432ada0fcaabbd57719e155ee2f0864b0c4d55de65280392ace16c41f9883d0f3a55dca44557985c232eaabbcce52aeb1b6c66055738a2e2e72ab8c3e925fd55be17c8234aadb00ec655556b8aea15e4ab4c5fb08ad559e2bb8579084a10acab18cd2a91316c42bb85792912334c65785cf0bce5596212956380b21072ab0c469090633629c0c1430f0a0cf49c083d2aabf1c2c0c88366aa7b17c42db953caabb0e7c99d555b8f1e1baa374c78b0dd155669e785e4aaaf10dc2d8951a9b83370450055558b5e2d3aaa9c34504c555463df88710236145c263424380a6090aaa5c29904c1528632594a0aa5301fc2389528aa9309dc45e5533903e0d3aa85c7db24c9538ea7192a988e64aa2a71c2770b72499296cc7b125b14aa603f85f1255137fe1398dfea99f167c13154b586a64ccaa57c78f0dc651c63b78658a6ab131c00684089dcf0bd413982369d331b4c28d4e8385ee066495c4e1b8bfa18b2709c5fd0c51381e2d992649bff0bcc0cc92af046d37ce2fd845a9b9b1b4c2f04d418c0e117269dc5ad2a3e34c69cd92649a4311fc32886189a2701fc23980a69a1b17c432894ce9a130d4c1664c1980fe17c460c4cdb8be609c490e4cb18e021d0a650c6510bc93066239844897ef1f0408d4b7b8122024c1b34b6780b2108a464c03b046d22ce07b82db0576232411b47f18fe215fc11887db2516200445947f1856e1fc440387e1045d28ae65b8b6705b6330c4748ce71456139466d4a2b85b6330c16885bf007628aca758cf316f6120498a8bf5a6164bda5bdc2d105b6330ca758cf30b7e00ec29294e32a2d2d9e2df803b195a139466d866501ee32f4189954a96ab232411a48e9860a0f0c1e081c126a922ce15b82b50b0a004412942b39012197474c88b305662d9c47482db05c2344a474c5bf007623a411a87e310860fcc2198e6e91d32d9c2df803b195a08d43f1884307e62d5447483132a652de621984351e192d5601d85bf046a1f8c42183f30f7e1f6c3f28b6716aa10cc6954b5587b603c408e811b033a2d542198f0696ab1aac352880103f21dcc1e383c109ba14345bc8eed0cca0aec15c834706fe0dc46f6826516a92de61e183c10a3214545fa4b678b7e00ec0fc87730782343470382f3046a1f8c3df884307e62d9c35286ab16f22dec0ce837f06e2386c61284dd0a1a385c2898c1896f734340f581f3023a047c0798e1309ba072470b851915a92de67038d0d078607ac0f98b79023a03cc70984dd03922ab25bcc1f907861dcc1e0819d1c3613745f18e130a1a385c1c580f316f62fda5b3c1f907861dcc1e08b67033a386c26e8e130a1a385c0798d0916f22dee28a811a96cf552470148e9878607ac0f983c5078223a2159c5bf00760f0c0f581f3078a) (ReplayFast.packedGroup 6 0x35ca2acc07f2a4513262ba8ee51e4a3bfc756846d02cf149462b416389ca13b404b800703da07d42ba81631ac235fc6b98d6d0b6200d424195950a4a01fc41d8845108221a43d9888d262a354433780fd06060b341a981cb1ab6067c054855f071e2a6a0b1c5c1000e059c27684e502c6025c0f681f50aea072c2648e971d223a847308525033e2a1a264c0330b660fd41f9959507ff10dc78543f5806616cc96d4163806616cc13981631cc239dc7368e690a4a565441d8819252221a4a9493150b02161470484c924f2003418882451b45059e39d8e1a82c717f4064c5c100131cec3164007800e393c753800919e215d423c8c56802716fc464400781923c841ff8f110026001a064ce4f1d4e002467880350192058c23683ef108a1f041ff85770aea149477d83e925fe13947128d3901e2066cad8811c82c73b84adb800919e23b84ad78dfb00fa08947278ea7006a0f6c1ff8007193615b42ac8f2109d634e4788816702c603ccab58f2f090a0fd441d88450f2e1ecc03e803504e22e1c05480a702fe1be446880bd255515660048cf12b5e37ec03e80c91c9e3a9c01a8f3507de21143d985591a722ce479785b704e217cc054855311e52ce679a800919e256bc6fd807d1c9e3a9c01a83ff000e057c2ba85790bf656a422f80a9003200940c9819f027a0c1473e45599e6a00246788e4f1d4e00d40cd95a92925032672795031d4d002678883ff000e0024790801389d60322004ce4f1d4e0ffc003815f0aea15e479a934d1076211443487e50012156400984e500863bec6c284fd007636bc7639599027915660038f35269a210444681930ab2158406483ff0aea13940de8efb1cfa149438c8ee11a0a3cba004cf35269a21143f2883b10d24a441ff800702be15d400984e500863bec0048d8517ee36bc09e81bd167234147708525098a130c0088585089536be7278ea70b7e36ba5fbc3ff09ca3bec07780fd17ed2ce6797854d0ed61d8c2bb8e7d0e8e1c6413a8b388013393c0048ea6a69b393c75395c900120fba79ace4f1d4e11a4ac440139a72004c0034e4f87fe138477d8f1125763b1c27e84e71e4215dc627956108fa33c26dfc0530baa101a5fbce250cca131a477c65f269a4ae21ffc8ef1d4e0ffcabf84611dc123be1ff88ef19e2119c23f8ee12ad63cba477c3ff0aea15e49738ee108c63c8426d8f111df64aec76384fd2ac10ffe003815f297a15dc62740c99a72004e0b48e4e801300ec6c24007ab363b841ff85f100123a9c23580071e42004c77d85250006032479a865f09920044002844b258e0fd2064c0131df6001c790959b1dc214940048ea707fe000c98a8e25019234e418188ef1b09000e23585f110da4a1442b88410896000c1fa48ef819234e40048ea7000e3c840098efb2b363b8429283ff0b6e11ac2f8803b07ea20ec41f929110d24ba42259315010238946fd866f01fa0b341a98e7d0e3209d430e40c980123a9c0098efb2b363b841ff846b007203cc1fa88450f82046c6c282ed1c9d004e1ff959b1dc20024753846b0aee15d41f492ff1c4a004c69c803901e256cc1fa40138aee15d41f492ff1c4a001c79083ff00123a9c2db959b1dc211ac064812509ca136479a8f110cb61c4cae4886f108222dc34682e31b09001e0038efb09be2fdc69c4007ab363b8400380131b7e20ec1ff80091d4e16dc2f883df2b0623bc69c84eb1e6a197c3ec85c92b1523be0038011000636fc42287c1022e064cacd8ee1010237ec03f8cf10192560c2bb85791e2213f401e8ec700b21074039861e800f36fc41d929107fe566c77080091d4e11ac2f8844b000e34e45fb88ef1df52fde0048ea7007236fc42287c10aee15d41f492ff09ba38945fb8f34800f566c77083ff0be20024753846b1b7e20ec948844b0b6e0f7cac184df1df63c4426084bf09fa568c76380070fb21724969c059261d36fe1ff80091d4e16dcacd8ee108d636fa477c3ff00123a9c2db959b1dc211acac184bf11de20ec6dfd50310dd23be1ff80091d4e16dcacd8ee108d617c41ef92910892122c76380591b7e4c3c11185c90fb100260048efb2b063c4427e92bb1d8d00261ff95c51e6a16d41f1959b1dc217c41ef95830aee15d497f84e31c4a34e4113866101e20b9426d8f2108de23bc95d88c5119a3b1c94887d90f7e1004004811aa57715dc2bc95c287ff560c79783ff19e24aec2e092d31d4e4a9c2708efb1e2213f4adf52d3a5a6540eae48f10a5a73c441f592bb1e5e566c77095830aee15d49698d390072540c1f492ff09ba389479080f108d256cc41c55038b823bec27884fd0e723b1c02c9503261d4b4e95d959b1dc207ec3b884eb09ca3c8477d84691b0a149401d958ea5770ffc6788f2f0aea3cd495d8f212b763a9c2dd95a7037e137c2b58efb1e221c3c39f8d850cbe572473e803b2aea0bd49698840ab4f3cd495d8f212b763a9c2dd85770aea34e4ad395c707d24bfc7128f1101e22abcae4d56508523b1aae3d2bb1e4256ec27a55c18b1a540aaddcf2f09b6570477d52bb87fe33c4797959b1dc215e495d8ea70b864a9c21d8ec72793118c2458c46a5771534acd8ee101920fac23492bb026a36145ca8f3505c63894ace84eea5773a9c79a85770aea34e427b803925760fa497f88451c4a1f045fbc0f105ca046a1ffcbf72b8a)) (q (ReplayFast.packedGroup 6 0x13a42968e25107a1e7464d8f1d18a633c4a274c9b908222dc42287e5000e13a429684df0ec61dc43729525193639b46838e329937070439f83b318a62e8c17782e31bae0d4c7024c8d800e13a429684df1d2e35842758eb31d3a197c369947505de38e2296c5b30a5902f60b1816709d2001c64d8147017a14b62d88d60828f00d46b040bd82c6059c64d84e91ac211e40b181671936398442284e91b0a20ec6b08841116e21a400387b309d60f6c26f854d0ada35446c88d73191a35b411380f70cca4c5403f852d002a131c05480a7017a051c10387a71af21f2436981a305be1a2a73ec5fd04c539862748e611c4a119c7484e61993613a400395271ac1326e26f84eb0066001c2d984e9193639847594c9b8066001c2d98c9b1cc34b6c7124c9b800e36142748e971c1a03dc33282e311921f6c40082b91936369a727c5f50fb1389623c92f69bf735846c88d731ada35341ed85b1006a197cad282250bea20ec3ec85cf1a9136166c284eb000e1d8c3b886e31b2235e43698b409b0b13ac27480070b6600cc93287e1116e1f8c421959d1b0a56947688e411a0e3baa6c2c5b31d663a5c71c8d078cbe0bbca56416782c6001c69281671b0a346c2d8803508da10ac1f8883b108e122c6df8d069b5f089c3ec86650cc234a426e8d449b0b001c3b1877109ce351469786e30da6136c54d84fd1a5131ce62c84e71a8a34bc32f86d327ad238e3698d2e82cf349468f81672576346a0b3c0071a5e31642d8803508da10dc1f8883d0f3a555c688416382c6059c69988e31a4931662e78d0691c711c46a280070ec61dc469786e30da6317242cc4312576347a0b3c16310b231cc0b384710ec61dc4a5d416790b2058c4718c7308e2138c00381670da63bc429285750af2311424592bb1d7d059e2ba81671e09314e6298c591e3931ce0038eeb1b0a31cc3698ed69b0b1d8c3b886e29a734aec75b4c7388fa3172633c5cf1b592f562c2858126a9130626084030f2d269e2e78da69143228446348e390b2058c00387630aee1dc42bc86e311c63a447598e9d0da6369c4d3852518e63a5c212843118ce3a2c2cc841a934f369c0fd85770ee215d44d384ef25fe38341938bd519370c4c71c4c738b9e088c36985af07be149474b8c6718e6196c9eb48e38ee2058c3b186e310b2001c64d88e318a71b543698e4891c700d42d89595107a1e7462988e29937001c64d8cf18b9e372a64dc0071e3a00d42d89595107a1e743b887630dc6238c62cc6db1cb5314e2d885830b9e372c27780350aee15d41f492ff2b2a210445b868b1b360b8c6a448e3890600d42d883db0aee15d44718eeb2b2a20ec9488c5309de0fa497f8e2f044e1f6462c8c738af2110c6364c678aee15d4abe4c538aee15d42c2865b2a5255f478248e3806a16c4aca8841116e238c2774bf781fa0b32471c5b10aee15d41f492ff01fe136432d859f0b221a14345870f0e262fdc1718e2911c638625fbc5b11b1635e4471c4372af521660b180071db63ca42d7885911c62fdc750846d25ee20f43ce8f0b0da6513a5fbc0071e521d8c3b884e31dea1b8c78586d3153613f459cd2bb1d852a6e2bb85750af231cc633844118a5238e42c8001000a00d475084e325763bd47858ec30cbe13f4218946c90b3173c6dc45598e7639da1fac5fd0c4d058e04b800703da07d40b18d331a4a071c238807f07ea34fc42c88e31536138468d85b1006a565441d88450f6602a40cf85591a292a6e6998d290a4a15d459d48e380fe11c416888e310d2340c2d9803311921f8c3d8884301524bdc0cf8d1b1a2a13841808d290fe6343a471c2d10fb6340c464c5b3006608da42cc1631a66349404b81ed03ea071c1fa88591a7d216e16a8d1090b3216468a82731a0521662e0873b1a0609a470d8d0a8fe7149498a45598e7621a494884710766156469485252a524c542fa8d0f06a6342a2acc73b0b821dac2bb81f50aea0fa497f84e10cda0da468d8d2f263e08a42fe85b1006a4bdc21b86cd0b52189c41e85c90c9613263ce85e087eb01fc23880070b5a17c41fa8d2909c2346c01a92f71076211441f92910f664ba422587f30ab10fd62f883df000e1494a94885925224a1441d88ab262a22bc6878d1b0b8a0fd468584c90fe709dc68144c98b5a4a8438787191a2a0d4c18083b287eb19bc00385ad0ec61dc413892a10e1e1c6468a83010dd61aba0b1c00709da13940b184c900fa08941fa8f0b1dea3b6c75083e10bea16c401a846d25ee20ec422928b10d21fcc2af8e1f01ee199426380150fb213f402485c9261e3b0a3f9c345243a09a46bf43f5800e13b4272816309920fd474885b1006a120c97b88450fca4afc6b643f58bea0fd474b85252a52216c42c87f3250a4c54706855f068a48741348d6087eb17d423885b1006a4bdc41d92912a5235cc13483f48abf19bc07e8303059913263b581f51bc237a46f58df11bea16c401a846d0a4a10dcad2883b108a20f441f929110d21ecc3ce92e92a524c542af85811ba237f433780fd06060b341b3931f0d9a4cba0b1c4e509da15d40b184c911923a5c7488ea10a4a238c62b48c9800e23246bf8a8787b622bc13b83f491930f6c457883f25d221143d9883b2522121401a80070b5a157c76b84371192517c6b648c984ee35b22afc07f0be254a4225855904ee) (q (ReplayFast.packedGroup 6 0x216601d843729c9201e2c580bd000e15d427288071ae632ac68284ed09d635b46b08d7f0b6211a4437883b10d21fcc42c8d5090b7021c1304859978a162a403c58b0ec61dc440382d110b213ac72582d505ce387c7128e7690b3201c00385b30b1602f42ba885910b6341465089a71d2200ec1f9883d0f3a390463382d10b660b5417385e71c2239a436693ea99430b4427287630ee21bac72182d505ce38549f58e6c934f149442c88070b1615d44d38c3898b315dc2bc9562934f0b442bb8579087a2d9c5e289a70b321d8c3b88dfa978b07ec3b8958c934f269c16a82e71c11269e71982db1c09238e1898bc4900f238c2c5800709da16cc27281fb0ee2269c74b8da7065238e493c8e0d0cca03dc18982b91006201c93d87e1048a000411a48f3aae628e2471c0070b66539a42dd48919992166276858b817a001c6528d0310b234fc471858b0b66238c4798d1b00760fcc41e879d108a1f942e08c5910b6196c6508d0b265e499411a86cd04ce0b4498f8d1491e715d46828d2509ce34cc479921c91c710946fe8d1b112f170c953485b8aea341469283df0b66088462c883b107a1f643ce85f51942342a2c5cd451d8e15d405e8ca510b234fc6828d2507be001c68185b30442316442d8d1b0b86011447188970b161e7445b8d2f0da617843428efb8c961c3c3154ca18b6631642fe94f50c51238e2ba80bd194a216469f8d051a4a17b42fa8d0b010e0984314829f0165216e76385751a0a34941ef85b30442316401d846107e220ec42287d90fca17b42fa8d0b010e098c11a82e305ea3bec6874859817a32942ba85791e22001c42c8d030442216c00385b3194231646a28ec707be225c3ce865111c6178242dc00710b2216a90ec4e12b7a34a279ac5750af2022422f4ca18be217cc69295af1a1521666fe8d1b10b234ba42dc0071a0615dc2ba8ca11a520fa497f84dd09c2343c68d85b31a66120443788450fca00ec42d82349e5f16cca2f4ca18c16340c05e8ca5000e1dd43b185751942346c2738d331e42349429286590ca231ea790c5750af24b9a650c5750af23284788d2e71a493bee1a98d14994316cc62c803b08d60fc441e879d19413b1e2bb85750cbe198469495711a1d380644f85e0996b32d4ad78cd89bb717c43ec4dd1844a16b4a654daf85960da267fc5251c81323619b816d0f8e0f3a639cee50a4a3bfa5c3c139016923ce69984631a49202e07b866510151e66152862681c316c44378841107a22dc3ce929c817b02f4ab580e11a5e03846e880bd000e1dac3b187710f32351437186d311e634cc3a084870e26318a479d5af1a1617cc1128c590b5a0f9c47984db10b234a41f08c7291e715dc2ba8d1b09ea0f6c45792ff107636bc6874799817a03840038dd10f32137469483e12b5e342c2f982710b5a139c68d8ddb115d1e666e880e11a66121c64640e19ba21e6405e95af000e35347638d7f11e635842718d731af203842768d9081c316b4369865f01c233fc77d48f39af238046c88035090e17cc138807d0b5a10dc47983f1170e20ec422834510d21ecc2af80a91aa2154c98a84e51ae53b1ead78d4d0be609c42d684e91ac200d42428d79086e3b1a77dc7130d093b8621b944f279e0fc2763c3f11bb7376c41f4e0187b6038497888ae9ba31e646c54d858cbe1a2a3ccc0bd000e36143cc8dd11a7e3b1c70095b51dfd3b1e2e78dc49c0315d42bc82210b6656bc7308ec71c0217b422b4ec7ab5e398401985b32a153a9e012813c9c030f8494587d9243a199432f83451c52157c79d4dfdaaca10ac68f4ddba5d234826e8c0bd1b0a1e6400385f32b5e39842d98d21006616cc7634799817a56bc6c28d0b2b5e00cc7308dfd000e1e646ed8e011bea37442d987750ec619643288ea70afa3b1e45a87e52a553a9e2ba855318f5380600385b32b5e15d42bc84570ad617b4274870f1bc237c421b88f29bb7121c2428df509d237826e8c0330b6615d42bc8ea68f3300cc2d995af0aea15e40c98ec7032600ccad780970ed607b40fa81cb06ce376c77087e326121e6416d8e010abe3742770c7b12b5e15d42bc845900f602a427484851bc13b1e0e08df5090e3a9e75387e30fbe1ec497480a900f6117c2f68d209d4f00cc2d9952a9cc309dc1348dfc9c4b19bc6fdc6eb263d3616ab580bc9a0f129c599452d84e60bd4464416781fa04f20b1c48b1b7d051e9e783f2817b058c0b38007017a14b468381471b0a11cc6fd84e91c4a3584328953c9c4b341c2f88147000e16b426f82212a560f7c3ed87e31086569474b8eb3134e197c3ec4dfb82c613ac0b34d85828e341c6b684eb09be3b4400385ad1dd6197c0038e410daa0bbca3c4d079a0e00cc6c54d07800e341c42287e51c0e362a683c00709d23ab42d88e24993716c4a93452d817a058c0b38c9b028e13ac27480071d5a14b46c58e25108a1f94a928e55000e1d8c3b88f3b0dca1b54678c2ef1745326e13b8d6d08e602f4646c0070eea1d8c328865918b5051e2748146817b059c0b184e9017a32340a3c033028d323664d8c8d000e13a429684df1ae633c40e0873f09d635546c88dfb18a610d432f935105a20b641d983531aa133c66468c9b09be35cc00384e90a5a356c2758e251b22210432f88b719e21a2c1c7868499e31b4c6bc4c9b89d609cc1348c8d000e) (ReplayFast.packedGroup 6 0x28ea5eecbdd06760cbc5244bdd97ba0cb453c4c2394b60cec6114d09860234229c1c20d270554fe042953eab4b010403c556f83220da2877d56f21de438c23490faa8cb1e141069464ab470d54166559b8efa1a0436f549b802e526aaccc517166d54fe0d580ae909f010ca9f47eb8fd6213c3cf55958e262cc2aabc0192aad519618f9465079d563e1998a1aab1b1d843b786a30dc9562e1ac8262ab132bc43068aeaab0703f4165557f838602d2abed295027955ee2b480b4aaeb1b5492b553f837a54fc09e410382061362ab9c135061d1b8635a86e0aadf55bc86f846f21b555be235848121d52c5e0c2836496172c5c1c2836d16152c5e5808379162d559604380b2aac32cc45828373161d555e00f8078aaa70404165554d807a02caaa4c059083d54f6aac83f08ddb0f6c376480b87c2202a770c5b11dc122ce33288b2aa5717fc22e54ad8b5e52b2515c65d14552f160198bc48bbb00ec2ee48598b6221629c0c51327014b5e17b92d6aa4f0b8caa64d218b5a34826d9c0371b6554960749406aa4700cca954a9b806e2a6a25fc5c1097d547e01a95a48dd30f0c374550b84425522a81c5cf2aad3a0e0188e82a9eb16b4a8f4b498b6e2d22686c5ad1a1936de1df8db6a8df09bca3754898b7e5222128c27104a153960ab8328a6b30e1c9ac544786fe511aa65c3a3284d4dae104936a915f0f6c45748bd844222f2a5ec0cd25c92ede2ba8bb6a91300ec1f850d9885e10d486c5483845608a4a3dc3ad28eb0ed4a36c18506d151860229324a53b16fc94e425180fa17cc12854538a6a11729f8c6c927e13c0616a8f00a7d715949f5544f8d6a0c729f5c4cd27ad4f269e49460a7af061c2a3441d80ba10729e7c1ef03ce071a9e4d3c9094e12c463553c993ee12944ff53958bae107a02dc05b0401497e92f89f3094e311a9aad35513fe12ac4f95355896212b462d5351a6a240dc16d9008a6a30bcc16e90ae8fe332b47268df71c42099c1a383130fe128ae5158cc8a69b4e8416652ff8d9a5302970c88b10d94b6e2b88c7685fb0aac17e52af8c7e16a2955c7690fd94a86048853d08b94a7601d95b8a43b021c1314f118ec21da43a04dff8f121b8a6fec21507b1372e35285889b8b08249ca4db586660cc453a4db188ca122c6244dad89b63c2a477c03705f223ba070c6d505de03826d1c6610571367e17c82e51aa1366e27e80e92aed365e2bb85751a9319b426c4caf81e6523261bc66f0d5d30c601b92af04692f560de933c978b09dc69d4aaf8b8217f425f4a9b85da08d251ec5c1263e1cec2cf8626897736d425d8431153628f46d38c370aee15e405e858b195e138c7908db11b5a13f42458c30947b2a6c25d84311a5e1d8c3b885b11b8a28f42c58d4904422abc6d884e50dc6368c61e4aaf87ba13f41f9883b108e21a45ea87d90cbe19946e58bc51b3528f66e285b1153612ec218857707e6210445b8a3d1b722abc6d884fd18692abe2bb857507d24bfc26e8d96947b12ec2188a9b0aee30d42a68dc5097610c42d883f3108a1f0408683eb153615dc2ba84fd1b620fa497f8d9b09f203c46cf8a3d155e0b846a44a3d947a04443528b8c9b3f03c408b81691b3d2a6e25d83fd153610f26e2c03b1a91365e6cd8dab1b952a6e6cb8dad09761d8c3b88dc5153636e26e2cd971b5a36a425d4a9b89ce1b8c6d184db1bfe2a6a6cbc4bb07ba0ff469795af1b2e08947908caf017a37f4ab58dc50b5a17cc21e84e709b6372c6d880f309fa197ca2984c69bfb3c8465780bd021a36e40f681f51e4232bc0e3819b08fa2b1a61bcc371bf93b1e0cd8aba986f12ec21887630aee1dc427386e31b4630dc26d8dff89fa36c26fec4bb086204342bb81ed03ea36e46ff8dcb1bfa138465781c71b62066c27e8ab89bff10c43b187710cfa1b4c3718c3c9bfb3c846d684e71b7236a62bc93c89b47372c3698db4897712ec6d44ca1a99a08d262cc0371bfd12fe39d8626897735242bb92bb1b4e36d4763858b0b6232842cd857509764bfc6cd82e110b112ee95d8da71d8e162c62c84250b6200e41f9883d10be37f465085970b1a36c407984bf01b603a465784791bfe368c7888dc50ca212ea788c0db0e76189c32584ba897f3b1c2c58db101e634bc95d8da71b6a316421285b100720fcc41e879d107e4ba442287e50f8220ec02c8dfd194216742cd85970b1a12fc6578dff1b463c44ad78dad243a371439d86270c96178436d8d9ea43b09dc6864f11a57e365a25fc58b01e6088494880390b620f6c6978f351b5a11847888d970bea02043ec844b097e55da788c03d03f607d4043802d04c6501c085819306a604741798da29d8f316421292bb1b4e37f46508597021a02f44038caf1a92371479a803b08ee19446d6953d04d609d46cb8da31c9f021c9704e25837a4de26fecca10b3a166c2cb8d2f1b9616bc6fe8da92576016462c8db51b4e10943698e4f021a38946a48d9b00760b8c9a84e4f9b9637f42bb85750b1613d401c92ff26a20b946cd4e2587b602f42c58caf1a9200fc07e8f35044200ec0168dad07e6021c41d8e4f1b2d37f62bb85750cbe19846d892ff1b3537ee01b956e857703cca4142279002089c3ec82bb0bda554a697c5c90b9e1734650d2d31b5117762bd94e50af6160c2ee947a98cf1a741da49a7806e046a30ad2e90c29))))) (q (q (q (ReplayFast.packedGroup 6 0x4976930925d185557961d48139061d166e152859b054201d4aeacc1d181a12ac602558d8a3230122cdc2a50b360ea42fb86290d521da43b095e48feb316c5698b3f14e62d845fd80a3067a09247c442878f0e194a13dcb631682320456a8bfd0f0e194c12487f5050e09ec05094db8b9e371aa12c69f0dcd4cee5178a2514e24ddc5284a8f955a2b445449377151d248eb388922a56f09a4a6d4b5fa68658cc99d416d8f0a4adc19e816c8b3701c42fb82a50c5256342cd942495b35a2c56c966b2c962a2c9ab8c8095b30f2c1e9878715b1166e03a859a94272d7c6278a1181462cda2cdc2a50bee18a42e186a90c161dbc2cd873f14220cf41998a47064a0bfc27c4a11ad16166c354958d054a0b445088029287213bc2668a132baa597c2a88a70abab581c2a89608942746dc861885923b928463c2836b07a220cc45d958d0c62284c014459b8f0a5a2c35487690ec21dbc3a2854d0b360cf4199830f148e0434b258a112baa0f4495b8834abab0e1c1b88a1ca56f1f3452893451421166e3b487610d521d1414b82a52ca60334ac685950b22166c1878029256e50e22cdc59b01da57541844aa5906a1f3441888d72d265a4455280a32d2a2fb41248b5a8b371e14b4583d31062204c3e280ed0b355a5641787f71062235c3c29691070e09f40518c2b178e1b8462d459b852e0a942cd87770eea56cc187830904020434154813f289e05ac5234b5f966e2d7c5f9824904f95a4e3c28aa51b8a2eac5f586e117f52a963c28aa515761b845694a139426194c21c8aba9427579c50956918f0a2bec58e86e1167d2b6656c838716895a3e2ef8652ad1b5a3423a846323d15a368ff846123dd5a2e106820914215a26b44837307162ab2b44cbff06e22b5ab43c10909e92a9e553833114295756aea82cead0b50142b5566b9b6a2f62b1dc18b2cd51c8e1c287232c755a0e2e08c36ac475844b11567b83de07dc04a814a90232044a27481787761ad419782ab0eb6205c4139675a89e07660ec834e8e47155439147cf813a1f3ab0ac053048954ce09c81cc902354cc40855b78f0a59d25aec0c1017e2d72a04d61528713cbe21a8f2e93d7128c63549dfa08245b417090b8938359ec52a49bd937a277c4f5833b1381277e19b8339138d26f65d189df067a26f24eec9dd2b6e27aa4eed40906720ccc4ee5409a8122e8a4f3c2bd2bc20d924f1c03d00f126fe4f389bf067a0cd44f149e793d6271c19889e6ac4b1dbcb1292aead03145c5af567f81fe13bab3ed2830abe13c21cac719072959ee19d8b7ea6e71da43b09372ac0b1da43b79604acf310aca8a4a0994160ccc5045677a01200cc7a756758efa3082aeac7770eea0404aea55b3831a56cab39c2ab178d59c628c898ea0cf00ec01b9066879f1e141e7459b87ca166ab37cab317c60dfc610566d990229cc28b8c74acd713542a556698cde0b2a2cdc3e70b36599e0668498accb5394a1f5663946200a2611cc231709594e2c69652acc3298c19e8c3cacbf581c5345615ac365852b2eca59040a2acab2dc33d067228d2b2cc3391781595e3c287871881595660e8c1309423032b29c58f0c914ee62aa855318ad3c463538f108b4308241c1963b277206822cdc59b0b41594604280830401593e3008260ac9b023c100564b857a5784aae5649802e007c05b55db8d56576ab23d05708c64172b22c01f083d590e300825eac83183c3088b98ac431594b10563f96ce10f2b1ec32d15e958ee1048383079d58e62cc859f0c9105b610283cf106220d43e287cd02d958de19b8ba2a567158c9594a818d56579253eca8114fa0dc45724a8187060db454056358d5e498ab19c18d04c158c6267850c8b431684324562f83de0da2b16c043027958ae2fb8626ac5306141ce82bd06c9068e115832482db068c0b65401a88e0dfc0bc9400ac4f17dc31456258816583a957c643255d0b0e1618364ac47586c2d4562189a64f5a370c5df0dc1587e09a8ba2ac3b2c341988af6ac370fa41f28508a93b5414a4e56198ec21dbc375495b92b2256c2d4495592a625542d446e186661b82b0bcb410a262cdab0ac1590a1d584e154867aac23133c9945451a0fa51447a7560f899e1422b06c1512809121e2438fd0ac17022c13056099872146463e56079856146462e56058a9607bc288560382864e0ab00c81f0fa557feaff833d06722862affca1f06762b9aafec0f3186157ee1c58a88abf3159c9b455f786a6097a9fac56f27e957d65ad84a316b957ce04e8a82abe3009401080d8abdf1d843b786e2abdb2d0419a8afaa7eb0ef49fa55eb80b21262af4c42721c1579e61d8519190157962b48744abc70af4aae55e183de0c9aaefc141289d577608887c28a031acc28047c3840a1f0c0b655db87521d12aecc03b25ed575e94a815c8fa31f440b655d5820a0802391c723105d4a8e35a81412545574e19b833115c549c69388fb91f5611ac7d755d18df2226246ec16f11ba1b7aae7c03b00663f5aae6c15b0651572e0108078ab930e843a342438baa090aaccd5991681571e9258ff508da48b2ad1c1052b455716104838b11c1220e441882ea9b700cc96c94daab870d4c18555bf806e49920d1c1d9034556ee17c929cab730d4c1d855b793c60cbc4ef55b383122972ad8c1c3076956a63c29382ab4f2f745d18b6f066a) (ReplayFast.packedGroup 6 0x5be417f82cf1d0a4ad40cf8ac290db15cc2b7886b10da217c44584b32942155ab7cc56f0ae21314261931501de196c1668e2cadef372475880470b86138c3f785fb1be60f8c0448d05259602dc0938bb70c4a2654b7ad3bf005937ceb7a8df31dd15bd66e48eb108c65be26f9d6fb19f63724758804707c615c404496f52dfa3c9c23d8f39112e37cc205840f016e049cb7b56fd9b9213a475856fb9b923ac423e96f989d23c9ab7acdc91d62011c1f1857101125bd40df81a71e4e11ec79c85c31a0a17ec44b8df3024e138c5db85470c4a1d9c9df85092def267c01656f59b923ac402380b6a64b06f499256f38ae65bd26e4cdc9086a3cca6e4cdc908f25bcc67d4dc99b1e522441e879d1e66372472c95031e355bd6a4496e109695bce23a84611e4e52c477456e38ae65b8a332c66505715bc62f8844aa5f318f497c9412addf366461556edac8653443f656eb878a1afc3bc4d4181263502b74c3a90e915b9e00e802701653f667e88fd908563faaaf9c09f2be55b96362850ea8f316f4a3c46758cea19c43bc56e3a91212ccb70c861107d5b7e33586690ef15b763808368adb7083c724c38907a139167248e4504015b6635d86b90b515b5e2fe921cadab1e440e946918f1e4d2c35c86910dc95b4e35e86e2ada31af4b67c40b25325b360fb849c8a03050c28b8500ad97507c15356c98f121d02b63cd4717455b163c586fd0ef21bfc96156c3997a11e471a56c1a2e6476c17190c0ad7f071c04b82b2ad7b0e74a1456bb8bb21de26a4c4f91a9213c2b5cc20f07a1567e01b959ea6db083c9b680dead6f0e041c78c0aad6b1bcc0ea56b38cde0b3ab58c58d0b2e189ab57c26f21a535ee5728d7b15e12046301845683a70e8c6fe41d183a6074440841d9906220b4409881d03b20c72a24c75d0ece5122b56c5690e915aae3b4875d0cb15a26966928325695066355874883ab0dbc12487870c6a5a2414481d503b65062b44c7fd0ff6207c416835103a24d5a25dc4bb000d047e2df8cae8233047c00281189b4b3694117566fad1259ba367c6cf2372109c8df48ef8b7a23ba96bc5b525ad4b1e2df92c684f71c0413d56318d8258c2aefc3352bbd583e360960eaa4716e4a9156218e065882afcc6ff2bf158463609610ad531b24ae6540d87425032260c3dd098155460799550ad4f1aac18756a5860e1cec185566b8e7e1ce41875599ab3228927f2cfe508ee59aab51d6a308ee11fc7d556a3a37611e47dc56a184ee425ab4fc46523655a769118fe908da4902553c033154d2b669108ad8ad3700f499254638df2518ab35c46508fe3f3a7c6cf8d04ee09c484d4f8d9f1a09ac7b15221ad3659aa5efd0ff17be3fd27f2cfe508ce11e49104fe59fae11847f2569b84f209bc13a8f5aacd759ac7b0826b1f1559ae13b966aad33481c21a91eca72b01649ca47c7a1a63f1c134915882df05bc3e383caad2f175c2489548ad2b1da43b7851103de151aa89c5bf0076544ab49c4611ecd528ea51826704e63e32a39c03b28e5597632f905896a72d4cb2e568bad1659c2b19d633183d5a46135914aad17425c1388f5eace3431c7dc8269229959ae138827921312d4e5a9909f04e23daab2ed1651fda09a487b55d188fe11947ef558f894231b2a63c081298d528e84d826d1ec550467e190cf04d245529eec34711654d269a48df2a76f120c94e538184360e9499c53778b86589a9bac0130b7e00ec9db533b8b664962963c5b70b6243fa92ec5b30b7216fc91651b1874a564a001c003262945a632f868c9b8b4b1c2244c2d8d521a649a04be3932a12ac4d54bdf84d245a25a9c26b26e92c0e871915d04ce47ca554c26724112a9e03e826929452a3e2dc8234951716fc95b4a81a28609ac85d4a138ca230b2370c6e115622c341bd8bde91af0cf453448d1a93a287a0b6c7610ede50940b6449fa4ba30ec62d849f18d51b86370838706e22c0a370ca8306de2aa20b6c07102d9166ea4e958f144d09ee1cf836682db0a9414b82a10b3601d40748a810ed21d840b6965d0d561d0c3a0836b073e15342b1827a82db1da43b0876f2d161aac3a1874106d60e7c2a685632cd6590c0b68835105a20bc46b87cd105620743fb94110dc24cecb388a8f2b9a4e044688a12941347dc90392091f862f148674833a3c609dc86246cf886a10bc8d8453194122a9a13dcc1b17c62acc6068b53162205ec37c80a304924f720b6c76f2cd620cc45d882f0fee20d441587cd105a5a2c168863102da20743fd83b9151e59c46e2878711a24ddc13d865316762c1c367856f2ba105b63b7966b105a207441a882b0f9a5a2c5458a8f02da37140ca937716562cec58384670df214c29bbc0a326ed37166e281a502f62fe2468d69116562cec58386f91b8a11cc46856918c224dde62b8bed26ee2d6ab38cc7b17f62cfc9bb8b60aca73f1c13b90d295b33f248ad826921a92a961b8838716092a2e16886310ede2b64545882d105e20cc3fd87f711762d0462e8c810c2209ea504c33d1411235e540876f2cd620b440e965328211fd612495848dc320c446b87f50f0a2a9437096910c222f1ab35d68b15b21e141e84db59b6a59ac19e8a46aca7146499d564b8f0e0f4ab19cc150a2e2962a2fc5bf28bd58262879438ac0f0ccc19e8a4495030ea43b48761150149865eb833114e5)) (q (ReplayFast.packedGroup 6 0x30a2317c57110f23a64671457d908e38022aec5c30b5615742be87dd0f3a394c6e186d50c5d15f62e185ab0aba00cca838e528abb15cc328847f04ee12cc433885f10ca1f9445688a7261218642be85810d021782070c09901c233bc2e18f2d07db11fc1fb8c2a81c302640228d830b863cb42c784cb0ade03840c986ed189a3c7c38983ed0aba01ec04488871dbe4a44b784c4d8386348c73d871518bd0fb62b9856f0e261574444885f07da12d2376c19308f6119478f8edf1b4206fc0e18ef91a6e39ec38a88ee81c3026402285c31e5a15cc2b780b700f6022476f85f108ca113442a885f0dda12d204cc4cb013203847748ea51abe313466585ab111622fa626cc4d1cbe03a4abf4c4d9abe03a42b9856f016a4bec0df807b0112021c68c8e8f1bbe00dc2fa8895258211325dbc0e90169222e3f1888111152c9e04392fa964b15cc2b88b2716324ef459248bf8066541c71b488b9d36218e2b88e9881c302640708ea48ddb036c05a455b8be64d8a070c09901c23a6a2abc0432649038604c84cb01c23ba42b886d30a3621f443d88611116231c04c8e9f08c63a3c23d8eab08fa332c6af808909963ba42d585730ade155c2ad870f0c56192c25c80db0b8e13e22abc1930aaa02dc347804305f23462070ce9f1dd215cc2b7857101c23aac74d86d30a3621f4430888b09663bec2ab45c78112010c0594119811202ca070c5730ca212cc431888d0a410266265809902320382264c4750b8e13222eec4771e0615cc23b86510965038677485ab01c211d46be803b1e1214b62b886d30a5a0fca2c9c03b1d82101442386ec81c316ac77485c71aee038472341198132132c77485ab0232164c23c85dc8b27046404c84cb1dd216ac65488bf1e4e3a14017803910d64a144248841080a21bc23085950b26163c2b68c8f1a0235946b58059037e0224965802d01f23ac245fc4cb1dd2026408c8ca90b1e16ac6b88da11ad611842eecd770b8f15c4369886f0a5b560428d44c98ae621bc41e885f0966194478a41e19e0612ca08cc09909963ba42e3852d189a11842d5803b1e4e163c5db862b0c96349c26480b5032606fc45f82f9007615cc0eb81df03c20fcc2ee8845107a1f043f2879d10be046454d85e10972037c3699388899316ac01d8f2719ba137c65182f907e61774671883d0da61322693c64b0b5600ec2b980db0972217c41e83f2976f3134230873f176e16ac01d8f271a4e03a466e8cc50a6a0bd46a08cb304ce4dd2693c0e919ad2ede5db957b19ad2ede2d5803b1e4e163c5db8cdd198a14d417a8d411966099ca394bb79b424b0c5db80b4989b5bccb7180db0c9618ac39f8d23016a3132691c56f0ace315a626ccc505ea544a296c5ab1dd200ec793847907e25b8c41d88450c96211c94887e5080a14b46918c4d2606399a626d3030ae615bc2b88e6b1cc614d46148c4508163132691c5730ade5bda45fcd231b42349a08cc2f902311f9e33082e3056d02662658ee90132182c2e34447907621ba04cc5ab1b0600ec7938f1b2de65b8c6c19489107621143f287c12522026469b85ab00763c9c77c84df1e3e3c3ca448841111a21fc2b785710a36155c340951281331d642b9856f03ae07843a888bd0ca622fc3dc80df11ce09a404c82730fce37e42238e7b1c460d4c9998ede9e3711d423c84611e353c9e1f9930b1d093c6e2c78cef1e3e3b7c6d08ef89e075b844374ee99dd210d42198f0e9dd33a9421c8e9a9d9b0be43d24eb1807a4b0c24980890a7a4a5c1004e858cbe15bc2b884c29b1f15bc2b8865f0a424b8426145218ade14826a1c0890059039e0429651257a039c4f14cfb810e00b2290c7130aad147623b8f1489973a1428e84cb1a8615bc2b885211d6200e423c847508ee118467d8f271e723ba42fd8da11e0603cc262928510820fcc2df8d8e9cb30a940594dc990d221e2290cf3307c614742658d4300823724a5385211e06136c793847d08f6118c67d8f391dd202242fd8d05259637ce26a84cd29fe15c463a899f2de93726020851d0b1e170c79c847f08f6119467d8f271dd20224961856525bd148621d8ecd080a4e746f9451d9e66396428e8eb11d0a132c6a185711b9210ec78d8ecd02d21b6c20285212df721fc4264dc98a3a3ac40208e591d0a15cc6e48f390ca216b42598865114e17ac36d8f1aadf3020c04487ec907315cc2b785f1088910162b985710809147672c84cb1a863a1478d8571107205a428e56f780fe111aa50c7e124c93a167428f1a9be715bc2b880f3098937262e183fa98ab4a4444344cb9e6637247588df318aa3ba426588790ae23c6c21c851b0db63962265c5730ade15c49488869088a111c2c280110996138c7814c559b923ac42748c5481ff03fc0164c559b923ac42718c55289a37cc98ac56f18ad3156a508c549d0b10e47994c559e3637cc62a8f331c5b10e46154c559b923ac42718f031e7237cc2b785711c5a21ac261865b18a938b62128df30ae6217c25986511e6531567818f391e4e15bc2b884c5262a5be40778e2d05fe0b3c7428749256a1c6462a54a19e4e37cc6e48eb107c615bc2b885c30bf61fbc21284e31e065bdc67d886d09864c5432d8e2d045616a4b7d944d294204e4b7c56fb8ade15c422b8c4d082a1b1428454a18ade3c0c98a8e2d0ae2130c32d84c501de) (q (ReplayFast.packedGroup 6 0x1d7c62b84af0bf6196463d486d892e12643b7886383ee1442430c9ab122212bc4ca485d892e12643b493d890af150c2a2876927bd21360c8937c90973a3c23a8ed8907311842318e9e8e073b7c2308ea48bbb581424b45938e061c1c2d4455d8c7a1fb2296c5bd0e2e0bd48b44521819a127225cc5730ae2313c6328c35095612b463a94bd13f111362b685d9193a1de2223c76f09221442202cbe3131d078615289fc81c3132c07081e10ca215cc2b884050972111c226847b1b1e3bbc21c86d30966217428d44b98ae23a6c74a84390da614b428d4447880a02642238425294d111e0708651099615cc2ae84471dde3b542748d2d1d0a21ac434885f118a12cc25c92d708fe036c7388ce3038612d602280890161111e26586d3088e0382226cf090872164a202c0e1099610143698439088f19442d7886310fe22942f54405899603840f08e9b080a11ec2234405899603840f08e9b080a338c22384cb01c2078474d80450ca202642b985211112217c259842507f510162028d2d099603840f08e9b09b63c2429088910fca542c6bb444789b63c22202c4cb01c207842718e9a83c316bc21a85dc81c303840f084b510da132c04c840509b620e4226886310f221a4742844719b9113641c8ce3088f10ec953440587c602642658041294e10ec430844719c63af4202884d10964a1442b8e851dde21eca1094171bde113476a85fb1a0a02246f9487b90f6118ca788ed490f715cc2b7887d1889111e2658099294e10ec430804107c615cc2b7886310f221ec42388bf118e10142718cd11a3a36ac707822b021219e45608447099a341462284631d692b069578497093a0224445c0d5005921b607081e1096a026426594a7087621b4445886109b620e645f887910c63af441c8eee917f211c43484051d0a3ae2430cec110c23c22445c56f0a9a11f42798c5710fb15c42668c4e90db0264a53843b099613a4271859308fa4c54339886d1d0a3ae47778861880a5bec431485d90c221f2339c5f90bf6150a2c9cf091de6218c296cdc91d0913262fd85a8896b3c540f080e10132132c2b886d30a3621e442384051d92111621d94a683c3038442e81e1099616bc2228f2700763622222c5af09923bf42d78f2309be34f401c852d1e29078626585af0132078423c847508c2111425a85af0b2614b476a4593807635aa25ac5af0ada0f9c2fd8d05259618a4316863d0f16222c00e802f00863c9c15996c5096a368433a8d7d0b5217642c944b58ac63bca222c56d19ae322c67485fb0c5218b43c5870f0e7e1cac66284b5088a19cc438c6550ef119ce32d86710ce6337465c82df1d0a1a3443888cc896b1e2c645856d0c761de42ec86c5088e1274046856308b9111e2b9857118c911161f38be50b5232cc013822b28a632a465c8cdd0076099c9ee41e18132132c2b98571164a078445f84b50966036c32586292c4e17b42fd8447016a111404d8ab715824f2c56144478ade57e462b44458b5e15cc2b78cd7088a4a4422348bf8b5e3c0a445c0891cb1078626585af0ae618ac32581e090bb03847558c2710ba332c6af84cb1116132c2d788be90bb026461486290c5a2174626863d10ca57e46248496989b15cc2b792cb2bf231a242ec64b0ae602d406d84b910ba4a4414f94171bbe1134b4d8e8e889b15cc2b780810bea1132614c5730ade17b42fc85fb0bfa3a3c6ef8081089a2154424885f080a3a245db8c491d1e57e46144c498ae615bc2b88c71081631a2614c5730c56192c25984b908c6036c74f957f1cbe50a4614840b166631bc1be8bf0985315c45f98b3706fa31e2613c4cb01c23a6c36988678b1230f241cc405109a4a1474240e1886a02642128439294e3a6a04cc4cb0132170c07088391e5a10e478a4839884a16ac2c688391b063c3c2168ec51b3a3c3c2b788671df2136c2668f1f08f6315a433c65f10ce3a1478f887310d213a43e088c51a6e00dc17c80f30d16146408d4839887230a46138eef09b63b547848465107231542904c29887216ac6148c271aee3bbc26d8f0919c611ec290827700662234a504c278872309c6bb4c29887210bc2128d771892309e7428c2910e613a43f28c271a5931262c6858f25863bbc2668d9d1d7930a621c88671e11309e01b8ecc90cf11ec6c746ed838651822aec57308ca20e425983ed90be2152070c4cb0132038443383ed0da6170c613855d0dda30f2613c5730ae2319496d88ef8c7a22c63c786588ddb132c04c80e110ce0fb436985c30ae610ec2ae8c6d0c7a4b9432c81f728ad15763c796d287db038426586d30132157432885730ae20fb46158c5118923184af796d087db132c2d5858f013203841f6855d0dda1b4c328847b08ca219476c80e92afe399c13a871505ea4bec0438de70be6185c45888ad116e1e7434385830bc11bb63698651008a15cc37680e9096611ec2328d7d1ad655fc04492c31ab202c438a85671905219e6bb858f07da1574328804501d2219c23d84651e123b54abf80891b4239c40588eef0e2a064c0df88ef1a59219e2b984b31856217421d8847080a3af2432c08925f51bb643288a70bd518be43f88a48abb170c2d58f150da6218c43f88a50bce173c6e143ed8b8615746c483ed195115762ae85c319ea15bc2b883f70c5e21a47428cdd09b633a423d8c27099a) (ReplayFast.packedGroup 6 0x15b424a84cd1122102c5618c6b08090fa61f483e707ca177224ad2af01c2309c2c985a9089e1fb40fe8c4d0ef1111e0f0844d013215bc26e84e71122102c7748c3883c311342b78447092a102c0f04511813217147744495889a026424a866d112112562b78447134a268c2268511255e12740fb849501322244b7284e10992222c62b4511813215bc2e28b25087a30e224ac56f088e268c4d2844d0132144424a886d092e19b49574495888e15bc22680990cfa1d5c0eb81df0ea2102c61c84950d361a4cb088b9f18fa29c428c833b11b9125622385110ade268c4d292af092914462b7884918ad1256223856f089a102c61c887b0fd9111e2268447099a215a223c44d088e07c424a93ed0a21111e227844d013221ac22387670ed219ac37f849d0816150400e8595132a0fec31687028a830f9c04c85a909921714381860c888f1134223840b093a1334b4a44478ada0264226844710d6113c1f3871b0b5217142a0471b803a16541fd8540888f19b42a381ef03e6111cb6f4541889a02642b684cd0a8e07bc0f984472dbe127420585410b82222c306cee918551506226849d081621ac22783e70b5212e6774898e889b02642b7856d0ae231c44d0899f0e36150463c86970dfe1a9c95793e1089e16a425c849d081a17642268c350ef210d46c98c92897315c44d0899f0132150463c86a70d2e15bc638871b0dfe4abc9f081f10926151c25c84e1087915062b888ed18ea1c3c38d856f18e2026462784af13f20334306885709c21502306c5710e3623b466e8c75189e183462a870f133e26842b78c71013215b4227849119ae222c64f85c52dbe16a266ec57118ea313c25789f9019a1834387856f18e20264b33849d089e1da466b888b1e4613842aa93d71599335e2e0862498ab15c43218c4f095612bc61a89f9081a148259bcee9186923b6387871b0ae2267c4d0856f18e2026431e8c5511da2b34b108187166e165c04c863d18aa18b49524cd18c7a15c40f48213093a27e42068c4f095a30d259bc5930b52113c2a448ed8e3615c459b88ed192332442b88e750aaa313a648c1930e1e0a8c1d848ed8ae202642b78c710e1e18f40c988ed18aa1c6c4cf89a1289a4d7c270844f189e16a4ae0888a8e3715c42b78c710ac6159463c8acd0e362cde1c98b368e3702642b8856f18e2158c2b2871b159a313c63c854d0cfa1d540ee87510e3e23ac3e6945b13f231ae0668c6a91db15c45668c790ade31c42b6869b0cd25b7c5ce885307820e441d78c908e3715c42b78c710aca2b34627856318f202642a6867d0eaa1d4463a860d095e1c6c4fc88ed106e15c4150936b182933162738ee8997311fc23c8eaa994719ac33693d6993b026469e847709ce3462647c1910e160d92645c21907b131ae31e86590fda170439c8d8c98ab170432c4c5187a635bc36e4c4d8ece140c45f4511819a07f40fb856d0ef214441f284150926102c04c8ac30b261704424865918934d5461545118a2214fc24b4ac3932a263c2568910911721f444547038ada21f438187790a76222e74f84771e451c0e6498477193d15063f68541109218f4b15870290fb11d423d8eaa90f311dcb71486b8c86105424e44c987ce1704264485dadbe19b433481f90a19212604c85c10b8a1504381cee308c23aaa2ddc76f10fa22422a0c46508ee3a3a265c7610ebe5b3a070c5990b3a1054613409990922b0c2dd88790132132c2b880e10a820f94205840f081a267c2c984ef09ea22fc2a685630aca043463c8acd0e06113c22885a910ba19ecb6c8c770d022e7409d942e90bb15c44cf93008e0715c44cf81d7109a1fb45f9876f255e584ca0045418b76212421e40e190922b0c43c80990ada15c41f480e1099a267c26a84d3255e125c24e84510a8214d40f481fd279a13e2070c3e910922b0c2dd887901c202642b8840b081a267c26985a9089e1c0c6274849958616ec43c80990ae20f8c424885d0816103c4cf84d509a60fe401692af08a203443f6485d87c615c4266899f09aa134c1fc84db255e217424e8451111521262dd80e1099610942b8843b1d8a3be4742886b10921e7c6de4c45831600b2614c4af18d52b0e2b985bb10f2038404c8ac3188e3a94381847708f23cb4a788cee958715cc4ce899b0ae2319421d804110ff1334b0794310a161d9c36281ef02b216a422a854a8b7715cc2dd887f186516ee43c85bb099a2b0a613d2af092e127422781f72dca16a2592cb251d36109c75e4b25885a10cc7444ac38ae230d443fc09910fd16ee04c85710b7630d443fd4a710fd2b060f781f72556152a2ddc879112216ec3b7887d8ed21244a2a850c8b7721e456081f70fda11440aa8891082e0f94070809909963be474292851082529c07084cb10fe3a944c785bb07e600bc016451d8a3a21f2560c891082a0f9443c80990a1a1d9c36088bf0fda113c2d4801d07f621fc4c748bf83e2124c2a548918a1614240fb876f093921e62b789a30ae631a42b88c71134a21e404c889118925894b66850a91230264a53856f10fe30e2444c40d0c86127243fc0e11e1e10cc75248798ade21e40f0cc3918ae12ac25681e118f51476219851c90fb3aac23f803d199521ee06689fd095a315a43cc56f134615cc634857118e20fa404c8c492c4a125c24e81f7019a023494c89fd08ba)))) (q (q (ReplayFast.packedGroup 6 0x16f4110835304c617b40ef87d92985077e697800683bb076469980bd1c9e33aa0eccf290b7a39dc13982f504ea33ac7929417050236e40038d2f03b2392c36a927f1b8d07662128435112e3a820e8c26b04ce1564792414581e603c40a2417d8cc2197c0a2ce1f2b3a3bd208bc32f05561ad4379877d0d02078440688d311ca0bf417d959b0dba1c742d681451042511c1a7834d03ba05f413588170c9a172c01b92650fc61f743df879d022e14642f241458d021bcc3be82ab065e0784472871d0e3e1ad446986dd0b5a203417e82fb021a07640e888e110260c6caef944f0d6e173c09f81df028a205c318864d0bde085c97682a314e5085e110803714b230744c48c15042e1d7c9949405097a306c33385530fb21eec08b42178c1619620e8c32f055607420f0c80f103a59d20ebc6bd0a11062e35086930b5103861e386450ef1026618281748013078407085730ade31a44ce899b0ae2319422784950822164c2098099099a062c0048a6d2c224ca4039806d0ebe1dbc4fb80690a96132462386591851062e27383f90a8e01a60c78c44801315c42b980e118ca12542b78c69099a113c2098009159626744cd81d70ea2111c0c7819103162fc4016803f00d200f427889f70a9a158c6238c6f042e1f3a223c5710ae6038463284950ade31a426692b5179e111c0f0899d1336113c20885930a9612e46234511807a350a25cc0e11c6e11dc23c8e5329e232fa24ac57301c230cc77481e1294d113e0f0857301c2113c61994a71dd1113e070857303c226744cd857118ca15bc634843d07f221fa223c335066231b460983e98d7a1e44375421788fe11dc665400981c215cc2b78c690aca00240f0857301c226744cd857118ca15bc6348217254e01149f5887f0822164a10bc099001213b42b980e1188e15bc634818703c226744cd857118ca071c9e782131b32305c2c993ea8013026407085730ade31a4651818703c226744cd857118ca0fa4623888b042e165c00481cb24ee084c60b8d9887d3026407085730ade31a4651818707d110163dc80de87d307842b980e1133a266c2b78c690132311c4458839042e165c965884a842f164c264854883c3085c0f08425013217042e2858f01c215cc96583e9188e02642e085c519710fa667a8cef1952332c3288878842f03842b98849188d078604c85c50b1a03842b98c332a922c92070c0e10a2202642e085c50b2a163c0f0875f092a586c26584050eba085c2288c2b111614d428692b52652056435093eb0d5a13ac223421781c214440f084950996212461540e183c21d7c24a961b080a038426582170ec21d7404c84cd280a0fa40f7844f0a8e16a427384b88a3b2b4c25889ca892b15c428e899f1342101410b81e10a7a4f8c22785a918aa31d43c581e10ae2313c29e851d042e267c4d0840527c6113c2d48c5518ea1e3c3ae80990d5e1254668818727ae04e427081c92a6e222a24ac51d042e02640f08571189e14f44cf89a1080a4f8c22785a918aa31d424a944d09c218b4445453d8a3a15c44cf89a1080a085c0f087610eba026427384dd07d2113c2d48b37081a10f228ec40503c202643aa81dd0ae217142e08511186a313c445887d0e6231e435086ad09d6159463b8b9d193a2b341c89331022223ac53787cd00e6516c4fc449583c21e4cb378571159a324463c44058ade078420284950a3a30e428889a3134a15c463887610ebe026429e8a7102a24fbc9948415082e1394268962302ea07a403587ed08a600b229ec56f0ae231c43af83352b9a2f4a28ec56f0ae2132c638449583c215bc2b88c71092a132c61c4495880a07842b7853d0a3a31fc3c6878b1836125463d451d8a7a10142a088df106e234c40781e10eba15bc0eb81df0b4a306c28e83ce8b4b07842b7879318f6183c59d453d880a150446d88bb03c2026433e87590eaa15bc0eb81df0ea214f4b478c7a8a7b1e2c3c98c7f0a7a306a2a0c0990cfa1d5c3a886df08721b7229ec75d11a6235446f880f118620dc38e851da8d20dac1c58373173e2b445fc92692c520aa4a278bd2892b026433e875703ae1d443288c50880b078420287610ade31f43c796d118f630e42558c56880b15bc2b88c70842f10142b781e10ebe1d8404c866d0ae231c410b840b187216442cf8c57095a27f406687ed08ba00641fd8ee8880b026433681e10eba1014a26854727ae07bc04c86970d3619bc3af85712c6231e46278acd173a2fcc2aa8e1d05560c9c5e8440583c21d743b080990cda0fa422885a70b4a167c2a6873109d6139c2b2869b0d2610149ea96112c62132c0ac8447158e29a45ca965f022234b2223c0990e6212542238ee9187d125664e851d089b2aec53181111719111e04c867d0ea2182c66b87931dd228c46028abb0e462e32202c75503ba075c2b88c79189e2b345ce8c7707224cc447587cd142206921f4c497117e1fb210bc8630939078604c844d03c2085c336866907d221b4205840515821432202c0990ade331461c43e98132085c336844d0ada21742488890842f113404c83e90b8a144410b8849277a30aa10bc09907d2170495285110b2a163c2c6844703c211342b685350a7a14ec44885bb117e102c2a08c2b18761dcc28384eb0aca1ab42578201193a2aec5c689ef042e044453143e9889a111c1f481e10132) (q (ReplayFast.packedGroup 6 0x117229eca5717620cb45c044bf9456329a25cd5d7040112562d185950c59113e2278fab08c23eba227c47908ce46ca223cf7104ce3e620cac4770329100e13c8f5e87ff0ffc598837316090ffe1c4836f17dd07460e888d0869f16fc2d991b8869b11fc23b8fd08683119c925431baba23fb4233924485fb50cc5a28613190d0bee8fb848b23f90afe2c6842085732c3c597833d14450ac6114829284671afc193422f857e0c8a113d3b1038903d67c6915d21c609a47eb400f806608bc3ed928b04a20a0c2f985b90fbe4ba440088190fca088c95b9545040e1dfc07a8245001e013c11387d681eb160c2e982b9113603d40f141978f021df41a040059aba0f140028233032e0bf4a84803305f6345c1588e0b29c20be41a68ae2856332b41e282e106360ac457142fb9aba0bf401995090466065c0028cad07860f149f98e0b06360ac417d8ae28563088c15882ab047224fc6d2431b878a0f1c56d82ab15b90bf61198197000a0f0c1e08cc90cba0acca4f8e0b1bba0d1ca4b8e5c846700141e283c704663324a4f82fd1bba09245a8419785a200146ae8c93195a0edc1e283c707820d3c70583ff15ba2bd40cb8cc90566527c0868ddd068e0d241418e5d060a06f47578a7f0b7a1984104823103421f6c3e488010f4e03d415c419785a23574019822f0fb620640cb800d07fe0c6c65641978fb620046ae80332a120f041e283ff15ea250c1e38add069e382c1688005195a088c64983b705721e5c6d1857f0b061bdc33180c7009e3abc71a8ea3080637741a381971cba0c1468b44039aba00cc1e1933329323a349548ea8832f1f743ce87e110360d2414281971e02178c0b2878725dd065e3c295050eb6567c0cb87d487ff0d3c705954f19590d3e16880051aba32b411183c3078a0f1c1e094a90cba3a4c01983e1069e345c17f94f9060638d472e865b0b3e3abc12f85bd045e37743ed87e1116e0ffc2018dbb15c1100e1b983330d0d0ffe16883c507822bd41b8837314fe1a1c096950514350d3e1e283c329523a4c6ae865d05a20f0407995011c6a0d3ca4e959f11b20664a6f8eae869f0f14168834d07822bd400287650ee61b94180869f1cba0dcc57f434d878a0f0ca548e9307c23574656865d006654240798223078e0f0411787db0fc61e5c3df823915c238d419889a6800b3574656822307860f141e38005069a345c15980372a1208cc56f894704720d3c168822f0fb61e5c07880f31c1652a4749434f869a0acc1198d171aba0f0c57282e129f50d360028d5d07860f1417e834d27e62b9417d8e0a869b00141e182fd07822c040fc81eb1c6a0cc4a358a1c85fb32b4119865d2a9e382a002c3c3078a2bcc119865d0566001470542339aba025c13b951d29323aa2002c005078a0f0c57982331cba357465682fd05a20c1415a8eaf1006549c93d8001063709142e78ea285fb0f141e18d5d16ca0bee16a8e34800b0f141e18af30466397417d8e0b000a38d217dc0ef07860f14a5482c705fe3a4c0798d16800b357400283c3078a03c416a8d1716ca0c1475785bd16aa1f9a119cd5d04ea099c75494991bb9089e33192ee83bf16e4119952283bb2be45878333165d07662e785e483a30f242cd419588f211d47f9417d841a083c4e241458be61872026c04d1afd02de112807d0f2d01360a28ea1167201347908edb016e15e42458b32828b16fc01d804d016e15d42bc800724ca1f8c42183ff07e24b9c2308eda809b33ac0e88ea125763b0c0268edb2ad63c94a9187dd0f3a53d400340518ca2001a026c04d0b66001a026cceb00fe074475092bb1d8600cc05b822124ca02f40ec8f2902fa02dc01992650fc222dc3f187bf0fb621a4945807f07ba088464c856d0af2051417c87a318b2523408e868d28f2014c028804d1cee08140ca87d303c6207c40a831f2a4e387ca23959d26463bd46fa84c706a6100c5f841d98fc64aec76183dd03be05143d18053097507466758033016e16fc93287e31086547c76d88af2ad63c9205bc1d11d864b4c2cb80b71db63cd4ad78ceb04d237d205bc1d903a23b0c00392d30b9216647858227016e3a842df803b08c2077464d8ee105a220f4366879d0bca19447928807263e0bcc73b41d1844e02dc750803b03b2001c25d805305fa37d413581d11e4a395c17d42fd8976014c0038227016e3a8401d95af05f73b6c230848b19364bf44654227816e3a840f0c435000d02de05b8f0b085a2ce205bc0b71e4a09dc1358ceb164e37d20efc4ed1a6502de0ec84e11dea0f8411080b719d600cc13482731bea39dcad785fd097e3b6c3258007097602f403f85b31a5e17940a2889f03be1e5a05bc1d909c23bd427680451e1602dc39d95c125a6366c76140b783da07d473b81c904ce02dc0438df483b33ca40ec8df504d609a47928ceb03c20bbc725421788c23714a4441e18aea341476d81dd1d42225c79487630ee215e4074843b1d86001c78586e309161b4ca158c4a83bb15dc2bc84612a26109421395631d85076679485bd2b5e3b6c0ee803705f20764675807f03c23a849c3951e83c30be401b81450b7a0884a6195af1db60f7c3cb8db903bf014c59c41d99e52077417c814503b256bc76d83df02fa16f404381e11c3e085c0ef8226842f0be401b85bd2985078604382f9006e56bc76d83df02fa) (ReplayFast.packedGroup 6 0x3bb411e8f0704a239bc0ce80f305a200dc08e87bd0fc2012ca2e4251801e385ca55823d06020bfc279423d801e385ca558eed05a207e40fe81eb03e608f478c865f04a239bc17f8d751a5639142de8037046a1f8445b94ad1e19094611e8f19001e385ca558eed05a2000c00282511e261c542748d2b1aea08fe32f823e84a308f41428251000600142e1800f1c2e0f0c1e2862d0c56167c16782ad854a551a142c23d1e32003c70b94ab1dda000c0028ce109d234ac0188e830f7a1f843068d7484a33c640078e1729563bb4001800509d234ac32f870f05a235d411fc5bd006e5292007c00f1ae908f600184e70009003e0078e6f05a2000c00283c3078e012c11e8ded2932534412f949f1e263b4c2f68ce10b7211cc019936529721c5478384e71e3108f60078e6f009632b40fc83c303fa07ac0f983c5068e2bcc1898e44809709d413382511e25003e0fc81fd03d607cc6ba800f060a391411e8f13009609dc1358ce1293e37b211ecd7503d607cc0fc81fd001e3914182804b047352646f6826919c206f45db404b8ee61d9437383c5078204d40e8400f801e33846ba82391e2652646f68269009508e66ba800f19c209dc025400f801e012e15481f903fa07ac0f983c5078239140ba830b0d4a0742007d49f1bda35d41548003000a32b40fc81fd03d607cc1e2826b1e26389c783830b09c254dc6c98eed1da63914292846311c5000e1f58239001e000c67082b3060a0592001c0031e26003c11c873b00960b44a47404b9aea000c11e8f12801f08e46ba800f1c2e00ec2df80031e2639bc025823f04a209cc1a388b309ba3bb2025cd75001e385c73780031e2608e401d85bf07d60f1c67082b3282e37b41a38267009508fe7838d75001e385c16d8273276d08e66ba8f19047e08e2128d4991bd908fe0018f131e32003c70b82e3047b52646f680a984d202a211ccd75001e385c171803b0b7e000c78983eb19c20acc11c8e6f1c4e155c7838ed32a6211a4a9d423980063c4c1e394171bda003c70b866105c600ec2df8267112a0d1c3ed87e111664a2c45b8eed26463b4c2fd8da129e63c1a0cbc34715c905961e183c1292d013e39f948e801f0f0c1e2800f1e32013c16882f927e634aa027d4ab001e0fac1e183c5009e4fcc27a404f87d6197402782ff1cde09cc054c4792539013ea55800f07d613d2007c3eb0cba16fc1e183c50cfa157c3378d2b059254341808c591cdd000e1f583c3078a130478c80031c2e19743378d75090a0b2413b82d12539000e6ba800f012e000c6f685b707d600ec13582b3009e08dc3f088290152064c0de81bf1cde3c1c1a383948153000c6f6826b0b6e00ec02782370fbe4ba4007809707d60acc2608f19015211dc0a240a984d61c3c0548e6f068e012a054c3c3078223c2027c00f012e0fac15980031bda09ac01d84c11e3216dc1e183c105a20b6c73781bd29660ebc783870f24ca12042ad400f800637b42f985b707b632b46708485006a09c403e8d75001e064ca4987ab0f624a2c3f18cdb04a2065c11b400f800637b46708d75009e39bc03e8271006a12142f985b707b6325c65681f903fa0edc0f581f302ca4a2c66d825106920d2c142819726124d943f187b101523914189800e832f088c15782ad0fb208f43cb416587860f043ed88ab046e0514168870f075d013ea3782db25161f6c98440158e1e0eb2001c003006a527c6704003800639bc1e383c329a23b4c23584c11e3216dc00a949f19c235d403f82790be20b6c98493650fc61ec4054837f009713944598eec802b000c73783c7078653447698d2b05ba527c23585b719c209e403f819901521ec43f182371ae9000e1e383c329a23b4c23584c11e3216dc1ed8cad04460f14a4f8ce1006a01fc0018d2b01e20054263873d1e0e066c5468aa32a3e08e43e54015878e0f0ca688ed3195a527c67080031a56005464b81f903fa0edc0f581f303263914189852b009609dc6ba404b85ae0c4c078807f006a11ac2f885b707b6088c05487ab0f5e1ecc40092910fb21e5c3de881b116a0ad42258c190dea198c027804b022a2d240bf863702ca065c9774015878e0f0ca6880031a5603c4a4f8ce1195a005411f823d0a5500561e383c329a23b4c03f803508d616dc1ed8cad0446005442292f68a570f141e38b50898f0f0c1e083b080073b4c2608f1911d23c1c2728eed0a4a000a260c5b707b60f0c1e283c70d5a37b4a688ed30be211aca4f8ce1006a22bc03f883b108a210494887c1116e112c60c866b1a56130416882e505ee385c73782c90b3e57da260c8690be232b41118c97076e1b7c70b94ab1dda197c07984c722d214ac26087d90d16046c35985010e22174443b46df9002088c33080f10fb21e5c11f8da28cd71f946ba83c3078a4c2416882e30cd51ab623b8d7507860f14135929d05a21a1e17c82e31a5619ae9f98e168ccf0aac8b646658aee4e92326d3a1059d191605193ba8c6313e4a2984f48c1b16f477340ff807e03fa2f7c5f108ca18722eeca7314d2128453645d383de0d92161c7050585172e380931a822f0de408b45c78f2237f22b3c1872bf2159c0e485c7039516ee12e808b2c99169635f86ea8b37166cb1b8a6a8b370ce419e8a368ae711f423d8fd681ef03dc332455988ce11e486d454b88f211fc91645418bf6))) (q (ReplayFast.packedGroup 6 0xdf44b449d193a20de41c7894493a325741ba898493970dbc48049aba01e0b5c85a495f8d565ba2158c95f053226ac14b82b0935b5b741d549a78f025b6a4d2c97f0322268a158c91112be0ac4254899a918304e40e34287850e2304ab349a189b213ca4cfc22b045251b21b9c37312890dc64cf892906e225124cfc36f070e24ba4cec949131a0df44bd499183ee0a4a158c0d70c8e0ac24c4c269228125ae1528628928f484486882e32301250e37f8744927f08ac09c830684a7154c1294913845616542d1822906120a8c85c91410d5609ac31391ac8dcb08ac81582e31ffd06460c886e491e308ac114839f2685208e1248635262e194a3e7c7670ebe0e5c3e783648ff30e9c98d435182fe1be41a8827d0ff2208a476c4ed09c64942475c36506c2181442d48e9a2ee45ec369917291c730fc55d85531871237e2e785b30bcd23760f481f127f121ee2b58d488dcb08ac114870b06d1129602781f701a2035407f817487cb132c95243e3a18247641359146809f0f8c02784a507ca26b2252c04f122621ec1f1404f854a244c1f1804f094e26721f3c78f0dc90f961f283e7094a599c4ce48db8f12509246cc7690e89235635f832891a70e646fe48d187360a9a467d2751f6922fe3b387448c8b05ec2a883870c8922ee1b883d091673ef42348fbe91370834b25488b8732205243ec6810e3d21ee25889ac83a71e4c0e94879873a4fa243bc33d2b5121b621c921890d71a742c44863826a0c1a42ec6a50611215e097884b84220714424c1ef02e90f8e1f189908e3f43248a782691f75094e37887810e3d01fe03f82690bea094a41cc277219d20de07493788fe700ec2df87f2905309dc7d947f388d22fd43f94821860a0ed240bc6bf064920560c283609023109c21a9232901f10bc912480d8b7e5322157c2af2436119c7e848078e7218b2401d69d1006486c2388fd0900711a42418fde8ba70af419283230ece174a3f3c4612a251f5e0de80ae8fab1afcaad47d38baa58521f1c3e307ca10f2027c3e507ce1eca025c04f00951f3e0f283d88f9743f485882d921851f260f781e703911f063a5920f22ae09ac868474b8f821d2c87d47c184ce09d48b347b38c7a125a3d8d5ab2506041494f47af842a0e8c0e447abab860c3a3d3c5c10c511e8e3d182f500951e8e3d1901105be3ff23d1c2dd05ee42da39ac7350e561de23becb8d0a3228e23acc3290eaf17643648d9c8eab1cb4ae047519e56121467647238bb21af46ce44c38b0a130a38dc63d27291c462fb85f90ef11a1e2df86868e070bbc173920a8c6317ec31885c109921a5c31646f78e4a1cac27c46378b1e53b22e8c5d10c6e0cc41968b848deb0bb4132425182aa094236fc08b011a1822142c0d105091ab692e92c721c616b4870468780765352335d0f50daa43e2331d57524a916963c885a48c6f28ec1958a5a8c2f134427a460d82aa1432303c78d196117465b78a49066e2ed22adc86f0b9e55622abc5d90d7a108a2a5c479006a0fc229ac22900b20f9401e8cfa8a5b06f4b1644c78a96131c7fa44c188ee1302295c03527a5131e2a584771fa91306232921e88e715ac29a84f488a758ec2b540a780fe029a225c4a318250edeafa89da875f11e47af43958b62173ca9e434ba18a1b4c86442af88c20aba1a4d0f9219e0c1480442af88f23f7a142c4530fd909962df94e684a31af4286423d8e120da211cc5cf2a3508c6af989d0828b024c3038260814b14ec408404f85c60bd417c902c8097012c17082f32309012e83182db207d00563c88c8a801f097406896ec80070294783804f1e2635d40018e6f002a3384a4f8ded04d616e400783c3078211ec02581bd1a5600dc1d6870f29ae0512052c01519c2000c73781c3009500561e083c7046237b403e8d750066013c789827704a208e43f187b1014a036c1e1800f000639bc11e85b90fbe4ba4153864b002a185a11ccd75009e548c7894231809e3c4c6ba8277006616e411e8251000639bc00783c3078e0f04a688ed3075a01fc239870f2751013e6ba80031cde003ca7580031cde003c118804f1e0d08c678c8231001e2bb42a68f19046216f40018e6f04a208e469584f3186252ac0788e1684a3000c737800f07860f04548423d87860f1c2f985f11bda53447694231801e0f0c1e286868097003c1e083c300060eac7374003800600140f581f306d608c4695804b047e08f40ce84e71e0d08fe27381c8847b08f400783c307822a4c54a836f262108f61188d2b05e635d2025c2311a56003c1e183c5078e3c6417b8d75006e16f411f82350fb61f843f288b7047a3c4c38a92d716fa25ac5b98b4d1dda52ac70b80f10cc20d1c025423d846234ac78c82f71aea00dc2de823f047a08d43f187bf001e000c00283c3078254b46f6826704a21c5c78384db1dda4ae41c5837f16e909460078af0847f35d41188d2b1e320bdc1b58003000a1db43b2870f0e8a08fc26d8eec847b08c4695836b001e0f0c0f581f30782524467042318006001427483c3001e0f149f98e1704623c6416f836b0eda1d940f581f307823c1c3a2871716fa2e241a383711bda2a7ca4f81ca8463000c2768004809709946f6400f85a2003c70b94ab1dda08f478382511cde0a1469583031aea3c6429685bd119e1f940258230850b35d40078e172956) (q (ReplayFast.packedGroup 6 0x243c48a89a7122e1e0c15886350d5e00541b58281004e08a400e832f0d6a4fd448382a712020e641cd80af10fa2462474c9a7122e064448386af045623a447e8acb06762414966890d0a2e5b02474c6af04564cfc482832f055623a2565c2ab056208ac11488fd065a44e41248900934f1abc2c448618a2e580a424c21126c204bc424452f8aa614ba357c8610d5e0b444cd878f254a005439d955b0ece0a8c298412b802a0dac2d385950b4616744888955054626cc4c385310f02269c377812a8d5f0b444cd80150b4e165498f86af0e664a944304ac388ba1fb2560c22b202240fc16a9050933724444ca84a313352a8e266850a92a325140c88950936f0a8c1d54999856208a44cc8981136e184c04f82491f312a7e0f981eb2d7d016e02e805a95231e348d84a8d92da071a53fca5d038d29c686b82e52155220e06a802c8a5f05ec29788832b8929be28493f10d820b2a3f5c5cd0872178445388810a3517ae04480450166170c2fd896a8bd31fac3e9457b8bd615ec2f44a6b8bae5aea26bd293048503fe26b866f0215013e02780fe8317013c0c54511809e14422c9c04f0b2521fe027887e80d3013c0344227809e089a52ec04f27611a46027869094b7013cb6c4a11809e4dfa4e8c04f1859272e027967a9373013cad949a9809e4eca4d1c04f2c4926760279664931b013c9574983809e50fa090c04f024104ce027813292f3013c9404973809e4cb24b6c04f279925a6027930692c3013c9a5494d809e4d0247ac04f11e924fe02792d0829b013c0a6414b809e052a0acc04f02b124ee0278a5c805b013c01645a9809e16a2479c8f317450dce115837312dd24d61d2895c925710d42a5492784d609dc7ba4913802a25b44ba839b122524867ac82712111244e30789789217442c1348f8282df08340b748c384525a2a431c0351ed9217635e955a8f470dac3d148158b66541a405d25f2ddd14c6a418014879316cc54d422f82a608ba142c63f0509034e02782810562034a1b6c3c90a6100ae1989464802b0ac44058953049200541b68229054a24444ca96e7013e3e2a00ac9530562202c124822906da08ac89d9109002a45041898972802b00ac00a85690b461654314801504564eac192436d86da202c150895306de261a3ccc0cd0fd90db640588c3102a0dbc1b687990ade05fc10782b1017e0efc115893d10c6217448d89590f0a0cf41e9883503c605040a18941259a253a3ccc80b102a0db41b780150f321e2c0158951268e1aac49e4815902a261a461c8151016272c484481585461e62405c22b045200549a1897e8f3300ac00a941504991c864c5888b12dd0dce99f892086e325ec0bc89308057254c015822b045200549a182b104a709244bf402b8056254a126c2b105020a9a015c22b045200549a1897f045200ac1bd9099045644ec00a914105aa09344b2402b805608ac11480152686094c1b78961270224c2129c229213208ac89d801522820b54495824d8d560c22015c027003a02bc0158935045608a41bd910922763e2c04d890914b6241418982ab1226240a015c01d004e02bc1158229002a4d0c1b88f8b126a026c051890a802b0ac4129801504920934114849515b2456c01596e6802b00544bf436181e20b84618402b84a600ac309860f05070a944cc4015845608a41b08185032200ac00a879912690056115822906c206141418097002a00ac3c08177049a4eec49a42838506094c00a802b0f0208ac114836106c61bbc0c28191049a009c00e80af06e6488441788c3126a1c843ccc5531345005600a89868507093412985950b4608a43cc8ad8849b00ac1298015045608a41c48393133a2054498402b84a600541158229131a00ac1b78387130a205449d402b84a60ac400a898d045608a44938249130a06441b0802b030a26a40bb8979127615bc104824d12d20cac14188350795093611582b104a6249c124824d06121a941158309060e261427282d1005625e400a898d0562087c4dc833309da45b485c9119234a467c11d85bf1015249e00a898d045608a4884913b22820c4c4bc888b267e26e419e89268ccf25b4445898285070ac41df822b04520cac8b6911922820c6414181e286e71e04b5c936b11fd094e00a822b129225741b9893f12524dac41a882f0f9a230c333893d060e0c24086867d04a625440c88945268a15544a64667802a25244ae8373127e24a49b5882f118608ac93189d10cfa205c129894112a2199c0c88944927f28444a2801512ba0dcc4a4822b127e24f44e88667102e2502333c32b0ccd2846115822910290dce4a4822b04520dcc1c58361030a24a24e8c5a704561654168963486e70dcc4a4488b8456205a015c22b04520d8c1b087672bc1005615082b1045616542d1822914b626cc00a82a312ea00ac445896d0c4e2504307837d0492456a00ac22b002a0c1c09c802b854626cc2ca80270b4608a400e8627015e254c5088ad8802b259415185a7045600ac2ca80270b4608a400e92630d5e1e4400a8dfd07b204f40f283610c4e02bc4e88ad913be0cb448d4a5b8456292619283230ebe28ae0f383d8943b24bc04d8906942308ac114839306fa25fc445893490c708ac431485d845621724b0c961142225141c6892e94230dd41bb892892c324f44b0837b125527464e8893d12c2) (ReplayFast.packedGroup 6 0x11f423a8cd91d2201143128eb70846007c72c4625854a169e2bb85752aee551c26c8ed109fa3b5a2d1c0172a8515c62d785b31b2115be32f86611d2e56747064531892a14b623d84631dc912562ba857925ce11ec23e8cf6880b03049cf43738f9e279c193875d14550dc632b887086333fe4134916a862f1a8c34a85a8862b08343c292a284a706dc30f424d81a20354099421f81fa14b20c8c2cf05960c04aaf412b94de055428540c3972a153c5cf401d825600541b582b10322093448c8903074a23c41d48909120e23fc480820902f2007441288350e9a4e3a00ec2b104a6030c063824d0256240c00a819112320ea447f88f1120e05e44808249074a24241048027003a02bc47c836b0456087c11487cd0cce3d6c7c381a1021a00dc07896a50f2e3e643ed8a8e84a709340958903002a064448c83a911fe23c44838179074a240420282b10492242410483bf045608a41298905062a44146e78316862b0ac41df822906320c540f14319845236541898dd484a709340958903002a064448c83a911fe23c44838179074a2404202890904120ac41df822b259a0c8c486813f0ae2078a126c12b12ca04ac0c882b1017e266c00a836b004e007424a83a511e20ea405785310632094c494892f04920dc4b5c882d0ff64c6449b878b1266027c126874e86e300541d4878512721a7c2c4425384a61254478897f056202fc0bc84050f72239a18cc531056202fc1df822b04520dcc1b8893112f6026c124840519663e1c7ba81e3063204fc191896e8a63083c1038930892b06444d94315862a0c6488344058562092400a836b0ffe2094144c2890ea64e3a18bc1e3062e44e21b9c015127a24d44a4419183222442129c5a70b2a168c2ce8954849b182c9524191adce26540c8870f092a00541b582b10452254c2b789870c263e641079391049226920c8c2a30e1e12bc09589670b2a168c31282b1050200544ab96e7054e0e5c4cc412b849a1abc115812b054606442c4825306e60ce4492933f12ed094e188832f1235064619d832d066e1c82095c24d0546199c00a836b056204ac4808949017e083c202412b8322094c4cf8767002a0e84168824d0a62266c31e86af0cb2182c09544058796101441a42538562094c35788e88a631e4c29846678ade2442095c9b302561a0437189ae8adf254c04f89948a631d743c5853083230b4400a824d05460ed41d585a3004e266c0c8822904565b740f8863d1585093e7af8fbb05c63e72126c6670ffa1abc00a822b049a0f5c2b788d3074e093c8bd90c9121e0b843eb8ac0849f1ff4115824f0fae1b9417282f92151093e2ca85a30c4e1abc3fe88e90cce0ac4115821f118625044a288fb12ba0aac127867f0d0642a47ce910d22f208eca2195228adf005433387fd0d5e009c00e80af0ade0e6c487888b128a287447e8f5e921f08ac114917b0e3e250415589448adf009c00e80af0d5e1ff447482d1002a16542d1862707660d142b790c923ca3eec66d93132a4515be168801507660d142ca85a30c4e009c00e80af0cce1ff4461856f1281230e47e88c2911723a4158824912a521f617c902a8ccf0c443fe890f0d5e0ac42d3822b0b2a168c2ce82291116256c4748325064609243b381ef06d2199a3fec90f0b4e08ac2ca85a30b3a08a443e8311102e0c9419189b50ece07bc1b4866712b65b9c3fe487d921e00542ca80270b46007443e832d066e25bc4a089130cce0e641cd80af0c4e2452489c87d065a25044ba815f0d5e0b4400a82b1045608a412487fd130a213c16c82f1203d21f648786af1226269c15885a7045616542d1859d045225dc4ad82ab0492261417790948ffb21f4357801506d60ac412489152632261430587fd05de292a48dc9770656262a489c913123615be48782b110fa02fc3578015077e0a04153895912ae25144a883d70c6a0e641cd856f12522574103817b0efe1bc49f296d3129d246e43e82b10502005415383d71236234c4c0891f00ee12c44be491b85620a0415380150b2a009c2d1801d015e2454313839b12fd24561158229122a0bbc16c8f5d212a09c485a49158d5e261448a8269122f09c488149158d5e08ac5658fa69227243c43e86af05620a0400a8595004e168c00e8667122e0a9c48d891307320e6c48a80af0c4e3fe248bc87d04560bbc16c82f11ffa1f5c7ae8941122b0ac4140801501360a9c1cc892c921f21f400a82b1045608a448a8339065e0cec1b983d71236245c34082ef05b20bc484a8ffd04921f5c566890f1eba026c4964917922a0cbc19d891b0d5e0ac44c28249159a25d4197833b123a245c03b85df12e12b361158229064a4cfc19187672c5e247a565c6af05ae0b5480887d71ee526161158229227e0b54853491b8456250499f891a922f08ac8cd82d52201245648a89528faf0054013801d0fad245635780150456009c114801d122a45ec864871f05c202bc0de9050922b0ac4357801505020a9c474824907ae165401385a3003a1a0447e890f015e3d7c4618a1d0736189a487c01511a60e9c4c248fd8d5e23a400a822b004e007413482e305f23e743eb86e491d308ac1149139281e425a43ec01506d60ac41df822b0452245431a89a7122e1e0c474890f0ade21f4482832506461ac43b381ef06d2241c37c817f120251149c7487d91d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38540de82e11a510a7e7348e11037a0b84692417b99ee32ac66f826b0a4a32d20a4c4950a4e1a7462e876b01821d8c2a6874705a201440fa817b029256bc1b489b682f7125456384e51b2e54d414f817b19550a7e0cd858a82f755e465241498aea125462b805102260a8c2ba849518ae03046398b2b04ee2b1c0bd876b0ec61534293874705a2303419c87850b420b8435185251c21030624a8051018217040a4829f0a520d441558bc68a531dac0fa940d1c360da21a8c1fb0ee20c9a155cb2b17da0dd416882ab1c121cec15183ac853f0524060849516561dac0fd81f50ee2149c563873b071a38241b28bed064e59ca0a4c0c1092a2cac028876b03ea0524086855f24f20a6414f8527158e1cec1c680bd06ce505c663429f80a215d42bc9569092a315c2bb85a7025e1f54a6041498aea15dcab88149018215d42bc9569092a2cac2938ac70e760e3468a85311cd10526060866f05a215340f681f503924c7c02887712ab5044e6b685251ae5032e3b187710dd503062ba854d0aee030429380c52ae2032c09784f2818b125402880c50d2a18cc0978a68819712540288a690c6615d42bc956918ae15dcab88528818b35e43578f1c8183125402880c101961dc419c83e718b9030624a8577189e03040a48bc7018a29a43b8936e818312542ba8c570ed61d8c2a68745021e0dac0288113158e0a8c60682090181044e24a857518ae1dac3b1854d0e8a043c1b58051074e3034060820f054a27ca087c17b02fe2b1c1d08bec81970a8c60640c1877215e4623856d079620d46db81e301822d6a062c76b0ec615343a2836b0e1e15d424a8c57132e264c2bc8c47165615dc62780510ada050c3198351158e0e9c1d08c0d17da0ee410683370df205fc0658b5b053e044c08786830552158493e8887104a03140f1429f8aea315c0bf820d077215dc62781430af2311c2b687d10183030414f89f286a315dc24a8c4f028615d462b811102f602f41a895dc8c67057c2bb877107ce5302065c3bb019658049c7459b8b36303c52b833b1701169e27285299dae149477842058ed61d8caed41d5854a202a0d0c69d07cd014624a805103aa064c2d38527040a04d433f8c5b0ee20434595838d0c660684a258c5d0f0615dc62786b3032614a434082a101691a062ba8c5703f615b43b88cc719120e6c5f686f927ea1d6c5e3882727b649f2294c09b13e615e429441a18aea315c0bd8c5b165615e46069359041220d43e681a1013627cc294c073093d08160ea8051021a12542ba8b2b18ae316c534817b040a14a46069359070e20d43e680bd034114a624a81d503262cac2938051021a15343b58a910a5219fa296c2e31aa914a65348351071a15dc3b8852d0aee313c0a1857518ae05ec3e1809b054227ca1a8c1fb0ee20cb41948bc683ab014424a81d50a521a04315810d16563034a1e8c5f07120d42340c68103a91abe1718e188d03014424a8529021a2cac62d8c0d025e1a0409c8b948d0329a41068577189e050c3c3877107023234296d44b298114a624a8b2b00a20434a0a862b287a317c09c8b95071e0d4674081bd017a33da0eac495158d01462a681f503da0d440e385270b1612543ba81ff0aee15d42bc8b2b18ae316c563819d0336331c02895690cce1cec66c8cfd0a4a14a466f959d09b232ec01282e5172a0e94aae8c0d1cfa2fb40ea829316b501462c5854d03ea07b41a881c7092a2b1c0cd8c5b00a233da293c4950aea317c62b8553158d0d4624a852d06a234fc6818b2b04d62c9c68543518a5a15d404b84950a9a1dd40ff81ed03ea149cace868118b650f462f8b2b18ae154c3788ac703920dac3578b950f5e21e46068bed03aa0d445ad824705251abe71482e11b151a063b587630e821d1c6cb836b0d561a74a9a87f9074215dc2b685750af2313c6238c5718b631745ca8c0d17da1e0c31986b307720ce4a3183cc8a4f14b42ba857925ce12542a6876b0ec615dc2b686810d5e3254772943d0e821d1c355869d06d635b46278b2b188e315c62d8c5d172a09ac29387830c661acc1708de9113a384440f835324fa2fb2357c52d0d021254ade4681892a15343b587631dfe50f43a086970e8e35cc34086ab0d460e845ca82e11c2a0b340129547165609ac6f5829704b91a8e24a83ab0cfe0b8470a83531bd609ac59546818ed61d8c2a687470e8235cc3fc8a912a6a19fc1cd95ab05c2385233fc495172914b62ba84950a9a1dac3b185770c5614b43a2867f07522e5434a95710d011a563418d451a060b8c68746839b3e38bc1708d908d03153429684f28cff199c296854d0aee15d4a9a89a08ccf167c2c886288a5b18ac2ba854d0aee07b40fa85c10e7618a40e485970b3e54d4b2484d9261e15340f681f5039215d42bc92e7092a14b46d48d1f1cca3aec0ce8ac48b4f12542bc8c468a6312542ba8c57158e14940ce8e6c8a5b07d42a681ed039212546928e69033a2b1a24ac49508c614b224ad56b092914b629684751d2114b6298852d112e11f466c45318a62167c23e8cd908763adc07485a68a6314c429686258b8618a2298c5750af214c422b852d08c615e42ba853108ae11f423a8cd91d220a942bc857508ae170c3168897000e1dc4abb843b1d6e3b5ca2584fd28563b4436984e11dd514c623185310bf6165c2cf85770af2) (ReplayFast.packedGroup 6 0x32c0bf82250aee1d8c06087710dc601042e183fb044601cca6081ed043e128400385710af215d4ab4848b0fd61b4c775421f8aee15e463241ed80a20134065817f044a15dc3b180c10ee21b8c02085c307f6088c03994c103da136c2bc85752ad24aec10f846719be13f46694223844a1d8c06087710dc6001c2bc957704461b4c0fad42b18b907b6112876301821dc40658051009a05fc3718007008213a405e876b0aee07b40fa857901d255dc05a957f2aca551c2b4836729ba088c3698ba328560c34a6093c3059d088e028804d0196136c95d80c104463b3a112cd79044a014402680cb0082136c77880c11e3a13a42c580bd006e03a405a957f2aca064c7398df125724ab444a4225819605fc95d8ebf0af215d4ab48ed70916339424a8c4682ff05fc3b180c10ee21b8c0038579044a194479d86d32b1e3172112c17f01961d8c06087710dc61dd432c8007257615dc2bc966d19021b4c7678f3b1b623bacada956d044713f4782417f8196001c69787750ec6196495d80c100a215d42bc8dad1e3a3afc7788f1707ba197c3288db11dae56bc79084571be233942f6827102fd087e69c84fd1da1032e0658e9c83f7070ca92417f9ba20f820bdc0330f59032e06585790aee1094ab1817a819703043b185770ee2032c0bf86e7287105fe0608eb302fe1b5c71c417f818202f40fd876303da1dc4373961f02e9032e03b80c10ec615dc3b885790196319453685170dc631b2065c0c11d6615bc05e87630aea032c6d38e8b04464b4c2e48885000e16bc36989b10d1631f446288c70fb21e74221817f1d221944ab58eac8197122c74895af2ad63c846f08ead199a15dc05e80c11d6615bc11285b50be6032c13886cd2b31032e1ee868b118a23343ec88810802146a060c0cb0aee087c25d9439084a0ab4028804d09d6346c05e80071a5e38e436d80c11ac112ee028804d09d6522a24ac5750af211fc2338f172ad23b5a247c7dd0f3a5452246c051009a35cc26f8d0288bf02f4132442b884a09921f7c277090a517a156c05109ce013210fc051009a139c74e40bd843e0ab472d80bd1c660bd46aa40bd843e02f46aa43e1915634821a8c29504b902f605e821f055a396c2ba8051009a0be468881c10ad502f610f82ad1cb6001c2d78d2f0aea15dc1a88e052ae2390c32f83e100a201342bc870f0e7e39546aa822105f202f46608c5325ce1a147208ddb11890ab610f83511c0a0b44028804d03f615dc3b885750af219bc003832924f20b24165802500420ab46aa873d06a6375c1f7858d0b1e17142e0842308be38e472a8e3d1c8211ac135842b28bd0fbe3b187710dd630da1a8c35105c2087c6aa43cf88620a7a1a8c21f06a234421ddc01727cd0d46028804d09d6087c2968e5a855700fc03b8166843f12ec10f82ab05da162a155c21f1a060aac028804d05a20ab439e877103f60ca416b8d5109ce358401c8d7903da05d43b180070dd634bc36d8a412d063b8415182fd1b150aae1558d9105e2340a155c2ed05de351210fc3bb06a21dc40fd832907760aac028804d09be04341688007017a1b6c1f782ef05ce33f47828e2f1d0e03f410f82cb02be561c2cc8eb325a610dca8183cf1d9d0fbe00386db021a02f4028804d09be1dc40fd83291ae632ac6a88043037e03f40b382cb02be561c2cc8d6125a610dca818d67079f18bc96743bb80a213ac02643519e3a0bbc6bc43279a7255ac76542ad855a0c9c68882e71a290c9e17682f31c650ab66aa8d0305d2356a155c2d905aa364214fc4fd02924e74a4241138b7e0bb40894205865a2eca0ffc03f027905fe6978dcc82f710b4745411d8072047498e83ee829313f43cf4143806651e2089d5d9270a54c2087c02509b10316a9885bf270a5762060c0371b8d014624a854d0ed607ec0f681f50ee215d462b80c1172a031425e959d02260dac028955d040a2a44355810f17da2b1c6068143064e2f1ca35833114d1050e3b18771297608242ba8c570df20eec2bc8c470aee313c2b686b30f0a0f3c41a882d10562264246853280a312540608b9502260dac062959d097a15d462b80510a4e317c09c83a3073a30345f6817f0292050ca458a6882870ee42ba8c570de215e46238577189e07ec2b68771028618cc106817b11c20cc41938bc682f720c441a88751056078c27f848f0a650526ace81ff03f615dc0f681f50ee21a9462e832701324bfcb038e44822715340f681f50226564429341138ed61d8cac940c5892a03045ca854d0ed61d8c0629593018a12540608b950aea315c2bb8c4f00a207ec3b8836b021e0ea41d28ac7181a1aac089810d026a0bfc05e8a69064e050c31987c306622f1a089c495018a15340608b950d5613ca062c49501822e542ba8c570a9a07ec0f681f50ee215e429381390f5e07240e38c0d25ce13cc18086a518ba0c9c5e3833319fe390a060c5750aee0314ab880c1092a315c59580510af205ec9738c73022609ac13a829f0a4a39a40a48de8853f15d42bb95711cda37ac0a4c353010e0a6412e40c581821d8c3b5854d02921d040628526829301442a681ed03ea052414f84e51b2e0ab40e3429f818215d424a8c5716560a7c0bdc17b055656bc7308d8b04e23532155cc7304ee044a14fc149018215d424a8c57165615e49738c73022609d414f85251cda)) (q (ReplayFast.packedGroup 6 0x4a240b14a4ba29a099c8d64a43a216099c8964427884e03d2517c60504bd28ae7ec842d08663f32351d2090d4643da50ec2731f71272613a82771f5126d613b91ba936717141fd49b184ee43d24d3cf6f04e2428a4d2c9a504f209b48a649a5a35a09c48a0499face2267c13896a0933f3d7c1358f889053476441490c087ff0ffc5f0837d1821266e12f825d0b2e59124ccc78b0e85261e4c38a6714860ccc52a49978cee0c224cac6210c4624fc49749938e5a17e4316415d8d7a05724c5c2c50759261ea878331067a2f0208bc117148d260652c958d183d19d6a6286752c0e295a33ac675297d25fe28184f092fb023cac5497b86a60b242cf921c92f30cb45ec4977866a0cec5b64975804a09724b8c6090b5125be268850a922b28bcb408b628e0b0da4382891492db0d4c0e7805b0c11259e234924492cb0af41d84963825200b24acc76712b123a6474852c92bb1dcc0fc96090005256e2308fe086b718141ad49598c1224324abc563253d2556af38a728e171c2cab74953a1b257a4873490f8d9e243c72684350009254630f80870732097247fc1b711fd253e2e785cd223925262e086370c4d251625d94028c7318e448048f7803e23da360c57108421b044b0435b86b6097a4a0c369076124f61d480b49273243c3aa841e926f3fac36a8fee926b001c21049338426071a498c6210f16188c396892f921a0802172d0c921520b947ff48fba18e23ec827492da17a122c85f492984460f82095c1cf02552496426856a840b2e0c1028a58923f17e438285a8923b199436285a8923728e419a8b6c8ec71d8c60f48819102309248cc4110bb5231e5d988c7183d245638485a88cc750ec33149139f661b4c7db46758cea0cd45d84911a84256b2487c571083d243636386c30b510d6614082b1078e09541ac814b03d924266e089c4920f01a42a449058b3e0b3a481c1b3061924060c595ee91ff551c059815d0a3523f6273858891f70b848bc48ab91563eda47cc5fd0b5123de012815c91e33dac0b48f3c91d71b4c7dd48e986b207b2470c72d0e6e0802466cbaf065e3022463c33514b119361c98a5e80bb017432648c3a33e10dc8d34895912a230c90a86d7240d230e36a86db2415230610881c4915710d47d548a1806a1fe2214c42923e210c48f34429885210dc8fd489da28610d48a546fb8c5a1bec2d446158c2a228a051c0a3013e272244ad1af23561b4c8d3488b8e8a1d9c2ed893e910f14cc298862c910b021c475825c91032ee419a8a5e8faf1f5c7e348798f121d0a438c1f103d207223fec8710ffa2ac2438c389070e2afa0d6c1b9035a07b2415c2ed2919201e2e08806904f173c894482584224a1a410d1af05f2410240fc72f09751ffe02280b28ffb0e4c60547f98b6254f23f5c5b12ab2152a3ecc2f121ad1f5e36a8fca8fa3146c05946918f1e1c043118a5b040218ec34847cfaab616242e08a5a8f8729740f647ad81fa00b2075c0eb01c607b23cbc0552bd51df63be8f710b5a3dba3bec5b30b723fd23bcc6a518cd1dd60a592dc8ee31384285476b858a096c0164763865e2eca388c71113a91d6e1da95b906151d4e3be8ba28e9b01a42a34741a7de1a1239ac5930a851c8617682f121f11c466838b1c898b16f46fd401189fa149400844c38a4a130ca944011a52221a4b7880110989029e01992d9014d1bf6602833317791be60ac850a814f00cc05346e98cbe51da373c091011a1232372c44305951b8e1d688c107611a7e34f86e31fba09a48af46e384d609dc7c746b3a5064d7cab846af84ea1a8e1398fec8d3f3d94874827121391a568508f6d04e243ea345d17501e2412a342d617163906260c6818900591a0e37386b905951a063ce857a8c9b141c9e240b1808605c40b9851b0c9a02c40d3830c8cff024422e467586620cf45e54363a8ea0d8a025c04b14e240021b9c2bd072e0dca326c01d0a36010c09080b08c6705440ba460381a60a4a2ddc1f125aa49cc31f849c8b4f03b40f645a189422cca2c5c1a703d915e601f856c8aef1c041cd87448aeb023c0f6445b842a06141cc81c480b7116c22c86030a8d001e003805a8ae3001c535456f800e2a321b8c00706e115b6003957c8a67001c3884531800e1cd225cc007097114b600385ba8a53001c32640e1800e0382073c00701cd149e003934c8a37001cb2844ff800e19d225dc0072dbd125600396ea891b001c95e445f800e1ba2221c00727411106003941c8803001c4bc43e1800e25b2193c00727450c3600392f2855b001c37e4225800e258a111c0072529087e00388f68403001c3bc41ed800e0802081c0070cea040a0f0c78b0d3e236c3b386bb0d221d0a060c73b104102f652d86e680e742bc189908e80a3001c0d3957c809b16bc450868a800f01cc05e804d1e6e001a026c073009a16c4003404d80e6001c21a80c103c221bc42088b7091a162c05e8051009a35e42758d910cbe2d3a0bfc65125e903060bf80730072030400385b107e50786039846108ee15d42bc8d8b2ad235b2060c83d0f3a03040bf8073000e34bc2d88d792a3635520bfc1e100e5030603985770af2030421284270866558c75f40cb8cde3422060c45f00e71d8c0608771019605fc37180410b860fec30592bb0aee15d4112822300e653040f6821f18e20ab42208326855b) (q (ReplayFast.packedGroup 6 0x321428b8c788d131a3c2bf868892c704ec4b1491392263eea10fc25f133d038e071821e99bb0a3cb274cdba13e09bc8674cd9931a1e62669c4e5256933463c78494999b04141b347038e06433c17590f89043208485c4ccb8f2637f217ad0c1234e0bd48ed4cc998520b32663cfa9217209dc8d64c11982230aa662c4af13c133064c68496997f11e48f94cbba4fe536a4d8c2731fe920e67f589b124a91abeb29921288675a6421992668d471a8c41c86ae9943111cacc45e989fa17a22b9d2090ca2481a0cac1950ae527ae25789ea8897112c4f44c4d989a24222b9c573245611fc7e940ad8b66173c650406980d202b25cdc4a1173520e613c8838997316f492c4447a442111a436cf4708ce415a3d1d023202e4154040905680971e8c025419f88f221b20cec2731fa106660cc8fd3033a3d220ccc19f033241a265ac72f0e4a24ba62cc1ef18b106ee0dd81af03d932ce24c85210c7e4a82551caa32871075e2c484e103ad32c61158a5c80270bcc00941ab836e06ac0f649598ede2562655c58d26a532a616696390a4d32960168c29820230a2651c5050879327e636862a98ef246449f48cfa4ea233c63b84691f5d327682690c505c245da313c5c10a661c943134adfacd219bc082810115be0b2264dd28309dd23d647a858897a71e345e945ff8bfe190c4804c9991be16cc698452b8a56152a64bd5631b3a190c3cc4c95867a58da649c0fd2d0d324639c894898f731ec0a24c8d921212bcb364c8b997a12147284c77a4ea3eaa3c4c03b18ed02f63c480bc96472c8c586492f878a24ba644cfe9033241e2643c16d0a6130466088a6898f7508430d4b01806a2c0263bc033006e3d2262dc9f3188e12a462d4c75873a0872639c76f0ed219ec4c64c7182aa5662637c98d093931b62e0872f0a6618a2430c78510c131ae4868a1098d359dc0188f6a98cf319c63490df08e23d8a634c46908da3db2633cf6721b6120c8754c5983ce07123f5c4350fd51dae114876a82ff16b40bf4861867a218218ac33d062912960f484a481cf020c0734227802a089a53ed6412b1119de33b8a7c95271764946467787022a4a0c8c66f0321116633b845898af054c9b845778f1a15da62ac06f00ca01d400e802c98a7188c31082a5003a16a24c1c9232811039e00f80e683bf09dc0ef41a38346260a628d1b508c24712626c4a3285629b428b8c6498973ecc23391c4988b173c88e4c3385e60bd4828434d869a489c23c8fec985b583cacc4c1988ee11848e54ae5986630b254ed55f2ae125c6152801d12e1256e045808f09190e2e27a84f90aca13621c2cae518320e141c58a9c85bf0bd416f90b086bb0d744ad4c3388ea11ec8dd43af875e42ea60ccb8307222aca572cad718420e0c5d245398ad614e427a4a1183462842528c33714cd2336466832b2cb1291e62e8b95067230324d7cae5183211f47d54923924626ba08bca3914ea294408b8a76918f36d44634205840a30cc51c832b148d30ce198833716d930b68ef8477236d30a608281ec984f344c9d39304983700940c68dae98332b948db4c159f6a119c8e34c13a6a2416c86782e122fd304628a8c4e973f1a9c4a640ff81fe500a519c1590a1925c64a689708a6f14dc27a495b973e28cc4ad4c0f961a2c8419c8ae898172c84586833315ed2586aff8a272c6e2c52332c6230f16258449f866497f328945a0833d1621247648e820097eb2c2c6bd4bf194b6512a514ca2916212f86185839f059d11661ab82c8815b024422c40ab815602b40164a05940a287a4ccc70113312f4e37f82008e8f1da43a34a29abf62d0a502ca2907162812591cb2307162a0a5e8c131024600b25e7c47708fe3ef24d6c9ad07692f2e7d9847f23b12f0648685da94df29745374bb595ca46d25d9cf1126e625325d8c433000924d62b889348c77196431cc63b0c712e7e5198fd2973b00540e581cd007e29725c2c0690a892e067b6826d21412dce13982671f292dbe8d390c104e63eca5b2c1ef012a053259bd499166d2d8e1bd8a9496ab0014132880896a338c46e982671aa52a4e1b78387152526267d4898921712d3e31186210cae296c05e872506e12d368ab8fc504d2434225fc4bf05652d16a088b451f26099c7b54b4584da09cc84f4b3989ce10f259bcd57198609a46ec4b2580d219fa582c56903992bce13294a28ab315645798f6290db11847f14811a9d21e920b7c14102dd1c36165947a86bb11f423184751f9d061e1ae83b1030e1c32407c01f084510b62168811101e485a216c433085a21b23fcc7f9114200ec7af4b0180723cf24b7c433258905560aa896e95ff583c57cc5a912331b1448c4af58ad6070427a4af38ab25a4a572c47508f23ed2571d1431f5609a485d4ae18b86529a56fc3c303d92b7634e96c8951b2a3413a8a8d04d645624a0c1bd12820ed256dc7650eee1962521ca432125295652a826b04ea442256cd141217209ac8d6490b9216424a566c43916a52b2e3af9470958b165c2114ac187620ed415e8368957f11947f14aa980760e52548c26b04ee3e5a546d6af214529c61808c3692830bfc4a0444795b2111c136827321491abe7b586af1f8529be0c483b094d73e241378fa8896f2aa48b243ed891612dc1f694c694af104c01640818bea020252ad08904de4232040c0810916) (ReplayFast.packedGroup 6 0x530205cd56901721462023cc1f0096199c00e818f0b86011c31481290bf6356a0c7c62b1a5a22fc60f804b003a04ec09484ef031e35dc333862b0bf610f402c8c55164a024c13d8d14831f53f4333862b003a2674b5484d90dfe063c2a484512c7d34b6025862b0ac635e4315872b0096199c68a8d2d1aed35e618482bd1aee5b2cab44d778722126c153419d84ca06726b9c2732946099c2348f909a0b17f45af93928a0f141c0f64c33aa8e02d49d782ce983f0c3c025c04b15f924feac192628cff170c274893e809719fc02582ab24c52d8e0e588f70a812b9e2fe93932c1634145af410585960b2408293368cef19dc5ba8b6315cd2c161328fbc919f3eac1328f5e8cff0bdc57e42918522582a0e5c67f183e1502025cafd0396012c02186670c5655949d78bf724c5012e467804b15f9233e0e595470cce18ac16693af00de55922b3cb2b13aa12bc59f41cb960a04bc31588cf042a159c0e54b7396e62d320e5c62b042a30cc93788d9039619fc55548cf854e2c14333862b186649bc93b88d9117e0ca4ac18a31281a498c5ca829319d64ccc2e188ce986715a43154b05960a18aa410d0d105de484217bc2f70fb335cc41087d92001208617582e920210bde4108c3321920bdc7ff406d80da3316031802c98fb1d7c662455195aa154463e47038e0642e26bad26d2351247e48f83669ae70bb417382ef20c5342668491c49ae347848ea86d323b935b64df809d06d935ae44a8ba2952b2a5419e8a068d6f204c35b4b77a7722dda6b3c4110a1135960fe87770fd935862068643092d357e0c180949abb1fb424c8643084134e669c8b8c9ab70e446acc8831aab26343f64d51ab46071a6a7c46701010de69aa83789a9b491c2338fee972714945c94d45836606a41864d438036572a69fd1ef018a434269ec883093934e65d084b113c134de1e182c69a6717649da4c7f991a530262dc8830a221262624c01d2a8214425f7c5711b392f4e27784f909b12a060d88a8096ef317c2a88c7e89f359fc27c4ac9800a1a1c4044aab8fda0e42507d1ef08da47fa1bccc49187612bc4f7437786ee0de24fbcb77123914661e08bd30ac622fa1c8c39118b507160f881e90389144e28c8513141d270e28c8513138527ae93c81cf09e10de6564837915550e464f589f7094227fa1bbc39106ee2fba05bc053016d220e06888829a631274068854091b31d8446c48bf8ebe22fa697d3492ad134b65bd85409a433314286407fa0ca3d2403f902498ef02540ac4b99a43e119c7ea493f927e1d125bbc76918ed2a66868868723dd11c6238848323d1251e3af89468187030c5d249478ece1dbc48e42db85b6251a16fcb9915320dfc5bb42db85be43f416d9196998b1d9c3b7877312392de65bc80048cff17ec33f4afd972a33145d04aeb83621f4230ccd210c31286650c832d06762bf2511caeb165e0cec5114d2b85a60b9c6a746918c421a4237ec6fd187928a66018c2f06722e2a3b1c763145130860a2855c96db50ec13c889495671b5c36d8ff68ec71d8c610839315651d8e1c4838715ad0cce3b18ba317060ccc5b64ce18c261a325eccb1116820ccc57d4007800e07b4045802c8ec71d8c195833917b12eee5dd8c03066630ba591c3b105fe1c2a466c8cd164515d6045857496472c8c5d14b69895a2752591cb6906662dfa193c32719c12ade5758b2f06722c3a4e7d60b11d1213628d9378901f1c2c0a2884c8147028c55b464d8c9a273c505464d870e19323fec285101d08c63fe8b228147028c1184d29804203646144b4f969e1a74a3e4d279aa60b6c7014bff816a23fe059801f11fd27363f68cc101aa10824ddc9cd1375209e2e68826942f2d0c610836f17fd273e1c48a16939b27344e74a51ac3a28824cbc9971a2927064e0965b14a22e8a50cca1b144e0cbc50c44d789ae36fa604d66118092a8604d836d86da2a845058335156927064e08c089a4b18f4b7c4d23811a1172690d2f107e12d960fb8b6491030e4c1c38880983f02340f64a75903e1c942b88c52947328e460f8a7514b1307e19d8337183d347e7f28c258532051246bcc0d11ae317251ccba317060cf451c4a75867229d256cca5f067630921ffc3ff2ac12a0609381a7000e00b2535ca812375287650e8a6b15b1347639f93669a3750e468cd6a9118d2f865f0830e9a2f1a5c35385a899bf13d42828cde8c1b0b3ca54860c9a2b0c24a7b830e8897112c6064d1388ca11ec9204d1198325a7c8dd4d0fa36a517c8604d0ba33e517c85c4d09a3921b4c8e64d078e7218aa419c8331f6d341661482ca8e071a1c8cf42f58e060bd2681c7932549340610c879307b133fe565936e99fb58644584cfb8c7a0a94b7c937899ef0bfcacb425984b20a4a67ac6510af533be0de80b4883b2434194441bad52106c20e85d9065133ae7099627052533a613b8fd099cb191c672405d864a0174191446b88d6490266dccdb19d24594136920899d309e4138915499b73e4c7f6826f1f8512de66d84b704ea09ac8aa4cdb99b643da672c0d70525338e5658a1099c34e642d44cdf89ea13e42819684989b3134a604cc7840215c43654c79921a0c9248bcf73122e429a535c26f04ea425a525c60f14f526964d28a6b1f71287652590c68807100c6638a1d218d272661482ce8807331c4e484028d1f)))) (q (q (ReplayFast.packedGroup 6 0x44fc8c285fd12fa4d3c8bd8a9b207e12341dd84e300f2464421d918d0292465205ed19b22f642dc88b85b3017a462c2a58985107902f68cd8651233a45ec85b87a905da40fc93182d10c96128400e8e2b0b864c0c5538e0704d244fc2fe897d269e0fd463c848d017a28c414a8576954f42dc8cd85b3222e1f744c2c79d047246523d4d17b222e466c2e790b70f52371a250d1172336173c85b85b301b636dc8c68053085e26146dd87a50fb61f7407488470f3a3e9c20381630bca12248c784a1154e186c89f4dbb9b7642da4c2d0b7130a36ee01980e91f4d2616168919b1b6e4634217911700a601c406d90b70b6638ac07280e901da3e9c8bd926305da0cbc81f8163007e15e41118d75231e07048cb847d256e44fc4c280930add36de6dd8db7231536ee85b919b222e173c21a85b301d23e9c2a5883d0f3a4cbc3d4917a9b6f466c6db8db9887246526dbd19b232a10ec8bd8589109f1b6c61e448f807a0b4485b8e2b22f6498c1e4953f207e213c7128083091906762d9848f2b7d038e071819c9b6b06f4071884e920755fc39f93c08f531b6c8ca43bba2f60b4401080171c56498c85b82ed207e0eec6ba89028b4f03942d3432f8b9e214442387a90fca227c1228235065e237a6d8c91d156111ae23592529b5f411c8b782e1217d295e3c58658946728cc52b417d82fa0f4a36ec7850db9354610780de8e971d2cb464c6d803a006c010954714fd2a0e38095c891b335440e6474ba1de2a0c3a5826704ea11a48b141db92e60a9a0d2c76f0eee2364636848681bb076c06e81a49b5b2d146444dab807e05d26d4c26922950d2e1a586db0dae44022a8c55118b915562aa8b429b4f0e1444a4da5854e551c3014c89839a322454446198ca210d430c415d892a05726d1c78f110e19623d3c5fb0f4d367e65184ee936b26d485d44b9844635d425c49b5936a3eaa6cdcf411eaa09ac79e4b018f122c026cccc0d041a29a26cbcc0d14d20cdc5ca4a1985a228626cad5ed14492dae861880d236d120e241925a8ec30bfc372433186620cdc5b54747804a504a243c7610e8d120e2418487244d120e24184811fd9364e0199264957b27c404d8abc98ef582c3f64baf89fe247426c40d980aa0362567c515159d0ef60f8810a87730ef41dc8bae962f105463b40e380e2038a4b3c51912cd1816130825d0c0a2c5a6c8cd89163932266c894351911364682d8fc30336481265cc46f24350c6e65c831a9b1f3f940a280f49b172e542558ba0857f0afc1fd46458c8a30aa382d6b107ea1c126c4cd89165519c633884f49b1312ac59f4ab9988e56145ad4a0d85fa318c3078c6086ef2af455c851714190b7e1bb82de9b07173c12246718a06176433886ca824304840ba4cb9828a2d4a3b4c7610ed21d0a558c5710841247e8a490c304d6477a382c015123d0d7e1808704811f023c1af94cf19912a0e133827522b90e0e5588a8307062c32558c381071a2ac24b3d41313591a7e2408966884f109c34f4cb38ad62f4a43cd44910f12b1612e825f003e2b125efc2970289189e3b3875d0c4d2e6e0a5813302e91b16ab195490d8a4ca2482c353120a57da383cb9517362e822a1d44d2666098c38385428c8b2aec602864518712a4613c8f6e934f2f7c54889a69663170c7094a9195222f7a547c235151e32e22d0cb2b0b422cfa594c0cd196527a60be8d83041627a2085c1f70216220a542c26b1f3514be5988a85161e14bc5944d8382fa296265fc26b22a12f3e5e78cbe86ff2a245a1837f160d32fe65f8fc89aff420c2428f529afb406c2428f3e946700942688a3282574fc40954d7b816a06e43e84bc18c4618845e089949af35304484809f2b31324e64986e49aef102c6604d3788f211d46734b05960a3d82087c10f08b91b9669b86e495d702d40218aea9aeb06a409e4d6d810603626b3d4a32195356e27f8cc681c31b1c0704bb5976a343a696cd6d0ce92ee61968bb8855f49bc1574b778db63b82568d1ab233e3ea488c85cf0fd5153e5bb8ac715ae153c5684d2b841e4c9c06f49fd93fa27cc2a78a029a4f4ffc6424d15a40a460490191f9241a0f3c8954a95952a2e8a4adc95b02652e6652d83e6833f067c5cc4ccd94b61baa410d0d123020b548d442eb9aea208417582e721f902360468c6e991b07146af4995878a2652028c1f300a131de63e96229893506c17b4c1fa9363122585cd2b1a4d078600a81e082ff11fc0bf437586ea2c2a3c0c6c51acd181e1cc933484b31e0472440cf819e0962300c39b0c0d0a4630082908f5b08ac3d6496d8a9a065247cc22911f10a0e141801c86ab0d544b6490f884a243a360c75f0d8126563c589948e831d04a1b405183ca01420b7c33102dd24f6152893c8d230f0c3484be7899e2be22bbd3930aee0fd25c0d15104d23ef249fc6db0dae3fdc1399100910324fc17b436d91020db25b9c40f1a792d365b98b81169926460f781f718ed19fe4c883288a330064753437587020dd41c78be6855f357c13dc137024e00b20ced5412c5902e61658ccd0591012e2fe934e808f01dc02580470c564ce40f494cb016a0074a7e8c1f0f1a19fc168856701720e44212935d2816225413d94c116de0674335427b991a0aba05cc5670c56012c023933903d2079c14a94cb016a53f40a280b9168a4d6c63f418f895e) (q (ReplayFast.packedGroup 6 0xa9400e819d199a0a6432a82a3049601dc163873f0e5a1cec4978a31135e24bc21e84ef17ce53040018d5a858f0a94310801d0c461e2c6668425099e0b1c1f38919104628c44d794c116de343a267c6230c421e2c152801d0c961ce43958569125e28c45688c93091f498c5af867684970a940ce86550c420074311878b199a01dc355824b061e0c241f3872b09be10f448e892f1a6614c40018d790cb90f9e31186210f160b1c3a2859912321bfc5e9424b8d5601dc32a8621054a0074311878b033a3334081873f0e5a24bc21e84ef17ce356c00180051a6e53020cec12d09d21884152801d0c462fc427184ed07f21094081878b0e1e0a6432a82a30876222c57f8bc1049601dc032872d0e9a0f9c1688129073e34f49c98b33054a192c4638c4d0e3e06748eb43e789d2138c276801d14622a9c4b381271a7a34bc62691cf23aa312c8e296c11725092e07e86550c461e2c152801d11162f043b0412d825a1aac31186210f160a9400e824b0caa0f9c6a384ff15f2123a1f3c12d00ee092c31184db0caa1884152801d17e2040c3c583e70b52246400e848f8d56123c37f84d5125e2f82247d5712d490f9e31186210f160a942cc84ff099e134c16380030752566448494c10aa2027c673424b825a1aacb3584f2833b16bc0ce88a5116e1a3434491690cc21b548b8419d8b5e15ec2f295150daa3112096c621054a00743118bf1025a0fe408180770aee188c21286210f160a9400e864b053219541518bc113ee28c40ce95991212530448a8c4d013e122469e92f91e8a3d7c7bc8fad1f1236fc077803704420f74029824b0f3506768609049237a475c2d9819d2a2a2dbc454873b0fca13148ed412d87f2188c31082a5003a1dcc0fe81f900062fc403b85770a1e4b946264103854a551c05a8569020607cc0f58777025a072439d8a9f112e17acafc83e70b3224644d043e7820604b415280b50ad207cc0f581c907522a7c2f5877703fa1e2c44b87ed078a551c372873b0eda1dcc3118621003a314c33d84cf00062fc4101c0771899040e32a8103112e080c08182a5020b02d42d18043025e01e2081c621054a007431180b50ad2168caa3878b020a01dc10181bd04f606c457582c701060f9c08184ef0f0232d447b41038f16328c0814203854a02d42b485a32a8e188c310878b003a1bdc27883e7175d041615280b50ad21e2c3ff85eb008a020cafc81050fa2123c0818203025e060439d84f2891f15a43118621054a007433289470f02238427187c884070a9402281050fa21ffc05a8621003a188c2b4878b0b7623dc65a843b1115041615287ff0106021c05a85eb2bf2188400e862317e20a8c2b495470f16080c0f381b1036e08441638599182e1364279867d196a1c9453a86ab020a08049728a310d62123c6268c12891f23cc24745bb854a02d400e893111fd123e5d18bad17050f9e152801d0a2257e2163c2a5003a345c2dd419784ca467a08bc197022e25dc4bc419792362e8a0b2d52f025b0a941e183c5025a03f45c382c6825b0a9409683e707860f140cb816506eb3124b634197a93e04b43b681f30782123c184412d825a10941e29279012e01dca3f819705a213b45aa4197a93e0f0c1e283c1135a28c47018e311ba62d445858196825b000c276809717620dd41e2949f078251fc07492fb016a555c09681bd119a2d424d6d49f03e60f040de89ac90973b74795437d8d9a237a1bac4ed1591041e5d082a513c101b61088071003a041c036436f86ea0df41b74181842201c400e81c9039a02140c0803d19890dbe5c48af106de2df21bec70f17ea0df41c48b74829701ac108812f02ea4f0c2c4932b03ee2b7c425955b0d7601c400e814b04b6062a425c06b025e08440ba93c30b124cac0fb8adf1956212c22d807106b20a9a655c071007a559256fc1852d7a2b7a599cb2b13aa128c599425584aa0a9a341d2790d050a4624b829109312b7e56f836887cf1dcc1f39520994b07bc0f988e88a0f141c1004aa781f635d210dc78d04351c0e4c48702923b34840fc891c8437086c1ec4985930a09dc13a8f7a930b44b41398f828c4b17ec31247a18be61e84aa2497d8ca243124a0c22b29a6024c652429b8536097a49ec0331931239617b8ba2917350ec46f48238b2e163465a8caa8e3b062499b46538012183c3c1863506fa1bcc32986d11045194e379878328ce22e447286530daa1c72494c5a912e6033a3f3c1f7007a1f423d4d54908591bee69895688bf3251c28445bb896a1d1431644b58bf21bea250c1e903ee05d2247c93d1281101e012801904aa180a1ddcb6512b20ca205ed19b1b7242dc05e803b0066462c7d3840707764672203d0b7017a00cc7d38037207e00ec8c58001005e128400e91172336173c2d98e2b0ca2179444f884710324a3c140848f0aee46340b18407231e122404484b501b216ec0d889288aef016421d8078891f02f485b80331f4e00dc81f84a11c5602c205ec4a1222e466c2e790b70b6602f47d38577233a19442f288a90fca123c3d24577817a3e9c01e90b7233612842d98119231e0eec8c587e708c2544424743bba2f600f425081192336225c3ff843b010612648ca85890db607d205ed0b72336445c2e784a10b6638ac05e85e50fd6227c454918b108e1f940208e070f4a548c1348273233a) (ReplayFast.packedGroup 6 0x9dc6ab43ff90120acc0b28cc304ea33ca1edccad07fe173c00283db090a197425f8809056600ec70381650fb61f7c67c8cc3196e33cc97487150cc22d246e89516890b001401a83ff090a361c70387e3108618662d8892a890b0ffc00283c3078e12142f685f304be2a1c6a54485800a121401a83ff0b6218621ffc00507860f0473c8f2b109616dc6c0803b04ea49943ef92e90e9e187438783fe8e9f3cac0028751090a1d3a25fc4bf0e9f0594159411581e204523a2c273166e39fa395c2770b7e00ec93287e3108622ba38fc3c3078a0bfc9f944a3989e27e42518c648e3b52241f885b1218909be1378b028e13220c24c470180e2202a238c471141d156e2d8855a8dff4ccc0a28c8f122109be1378275197d09be84d826f21950a2e31a828a801b549c00682448863173421885e68b6b11fc291cf6f08f63fc437f847b1fe21c2438e8f53046e182c2da85231a82269c38088bc8e3b11ec2748ff08b4316841528b328e0316e43808fea8e13139c7fb46ff89b63f9a359c3012b5508de2328236898304ac359425184a24ad41654237898211ec924823709d241ca11bc6ff248603a411b45b585f216d432f92b110e621a43f288c519c222f211bc46521da1304022846508f6492411b826b04ea55fcab29152846f00dc23284c108f64924273924d05f216d411b870109b648fa380c7e1116e1f8c01b82f90cbe55446c246ff88fe2afa37bc0150e39009e01389288d8307c465246918b6259e200bc023002d1a3603a8c9681630594058405183e20142073c16501cd10060b284008aef01042bb45cb8736172a344c3eb1601190614d9564819f1904067429b854a0a6a33dc043015e162e0d881650b15038e0b280e286ab1c241aa4677931a2732326c7730d81192601e8c5a8c87010c54045f796460ed2003c229000d0c9e00a8326802f005c5b945bb82ca21322d7c64d140915262e08cb4811b11740468456853718ac2fe854904360e6c14d4549845216bc4dc85488b5f17f414b825e8a93152433394fd0c5652642d380ed01d2162403a8ae100e20a5c0a285af085a1ea46ce85050f325aa40b68ae70e7e13ba2d7c5991382578c4c34599889e30aa2b7c5fd2932273a2a4caaf0b8217f4114934f29320fd4392872f0a9223e42b88c6f099d1526a4c881f0cde0a3c682453185420a8c1bc426d888e2cdc404826d1a9513de27b8d67086a13ca27bc4f72946099c13984351f2d13de3e38435170113ce7b790a304da1f1a26fc5f70c91134e6d490c4899f01d4152849e8967084453f446d8b86363220acc3d0f0a3012081c4150b2e16340818628883b414c20cc43520bd040e08184150b3a165c3e744158c861fb406881f703d2125c20c87991ac2105420e89e2882b190c24b84190fda07a40fb80d1082a10760ba859d026510566b0858d0c861e6424b84190fda034408184150bb235949fe8d43289610746d18378883b1634a53859d03d207c42b7841d2d560de220ec1f10a9221ea081c49b08da190c3f680d103ee1e646b0859d0b2e163420e94a725f612cc31481030c5912ce7f2837905462cac4cf89a701ea10d45dd448f861e2f449fe446d8c86165c0a28c7688d30c2c3d594a88887194424584651a1a0f9c456441b84ee20321f3c85f09650b1e2d9865108fe4a6c0ef424b84964214828907f0b1210e4427424b884a01d400e824b20de10ec83f9071058e227c423881900ca01dc8288589203a058c3cf81490fa6090c83a84fb20ee0c441898281017a051408495712952073c288955f073a0e5c6968f56858f4214125906f087641c42e69011084a41fc2d985e70db64142125c425203a092c7ab907f210a173c808905100761b6ca6d893d1dc20bdc16a826908da02f481494b520e9092e842901d0b9e01bc80880750496421c828803b084a046483a907f0db6536c77082f708d2240c840424b884a40448428477291220f43ce9051203a540c83f41e1807a04620d6c2d5017906864f194b700aa015c0d6413b8c46092ca53810383421cfc08181e10ac615a439587390496188c310878b054a007432a82a3125e0c3cab9830909be04a409d821d123a50e4001844316c635644054103834215a439f87390496040c310878b054a0a8c14c86550836324c5af82c7091e10ca163c0a30dc249ac58241a18546092c310862303420f9c20d865502060b1c15284cf08be134c3968725132e27742568a4689a72de41b844cf87ce0a9400e86210c4631f43b9876704961e2c5f7842c8837188c152801d0c4224341e2865506e2265437f85db083a4dbc20d955703ee2b0a1f3c10304960b1c310862303421e2c152801d0532195415183e7099e0d74486892f26de1bfcaab854083430a9400e8a5b0341133e4c388cd026a1aac185830f09ee0e7ca5443e78c4618843c5860b054a007458c89ed16ae300c05f820f07ce028c3a78be90d221c044978bba87cf300c1f381cd2a6604bc5c5833714c10f9e31186210f160a9400e872d0e760ea44978b9911990b1e4d786230c421e2c38782a5003a192c16386cf00b21c6c151829911560f9c1a78033099e2dac587880d24ca00143f18db1111e1cb43808561154a2b421f3c3e72175133e45586cf00b21e2c325827304d22b4444e872d25f2243a1f3c43521890b1e4d78c2a8497040c31186210f16))) (q (ReplayFast.packedGroup 6 0x3d3c13b900885c30b9430e824b05c202f230ec2e310f918665678a148c1b19fc15345f9a6de01e22fac38d022204b22a0c19506ba1e9c2a089430c55000e00189c88a0f000c28345a780061b9a2c2c0031a8915e60018db48aeb000c2ba457180061f9a25cc003097115be00185a68adb000c2fc454b80062ac2047c003011d15260018d7a8a67000c5ff45318006256a0e5c003039514b600186428a53000c3e840078006001a293c003198d147e0018cc88a37000c61441bb800606ea287c0030c4d06ae00181aa89ff000c64344bf8006327a25dc0030cc9127e00188e0891b000c4744485800624d223ac003128911c600189388883000c412441d8006221a075c00301d5106e00185788833000c2b8437180060dc21ffc0030ad90fc6001853287c3000c29643db800614a21e3c0030a4d0f16001851a8787000c27f43c1800612ea1c3c00309190e0e001844086fb000c1f0430d80060c32156c0030559088e00182228403000c10041ed800607b21bac2d505da40ea1afc2ef04950d1e0018ca9004a34a2198c76b27310cbe0a583ac85d310dc37a42d383aa127a15fca370656291215bc3310a790ace00182110f850a461af83b0834350840a28290825b417c09690610ca2085c82980410342416c21c82b300b210ec2bb82bf07f6057c27d85c504961b4c2bd862f0a3d0ace096906120aa53d42e683dd025a418432890010b72085c829889f11464ba4159902303e6374423d905d09ce136cb2e824a8567085c8298041200206840969061178a55947a341fd88ee07f210bc4192002405c096906108ee417c0fec651155107ce1359544834301d40969061034203a47a3827720010686152812d20c2417c3288b1f0872416a096c12d03422b8482981fd10ca07ca0fec1a115c2085c829412d834207f4159886d0c4a04b423642b383fa416c0d0843b00ea417c00a88652a8e168cb2390410c922ce436d8589285507f621281a12002414c01d904103fa414c0d0821788f23d1a0e4cb171ab9068682081c920be400482081a11e8e00cc21290170b9e085c13490230566414ca8988a10fb2192c2e08e12856717f42e18b3104db04ec3164217884a326436d905a8393417c80081a11e8e00cc2d98ae120a610741f895130a6220f41688a290f3a0df480b41a18006400482f803d10ca03a482b81c925f6190403d90230bea410413688970342414c20e87010912085a136c4250f4610ec829905b00762ddc2e79016839303a4432803d2002417c97d8641016a02140e482112aae109480b87a32082173c2bb905320b600ec5bb41fda0be11d4230905d20ae17ec4038da10496416436a865f0fb24b220fcc54919ad07ce230905683d73d1c7b082ed1f5105d61c18ae916fe0e1c54b416585ce0b4c1748ffc8287319c5a68d7308e222ca006d1ed24120fbc8674005869619ac860400382860594006800503f21d940f587730dd6136c286800302ea50e20a1c14302c9074636a824a82cb0744a3f800503f20f0c0f583c5078205d42768135025e351c0b28ba283a351fc006800503f20f0c0f983c50ee60f04001895d287258c4286860d09c2138c18585770ea603a44998165875631220a1c4e9000900360068165000a07e43bb81fd0eca07ac3b980e908761bac0018175093a143c626411f827611b2054d4cd01510036002843b001902a62d982691b2500362128cad0eee07f424e800d199e02a408f85d519da192c66a8163194e211c2d99518801b07f43bb849d0eca0034a4c8659015100363b283c50ee60f040068de31ac609a403b86eb03a238ea006c425195a014c006811f1bee37940b18d4b0b6600cc1978dd2801b10946568d4f001a047e0fe8777093a00140f9877300ea00742ed80a915b6170cab485fb0b524acc23640a980ea0e42006c075078a1dcc1e08d692a4209a403b955b03a238fa002c00d000a0acc0b28cec800b00340548d351c9a047c38f8e21000a360416a95310fc6210ca808b790a9502a6006811f1b0200140fc81eb078e050c2b78e4d1bee0bb40544143800a025c006811f1b021d4479582772b763cc415b8e2105c20312006c00d028600346a98005012e09b4645841b1ca109b604b800d1aa6047c00281f903d60f1c2b78dd32d8609a4797400d995a173c002826d00e20f6c1598165097e202400682ef19f10ade1e183c52a7109b665685cf000a0f141e0826d05a2003401a84790fd610d432582792a421b3403a8986801b32b42e780050cba12fc40482b300761e940b287db19f232dc40c8313001909e62d893d084db0f141e08a3128fa047c1e1869d0759047e13c9499023e00147268d5316a200ec70387e3108618640a1c2b302ca32f208fd501000a09b473c8df71b02099c01d92650fb6200415b865d28fe39e46c082e7000a0f141e081d129563bdc0af8143023e34d20a1c3c524f253e47988d470cb6050a15bc2e71bee32b471087f106260d1c2c282b684db001413680db28fe0ffc1e183c50cba12fc1848374828f540c21b814687ff32b42e783dbaa42192c3f5426d84f2182c1ed826d000a0ffc24287650ee61bac00186db086e01dc4f84485878a0f044dd43ff878a0f040388075086a29421edc3c5078212fca3e865d061228c403889dc84db025c3a2826c84f30f6c1ff809704f21d146c3427984f2) (q (ReplayFast.packedGroup 6 0x1d424289c10cbb2b8421644df852e13e405583a905364ebc10982a5093e137c066851f064902ae2b488bf29ca084c9d6801501562e72321d41514621aacaf2460989f2011a144c17904920a222c1c13b176614b609d8a568a3700fc2bc80e91c4a54fc04183868a2b08649e144958da600dc17c84c51b8e1f842c188b72aa9121e5748b910c1e2e3a235c2a5003a18e222ac4ef07862f4a213c7232ab50f6eaab805727fa015433d43bb9a8615dc69e439b8032007c2d3807886bf270c4e3851513f50d561c3821d08350d1e185839d07b50b16aab803d13c654fc449830c85630bb41af4225851e0f1c012860d0a3506ae2018a1d0213021ca03410194aa290a070c6a31911009e39e83010e76038403a802713d659f4162839b06a61a9c24381ab0e661ca43378101056201bc301410180ea08ac153806f18aa0aac1dd894d2d52190c22a8d4881c31cf439d872915ba19bc18080e12aa6568c39e873b021227aa070c10108d60c8433783012b461cec07081098ade009a070c1010cde0c0423583212b4615bc080846b0e761cf4180967d06a60e6c19080e1090e1d6408484270d9e1a142418ab6821304245a9899f109e269a084cc0f0d0a2ed2080c6a70e76040401383010e7a19bc115894d12e62344b3e41018cde08ac26786a71319038633786c908d608ac353898d05a5009e112866f0602009c164810108d617143998729092a08ac94192b501c20b34010802500360d1c63781e9173631fc0138301020219bc164846b01c217141158225068e33043638be5090e04221a3c43b0ead089618080270e6603840d58225052a0eaa112c34707aa0eaa080c66f0602009c16682c90ede040419441db942a282c19c8a0682132d4c2b340e18602009c0d589b6804f1714337822b044a0384235866f0602568c39e802702124a7c162802500361714115869d07f6076c0aa8c7d08160d520edcd330d96165c22e849707210386337839b0b8a08ac0ed40278cde0c04165802706020e6c1a985c50cde568c39e87330e5208ac29682a701c2339415885a90c12138402d452d8b8a19bc1158225929a295a013c39b0b8a1ccc394866f0456009c11284190d8e14b42ed4225845619bc2e285a90e521ccc013801906020e6cad181ab054e253411286df06420fec0f680770439009e0708026890f02d40d5c66f04aa0ea41d082cd2a8e09541d081ab266619bc1d482cd004a157c39e87b1074e23640f4952b0526295c15341ab8cde09541d483a105920b340a9832904aa0e8433783a9059a00941648153090e06ac306822b0d4e2562306c28d04b9121e12a83a10abe19bc1d4873d11b207a4166822b0592054c01286a706521dbc4ac825d05322aaa12ac2550f1615a4541848728325252243c56904aa1e2c541855f0f924eac19442558ad24eaca138487039a49e42af8137275e539412a87ac890f4eac3378487275e559400d80430f92506419482ca890f4eac337855f0f92121cab2801b06520b3a243c487275619bca0a860d186513e639787250b820abc10083712c4d0abe2e0813b0e761ce433882af24de19da157c6710e761ce40e6829b055e04ec27687a70e761ce45a288031655105e0979438855f04ec334873b002a170439c869d1c2619742ec84c909f219c40e684ed055e1a6420b841305a51a66acc814329810abe0e68015055d19dea0a8ceb054d13e639d873909f1197609d87a70e761ce432e84f9825e13e232ec13b0b82384c34e87390e761974338c76f0276170470980e9007a50546d2465d802a07349378d5f09ca04dc13d86f900ca50e22abc2a5003a253229fc5210cb914b64a682a685630a041588972851f0a3cb2144f98f9221c4159400980124bba0f1c00903c51366004889888d71ccc394820088af1a64354898c86df275458e84b1167d015e02b93fc821f478486182e322e90296152846d0bf610f402c80a50192570400e806f021e115c2118d9f06de14fc281837086df4e5c3a6410f88da17ec21e80c92b825374205810f09f20d8a087c45117a502962fd80c929ba11b421e80a50bf6159457a95690816043a052c2a308da17ec21e80c90b1202949508371184a0ec41da836915820bfc33840a588da17eca6e80c90caa14ec0528d23093a102c0878af486c731546ce41818d3e11aa061c2a5003a2d3c33b955b054a00743e795470b1217ec05a85a30bfa1afcb0c878f0d4a1b9415186a50d7a1ae4995870109b21afc35d96190e1a0d8c1b7852d0aae0b4cb1f84ed03023454061820513bd14b6b7c87ed092e14b446e4677aab61af4152801d0f9e16242fd86bb2c32170427386772c7e1c56b7c92fa8cef556c35e86bb0d720a9400e867710151c062b293688dff06ac1d846f58bf625ac08c401384ea004a375c09f15111b9e13982f31191162e02b80550b151a463ce8690823f047c312469f8d3e32e4913446b88d6488a25fc62b097e37fa332ca7d15de2e5c3098ba68cc33d7c23f90c68b0f5aac2c3465da8420a9a0e5c6d529d220520c1c19503960d72036c8c1030601b2090c21100e200740fb805501a20482159c071003a01ac03082b282a305441088dab056519664c28f588c931bfc22343cf9f3a3edc7d88fad079e3de2289c51306ed190e49786e48c5f2a844df46279b3609c413b8ffa8c3b1e9454742e5a0fa) (ReplayFast.packedGroup 6 0x11e03a80468153109457080a7805225bc21c91b880fb06b43e54029a3ae01f48da86a723ae4484054807d236a1a6496280a700524304a448aa9108a12a43f280b31f664afc32040b380fa46d434c92c5291220ec9488029007a1bd429591c5298e451a054c64b00fa46d434c91d7258a1824860407da18205ec020807d016602a403e91d71f6602dc8ec88290e2210ec5e291bc816f00a4a5381030066475c2d9817b087646f42e683dd084a192c62a82990bca03bca099121113e02dc8a3417b8206192c03e91d702f6555c2bb8425237a173486085b30bca227c42383ed07c644840b1811f23890fb6860912100fa05ec2bb91bd2aae1094081864b23ae16cc0ec889f1152211c3f281631b263ecc31391c487c720a404383e282f701dc01494a68153040c020807d003a00a431e80a907da00942228d3c815305ec7d991d7218216cc081864b00fa15dc8de81a1085e1734054914687db01f4081863d008200741f6849d03d203545cd43ed805211121b7c01d0aba1ecc0f489690aed05ee081863d00fa189cb7c855d0f66501c0908576820705ec081807d003a0fb431388970f2e126c4f182a706de08641f1808712d10fb6860807d02063ecc1f6914704d20dba1f6c02902f6040c03e801d034201642bb853106de1284414811f0bfa07220bdc10300fa4f22081c07d072210ec0d081030ce20f8a081c07d0acd029e03e91d70c3246d408190c10b6605ec31291c507da3ecc62580a702f600a408190c100fa18648da83ed1f6609a4320ce13228d0fb644b83df8876077e338839082f7040c8608619236a0104325817b03be47141ef88970c82109421d9147237a099c1f691a708c6240c8ea43df82f6040c86080291f6609a433b914683bf040c30c867e82f7040c32a8619236a01f40bd8ae10c4e11b421d8fb313a61bec23e856323a905ee30c91b500fa274c625869f0ffd040e08191d900fa11945e581e12389040e30c91b502f6010403e956523ae44842e790c123b218648da8627238a17c41ef82210ca216b403e8029228e0f8c3d089d7271a196cb5591bd12e210ec081871082f743048eb91d90ca216b403e8fb31052275c0ef817b256e17b403d954b228d1a9e8ec90c103fa448230cc6190d330fac03e8c5108f207847d9461980fa27ca304caa9224114aeb6b807d021200f401486f5258a00ec38e883b25221a6441e879d23ae448455488df0c961b341fa93c90742182203ed1d701b603a48608fb30c3216cc14d914704d201f435391b5258a11e429546a7805201d4a534619a18203a47d9803301b6475c8ec85ad0ca22f2c4148c27238a0a5c95b86188d334714244849b298e1a6234fcb331a4a159a34cd417228d19fe08f91b48c4f00a408c8075254d18660a29146836713b404041a9835206cc0f645138c4e366c8078269204d0dde289861906ed05ee0bd95228cf707342a78b4c8ce318949bb84968b470e2450b41b7836e14a22cac13b0c51150e04985431a81107ea53858d1b39011615292a70b2a163402285a32a8e046420f88830ab912ce9e7804100b212cc52e856f0aed0b1ea91939b058d19a61c68b94835b0bbc0d6463b85ee0c3c6d38ba28bd72b8c3fc84d28b0318ac683873f008d046602281188ac3550430f860284a71e3c31d417f924e242a075cfe5158d020604085611e8a17ac821904f02fe11ec82584e7049603ac824417f9ffe413c2b08f4502fe09ac593902082ff41342f5904302fe17142b08f450496413c3288253165a412c2c3959482ff15847a285eb208605fc95345619ffe0204827847f209a16b4328952303be1f742c0856129b117ae8268081209e3ffc0fe90148ac317ac82641fd886a07f2221c72f0401020680a8fff0102410c2218669291220f43ce8841111a517ca89803b209a0e5446f864b0ac119a621a904c8103413404085eb88724122040cfff0b8601043348ae10876411433d8f450c8217ac810904704ce41043388081202919ee13490210cef384c09d8e1a8cd32c747ff904d0b66010403a843b003a19a46c98f450bd6551c3848b328cd310ec8228fff209a16cc3ed87dd108e1e74a8a864b0c4a411c0b190148ac3412436682d10da6092c6488a3d1292412c820870f071a1582221c46108f2411c4328f4482ff413c212904d008210ec03a90451ffe110c7a2847f04ee05fa221d56503c24084823826b088505fe822904d209e1944221904718f640840bf88ad07ce1224599451f86a60b82129c67d209216243698b2f01d703ac33e82f7061e19a2075c4650dda411a00dc353243a021c4bd859f0c1a0b34ad1851f0036054c07582528ce3118c233904b12063d12334c67d209a1624a434643a9ba500a290c4b506e10b0eb378385031a0b0c2d4825b273105662cf81ef03ee0564001825b06cd137e96684230bb20c92200c33d18010f1e1958a1a815721ac05542558a42133a055d41501560ea451c40ab8156190ca0a856904aa0a9c0d283c7055f4eac15788be878f53941e3425582765ab49d5825506490f1e194867f03ce07dc93b84010f91055e3938731040102ae2b480ab12be505451c40ab80ce190c27c80ab07521cdc14d93af054a199ca7e84df0ede19a40108157078e0c8a334c643054a53f4333941509f202ac1d484df0d92084c33481ef19620c8a334c7370e5a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe441802d01221fb2011c02300ea00740eb802f00ca372c2c4932b10d613ac27284ed0e9a10f4206818b050a315413d87ad01f603543c882a3052a01e41d9823d0e8e05142a780eb0ace2bf4050822d1ed901e61b285410a9e0b7c03c40d589da13ac1aa8779070a124cb46854f00f3208469f402383ae00bc03c80cd01aa008c02c823e81ab00bc0eb807900e20a8406a8229045600546e5858926562a9c275869d06d203b437140d5805e075c03c85892c324cac27584e50f321d346a081d7005e01e42c484e50d2613ac066823f09da4cac6e5872328960a8403882a501da088c20d893b173a0a1466b947b032a09446088b531b2101e600e817b01aa093403c417b803a099c02c80790b1214c40bd86a10405099e00e823e83af0f6c344813d06be102403a843b04ce58642c4828910d6138423681d705d6125c27e84a285131a2409e84090b120d7c21d84250d9a138414444098d1204f42c4802f13650d7e01b80330d1204f42c4835f09ce3d44349869d09c23d340408f531b964cac21c8b8d131e0b9c16a801f1e86568c1288547186a238c27e84b31e950d7e01b80330d1204f400086cd084a10ec7a585891ea617342d985e7113e211c20484fd09c23d32144c00105120bac1af826709fa16b432885cd0afa10221edd677006e31a21bbc385076a007a1afcf710062403a175d00700623da2144d00d00623dba133cf650062401209ec7891ec600c480141338ff62074144410f8c72334203ec07d021d04961cb8c748217597c01440e78bf616543164091812207b204ec6bf142101563c28783162501363e384f304ce09cc7cb401f80aa007c0ef84cf19fa0e4200fc055013a13b444a801f00ea07d200fc01f00aa0274276889509d2138c0ef804101ce133c9fe401f8082077c04e84ed09c613a444a80e7002a007c02c805f0df2042c1ed804c821704e45d1841705e9013602a8015008202742718059003e1be402f81df09da13a444a80e702160274276889503be1a8c0268377157a13141af410b93b22c842538b3481cf1d2400a8171026a04bc03084d5026614c40738ba3170a111c1758a89167a154c5a3409d80aa0104085843b00b2158c04e84e10d8a01e2085c04102160fec2e28562821704b402a81df00ea01dc2b1813d09c202e61c88c4d1596142204ec4cf00ab142c03b81250a160fdc21d8041002a027411f81f703e201542b184e109ce169c34986a5265623543a6810b1a8202e211fc4990bfe127204ec50b024a04b409e8015008210ec1fb82db284201d40ef89151212530405f84d1254a4b943bd879303e207a4b198563047e02749b644d18a160494096813d002a010421d83f705b601d463f42db9122268c2688d3c827b10ec03a81df0082481c90490cf23ee00dc50486091a75049628583f70876077c020801509da138c092856d05b6220c69e8c6f0c7e57bc2aa813d2c4235049618447185a28222aac50b0876005402082db1a7a13b4af783f709c6220c637856d024a01d40ef8139183e282430c8c2c85b70054020850b08760fdc27684e30ada04940ef84e90e9201d4094812701fa55043248a0915122cac6388555295e483c16d86648adb125c38480fd18e50496031812502f61c22285c50b0ada03a408285628adb5164285d4a70b8a142c27485628a17529c2c885c50a16077c3a4856d240a483c7e2920d08fe10e4509456d8ada11ec23e8fc88adb17e42b692131c5a48222fcd2151c5a482a2b6c71318bd142e0ef8041002a0a9495283bb15961e3c03085f92ae622046b543bb80820a9431e83ba89ab01840bd420387c6272c3f68d5d2c6226320f7c6c50aed077e5708041002a01d421d826d05f6135427381df09c213b42e180150b4207d434e80c308da570470d862683bf01042e180750876005413682fb09aa139c27684e103de077c366820283df005443f850b0df215b4ab481ef03ee1f242fe80b50129189e39a867a89ab0054020843b00ea09b417d858907bf22540fa42fb8c7a1352136c07507bd077e21d807503be01d421d85c30082005432a84d50b42189c17d826d0bfa2d1405a80c3199607d4014844b067a01dc53646278bf64b2c63d8b4489ab4efc3d98d3d08da17ec37d8b2509aa255a30ccc7b088d06c634088ac834f005499e8087034e06c43d6802d110a0a341114609aaca12da2d3ccc1093219b433783bc8ac70c3c44a858911c9131604d804d0d4507ae37484c4809b3f1c7d48f610b66013427684e1025a07ac7e08169195d01367e38fa90db63f2c2c4804d19e114ae1408242809b0b447e38f611f5221647de867d061e1f5c2958f7b0b9e013432f84e31f8114ae21c8fc689ff04b44ef82ed05ae42aa222c6af088a26c487f444584ea2a42221c0711a020de21f6c685026a18ca1f1c24d09410b360b4882a816301c4058421b8e4a110a0bdc5a70265027604e86ea816f009420382cc81671ce42c480b30bf601d42cf858f0e7e005466c82d2816701d403880a30e7e086c39c896b0b1a02cc27f8a38816701c415280a90d9250e417a80b701660c2205bcd8b138102ce36483210ade367459482d2815301c446340a3827602a439c85890ad202cc05b80a3016a244c4f88c41095e30ba05bc0b30ad21ce42c4802901521cfc038821b0ac61054322943681671ce42c4813b0e7e) (ReplayFast.packedGroup 6 0x372c1bb947b0399023609d86550cae0f04a01830706d6170c570862d07e21ac403a801d2b8212d4270811f09ce1cd470d83f90392039c03b82a313d20a6432584250cfa01f4305806514de0da41488193011a27a40fa844b0b420edcadb83d1067a135441787f704fa09242009391149d023604684d50b41059646392cd18990236305808103ea112c2d095b704fe14dc01b80ad0b6657f488f407d80fa0b64046816509fe1cec315407d89da0abc03a807c855f170c3f7421b85420e420edc4ff02cb059404082f305ba42a2046c2a5003a0b442e1821b011a030c5a784e109ce13b43e781db265617ec33980e7055e073427f854f02ca3052157c2a328f5086e152807d85b213a403e926301ce33bc23e8090811b195c32a82a5003a0b442e183c109ce086c23a84e109da1544629931f0bb20abc310808d1a5e059405a80e7182a118c6d7455187820b4498f84ed09fd07ae2de81ea892716f4249454d8a9a318c99085508b2b3f946158fe5085a0a945f195d505a603343f6863f0bae24040388a692cbe317419e859302de5aa45e34593a87200a22c5c60f1791161e18587ab12ea24122c1c68f14ed01563c38055162915f611b95c682ff242c0bf89208217166c0854571825e02aa084c0e9021115b62c9874c877b13b42c4425b804e5682101ccdb191107261de8d54801f080c1f193c7001e096c0e445698ad211fc23e91de8ad33ee423d8fb48aab100c36d84448aa71d4cb3145479356431a2a0c2ed05aa40f21fac30f06160e5ca5441db8bfa1f3c1fa40fb952a076c19d80fa88031004529453d80522874a1b45399a220224b514303860630da29bc6dd1ade2c22298c4b710b61a8a297c4b729021a8a291c3bd18dd02366608c6f2716023228fc03329c50e7e1cf899880db04bc03644738a6e14e4239937a8a172d3454c44fd9fd63dac0568f7e85c3102c17044f38c5613e405a42798b9e09e210dc21b08e91356233847d22c209a4875441f86f215a409d841e839f073c94196a91539134616b8313048a20141a140b1816258b2262c3e3093912f62c7859f0bf633020bcc9c5096229ca004c1790de60022259c91704ee2a12251cd4327fa16140ff449989461264253c40510cd128e92c843924ad1266881807724b21264918803b23ca44dc0a392568933479403a84250aee495c202923d24b2124c218889f1152211c3f283c9049644dc0a488ec892716e499d445d80e20a944aa44418a463fd2217c39d0ba50b86338843c85b30b6417042df816a0d7216cc2df05de0b6217eca791496289a15bc2fd056d0b6e2e685b305b5107e34e8586882f165c3fe40eb8d2a03ac13582771f2910269fb936e845708ac194400d801a3f0a202d43b0cc600a21fdc43508ee0e520d1d4e503450a2600a828883e716e40f9436f80e20dba107c019041d04f6344813c8143167405043f78876107a1f3c08b0c190f360138a70811f0794360402183e2023a00bc021002d0146021805087770cb45344201885e0f9a0aec15d04010ece3b3864c86df07a42b840dd840e03721b2c2d11101023e0f2808e845308a4298435f857a0c8a1abc51f05ed0bae1da83b106ae0c2a16cc2d905e23ff216fc24b017a0b5c17042dba99a0f2215fc97d218d093e1e084c88123093c0d680911ee50ade5068b2e85131da434b8b9e8507039c21e423fa54a07520bec0930ab902e61528045803a077c0738041008a0de41c8940b087601dc53480b900520cec57e88d70ace068425b8b53074602d205cd4c107ee0b6a022c1df01ce0a64151804505a607d42d083b7089610ec03b878511ae00a40be80b9106a20b44f98c4709c21ee43fd8b5d080a50ec1388d50808b0a8c0738acb003a077c022843b00ee0f9497287b3034253040fb81e1065208fa022c0e7254a1e2c31e82a305322b2c02081df07f60eec1f1858f26de018424e855d164a011420f81452652583422084bd047e0a0c4cf852e85072eec0ee8439134d08fe0148b5303b908f68df86d32385078e51c802883bf372c0ce80e70b12586427688b100ea10ec020801d07222bf411f8d3d03d2128453481df1b2e0cb42d28bc683bf139c2768081022231b4563419d8b1205de2e294a681cf0a241518ae1033a10ec57083f901ce0a24152864b05060bec599844b03be0e2462f414b8caa0dc42ed84b481cf0a242e1899306e2039c1b582a3056e386ca6e81770faa372c35e947b075a0ed460d82a9029605ec6cc82a506de30341e58831178e1adc251417795c20a24151817700ee530446b802882ef2b8414482a5056e53742e1862d1c360a64151864b0506264c1b880e706d635dc3648b3303ea56dc03b83b7077e112c0fa86751b320f344188835105a204c3fd8c4713e629a45e38b5d0fea0504aef8bed03c60aa40bb823c856f04ec144c28504db09b41bc428580ea2b82107c025010e180a083c64b020e2e5404f82a31706083c09d8ba504b220d43dc8299169602fc6a84267854a00742c14251992a29ec19c8a3e842f020417991ac834f0bb41738216821300f40848bd50b16069a0a3c5b1028d09366118c9514760ce453c422ba67e1b0c5fb417b8a7a0adc15f40fb942a0cdc55a40eb9fe609a48b340d5847a1c2c22e40a18b1a165c63c409185b23d7203cc0791fa600cc86f40798076218a02bc17100ad)) (q (ReplayFast.packedGroup 6 0x28c20e84e90ad61524316876700fa06e40ac406d800e000c141402b800e000c14182a3000e0a942c48a39118e003c32a8003003a2f040a596a90c5a17ec25e81f5189a0194035802b1a9a1b5492184671fd500ae14c82a5003a000c007862d097a1d9c70d80b51ada2e1cb5e807d00560c3a035c007000610f2015c3210dfd003e00380030b8610f2003c2a5003a003c3e7865500060b4c003806b0cba00aa035c49d03ee1314551402b85a6000c32a849d054a00741f18029054a007400787cf05463022007c003054a007425e82d2800f000c31e86fb0f65000e09d802b000e003c152865500d6025403695c11996000c00e865700f207142ae85fb049e1f3c18782f711e6078a03cc6570056001c00782a50caa01ac04a93bf0006109400e80790532163c2e092f90f9e022a04ad6f92a99022e152801d007e297409783f7199601fc045827b08a21152045c12f07ee06d4a168a3900521c0c2c19599071e23ca03fc55d01aa07dc06887ad064501e6015800f00d64efc152801d000618b420b827a80d757040018b668057000c09d95c116ce003c09d86550006001c1fb802b26560a9400e95c1096a1704a6e86570ece01ac44a8d270ac600fc05a84250c9632cc151829900ee2b4497c88c70a160ca429d8b6480d732cc42982a32cdd00ae007800307ee195c09d94dd0caa001c152801d06e200ac2c785c10f9e149c151863b007e4efc15280b5084a0074151829900ee4be410e809502520c24190802e8057003c00183f70cae04ecae082a5016a195421280070c96386c31685fb082e15740f881e903ee0c9c1ec966f18aa58ec229854f030644ac03c91ef072a4832001c00f054a007420880030caa12ea011c4a102a1000e007840b10ba001c15280230006332c09c864303ea168422588950702041a001c023001e5374205841310ba109400382a5003a02d4015806b0b86170401f82a3043a029430d800303fe01fc1ff400392c60c242ba808b1946056c001892509dd029604a82d103ea168444a8af3000902561c28a390e0501ae007840b0046001c208802b054a02d4209885d1c3601ac32181f50b4222540028b45009a09cc49f88ea80d70a9400e89630546007416181f50b4222544c48b4506060592015c85d054a340409a8643070a0f7a011c00f00ee003c0118411054a00742bb802b0ad6337c27885c10a061482015c00f0816001c01585c1061e0bdc083402b801e53742ab82a5003a104425a8e1b0aee102c209800700de297414c802b00d6195c1b885070a0606e4278406b801e104c152801d14ba001c66581930aee102c011956910ba10943258c59191a28cc01686c901de185c07f88c705a22b44040844f023a528c595402b9ada0712011c00f0822217400382a527aa133403b94dd003a15dc27a84f10b82190c26485651c3612d42298191060d003e0078d9d02765702007c299000e0a8c152801d10ba5aa402c800f0b1a164431185c30b825524015836525f2008caab848f0aa5008e151864b10ae008c31d81350665008e56880a700d5003e00380592d52217414c82a3054a192c57080230056003c0148ad1014e01aca1b965f02762b8cb5b8265075d01ae035885704621bdc370402b803a02d44f1836f02a1003e00784f70df9008e32a82a5003a17f497c899b1c3631f422f400f98162da40ee40078276003c037843b054a007405294dd00462174b5480071526328c015899105320d6c1b8402b854a02d448181bd09e1001e007806f054a001c0db80b4800f003c15180232d52217403b88c70046003c052806f00ee10ec152801d000e07940f4802b012a28cc28182a3043a06a40dd84f0805707a4011800f00ee10ec152829905460d6c10e8371035206ec4bf4007801e01dc011885d014a10ec2278b2b14d25aa4205806f084a01641b582a5003a192c1518a6f181a07b405d807f000e034c0fa83b7178e56dc4f9802b1a5608ec2f5407f854a0a64af84023801e5704052806f00ee10ec212805906d60a9400e864b0846126c2ae82a325f207a40fb888313d214a406080d52ab64cac01186b100fe113c5348c0d1786372c1e5947b10620aa4409831d178d01fe2c486cd00fe372c0bd407f8ab20d740cf84eb0b6615ec44f88a711524a2c42187e5046a2a6c16883ad068a0fcc03f40d5918e113c064d4c100510306117898b27f5003e02c871b02420a9400e829901aa032406085c3112e047c2bb8041001e07ba090c2a5003a0ecc24f40c181aa5aa442e865705460164152801d2b8211c4060810b13c64ff4aab8631118e029c2cc410b82420542060c2990cae035406482a300b211c497c810b09de0304278410b87620ed42b5880f0bee0c0423940d58cae01642a587551b39032609d95c12d52140c282955b054a007402c871b2a92195c14c82a306e24be41e183f10b522b8406481870392350caab89e327fa0bac1a383ad1462116408580d5089d072625282b3070e0baa0bcc5b31021039e0bc8a6280fb01f40e6830b01ce072409d8d8b171907260e481cd061601f4083843b04ff01d400e804105f5039e0e6830b00fa18ac073846d08761ecc083c1070b41039e31582a5039a0c2c03e80e7171a12b44f041cd95c202340e4c07500fa18acb528afc811b0a8c5708075003a170c273813b1c36570425a808d0186) (q (ReplayFast.packedGroup 6 0x784041855d1899025600182a50a725534b514073854a18f424e81a1012a07dc0838329118d00ce09c802b1b96074c001802901324a943af88c7085e08bc1948325006607dc16086b300e602e41c540998052372c0e988d7005200ac6e581d300060a9456588c703ea10bc11783250532315401986b306360224202957f1a2501ce00182a50c7a0254972843b069900ce00182990a5d00c6014899f2b3100ae057811f0066034c00189a700621e3c04c80c700560494082807305da057c07b8838813300cc0698003134e00c43c7808d023e02bc152812f007e015c0b985890132045406c8257053a0eaa063c00301a600c42138033025242442ea8053134e1e3c366811f020a02bc0af900d09a2046c063858880630474018411ba1663e9413b9198806302bc030803301a6000c4d382290006034c01989a70532041415183330056022c01890fe8067052c08d8033020a02bc151806105320474114813a8297046c08280d30546001c0018acc823700cc2c441158aea03649a7835904c503662ba80d90919031e1808124806700cc08f80af0546372c1528779083e0cba019c2a3023a0414199811f05460c140158003029600c487b402b823e034c001802b018e0c1401982e4818f00ac08e80d3000604540638512822b04d405740739ea609dc841402b823a034c001810d00e609dc01589a7018e00cc92a40c78532022a015c00300e609dc1348037021a047416881050c9616cc01584990daa072c0f585cf226211a4885402b820a0f243ee879d0fc2206c3f187bf0fb6200440c85b3000601cc13b810d05a2047c1b580af02be192c1808033018e173c2f186d90056464a063c00304ee057c6d9911480e7043408e80d3020a000c0398f8102fe031c0198f7e818f04341688f8508d21b540f58f7c80e7000c069877d020a2a6c3ee879d006e047c1b580af0c9601cc2e785e303961b6c06383011fdd031e0af82d115361f6c40c88010fc61efc3f0881b0fba1e7432585cf0bc61b6401586db1f4501ce00180d30efa041454d87e30f7e00dc08e82d1023e02bc0af89a700e653bc7d24073821a0b4418084691fce0aec7f5402b806e03c408a83130fd2360c15a833f018e04cc416802a8067047c18082d101a60414057815f01ee000c32580330efa3cfc7a18f530b9e0c4c36d83430bc6206c45240338006192c13b8033203601cc84140f7800600dc07b827702a236cc0789133059a046c189857f17510546001864b222a01cc8cc40f7806e000c325877d291a03c47bb8fa500e7173c36d81788063047c18082d101a60414057815f000600c40a582e507b63dac857807301e2046c3dd87bd1002210407b88af21e2138486e4031a16640348488f6f01e20c4c018811b0f761ef4400884101ee22bc87984e121c1052e0828dcb0872001a09dc08b066504a68738fdb04ee48e2092c35325c604861a98224823f02bc68080d3020a000c22280ff000e10e4351411d815e000c67f4105820a034e06982d2821f000c4584105815e0414250810705a60a646104105854a041405780610452041e001899e815f000c152955701fe02bc01f93fd00b2047407f82a3020e2fe40144107854a02bc082800316a60a94057810500ae03fc14c82a32aae000c12e80290d46128c1af88c6815f03fc15282a32aae000c32580af058a041c0878007118e5aa408f94390d5a04f45fc8b532a96165c6ce8953145608d413b87dd246a49543489226823f0a9415180ff021e231caab80030082338a087c029020e0a9405782c501fe0a64aab80030ea650dc4cf825d028a023c092830d2b4a49c4b2f4107854a02bc16280ff05320a8c6a1955700060b44083811f286e043c4cf411f854a03fc0018d43054602bc16281070051043e66e954b04ba0d5c52b8636820f0b4451889612d5250e45a982e50e420bb416b80cb215d02be07f82a505320a8c6a195570006041c08782d105ee59a4b5494390b2625843518531007a02bc0558636821f03fc151811f1a360a9415180ff023e001caab8d43020e043c1878299003a000c56588c7133a174c194803d0082097462c842d0866080c38d81572cdd047e07f811f286e00a208fc0ff054a350caab8003143a100c29a803d005204765658982821f0a8c0018a390b262bb4b548a1d0596167caa5410781fe0a8c18381db14720a9414c955700062bb40d58605143903fe152801d0006094a06ac36b2cde0e142d789e706da5272069c63d054a0252061c0f5086a269a052c78f0147000c11f408d80064a92045c587061d01f607a89a716a6051c0bf4079803a241c9b4949a80db17141e6406b800618aa015c2091175003e60286fd1812053c0388007187a0ce469c835f1812001c03896cb2791001e60486fd000e33fa001c00700060a0c09d800f00d6001c2768003054602342e084e100ca010427382a5003a57043168e1b097a16842b6802b079a01b405a867a8057003c2e08e1b00d600ac00182a308da139c152801d0c5a12f42d084d52b8212d4061810f1b9608147da84631f5d01b6152801d0006003c2e0862d097a112c2d095c1096a386c32b86550782500c1e696bd0b46007a015c077000d003e00380770b1201b4015800f0cae19540038003054a0074035804104fe00a40fa8c4d27e221fc37d8d0908c6119c6b889131206) (ReplayFast.packedGroup 6 0x3c86a90cb211a000c85c8147006a13cc7b0408b8042007c096808b0132029485c4099825a008400f85b30132027c8cf83c90fba1e7489384390471027e01084370b82000c13282d103b6384c0e74099a3e60ba48d6408b825a007c010808b01320084096801f01e6027c052d0cb0072051c846409f8b660b3204cd1ad0006007c68384f0811747ac86682e92349020e0318c3a80eb0b8c8bc4071922e12cc18c406784ce0a94abd406380562c7202fc00f06f1017613a82731fad0156328857b0b5a1852025c58b179900be32883fa801f00bc007961904a900be14b80e9005e0a9400780750e4612fc2678d91088e0514b0c8798805f0a9400780750e4612fc074802f00ea003c0ce836b0542165414b814500ea5a8c0ca800f054a162427581d700fa3642017c36b001e01d415081df0b2a2f7c00781df00ea0a946c880c31855003e017800f00b900be017804b001e03a402a89af01665a8a02ac0751855003e150829701d200bc0388075001e10b402f82a50152020cb5494390d1a10840a294fd16a5012e267802f00ea0a94025842d034203a4150800f163a18ac4cf404b80ea01c415282a1009602a40318b1d00aa31045328c07177e310c22e8141071221da02ac0e900aa0a8403a83b9082a01c42c982a50f2a0a5c07684cf019a193c5318c05131e2d6461e8c3f177a226c35a96b5105a13645f586ef0de226e461c85072d2e4dea031c0a900bb00bc053404b854203a4076805f00ce133c066807500e20a94b54805d0b2650e46ae84211282003cb588b531b1100be0318071054200bc51c82a101d200bc03a82a5052e05b426780830f3218940a2804b08ba2d4a031c29700c60a84152879501d200bc03a8285099e020c045804b08b9022e03a86a316a603b41ad808f03425aa4242404b805e012c15080710956235a041c07117f1018e15080a9005d012e01780750542003a017c0e9054200bc03a80710b26012c15096a900aa50dc57d8b11144a0c545a040559f6e134c14d8832809710e4014402f805e03a4025402f80be01c403a800f054a03a40178981020500be0148075054a595c038829709da00bc5328a2114ce28b41a589130c6a09dc1348273050e1014369829b229d00be086820d07a620c43e2816b027e03940768223008201d403884e30b26133c491850d0ede00ba025c075001e012c04082a500c6064c0418b1f12962c3459080551352529c2d585c500ea01c4510820d07a220c44098861163615bcb54813f15ee4e0ca2783610695020e142807104260a5c00f8075001e0a94072899f091a04fca53858f0b8a097c3d583a106ae121c5c88b8f146a2dfc5d1877f28764e0a031c07100ea003c0258063052e02042c996a9089a01d40bb807501162b844cf406380e201d45108b0d1642218458d96a915ee50dc0b7404b80be03b41b5804100ea089c11896a702e9008600f91f121a600848d581a7003e47c40258fc708f203148694021803e47c40258fc721a6018c01083ef2425018e00f84328043012c010801f23e23f1c23c945f21a5012e02580b5003e47c4031921310ca480423091ab013e18ac2b8808280c7026400f91f121a611dc546810900c604b204fc099007a012c0019213151a001c30f4099803e10cc869801f23e2517c23088652401025e2da8119046d020e8d5812d003e47c408990d28097007c04180e90095020e8f880e91f8e11e406d829b22b22a2c869402180420132039c00304d9012e869801f24263f1c8f8843307dd0086869810900060a6c13691f11f8e11e402580210866544a010c03f000617f48d5801505a20b541779183242a008493c85c1070e18ac63585710a31018e08991aa806700ac1528b2b16d22c72011c0070c960ed41bb838515a1001e0318033054a01dc01582a3004602940038b69156d018e019807700560a940018acb0e2218f445880630e8200a2031c03300ee0a94015871100c20074595809502160fda019c2a301fe008c0198083054a27a401480af0326000c565807300c6112c0fa8b09106220b440987fb012e15dc02285090256138c270808105b20014a1d85b908f6136c3458c30812f0a940fa878505320edc2d080af084a192c04a8a69178e27cc5ae8ab9063e34ac123823b012e17aa039c2a5189a5304acc80950aee01ca041c0af00de00a4152801d00062b2c19496a902a63134a60863d1a7a10ec04a4033804603fc1518a388047074c6e58023006602bc2d08bf900f3018cacc802880c7000c1f2403380ee08440118dcb07da00a401182a51b96074c0038b691655008e03181d3054a00ccb548dcb003a00ac01188c680c700a4019802b054a007401196a91b96074c46381d3053200ac037803300060f946e582a500c655940f08a1d0752070c48f809700060a94b5583b703ea112c03c878513fa02fc695406382720a64001899f028a20cc015842505a2192c031843b136a49c4a89855b2115018e14c8003133e100c1ce825f00665aa4045825d004a167c1678145106600ac212864b129e018c26e84e7079e26d493888a080c7000c01584250c964f3c3b889af0ff226d2011c12f00c6008a019c02b00ee372c0e98003054a00cc0418577159601cc62640839b9600cca6082a51b9600cc484809f0056020c09c842505a2000c09e88cf1a3e01f2041c2a52a9a)))) (q (q (ReplayFast.packedGroup 6 0x478c0148439008212544d9849880b701cc8f18029087216cc0b980fd0b8a13b427084e7254e02048e991df1f7217a414f80f303360c448bc8c3105a259a2029c06500e610ec8e091e3005210e408e91cb218e010489280fd0b8a13b4040803700a612246df8851108e1f9444f87a511be085c02486cd0799014e8638081006e4704892805307ba478c01484390442139c270806923a6016c0a480f300f61e6a07ec07323c600a421c85b30932101424a84310102227c423814901f9047603990c7024610ec08e848b2381048e03991e3005210e40bb84a6823b01cc8f191250b9e00a421c85b300ee10ec8e0816309ae211c140889f0bca237c32586cd080a036c27081a91122086a07ec4e323a503de32380d70526126c089809318ae3152075c69d008e21e206ec14f081102c6a9a80b081a304bc09d40c980060e7a04fc0030511026600196aa812b000c565408f81fa1a0a035c37b0265013e5128aed065a2bea023c04700d501364898ab3126d011e00194fd011e163c0e2866700e6013402f8151008e06e421e840b081e1cb403784ef1a3a2f4c027845102f5023e00194fd00e601343149627031a17ec02f81510b12011c0dc82e127c21cdc22a404d8006017c001862b0d3a000c315873b09f2070c68384250b82384c355804d00e626bc04f8ac70cd22caa026c04d000618ac355873b09f217040e18d070f4e384c04784ed0379023e3058dad00e6050c63384f115122bb40d3819901310136001862b0d561cec27c81c31a0e1e9c2e08e1300ee1c3c2cd8a2326722d340268b4503ca1b6c2a6407981ee0cf42ee4031803e432a00cc1d10101005e03b80031a062b2c31e8a57002e23bc2128019000e00c4014807900fe04f415c8029000e000c3258b530d461d6c1da830105a20c940d284fc80ff5be4a9240798e2a0d32018c019000e000c681818b0c7a0f9452b88ef2c66052c2c1959904b20e2441a87cd0f72530438a809512da131c01886db15a900c606e88e68033000c1f28d03159618f452b88ef0082001c21d837702da54d40d080250062068c4634017803201e4047807700fe02343c9878b000623bc31e801702b628e42658385003e2f3c0644019811a1e4c03b8079011e01fc3c5875d000623bc31e8019004a03440b6855d08162dec228966f0a9e15ac7e2920f08fe53049024079811e01dc0468793000623bc07580d10aba024c09c8a3900ee01fc00188ef134a01e2075c63d002e060a047c63d002e5be40c1883680ff02343c9878b0eba18f400b807f025e0ed41d88123032e04c417f818902d605f41b4407f811a1e4c3c5875d000623bc31e8017011e05340038299076a0ec467d82ff06d205140d0840b087601fa047c08d0c7a005c00c87930f16056c09b83b4806b00d401d8f7080970a8c3058399042a0e9c332804b052a047407581c7033a023c359899f0a260b5c176909504e23d7208ec07700bd03ae02584e70c1608540d7830d052a0f5c1cc83a70392267c12e83e104be00940ae8636809704bc01f84ed03820e642af8585074e1994305811d03ee0f9c191899f01d603d424083bb0095047610a81410732047430583a703da088c1eb829502ba18dc0e5821e82bb5864995815c8397182c31b82b704be269c36d8b52839304f41cc821507ae01f412e825f07c20a3c1ad802502ba18da00ec01d0a45003e007957a812f003c04b4073801e01ca073c00f01cd071600e88f48387003c27941bd801e0b7a022c00f0089046600781188377003c2b041b9801e16020d5c00f035506de007839a836b003c1aa41a9801e31fa0d2c00f0c5d067e00e8456831300740c4419d801e31b20cbc01d17a106460078576831b007425a418b801e27a20c3c00f0a65060e00e827a82f700744834179801e159a0bac01d0e9905ce0078d4282df003c28e416d803a34f20b5c01d110505960078afc82b700744b14159801e16ea0abc01d1a2d054e00781f480d300740344151801e0e420a6c01d14dd052e00789088283007453f413f801e254209dc01d0ee904ae00e83168253003cab2404f803a013a092c01d0315047e00e8510823b007452e4115801e551a089c00f2d95043600e89d08217003c6e04107801e26f2082c00f2a7d040e007942a81ff003ca0540f7801e508a076c01d06f903a6007861e81cb00740a640db801e0a9a016c01d0059036600789d481a7003c4ed40cd801e2802063c00f13dd031600789fe8187003c4fa40b5801e2792059c00f138902a60078a02803b003c00e40a58ca216d204fc9891a15015e8e486512395012647d85410a8d005604f84e5003e003c0108015084a10a421b88c300ae0b543ac80a4802b0b4401f801f0152000c2e08049234a467c88c9441107620f4287884710d21e740a488df23421b3402c8c91129246a43978419002a45b4337855f11f21bda00ac015290a1fcc27d91a30846124412740498b8200fc00f86db05aa012401d80b3028e443a059c03f002a49e4337855f01fa5aa4a20883d0f3a4cbc2e4882706c616a402c818d066101262e080030b660054893917d047249e42af84eb113e0c4440c8d83009206243828331034a07e2054c01f23e644b401d81472359027e04f8021003e10e40cb85b30db62164893823929b6227c00088191b060c4418980a5a4f245f204fc021003e) (q (ReplayFast.packedGroup 6 0x105c01681830f5a03e411980b1018a0654017c3bb178d009600c8005004900660098047004a101400c8425005e00dc21d8039012e011201cc6d50ca20b6c91b40378026009436d8425008e00bc21d86d72476006401b849305620b3430e80ef01e603c43ed924f017a206433c913504861f4c140831105960fd4041402f856200bc36b86db04ca48ba017c2b1005e1b541329228805f0ac41329224804b16240304013884a014c0179441107a1e7441d88190b7e021c04083eb0052011c009802523c600e4168821700920be424c91250b9e076446f86cd007a0c44b5482410502020c28a818f029500f6337801b08b227ac1648c1b03f500e6017842b00a500960098425005e021c0238fb900a6510442287e50102478c37391ad00720be4012849880730994029402585a20124013805307d61a1c02a80cb06a6568401283508027109402380390026015c02940138072014c0178425288221143f280870102004c01e826500420b4400d8c9c807b00e4017842500a65a44343403980a600bc2129441107e4ba43288039155207cc08e803d0252441a08ec42500a600bc328803915523de413b8104807311dc029402f80a6021c0408039008e431c845802f2189021e029811d00ee011c212806502461cac3438265010e0b442bc8f7903fa20ca091c053023a16dc023842508ee21bc41e879d2116431415f81d8823b01dc0148053008e10948639441107620f494888690f3a0474032868704ca0b448f1912511be13948e9805307d613ac8ef8ae5010e15e47dc899f0a8629a48e585170985021e0d58a1d0806021c0c1411d884a011c863802900a6510441e879d224a22e48f140af815e030c19b80d48033020412580190dae41ea089c99f05da144a008c431113e11bc008410f8e321c5c24c40038006035203cc2810105000e001807881ef000c07b40e78006039a086c00305f904160018b3e8207000c12640ff800606a207ec003043503a6001853e81b7000c6c840d580065952068c00302f10326001816e80bf000c02f40c580060592061c0030bb902e60018150815f000c38340a780061742052c0030225028e0019260813f000cb36409980062f7204ac0032b4d024e001943c811b000c07f40838006036a03dc00315a501d60018bd680e7000c539406980060312033c0031839018e0018bfa80bb000c5b0403380063202015c0031905008e0728322802f0a34a3d400780ba3d8a001c2a30056019c04c8095000e01dcaad800300160ddc46380d5064a259400f4003812a556c015807700ca001c00b842500ce02640018299087a01cc0118063118e28e406a84df057a2b141d88ca10019008e0018067005601cc21280330c96008c02996a300d101ce0038bb680d300a42ad82d110b2422a015c1d50c7a043c019864b010610d404a802b00a5019e033878b0145019e3c5808d0b4214b4235807704ce001c296809f00d21e2c0468095055a019c001873d075601bc0328a390312267c029861b269e565c60c81b505b22e52034c78b011a1684296810d01920a3c04a88db0f16023403380330006267c03886d502a5018e42e8d18805702bc015936f17b1016e67b835305fe15c41d6403380b6000c0038bb70066018c00b861b0006269c2d040638afa08dc1a0844080b7001c034806300ee02e40018bb7012a0a8c02d955b11ad01a6212802b1655016e8dc8057a18a478c1f78fb680ab267c09e807c80a7002c02991b9014e020c32880472375014e8dc80472376194421290bb069e446c0ec82c71152228c7d587e525d200f4094914314d607ccadf8d1115ca52c4040400b8082014c014800b0d9a015402b969b0112001c068819100be31540aa81a880af010402b89b3009a11fc022405780ee10ec212802900e6015c1a5804d047a11fca9182c714d21f6c28b88470f3e448a02bc4e70ad2011202ac04508f611948e384e71a11002e029800b00520104039805500b6015c8e4843919ea0b1c04188a31f5e10ec9748069012a001c3d9955b01d2040c0f9914480d310ec07f9619092e054202dc0530052010408c807500b6109421c89b30b6a1624034405b8106016c039804501fe23f42b4405b812a556c02d407580aa19440528fb72a46448c3ed884703be030c25484b11b7e30bc21d91be80ab002c0148073217e0154432866080ab431421c8cf5113e206402a40698172318202ac073057e431421c8083087642f402a85f3212e17b404982610502090c8454055a18a01cc9c68119133e422c2958144801700a403985f108ca015415f90c50b5a10e403a8439087e24b485e85cd0402178442a889f0892211c00588ca80ab00a4039806904ee01544198651087233d444f8f79108e058c7d680758876020a02ac06904d61194014807503be015203ac0410252452a02ac4650be210e402a870f01722832034c0690b122d02034c02900d201ec7db85b9087e010403a85ef09ce477438c801f020a13848e885450a4a2cea03dc5b90a3d01d62dc88b50fca56fc0d940698ca210e40d88d0c80c303fc02dc01702a5014e03991e3005210e408e91cb218e014c02d80590322018404084950932171427392a723be21247638fb880c30104039807480b701cc89280412382016c0308069010201d627683bd036e065c3d68499080a01d45d1406980e6) (ReplayFast.packedGroup 6 0x5e02f80770006006c28d803f002e031402f801305aa011c01380dd067600d40d684eb006e08b407980ef0236008c0178094804700fc0118519028e012c88a40378006031400982d5008e109450c80372d52517cacc8482806b0aac0e083990abe326a013caa7018a020c4b08a41045a009c0d6832300460c9405084eb03ce033c3b78157080e1b8a013c05b00f9006e02f807700be004c00180c505620bb416a8047084a01bc00d829501ba0cec0138081027e00d4024800b205e404c044803b193100d608a86b2804f017c0098003018a006c06e833b07ae0f5417682d5008e109401a81130242045a00dc05f00ca004c00180c50562005c17682d5008e10940818961148208b4022801b0092002c81790372026184436d827880375aa4041801b079a009c672858d018256c4211811f098213c2022c0c50226096c08b401780be01dc001805f0b120114272851b007e5864435932b018a004c16a804709d601940ba80170f220fa41ea85a5052a023c25c805d01ba07dc1968063045a03cc077811b00ce0e6402583e11756092489e4067828e153c88940638006013a00bc065007e020c1da83ad080e31543d680170705011602f807700be5864001801300de011403183e90b4a061a031c083041e014e04e8204808b017c43586cd0006031400982ed05aa011c21280350226045cad083530f220f5411240418006031400982ed05aa011c212802500da012400582c71e8500de8c38fa1127a444201ac13d0d5a49943ee879d006a517c01b9450806b3d24835893d2031007600180c500a60b9c16a917c80330b9c04b400b86ea3272001c019026a0064023801d09da0644005858901a2000c05c808d00860684091401d8032017c00e8dcb00860a5421282d104ca011c21e80d1017202346c780f908164bfa00ec05f0026372c001401980be01dc02f8035087600646e584e1003a00e407e889101fd0076020869b09c2139c2e2843b008e00e404280e100da007405c40398006004a01ac05f00ee00d201bcd7f2a0635f201ac05f0072011c009842505a2011413282d1006a00dc06886db02d2023407896d5176d011601c804700261094041828104ca011202cc20f25f501163568035006e1b6c0b48cbb203100de8339227225e19440564035a44a05a4835402b805602e2018c29500b900ae04d820700560d14a0f805d017e01ac06f402b80be064c033809b00b200ac2578031081610ec1fe8425008e081c14a80dd00ba004c05f80df0f6e1ed443a87fb26320a2c1238035010201fc5f996190a022ff201ac9a701ea2d4c36d8651006a09e2018c045087900ae023802b00c60e4c0408037072e00c432c8f611f9207f42224037818a00dc019807181a6037201bc5a500ea031403b803680cf020c02f819300ee004c001858900b2026c103876300e2035452c806701ae339405280f7111200bc12b812a80e358640098077010601c49ab8787105e4db43fb80bb0526091c049827c80e3028c07b80b880b3017c045807100ee004c2c48002800f01c4045805f0136011c0c987690e92020c140842500de004c02c81bb023a1df422284e90cb21a8c93f8147000d01c6045805f0136011c0c9878d0c0201c43a180590086038a038c0470c0200941d280c507aa1e34021803f012204849f9807102cd038e2238295145d022e34e805f0026022c03b80028117017c009809b01c6011c3be808b004e1cf42e583a507aa04b41f38077018a064c20d8039022223c416a8f42825b03140098425134e05fc5a982390b9e227c40c80dd02220cb4289824509da00040a380f481c7064c5db40c380ee017a045c05f00ee04b402381930262030c039812f018a038c1c680210ae619440454131832602e409780c501c617d2097c19f00fd04b634e811d011904a635580c480d701ac3da40dd80ee00e2038c0c5267e053c06e822b004e54d403840d38676004a02ec0d300ba12bc5ad412787460312092cdcb0189021e02c96b3010d03aeb1e8a1e80e3011c038851305e2267a054c0cd01d602a2001c08300be000c07b88c681e703cc857412380e2267c36b8b52823b011c2aa86a2822f011c81e8ffd04ee3d0a087c3a5018903e6023922719d24372079c047232609dc7d140f1808e3d248368277200503be02391891f4209dc85640ed8152183c03440cb872e031205ec139018900c600f804700623ef413b91f28163020422d409785da04b2003c0071f79022613582d505da407a043c30703b60312042d2eb176e02143d74039807229a2028c05105ae0bb48584051a0720b548054043810e025c0718127010e025c02880e3042a010c1e280ec8087025c04380e30af2171c0238081052a52040218047037e1f0425b94150b8e0854028830d023e0224b448a490b065304ad5810f003e1d2a044c047022e2872021d4810af203140218a19002614f2021c0e3037e15e406280432d120394acc808900520bd451184ed0301025e097821902e20562043c139176d02060408399176d02065db818511a61d74593836680b30bdc18780c480af0dcc0624055a832031201cc03900e500f6a6580c4807312bc0594035806a573c871402f80260314017832d095e02d201bc013065a01cc05984af005f00bc062402d807e1624009804709d613b421e80b900b21034205812500ee))) (q (ReplayFast.packedGroup 5 0x11c2ef80248013000c0028031024a0024001802b001600f403d84af158d002e001800b01ba00ac009800d011a0044021811c801b000c09380cb00f62b5c56a86531559002e0158003008e002c08780068017000c0238017000e049c56b860f00f5002609280050016000c0158009001a110c0734009800600ac0af8b71001202f4b548127016205cc043400b800600140058030801b000c09380c91575002e0018047001a049c003c00300a60204351400581b2049406d80dd000e057c5a08047000a04a45a18011002a13ac0058d950045004600c8012800f049406d80dd0052000c0828b41041600c40238017004200ec003803d2619001e094800315122d0436a815f1b2a015c082878306fe001c0b08040801b00ac004cabb096201ea003c003020a18d41df80d916862d046ca80bf0da2015c0048b068007030c01c8047004e017c0068003002600dc0278011006a02ac003804a806b014456c40038072011c08280450005009e01c80470b1221acb0c805f001a0124009803f006a009c008c60f071e0042024c079102e2354337804900de039201ac0eb006a0f1a01cc1250072017a013c027066e2ee2013ca5f06562932011c023004e1c6400e401982d21b6c00c402f85a200ba001c003057d014e140852e80a30b44128404f85a2040a025c2d101f5012616880b700b900160018004808b0b444b04041818a000c1a4403f85a2029a01dc0030cd500de1688106806b0b44ae9402d8006423a013c0032185009600190fe8047000c85c4021800643d200fc00321b9007600190c68037000c87240198006403200bc00321ed005618280c48023000c86a400d8026020c03b806f002200344359619075a101c02940119b96003603b80388017334cacc400380be01dc00180c500be004c005801905ce007c0238021001a0424021801112c208b413784b7028e0402008c003018a017c009800b0032003402180832c320162006c05f0026000c062800b00320b9c010801f05aa0bbc0238425001a1b6c008801b002a005c00982ab0ae2157c93c84eb021a181cb548c952c65006e00f8047084a3f2c24c83ef23e9004602f8425008e000c062801305ce002c00f800d00320b542c480150022005e00e83ef1f3d00462c4961900ca00fc15587ad0cde171c05b80828017017c0098003018a002c01680dd06760182005c01700be002c03b801a8017009421d8003018a004c17682d5008e010427084e700da04640288049001640dc8189035206616e436d80108037005c02f843b0026011c00180c52c32006c2d2804f01fa068438a81128037017c00b96190876000c00980e9015d) (q (ReplayFast.packedGroup 3 0x2c00180d1005600040048c85282a2b52004c003000216944358bda8003017c0048001000e001406980728003017c003800900e6034402f8047000a00043098033003a0cb4006400180e60014009832d0002003404f96a90131003600185a500e90006212802d004215ec2e7889f103209143e98001003609e421d801e80170cb4009400980be001c00180d100be183c06e8009000a00bc2d296a901fd00260238016800f057c06e4005800600c400280090006011c005870f021e02a4003812900aa2db4007804c800f000c0878047000d002e02380ed024a033400580c701ba005c08596a9016a0cd400e400b80d2) (ReplayFast.packedGroup 1 0xbe002402f801300be001c000800501660cb40018001019a169405a40018002017c004c0710009000602f800501ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37328 : (runProg 6 (evenMask 217) (s37328,get4 s37328 0) p37328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h84 h86 h88 h102 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37328 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R Z7042 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R (R Z4899 u48 48) u112 112),(R Z7709 u116 116),(R u79 Z757 79)⟩,⟨Z1782,Z5707,Z1782,Z1782⟩,⟨(R u113 Z2739 113),Z6348,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3730,Z7169,(R u1 Z213 1)⟩,⟨Z1129,(R Z5076 u86 86),Z1129,Z1129⟩,⟨Z1941,(R (R Z5869 u48 48) u112 112),Z1941,Z1941⟩,⟨Z2978,Z6528,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),(R Z3986 u86 86),(R (R Z7291 u82 82) u116 116),(R u65 Z446 65)⟩,⟨Z1321,(R Z5352 u86 86),Z1321,Z1321⟩,⟨Z2214,(R Z6103 u82 82),Z2214,Z2214⟩,⟨(R u127 Z3154 127),Z6670,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4502,Z7584,(R u79 Z645 79)⟩,⟨Z1511,(R Z5533 u102 102),Z1511,Z1511⟩,⟨(R u49 Z2514 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R (R Z6929 u83 83) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7070 u92 92),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4942 u86 86),Z7746,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R (R Z5749 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2781,(R Z6438 u116 116),Z2781,Z2781⟩⟩,⟨⟨Z264,Z3794,(R Z7198 u82 82),Z264⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5116,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z2033 40),Z6030,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u106 Z3005 106),Z6556,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z486,Z4078,(R (R (R Z7338 u83 83) u92 92) u108 108),Z486⟩,⟨Z1383,(R Z5380 u86 86),Z1383,Z1383⟩,⟨(R Z2267 u48 48),Z6138,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3201,(R Z6692 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z692,(R (R Z4680 u48 48) u112 112),(R Z7634 u92 92),Z692⟩,⟨Z1536,(R (R Z5581 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2535 113),(R Z6250 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z6961,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3637,(R Z7107 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z939 u20 20),Z4980,(R Z7808 u108 108),(R Z939 u20 20)⟩,⟨Z1873,Z5786,Z1873,Z1873⟩,⟨(R u127 Z2847 127),(R Z6464 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,(R (R (R Z7233 u82 82) u92 92) u108 108),(R u15 Z309 15)⟩,⟨Z1265,(R Z5157 u102 102),Z1265,Z1265⟩,⟨Z2096,(R Z6056 u92 92),Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z6587,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4262 u86 86),(R Z7423 u92 92),(R u15 Z518 15)⟩,⟨(R Z1416 u20 20),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2339,Z6166,Z2339,Z2339⟩,⟨Z3224,Z6886,Z3224,Z3224⟩⟩,⟨⟨Z716,Z4740,(R Z7658 u92 92),Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5615,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6286 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,Z6986,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3691,Z7126,(R u84 (R u68 Z175 68) 84)⟩,⟨(R Z1072 u86 86),(R Z5012 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1925 40),(R Z5814 u102 102),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2921 49),Z6496,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u68 Z380 68),Z3866,(R (R Z7254 u82 82) u116 116),(R u68 Z380 68)⟩,⟨Z1296,(R Z5316 u86 86),Z1296,Z1296⟩,⟨(R u106 Z2170 106),(R Z6082 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3096,(R Z6620 u116 116),Z3096,Z3096⟩⟩,⟨⟨Z568,Z4374,Z7464,Z568⟩,⟨Z1494,(R (R Z5503 u48 48) u112 112),Z1494,Z1494⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z6196 u82 82),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u127 Z3250 127),(R Z6906 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4822 u48 48) u112 112),(R Z7684 u92 92),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5654 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,Z6312,Z2668,Z2668⟩,⟨Z3493,Z7012,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3560,(R (R Z7048 u82 82) u108 108),(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4908,(R Z7725 u108 108),(R u15 Z761 15)⟩,⟨Z1789,Z5715,Z1789,Z1789⟩,⟨Z2750,Z6408,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3743,(R (R Z7173 u82 82) u83 83),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5084 u48 48) u86 86) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,Z5878,Z1977,Z1977⟩,⟨(R Z2988 u42 42),Z6535,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4006,(R Z7296 u83 83),(R u65 Z452 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5361 u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2236 u108 108),Z6110,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6675 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4539 u48 48) u112 112),Z7595,(R u79 Z656 79)⟩,⟨Z1515,Z5541,Z1515,Z1515⟩,⟨(R u49 Z2522 49),(R Z6227 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),(R Z6934 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,Z7081,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4951 u86 86),(R Z7762 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1820,(R Z5756 u102 102),Z1820,Z1820⟩,⟨(R (R Z2802 u86 86) u102 102),Z6444,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z272,Z3800,(R (R Z7215 u82 82) u92 92),Z272⟩,⟨Z1235,Z5128,Z1235,Z1235⟩,⟨(R u40 Z2040 40),(R Z6035 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3009,Z6562,Z3009,Z3009⟩⟩,⟨⟨(R u106 Z495 106),(R Z4126 u86 86),(R Z7344 u83 83),(R u106 Z495 106)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5385 u86 86) u102 102),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2303,Z6148,Z2303,Z2303⟩,⟨Z3210,Z6700,Z3210,Z3210⟩⟩,⟨⟨Z703,Z4706,(R Z7639 u92 92),Z703⟩,⟨Z1545,Z5587,Z1545,Z1545⟩,⟨(R u113 Z2540 113),(R Z6260 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z6971 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7113 u92 92) u108 108),Z88⟩,⟨Z1025,Z4988,(R Z7812 u116 116),Z1025⟩,⟨Z1894,(R Z5793 u102 102),Z1894,Z1894⟩,⟨Z2855,(R (R Z6476 u92 92) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z318 15),Z3845,(R (R Z7237 u82 82) u92 92),(R u15 Z318 15)⟩,⟨Z1283,(R Z5164 u102 102),Z1283,Z1283⟩,⟨(R Z2108 u42 42),Z6062,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),Z6595,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4270 u86 86),(R Z7430 u92 92),(R u15 Z531 15)⟩,⟨Z1464,Z5420,Z1464,Z1464⟩,⟨Z2345,(R (R Z6172 u82 82) u83 83),Z2345,Z2345⟩,⟨Z3228,Z6891,Z3228,Z3228⟩⟩,⟨⟨Z720,Z4758,(R (R Z7664 u92 92) u116 116),Z720⟩,⟨Z1606,(R Z5622 u102 102),Z1606,Z1606⟩,⟨Z2594,(R Z6291 u83 83),Z2594,Z2594⟩,⟨Z3451,Z6990,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3697,Z7133,(R u68 Z180 68)⟩,⟨Z1082,(R (R (R Z5025 u48 48) u102 102) u112 112),Z1082,Z1082⟩,⟨Z1929,(R (R Z5828 u48 48) u112 112),Z1929,Z1929⟩,⟨(R u113 Z2940 113),Z6504,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z3875,(R Z7263 u82 82),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1300,(R Z5330 u86 86),Z1300,Z1300⟩,⟨(R u106 Z2180 106),Z6087,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),Z6627,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z581,Z4418,(R Z7486 u116 116),Z581⟩,⟨Z1499,Z5511,Z1499,Z1499⟩,⟨(R u106 Z2393 106),(R Z6202 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3254 127),(R Z6911 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4855 u48 48) u112 112),Z7689,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5663 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u20 20),Z6320,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3500,(R Z7027 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R Z7052 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R (R Z4917 u48 48) u112 112),Z7729,(R u79 Z785 79)⟩,⟨Z1799,(R Z5724 u102 102),Z1799,Z1799⟩,⟨Z2769,Z6420,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z238 65),Z3749,(R (R (R Z7185 u82 82) u83 83) u116 116),(R u65 Z238 65)⟩,⟨Z1171,Z5102,Z1171,Z1171⟩,⟨Z2015,Z5911,Z2015,Z2015⟩,⟨Z2992,Z6540,Z2992,Z2992⟩⟩,⟨⟨Z471,(R (R Z4034 u48 48) u112 112),(R Z7322 u83 83),Z471⟩,⟨Z1341,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1341,Z1341⟩,⟨Z2241,(R Z6124 u92 92),Z2241,Z2241⟩,⟨Z3188,(R (R Z6680 u108 108) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4576 u48 48) u112 112),Z7622,(R u79 Z660 79)⟩,⟨Z1519,Z5550,Z1519,Z1519⟩,⟨(R u113 Z2527 113),(R Z6232 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z6938,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7098,(R u1 Z40 1)⟩,⟨(R Z886 u20 20),Z4966,Z7768,(R Z886 u20 20)⟩,⟨Z1826,Z5762,Z1826,Z1826⟩,⟨Z2806,(R Z6450 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),Z3814,(R Z7223 u82 82),(R Z295 u102 102)⟩,⟨Z1247,Z5138,Z1247,Z1247⟩,⟨(R u40 Z2049 40),Z6042,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3018,Z6567,Z3018,Z3018⟩⟩,⟨⟨Z499,Z4146,(R Z7386 u83 83),Z499⟩,⟨Z1400,(R (R Z5389 u86 86) u102 102),Z1400,Z1400⟩,⟨Z2319,Z6154,Z2319,Z2319⟩,⟨Z3215,(R Z6706 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z708,(R (R Z4715 u48 48) u112 112),(R Z7643 u92 92),Z708⟩,⟨(R Z1550 u86 86),(R Z5599 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2544 49),(R Z6272 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R Z6976 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R Z7117 u92 92),(R u1 Z103 1)⟩,⟨Z1046,(R (R Z4998 u48 48) u112 112),Z7842,Z1046⟩,⟨Z1912,(R Z5804 u102 102),Z1912,Z1912⟩,⟨(R u40 Z2871 40),(R Z6486 u92 92),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R Z7244 u82 82),(R u79 Z341 79)⟩,⟨Z1288,(R (R Z5183 u48 48) u112 112),Z1288,Z1288⟩,⟨(R u106 Z2113 106),Z6067,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3080,Z6608,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z545 79),(R Z4294 u86 86),Z7434,(R u79 Z545 79)⟩,⟨Z1471,(R (R Z5439 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2357,(R Z6184 u82 82),Z2357,Z2357⟩,⟨(R u63 Z3235 63),Z6897,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4789 u86 86),(R (R Z7675 u92 92) u116 116),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),(R (R Z5639 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2607 49),Z6300,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3460,(R Z6996 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3704,Z7144,(R u84 (R u68 Z184 68) 84)⟩,⟨Z1086,(R (R Z5047 u48 48) u112 112),Z1086,Z1086⟩,⟨Z1933,(R (R Z5853 u48 48) u112 112),Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R Z6515 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R (R Z7278 u82 82) u108 108),(R u1 Z414 1)⟩,⟨Z1304,(R Z5339 u86 86),Z1304,Z1304⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6092 u116 116),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3127 63),(R Z6656 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u68 Z593 68),Z4430,(R Z7572 u92 92),(R u68 Z593 68)⟩,⟨Z1503,Z5519,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6915 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4866,(R Z7694 u116 116),(R u79 Z748 79)⟩,⟨Z1735,(R (R Z5683 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u49 Z2706 49),(R Z6332 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7031 u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R Z7058 u83 83),(R u65 Z20 65)⟩,⟨(R u79 Z790 79),(R Z4938 u86 86),(R Z7738 u116 116),(R u79 Z790 79)⟩,⟨Z1810,Z5742,Z1810,Z1810⟩,⟨Z2776,(R Z6432 u108 108),Z2776,Z2776⟩⟩,⟨⟨Z250,Z3767,(R Z7191 u82 82),Z250⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5106 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2025 u104 104),Z5938,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2998,(R Z6550 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z482 u42 42),Z4046,(R (R Z7332 u83 83) u92 92),(R Z482 u42 42)⟩,⟨Z1355,(R (R Z5373 u86 86) u102 102),Z1355,Z1355⟩,⟨Z2262,Z6131,Z2262,Z2262⟩,⟨Z3197,(R Z6686 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z688,(R Z4610 u102 102),(R Z7630 u116 116),Z688⟩,⟨Z1529,(R Z5558 u102 102),Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z6242 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z6944,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7103,(R u1 Z44 1)⟩,⟨Z934,(R (R Z4975 u48 48) u112 112),(R Z7794 u116 116),Z934⟩,⟨(R u40 Z1835 40),(R (R Z5779 u48 48) u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2834 127),(R Z6456 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3826,(R (R Z7227 u82 82) u92 92),(R (R Z299 u86 86) u102 102)⟩,⟨Z1259,Z5151,Z1259,Z1259⟩,⟨(R (R u40 Z2055 40) u48 48),Z6051,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u127 Z3045 127),Z6579,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4182,(R Z7411 u92 92),(R u106 Z504 106)⟩,⟨Z1407,(R Z5407 u86 86),Z1407,Z1407⟩,⟨Z2328,(R Z6160 u116 116),Z2328,Z2328⟩,⟨Z3220,Z6711,Z3220,Z3220⟩⟩,⟨⟨Z712,Z4730,(R (R Z7649 u92 92) u116 116),Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5607,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6280 u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,(R Z6980 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3666,Z7122,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1065,(R (R Z5008 u48 48) u112 112),(R Z7852 u116 116),Z1065⟩,⟨(R Z1919 u102 102),(R Z5809 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6491 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z349,Z3861,(R Z7248 u82 82),Z349⟩,⟨Z1292,Z5190,Z1292,Z1292⟩,⟨Z2135,Z6072,Z2135,Z2135⟩,⟨Z3089,Z6615,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z556 79),(R Z4306 u86 86),(R Z7441 u116 116),(R u79 Z556 79)⟩,⟨Z1481,(R (R Z5469 u48 48) u112 112),Z1481,Z1481⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6191 u82 82),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u63 Z3244 63),(R (R Z6901 u82 82) u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4797 u86 86),(R (R Z7680 u92 92) u108 108),(R u15 Z731 15)⟩,⟨(R Z1655 u92 92),(R (R Z5648 u48 48) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2634 113),Z6306,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R Z7004 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3725,(R Z7163 u108 108),(R u68 Z189 68)⟩,⟨Z1096,Z5054,Z1096,Z1096⟩,⟨(R u40 Z1937 40),(R (R Z5859 u48 48) u112 112),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2958 113),(R Z6522 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3895,(R (R Z7286 u82 82) u108 108),(R u65 Z434 65)⟩,⟨Z1308,(R (R Z5343 u86 86) u102 102),Z1308,Z1308⟩,⟨(R (R u106 Z2188 106) u108 108),Z6098,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3140 63),(R Z6663 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4466,(R Z7576 u92 92),(R u15 Z621 15)⟩,⟨Z1507,Z5526,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6216 u82 82) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z6920 u83 83) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4890 u48 48) u112 112),Z7701,(R u79 Z752 79)⟩,⟨(R u106 Z1753 106),(R (R Z5698 u48 48) u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2731 113),(R Z6339 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3531,Z7036,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R Z7043 u82 82),(R u1 Z4 1)⟩,⟨Z758,(R (R Z4900 u48 48) u112 112),Z7719,Z758⟩,⟨Z1783,(R Z5708 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R Z6402 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R Z7170 u116 116),(R u65 Z221 65)⟩,⟨Z1141,(R Z5078 u86 86),Z1141,Z1141⟩,⟨Z1942,(R (R Z5870 u48 48) u112 112),Z1942,Z1942⟩,⟨Z2983,Z6530,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z447 65),Z3994,(R Z7292 u82 82),(R u65 Z447 65)⟩,⟨Z1324,(R Z5353 u86 86),Z1324,Z1324⟩,⟨Z2229,(R Z6104 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3162 127),Z6671,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4506,(R Z7585 u116 116),(R u79 Z646 79)⟩,⟨Z1512,(R (R Z5538 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2515 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z6930 u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z7071,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4943 u86 86) u102 102),(R Z7759 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5750,Z1817,Z1817⟩,⟨Z2790,(R Z6439 u116 116),Z2790,Z2790⟩⟩,⟨⟨Z267,Z3795,(R (R Z7199 u82 82) u116 116),Z267⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5118 u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2034 40),Z6031,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3006,(R Z6558 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z488,(R (R Z4106 u48 48) u112 112),(R (R (R Z7340 u83 83) u92 92) u116 116),Z488⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5381 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2295,Z6139,Z2295,Z2295⟩,⟨Z3203,Z6695,Z3203,Z3203⟩⟩,⟨⟨Z694,(R (R Z4694 u48 48) u112 112),(R Z7635 u92 92),Z694⟩,⟨Z1538,(R (R Z5582 u48 48) u112 112),Z1538,Z1538⟩,⟨(R u113 Z2536 113),(R Z6252 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z6966 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R Z7108 u92 92),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z4981,(R (R Z7809 u108 108) u116 116),(R Z940 u20 20)⟩,⟨Z1885,Z5787,Z1885,Z1885⟩,⟨(R u127 Z2849 127),(R Z6472 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3837,(R (R Z7234 u82 82) u92 92),(R u15 Z314 15)⟩,⟨Z1268,(R Z5159 u102 102),Z1268,Z1268⟩,⟨(R Z2104 u42 42),Z6058,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),Z6588,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4263 u86 86),(R Z7424 u92 92),(R u15 Z519 15)⟩,⟨(R Z1418 u20 20),(R (R (R Z5414 u48 48) u86 86) u112 112),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2342,Z6167,Z2342,Z2342⟩,⟨Z3225,Z6888,Z3225,Z3225⟩⟩,⟨⟨Z717,Z4745,(R Z7659 u92 92),Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5619 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6287 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3433,(R Z6987 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3692,Z7127,(R u68 Z176 68)⟩,⟨(R Z1074 u86 86),(R (R Z5017 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1926 40),(R Z5816 u102 102),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2927 49),Z6499,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3868,(R Z7255 u82 82),(R u88 Z382 88)⟩,⟨Z1297,(R Z5327 u86 86),Z1297,Z1297⟩,⟨(R u106 Z2171 106),(R Z6083 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6623,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z569,(R Z4387 u102 102),Z7466,Z569⟩,⟨Z1495,(R (R Z5504 u48 48) u112 112),Z1495,Z1495⟩,⟨(R u106 Z2380 106),(R Z6198 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),(R Z6907 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4827,(R (R Z7685 u92 92) u116 116),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5659 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2669 u20 20),Z6314,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3495,(R Z7013 u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R Z7049 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z4910,(R Z7726 u108 108),(R u15 Z763 15)⟩,⟨Z1796,Z5716,Z1796,Z1796⟩,⟨Z2753,Z6410,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3745,(R (R (R Z7176 u82 82) u83 83) u92 92),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z5086 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1978 40),Z5879,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2989 u42 42),Z6536,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z455,(R Z4014 u102 102),(R Z7305 u83 83),Z455⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5362 u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2237 u108 108),Z6112,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6676 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4546,Z7596,(R u79 Z657 79)⟩,⟨Z1516,(R Z5542 u102 102),Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z6228 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z6935,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7095 u92 92),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4955,Z7764,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1821,(R (R (R Z5757 u48 48) u102 102) u112 112),Z1821,Z1821⟩,⟨(R (R Z2803 u86 86) u102 102),Z6446,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z3810,(R Z7216 u82 82),Z275⟩,⟨Z1236,(R Z5129 u102 102),Z1236,Z1236⟩,⟨(R u40 Z2042 40),(R Z6036 u82 82),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u106 Z3010 106),Z6563,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z496,Z4134,(R Z7349 u83 83),Z496⟩,⟨Z1395,(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),Z1395,Z1395⟩,⟨Z2312,(R Z6150 u108 108),Z2312,Z2312⟩,⟨Z3211,(R Z6702 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z705,(R (R Z4710 u48 48) u112 112),(R (R Z7640 u92 92) u116 116),Z705⟩,⟨(R Z1547 u86 86),(R (R Z5594 u48 48) u112 112),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2541,(R Z6262 u83 83),Z2541,Z2541⟩,⟨Z3372,(R Z6972 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z7114 u92 92),(R u1 Z100 1)⟩,⟨Z1026,Z4989,(R Z7815 u116 116),Z1026⟩,⟨Z1896,(R Z5794 u102 102),Z1896,Z1896⟩,⟨Z2859,(R Z6480 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3847,(R Z7238 u82 82),(R u15 Z320 15)⟩,⟨Z1285,(R (R Z5168 u48 48) u112 112),Z1285,Z1285⟩,⟨Z2109,Z6063,Z2109,Z2109⟩,⟨Z3068,Z6596,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z539 79),(R Z4274 u86 86),(R (R Z7431 u92 92) u116 116),(R u79 Z539 79)⟩,⟨Z1465,(R (R Z5427 u48 48) u112 112),Z1465,Z1465⟩,⟨Z2347,(R Z6174 u82 82),Z2347,Z2347⟩,⟨Z3229,Z6892,Z3229,Z3229⟩⟩,⟨⟨Z721,(R (R Z4764 u48 48) u112 112),(R Z7665 u92 92),Z721⟩,⟨(R Z1627 u24 24),(R Z5623 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6292 u83 83),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,Z6991,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3699,(R Z7134 u116 116),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1083,(R Z5027 u102 102),Z1083,Z1083⟩,⟨Z1930,(R (R Z5832 u48 48) u112 112),Z1930,Z1930⟩,⟨(R u113 Z2943 113),Z6511,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3878,(R Z7268 u82 82),(R u88 Z393 88)⟩,⟨Z1301,(R (R Z5331 u86 86) u102 102),Z1301,Z1301⟩,⟨(R u106 Z2181 106),Z6088,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),Z6628,(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R Z586 u4 4),Z4419,Z7488,(R Z586 u4 4)⟩,⟨Z1500,(R Z5512 u102 102),Z1500,Z1500⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6203 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3255 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4857,Z7691,(R u79 Z745 79)⟩,⟨Z1712,(R (R Z5668 u48 48) u112 112),Z1712,Z1712⟩,⟨(R Z2673 u20 20),Z6328,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3505,(R (R Z7028 u108 108) u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R Z7055 u83 83),(R u1 Z13 1)⟩,⟨(R u79 Z786 79),Z4918,(R Z7730 u116 116),(R u79 Z786 79)⟩,⟨Z1800,(R (R Z5728 u48 48) u112 112),Z1800,Z1800⟩,⟨Z2773,Z6426,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R (R Z7186 u82 82) u83 83),(R u65 Z239 65)⟩,⟨(R Z1181 u83 83),Z5103,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2016,Z5915,Z2016,Z2016⟩,⟨(R u106 Z2994 106),Z6546,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z473,(R (R Z4036 u48 48) u112 112),(R Z7328 u83 83),Z473⟩,⟨Z1343,(R Z5370 u86 86),Z1343,Z1343⟩,⟨Z2250,Z6126,Z2250,Z2250⟩,⟨Z3194,(R Z6682 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z671,(R (R (R Z4605 u48 48) u102 102) u112 112),(R Z7625 u108 108),Z671⟩,⟨Z1520,(R Z5554 u102 102),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R Z6234 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),(R Z6941 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,Z7099,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z4968,(R (R Z7788 u108 108) u116 116),(R Z887 u20 20)⟩,⟨(R u40 Z1829 40),(R (R Z5764 u48 48) u112 112),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z2814 63),(R Z6452 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3816,(R (R Z7224 u82 82) u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1248,(R (R Z5144 u48 48) u112 112),Z1248,Z1248⟩,⟨(R (R u40 Z2051 40) u48 48),Z6043,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u63 Z3024 63),Z6568,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4154 u102 102),(R (R Z7395 u83 83) u116 116),(R u106 Z500 106)⟩,⟨Z1401,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1401,Z1401⟩,⟨Z2321,Z6156,Z2321,Z2321⟩,⟨Z3216,(R Z6707 u116 116),Z3216,Z3216⟩⟩,⟨⟨Z709,(R (R Z4718 u48 48) u112 112),(R Z7644 u92 92),Z709⟩,⟨(R Z1551 u86 86),(R (R Z5604 u48 48) u112 112),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2545 49),(R (R Z6274 u83 83) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R (R Z6977 u92 92) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,Z7118,(R u1 Z104 1)⟩,⟨Z1048,Z5001,(R Z7844 u108 108),Z1048⟩,⟨Z1913,(R Z5805 u102 102),Z1913,Z1913⟩,⟨(R Z2881 u24 24),(R Z6487 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,(R (R Z7245 u82 82) u116 116),(R u79 Z343 79)⟩,⟨Z1289,(R (R Z5187 u48 48) u112 112),Z1289,Z1289⟩,⟨(R u106 Z2115 106),Z6068,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3085,(R Z6610 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4298 u48 48) u86 86) u112 112),Z7436,(R u79 Z550 79)⟩,⟨Z1478,(R (R Z5460 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2358,(R (R Z6186 u82 82) u92 92),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z6898 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4790 u86 86) u102 102),(R Z7676 u92 92),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),(R (R Z5643 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6302 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3462,Z6997,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3706,(R Z7149 u116 116),(R u68 Z185 68)⟩,⟨Z1093,(R (R Z5051 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1934,Z5855,Z1934,Z1934⟩,⟨(R u113 Z2953 113),(R Z6516 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R (R Z7280 u82 82) u116 116),(R u1 Z415 1)⟩,⟨Z1305,(R Z5340 u86 86),Z1305,Z1305⟩,⟨(R (R u106 Z2185 106) u108 108),Z6094,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3128 63),Z6659,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4454 u48 48) u112 112),(R (R Z7573 u92 92) u108 108),(R u68 Z602 68)⟩,⟨Z1504,Z5520,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6916 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4872 u48 48) u102 102) u112 112),Z7695,(R u79 Z749 79)⟩,⟨(R Z1736 u42 42),(R (R Z5694 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2707 49),Z6334,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,Z7032,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z7066 u83 83),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4939 u86 86),(R Z7743 u108 108),(R u79 Z792 79)⟩,⟨Z1812,(R (R Z5743 u48 48) u112 112),Z1812,Z1812⟩,⟨Z2777,Z6434,Z2777,Z2777⟩⟩,⟨⟨Z261,Z3771,(R Z7192 u82 82),Z261⟩,⟨(R u88 Z1216 88),Z5110,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2027 u104 104),(R Z5942 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3001 106),(R Z6551 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4058 u86 86),(R (R Z7333 u83 83) u92 92),(R Z483 u42 42)⟩,⟨Z1363,(R Z5376 u86 86),Z1363,Z1363⟩,⟨(R (R Z2263 u42 42) u48 48),Z6132,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3198,(R Z6687 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z689,(R (R Z4634 u48 48) u112 112),(R Z7631 u116 116),Z689⟩,⟨Z1530,(R (R Z5562 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R Z6244 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z6945,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7104 u116 116),(R u1 Z45 1)⟩,⟨Z935,Z4976,(R Z7795 u116 116),Z935⟩,⟨(R u68 Z1848 68),(R (R Z5783 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 Z2837 127),(R Z6458 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3829,(R (R Z7228 u82 82) u92 92),Z300⟩,⟨Z1260,(R (R Z5153 u48 48) u112 112),Z1260,Z1260⟩,⟨(R (R u40 Z2056 40) u48 48),Z6052,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u127 Z3049 127),Z6580,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4186,Z7412,(R u106 Z505 106)⟩,⟨Z1410,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1410,Z1410⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨Z3221,Z6712,Z3221,Z3221⟩⟩,⟨⟨Z713,(R Z4735 u86 86),(R Z7650 u92 92),Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5608 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6282 u83 83) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,(R Z6981 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R Z7123 u108 108),(R u65 Z127 65)⟩,⟨Z1069,Z5009,Z1069,Z1069⟩,⟨(R Z1920 u102 102),(R (R (R Z5811 u48 48) u102 102) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,(R Z6492 u92 92),Z2912,Z2912⟩⟩,⟨⟨Z353,Z3862,(R Z7249 u82 82),Z353⟩,⟨Z1293,(R Z5313 u86 86),Z1293,Z1293⟩,⟨(R u106 Z2167 106),Z6078,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3091,Z6616,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),(R Z4308 u86 86),Z7442,(R u79 Z557 79)⟩,⟨Z1482,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1482,Z1482⟩,⟨(R (R Z2371 u42 42) u48 48),(R Z6192 u82 82),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨(R u63 Z3247 63),(R Z6902 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4809 u48 48) u112 112),(R (R Z7681 u92 92) u108 108),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5649 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6308,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3488,(R Z7006 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3726,(R (R Z7164 u108 108) u116 116),Z194⟩,⟨(R Z1098 u24 24),Z5056,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 Z1938 40),(R (R Z5863 u48 48) u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2961,(R Z6523 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),(R Z3911 u86 86),(R Z7288 u82 82),(R u65 Z437 65)⟩,⟨Z1310,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1310,Z1310⟩,⟨Z2189,Z6099,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z6664 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4470,(R Z7577 u92 92),(R u15 Z622 15)⟩,⟨Z1508,(R (R Z5528 u48 48) u112 112),Z1508,Z1508⟩,⟨(R u49 Z2509 49),(R Z6218 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R Z6921 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),Z4892,(R Z7702 u116 116),(R u79 Z753 79)⟩,⟨(R Z1761 u102 102),(R (R Z5702 u48 48) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6340 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R Z7038 u82 82),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R Z7044 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4905 u86 86),(R Z7723 u108 108),(R u15 Z759 15)⟩,⟨Z1786,(R (R Z5713 u48 48) u112 112),Z1786,Z1786⟩,⟨(R u113 Z2744 113),(R Z6404 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,(R Z7171 u116 116),(R u65 Z225 65)⟩,⟨Z1142,(R (R Z5079 u86 86) u102 102),Z1142,Z1142⟩,⟨Z1943,(R (R Z5871 u48 48) u112 112),Z1943,Z1943⟩,⟨(R Z2986 u42 42),Z6531,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z3998,(R Z7294 u83 83),(R u65 Z449 65)⟩,⟨Z1333,(R (R Z5354 u86 86) u102 102),Z1333,Z1333⟩,⟨Z2230,(R Z6106 u83 83),Z2230,Z2230⟩,⟨(R u127 Z3163 127),Z6672,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4510,Z7587,(R u79 Z647 79)⟩,⟨Z1513,Z5539,Z1513,Z1513⟩,⟨(R u49 Z2518 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),(R Z6931 u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z7072,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4948 u48 48) u86 86) u112 112),(R (R Z7760 u108 108) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨(R Z2800 u102 102),(R Z6440 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z268,Z3797,(R Z7200 u82 82),Z268⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5123 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 Z2036 40),Z6032,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u106 Z3007 106),(R Z6559 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z489 106),Z4114,(R (R Z7341 u83 83) u92 92),(R u106 Z489 106)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5382 u86 86) u102 102),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2300,Z6140,Z2300,Z2300⟩,⟨Z3208,Z6696,Z3208,Z3208⟩⟩,⟨⟨Z695,(R (R Z4696 u48 48) u112 112),(R Z7637 u92 92),Z695⟩,⟨Z1539,(R (R Z5583 u48 48) u112 112),Z1539,Z1539⟩,⟨(R u113 Z2537 113),(R Z6254 u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z6968 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7109 u92 92),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R Z4982 u102 102),(R Z7810 u108 108),(R Z941 u20 20)⟩,⟨Z1892,(R Z5791 u102 102),Z1892,Z1892⟩,⟨(R u127 Z2850 127),(R (R Z6474 u92 92) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3842,(R (R (R Z7235 u82 82) u92 92) u116 116),(R u15 Z315 15)⟩,⟨Z1273,(R Z5160 u102 102),Z1273,Z1273⟩,⟨(R Z2105 u42 42),Z6059,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6591 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4266 u86 86),(R Z7426 u92 92),(R u15 Z524 15)⟩,⟨Z1447,(R Z5415 u86 86),Z1447,Z1447⟩,⟨Z2343,Z6168,Z2343,Z2343⟩,⟨Z3226,(R Z6889 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z718,(R (R Z4747 u48 48) u112 112),(R (R Z7662 u92 92) u108 108),Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5620 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6288 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,Z6988,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3694,Z7129,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1075,Z5018,Z1075,Z1075⟩,⟨(R u40 Z1927 40),(R (R Z5824 u48 48) u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2932 49),Z6500,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z3873,(R (R Z7260 u82 82) u108 108),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1298,(R Z5328 u86 86),Z1298,Z1298⟩,⟨(R u106 Z2172 106),(R Z6084 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6624,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z577,(R (R Z4406 u48 48) u112 112),(R Z7481 u108 108),Z577⟩,⟨Z1496,Z5509,Z1496,Z1496⟩,⟨(R u106 Z2381 106),(R Z6199 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3252 127),(R Z6908 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4834 u48 48) u112 112),(R Z7687 u92 92),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5661,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u20 20),Z6318,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3496,Z7014,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R (R Z7050 u82 82) u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),Z4911,(R Z7727 u116 116),(R u15 Z764 15)⟩,⟨Z1797,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1797,Z1797⟩,⟨Z2767,Z6412,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z233 65),Z3746,(R (R Z7177 u82 82) u83 83),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R Z5093 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1980 40),(R Z5886 u82 82),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2990 u42 42),Z6538,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z459,Z4026,(R (R Z7320 u83 83) u92 92),Z459⟩,⟨(R Z1339 u82 82),(R Z5363 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2238 u108 108),Z6118,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R (R Z6678 u108 108) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4550,Z7604,(R u79 Z658 79)⟩,⟨Z1517,(R (R Z5547 u48 48) u112 112),Z1517,Z1517⟩,⟨(R u113 Z2525 113),(R Z6230 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),Z6936,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7096,(R u65 Z34 65)⟩,⟨Z881,Z4956,(R Z7766 u116 116),Z881⟩,⟨(R u40 Z1823 40),(R Z5758 u102 102),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6447,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3811,(R Z7217 u82 82),Z284⟩,⟨Z1241,(R (R Z5134 u48 48) u112 112),Z1241,Z1241⟩,⟨(R u40 Z2043 40),(R Z6038 u83 83),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u106 Z3011 106),Z6564,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z497,Z4138,(R Z7351 u83 83),Z497⟩,⟨Z1397,(R (R Z5387 u86 86) u102 102),Z1397,Z1397⟩,⟨Z2313,(R Z6151 u108 108),Z2313,Z2313⟩,⟨Z3212,(R Z6703 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z706,(R (R Z4712 u48 48) u112 112),(R Z7641 u92 92),Z706⟩,⟨(R Z1548 u86 86),Z5596,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2542 49),(R Z6264 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R Z6973 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R (R Z7115 u92 92) u116 116),(R u1 Z101 1)⟩,⟨Z1027,Z4990,(R Z7816 u116 116),Z1027⟩,⟨Z1897,(R Z5802 u102 102),Z1897,Z1897⟩,⟨Z2860,(R (R Z6482 u92 92) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z335 79),Z3848,(R Z7242 u82 82),(R u79 Z335 79)⟩,⟨Z1286,(R (R Z5179 u48 48) u112 112),Z1286,Z1286⟩,⟨(R u106 Z2110 106),Z6064,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3071,Z6599,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4278 u86 86) u102 102),(R Z7432 u92 92),(R u79 Z543 79)⟩,⟨Z1469,Z5430,Z1469,Z1469⟩,⟨Z2348,(R Z6176 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z6895,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z722,(R Z4786 u86 86),(R Z7666 u92 92),Z722⟩,⟨(R Z1628 u24 24),(R Z5624 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),Z6298,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3701,Z7135,(R u68 Z182 68)⟩,⟨Z1084,(R (R Z5032 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1931,(R (R Z5833 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u113 Z2946 113),Z6512,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z3879,(R (R Z7269 u82 82) u116 116),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1302,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1302,Z1302⟩,⟨(R u106 Z2182 106),(R Z6090 u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z6654 u108 108),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z588,Z4422,(R Z7567 u92 92),Z588⟩,⟨Z1501,(R (R Z5517 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2401,(R Z6204 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R Z6913 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4859 u102 102),(R Z7692 u108 108),(R u79 Z746 79)⟩,⟨(R Z1733 u42 42),(R (R (R Z5676 u48 48) u102 102) u112 112),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2700,(R Z6330 u108 108),Z2700,Z2700⟩,⟨Z3506,(R Z7029 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R (R Z7056 u83 83) u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4919,(R Z7731 u116 116),(R u79 Z787 79)⟩,⟨Z1808,(R (R Z5739 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2774,Z6428,Z2774,Z2774⟩⟩,⟨⟨Z244,Z3763,(R Z7189 u82 82),Z244⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5104,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2019,Z5922,Z2019,Z2019⟩,⟨Z2995,Z6547,Z2995,Z2995⟩⟩,⟨⟨Z480,Z4038,(R Z7330 u83 83),Z480⟩,⟨Z1344,(R Z5371 u86 86),Z1344,Z1344⟩,⟨Z2251,Z6128,Z2251,Z2251⟩,⟨Z3195,(R Z6683 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z676,(R (R (R Z4606 u48 48) u102 102) u112 112),(R Z7626 u108 108),Z676⟩,⟨Z1525,(R (R (R Z5555 u48 48) u102 102) u112 112),Z1525,Z1525⟩,⟨(R u113 Z2529 113),(R Z6235 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3316 u112 112),Z6942,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7101,(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z4969,(R Z7789 u108 108),(R Z888 u20 20)⟩,⟨(R u40 Z1830 40),(R (R Z5775 u48 48) u112 112),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 Z2815 63),(R Z6454 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3817,(R Z7225 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨Z1256,Z5146,Z1256,Z1256⟩,⟨(R (R u40 Z2052 40) u48 48),Z6044,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u63 Z3025 63),Z6571,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4174 u48 48) u112 112),(R (R Z7396 u83 83) u116 116),(R u106 Z501 106)⟩,⟨Z1404,(R Z5395 u86 86),Z1404,Z1404⟩,⟨Z2326,(R Z6158 u116 116),Z2326,Z2326⟩,⟨Z3217,(R Z6708 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z710,Z4722,(R (R Z7647 u92 92) u108 108),Z710⟩,⟨(R Z1552 u86 86),Z5605,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2546 49),(R (R Z6276 u83 83) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z6978 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3663,Z7119,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1063,Z5002,(R (R Z7846 u108 108) u116 116),Z1063⟩,⟨Z1917,(R Z5806 u102 102),Z1917,Z1917⟩,⟨(R u88 Z2889 88),(R Z6488 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3859,(R Z7246 u82 82),(R u79 Z344 79)⟩,⟨Z1290,(R (R Z5188 u48 48) u112 112),Z1290,Z1290⟩,⟨(R u106 Z2116 106),Z6070,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3086,(R Z6611 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7439 u108 108),(R u79 Z551 79)⟩,⟨Z1479,Z5463,Z1479,Z1479⟩,⟨Z2368,(R (R Z6188 u82 82) u92 92),Z2368,Z2368⟩,⟨(R u63 Z3239 63),Z6899,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4795 u48 48) u86 86) u112 112),(R (R Z7678 u92 92) u108 108),(R u15 Z728 15)⟩,⟨(R u88 Z1646 88),Z5645,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2610 49),(R Z6303 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R Z6998 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3719,Z7151,(R u84 (R u68 Z186 68) 84)⟩,⟨Z1094,(R (R Z5052 u48 48) u112 112),Z1094,Z1094⟩,⟨(R u40 Z1935 40),(R (R Z5857 u48 48) u112 112),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2955 113),Z6519,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3885,(R (R (R Z7284 u82 82) u108 108) u116 116),(R u1 Z420 1)⟩,⟨Z1306,(R Z5341 u86 86),Z1306,Z1306⟩,⟨(R (R u106 Z2186 106) u108 108),Z6095,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3136 63),Z6660,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4458,(R Z7574 u92 92),(R (R Z614 u92 92) u108 108)⟩,⟨Z1505,Z5521,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6214 u82 82) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6917 u83 83),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4874 u102 102),Z7696,(R u79 Z750 79)⟩,⟨(R Z1737 u42 42),Z5696,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2719 49),Z6336,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3527,(R Z7034 u116 116),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7067 u83 83),(R u65 Z22 65)⟩,⟨(R Z810 u112 112),(R Z4940 u86 86),Z7744,(R Z810 u112 112)⟩,⟨Z1813,(R (R Z5747 u48 48) u112 112),Z1813,Z1813⟩,⟨Z2778,Z6435,Z2778,Z2778⟩⟩,⟨⟨Z262,Z3774,(R Z7193 u82 82),Z262⟩,⟨(R u88 Z1217 88),(R (R Z5111 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2028 u104 104),(R Z5943 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3003 106),(R Z6552 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4070,(R (R Z7334 u83 83) u92 92),(R Z484 u42 42)⟩,⟨Z1364,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1364,Z1364⟩,⟨(R (R Z2264 u42 42) u48 48),Z6135,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3199,(R Z6688 u108 108),Z3199,Z3199⟩⟩,⟨⟨Z690,(R (R Z4636 u48 48) u112 112),Z7632,Z690⟩,⟨Z1532,(R (R Z5573 u48 48) u112 112),Z1532,Z1532⟩,⟨(R u113 Z2533 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z6959 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,Z7105,(R u68 (R u65 Z62 65) 68)⟩,⟨Z936,Z4977,Z7796,Z936⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z5784 u48 48) u112 112),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),(R Z6460 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,(R (R Z7229 u82 82) u92 92),(R u15 Z305 15)⟩,⟨Z1262,Z5155,Z1262,Z1262⟩,⟨Z2083,(R Z6054 u92 92),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z6583 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z506,(R Z4258 u86 86),Z7421,Z506⟩,⟨Z1413,(R Z5410 u86 86),Z1413,Z1413⟩,⟨Z2330,Z6163,Z2330,Z2330⟩,⟨Z3222,(R Z6884 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z714,Z4737,(R (R Z7655 u92 92) u108 108),Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5613 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6283 u83 83) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,Z6982,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,Z7124,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),Z5010,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1922 u102 102),(R (R (R Z5812 u48 48) u102 102) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2917 49),Z6494,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3863,(R (R Z7252 u82 82) u108 108),(R u40 Z357 40)⟩,⟨Z1294,(R Z5314 u86 86),Z1294,Z1294⟩,⟨(R u106 Z2168 106),Z6079,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3093,(R Z6618 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z562,(R Z4310 u86 86),Z7451,Z562⟩,⟨Z1483,(R (R Z5484 u48 48) u112 112),Z1483,Z1483⟩,⟨(R Z2372 u48 48),(R Z6194 u82 82),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3248 127),(R Z6904 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4813,(R (R Z7682 u92 92) u116 116),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5650,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2655,Z6310,Z2655,Z2655⟩,⟨Z3489,Z7007,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3727,(R Z7165 u108 108),(R u1 Z200 1)⟩,⟨(R Z1100 u24 24),(R Z5074 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z1939 40),(R (R Z5864 u48 48) u112 112),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2965,(R Z6524 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z3974,(R Z7289 u82 82),(R u65 Z440 65)⟩,⟨Z1311,(R Z5350 u86 86),Z1311,Z1311⟩,⟨Z2191,Z6100,Z2191,Z2191⟩,⟨(R u127 Z3152 127),Z6667,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4474,Z7578,(R u15 Z630 15)⟩,⟨Z1509,Z5531,Z1509,Z1509⟩,⟨(R u49 Z2510 49),(R Z6219 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z6926 u83 83),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4894 u48 48) u112 112),(R Z7707 u108 108),(R u79 Z754 79)⟩,⟨Z1765,(R (R Z5703 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6344,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3538,(R Z7040 u82 82),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,(R Z7047 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4907,(R (R Z7724 u108 108) u116 116),(R u15 Z760 15)⟩,⟨Z1788,Z5714,Z1788,Z1788⟩,⟨(R u113 Z2745 113),Z6406,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3742,Z7172,(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),(R Z5083 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1944,Z5872,Z1944,Z1944⟩,⟨Z2987,Z6532,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z450 65),Z4002,(R (R Z7295 u83 83) u92 92),(R u65 Z450 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R (R Z5359 u48 48) u86 86) u112 112),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2235,(R Z6108 u83 83),Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R Z6674 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4538 u48 48) u112 112),(R Z7594 u116 116),(R u79 Z648 79)⟩,⟨Z1514,Z5540,Z1514,Z1514⟩,⟨(R u49 Z2521 49),(R Z6226 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3273 63),Z6933,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7080,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4950 u86 86),(R Z7761 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1819 40),(R Z5755 u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2801 u86 86),Z6442,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z270,Z3799,(R Z7201 u82 82),Z270⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5125,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z2037 40),(R Z6034 u82 82),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z3008 106),(R Z6560 u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4118,(R Z7343 u83 83),(R u106 Z492 106)⟩,⟨(R Z1390 u92 92),(R (R Z5384 u86 86) u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2301,Z6147,Z2301,Z2301⟩,⟨Z3209,Z6699,Z3209,Z3209⟩⟩,⟨⟨Z702,Z4704,(R (R Z7638 u92 92) u108 108),Z702⟩,⟨Z1542,Z5585,Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R Z6256 u83 83),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z6970,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7110 u92 92),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4987 u48 48) u112 112),(R Z7811 u108 108),Z1023⟩,⟨Z1893,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1893,Z1893⟩,⟨(R u127 Z2852 127),(R (R Z6475 u92 92) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3843,(R (R Z7236 u82 82) u92 92),(R u15 Z317 15)⟩,⟨Z1282,(R (R (R Z5161 u48 48) u102 102) u112 112),Z1282,Z1282⟩,⟨(R Z2107 u42 42),Z6060,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6592 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4267 u86 86),(R (R Z7429 u92 92) u108 108),(R u15 Z530 15)⟩,⟨Z1452,(R Z5417 u86 86),Z1452,Z1452⟩,⟨Z2344,(R (R Z6170 u82 82) u83 83),Z2344,Z2344⟩,⟨Z3227,Z6890,Z3227,Z3227⟩⟩,⟨⟨Z719,Z4749,(R Z7663 u92 92),Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6290 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3437,(R Z6989 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3696,(R Z7132 u108 108),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1081,Z5019,Z1081,Z1081⟩,⟨(R u40 Z1928 40),Z5826,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2935,Z6503,Z2935,Z2935⟩⟩,⟨⟨(R u68 Z390 68),Z3874,(R (R Z7262 u82 82) u116 116),(R u68 Z390 68)⟩,⟨Z1299,(R Z5329 u86 86),Z1299,Z1299⟩,⟨(R u106 Z2179 106),Z6086,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6626,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z578,Z4410,Z7484,Z578⟩,⟨Z1497,Z5510,Z1497,Z1497⟩,⟨Z2384,(R Z6200 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z6909 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4836,Z7688,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u20 20),Z6319,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3498,(R Z7024 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R Z7051 u82 82),(R u1 Z11 1)⟩,⟨(R u15 Z766 15),Z4915,Z7728,(R u15 Z766 15)⟩,⟨Z1798,(R Z5723 u102 102),Z1798,Z1798⟩,⟨Z2768,Z6415,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3747,(R (R (R Z7183 u82 82) u83 83) u108 108),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R (R Z5098 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1990,(R Z5887 u82 82),Z1990,Z1990⟩,⟨(R Z2991 u42 42),Z6539,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z462,Z4030,(R Z7321 u83 83),Z462⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5364 u86 86) u102 102),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2240 u108 108),Z6120,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R (R Z6679 u108 108) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4574 u48 48) u112 112),Z7611,(R u79 Z659 79)⟩,⟨Z1518,Z5548,Z1518,Z1518⟩,⟨(R u113 Z2526 113),(R Z6231 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z6937,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7097,Z35⟩,⟨(R Z885 u20 20),(R (R Z4962 u48 48) u112 112),(R Z7767 u116 116),(R Z885 u20 20)⟩,⟨(R u40 Z1824 40),(R Z5759 u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6448,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3813,(R (R Z7222 u82 82) u108 108),(R Z294 u86 86)⟩,⟨Z1242,Z5136,Z1242,Z1242⟩,⟨(R u40 Z2046 40),(R Z6040 u83 83),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3013,Z6566,Z3013,Z3013⟩⟩,⟨⟨(R u106 Z498 106),Z4142,(R (R Z7357 u83 83) u108 108),(R u106 Z498 106)⟩,⟨Z1398,(R (R Z5388 u86 86) u102 102),Z1398,Z1398⟩,⟨Z2318,(R Z6152 u108 108),Z2318,Z2318⟩,⟨Z3214,(R Z6704 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z707,(R (R Z4714 u48 48) u112 112),(R Z7642 u92 92),Z707⟩,⟨Z1549,Z5598,Z1549,Z1549⟩,⟨(R u49 Z2543 49),(R Z6270 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3376,(R Z6974 u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R Z7116 u92 92),(R u1 Z102 1)⟩,⟨Z1038,Z4997,(R Z7841 u116 116),Z1038⟩,⟨Z1911,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1911,Z1911⟩,⟨(R u40 Z2865 40),(R (R Z6484 u92 92) u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3849,(R (R Z7243 u82 82) u108 108),(R u79 Z340 79)⟩,⟨Z1287,Z5181,Z1287,Z1287⟩,⟨(R u106 Z2112 106),Z6066,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3079,Z6600,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z544 79),(R Z4290 u86 86),(R Z7433 u92 92),(R u79 Z544 79)⟩,⟨Z1470,Z5432,Z1470,Z1470⟩,⟨Z2356,(R Z6182 u82 82),Z2356,Z2356⟩,⟨(R u63 Z3234 63),(R Z6896 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z723,(R Z4788 u86 86),(R (R Z7673 u92 92) u108 108),Z723⟩,⟨Z1629,(R (R Z5628 u48 48) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2598 49),Z6299,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3703,Z7136,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1085,(R (R Z5043 u48 48) u112 112),Z1085,Z1085⟩,⟨Z1932,(R (R Z5834 u48 48) u112 112),Z1932,Z1932⟩,⟨(R u113 Z2947 113),(R Z6514 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3880,(R Z7270 u82 82),Z406⟩,⟨Z1303,(R Z5337 u86 86),Z1303,Z1303⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6091 u116 116),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3124,(R Z6655 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z590 u4 4),Z4426,(R Z7570 u92 92),(R Z590 u4 4)⟩,⟨Z1502,Z5518,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4864 u48 48) u112 112),Z7693,(R u79 Z747 79)⟩,⟨(R Z1734 u42 42),(R Z5679 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2701 49),(R Z6331 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R Z7030 u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z7057 u83 83),(R u65 Z19 65)⟩,⟨(R u79 Z789 79),Z4920,(R Z7736 u108 108),(R u79 Z789 79)⟩,⟨Z1809,Z5741,Z1809,Z1809⟩,⟨Z2775,(R Z6430 u108 108),Z2775,Z2775⟩⟩,⟨⟨Z247,Z3765,(R (R Z7190 u82 82) u92 92),Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5105,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2024 u104 104),(R Z5935 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z2997 106),Z6548,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4042,(R Z7331 u83 83),(R Z481 u42 42)⟩,⟨Z1349,(R Z5372 u86 86),Z1349,Z1349⟩,⟨Z2252,Z6130,Z2252,Z2252⟩,⟨Z3196,(R Z6684 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z682,(R (R (R Z4607 u48 48) u102 102) u112 112),Z7629,Z682⟩,⟨Z1527,(R Z5556 u102 102),Z1527,Z1527⟩,⟨(R u113 Z2530 113),(R Z6236 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z6943 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7102 u108 108),(R u1 Z43 1)⟩,⟨Z889,(R Z4970 u102 102),(R Z7790 u108 108),Z889⟩,⟨Z1832,Z5777,Z1832,Z1832⟩,⟨(R u63 Z2826 63),(R Z6455 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3823,(R Z7226 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨Z1257,(R Z5148 u102 102),Z1257,Z1257⟩,⟨(R u40 Z2053 40),Z6050,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u63 Z3037 63),Z6572,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4178,(R Z7397 u83 83),(R u106 Z503 106)⟩,⟨Z1406,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1406,Z1406⟩,⟨Z2327,(R Z6159 u116 116),Z2327,Z2327⟩,⟨Z3218,Z6710,Z3218,Z3218⟩⟩,⟨⟨Z711,Z4726,(R Z7648 u92 92),Z711⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R Z6278 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,(R (R Z6979 u92 92) u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3665,Z7120,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1064,(R Z5003 u102 102),(R Z7848 u108 108),Z1064⟩,⟨(R Z1918 u102 102),(R (R (R Z5807 u48 48) u102 102) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2900 88),(R Z6490 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3860,(R Z7247 u82 82),(R u79 Z346 79)⟩,⟨Z1291,(R (R Z5189 u48 48) u112 112),Z1291,Z1291⟩,⟨(R u106 Z2119 106),Z6071,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3087,(R Z6612 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z555 79),(R Z4302 u86 86),Z7440,(R u79 Z555 79)⟩,⟨Z1480,(R Z5464 u102 102),Z1480,Z1480⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6190 u82 82),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u63 Z3242 63),Z6900,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4796 u86 86),(R (R (R Z7679 u92 92) u108 108) u116 116),(R u15 Z730 15)⟩,⟨(R u88 Z1647 88),(R (R Z5647 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2632 113),(R Z6304 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z6999,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3722,Z7162,(R u84 (R u68 Z187 68) 84)⟩,⟨Z1095,(R (R Z5053 u48 48) u112 112),Z1095,Z1095⟩,⟨(R u40 Z1936 40),(R (R Z5858 u48 48) u112 112),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2956 113),Z6520,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R (R Z7285 u82 82) u108 108),(R u1 Z426 1)⟩,⟨Z1307,(R Z5342 u86 86),Z1307,Z1307⟩,⟨(R u106 Z2187 106),Z6096,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3137 63),(R Z6662 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,Z4462,(R (R Z7575 u92 92) u116 116),Z618⟩,⟨Z1506,(R Z5523 u102 102),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6215 u82 82) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6919 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4879 u48 48) u112 112),(R Z7700 u108 108),(R u79 Z751 79)⟩,⟨(R u106 Z1752 106),Z5697,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2727 113),(R Z6338 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3528,(R Z7035 u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7069,(R u65 Z24 65)⟩,⟨Z811,(R Z4941 u86 86),(R Z7745 u116 116),Z811⟩,⟨Z1814,(R (R Z5748 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2779,Z6436,Z2779,Z2779⟩⟩,⟨⟨Z263,Z3793,(R (R Z7197 u82 82) u108 108),Z263⟩,⟨(R u88 Z1218 88),Z5114,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2031 40),Z5947,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3004,Z6555,Z3004,Z3004⟩⟩,⟨⟨(R Z485 u42 42),Z4074,(R (R Z7337 u83 83) u92 92),(R Z485 u42 42)⟩,⟨Z1366,(R Z5379 u86 86),Z1366,Z1366⟩,⟨(R Z2266 u42 42),Z6136,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3200,(R Z6691 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z691,(R (R Z4678 u48 48) u112 112),(R Z7633 u92 92),Z691⟩,⟨Z1533,(R (R Z5577 u48 48) u112 112),Z1533,Z1533⟩,⟨(R u113 Z2534 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,Z6960,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,Z7106,(R u68 (R u65 Z63 65) 68)⟩,⟨Z937,Z4978,(R Z7805 u116 116),Z937⟩,⟨Z1871,(R (R Z5785 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z6462 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3831,(R (R Z7230 u82 82) u92 92),(R u15 Z308 15)⟩,⟨Z1264,Z5156,Z1264,Z1264⟩,⟨Z2095,(R Z6055 u92 92),Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z6584 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R Z4259 u86 86),Z7422,Z512⟩,⟨(R Z1415 u20 20),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2338,Z6164,Z2338,Z2338⟩,⟨Z3223,(R Z6885 u83 83),Z3223,Z3223⟩⟩,⟨⟨Z715,Z4738,(R (R Z7657 u92 92) u116 116),Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5614,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6284 u83 83) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,Z6984,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3690,(R Z7125 u116 116),(R u84 (R u68 Z173 68) 84)⟩,⟨(R Z1071 u86 86),Z5011,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1923,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6495,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3864,(R Z7253 u82 82),(R (R Z374 u4 4) u24 24)⟩,⟨Z1295,(R Z5315 u86 86),Z1295,Z1295⟩,⟨(R u106 Z2169 106),Z6080,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3094,(R Z6619 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z565,(R (R Z4354 u48 48) u112 112),Z7459,Z565⟩,⟨Z1490,(R (R Z5495 u48 48) u112 112),Z1490,Z1490⟩,⟨(R Z2373 u42 42),(R Z6195 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3249 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4815,(R Z7683 u92 92),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5653,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,Z6311,Z2664,Z2664⟩,⟨Z3491,(R Z7011 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3729,(R Z7166 u108 108),(R u1 Z201 1)⟩,⟨(R Z1102 u24 24),(R Z5075 u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 Z1940 40),(R (R Z5865 u48 48) u112 112),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2972,Z6526,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z441 65),Z3978,(R (R Z7290 u82 82) u116 116),(R u65 Z441 65)⟩,⟨Z1320,(R Z5351 u86 86),Z1320,Z1320⟩,⟨Z2211,(R Z6102 u82 82),Z2211,Z2211⟩,⟨(R u127 Z3153 127),Z6668,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4498 u48 48) u112 112),(R Z7583 u108 108),(R u15 Z634 15)⟩,⟨Z1510,Z5532,Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R Z6220 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R (R Z6927 u83 83) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4898 u48 48) u112 112),Z7708,(R u79 Z755 79)⟩,⟨Z1774,(R (R Z5704 u48 48) u112 112),Z1774,Z1774⟩,⟨(R u113 Z2738 113),Z6346,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R (R Z7041 u82 82) u92 92),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37328 ok37328)
