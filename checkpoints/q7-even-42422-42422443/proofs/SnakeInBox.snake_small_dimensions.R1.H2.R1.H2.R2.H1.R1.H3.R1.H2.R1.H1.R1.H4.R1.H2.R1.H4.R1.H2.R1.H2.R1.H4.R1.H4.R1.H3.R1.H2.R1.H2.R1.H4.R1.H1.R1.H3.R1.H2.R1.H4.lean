import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s40059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056415) (lf 8707745985290935238668) (lf 57349)) (node (lf 8043618171440365453450) (lf 878294296514854936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 9150548910053085855760) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 891817738707189768) (lf 15906676901) (lf 15906676901))) (node (node (lf 1122313) (lf 3440927) (lf 747687703466000420) (lf 1122313)) (node (lf 1368227) (lf 1080971124227833896) (lf 1368227) (lf 1368227)) (node (lf 1908933) (lf 7895981168451274506268) (lf 1908933) (lf 1908933)) (node (lf 62129722712109) (lf 122606687223846) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1140973579) (lf 3342663) (lf 9002893904764476096550) (lf 1140973579)) (node (lf 129204361732267) (lf 954870335869190202) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953375891) (lf 9298023796645367906344) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 1099000917913403462) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14295408787) (lf 3342709) (lf 7748515314347014651954) (lf 14295408787)) (node (lf 8929061901273685835922) (lf 6346382602065745772560) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698504347) (lf 9150422830154240180278) (lf 14698504347) (lf 14698504347)) (node (lf 1693419988264583272) (lf 801715504489578504) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1138823) (lf 1056881) (lf 7231889370199221420052) (lf 1138823)) (node (lf 10805813397) (lf 963877532842246168) (lf 10805813397) (lf 10805813397)) (node (lf 1564855) (lf 7084306412609045069848) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 14966423564) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342585993) (lf 3457321) (lf 11006509092) (lf 11342585993)) (node (lf 8412490009117514285188) (lf 963864889196724268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772377291) (lf 7600923335263932383260) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 516156) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842263877932630150) (lf 3473751) (lf 93463857561642) (lf 7600842263877932630150)) (node (lf 59926403964941) (lf 1080969474624847936) (lf 59926403964941) (lf 59926403964941)) (node (lf 1531287650685190164) (lf 7084333445201925619756) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16846315731) (lf 6051162634893771505672) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 3539325) (lf 1062957271447273532) (lf 5838921751)) (node (lf 11437512784544503578662) (lf 7822176171160722800656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 23623368784) (lf 9150566947541339553850) (lf 23623368784) (lf 23623368784)) (node (lf 8255332443) (lf 8707908112678497615880) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 134150351650836) (lf 2483134469)) (node (lf 1269911) (lf 878304192388087836) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 8855256894083166552088) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 14966489108) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476770955) (lf 3359031) (lf 8560199067492894195748) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 837765199141748782) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806795) (lf 6862963506918730334248) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449927727) (lf 15839256684) (lf 7449927727) (lf 7449927727))) (node (node (lf 87970662170764) (lf 3162467) (lf 14093533244) (lf 87970662170764)) (node (lf 25841409253391) (lf 981901280086278228) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 9297996777246626889772) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 7748299118475156291592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261021641035644936) (lf 138551552344099) (lf 7748524331441874059332) (lf 1261021641035644936)) (node (lf 16711606441) (lf 6715398548333900709904) (lf 16711606441) (lf 16711606441)) (node (lf 1925349) (lf 9298276011418640646208) (lf 1925349) (lf 1925349)) (node (lf 68727732084797) (lf 7231871351402665394188) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 909808493958610964) (lf 1006706695)) (node (lf 270361) (lf 774711505823563816) (lf 270361) (lf 270361)) (node (lf 12027736546106338197510) (lf 6346436651858344083484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960523) (lf 122606552842276) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887652997286160605188) (lf 3408193) (lf 111061815083046) (lf 9887652997286160605188)) (node (lf 15637749925) (lf 878304194132918326) (lf 15637749925) (lf 15637749925)) (node (lf 5436465169) (lf 7822239234749645635624) (lf 5436465169) (lf 5436465169)) (node (lf 62129856913489) (lf 891820491177246788) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 3309933) (lf 127556905664586) (lf 14161240211)) (node (lf 1466419) (lf 1135043458626453624) (lf 1466419) (lf 1466419)) (node (lf 2040021) (lf 9298140892434703007788) (lf 2040021) (lf 2040021)) (node (lf 7986896951) (lf 747672308961034248) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946378251) (lf 878304191582781456) (lf 9003074065242245660740) (lf 1946378251)) (node (lf 67624059232299) (lf 7600923328666862616592) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315726437) (lf 14965792828) (lf 7315726437) (lf 7315726437)) (node (lf 16980549869) (lf 129751768203276) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 548869) (lf 2023615) (lf 9002956940865608237068) (lf 548869)) (node (lf 33537319477269) (lf 878297595049787416) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311901) (lf 9150666003643397701648) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 105012487913480) (lf 1892455) (lf 1892455))) (node (node (lf 13745036271621) (lf 3178789) (lf 765702100633337892) (lf 13745036271621)) (node (lf 24741763391493) (lf 1116999921246863400) (lf 24741763391493) (lf 24741763391493)) (node (lf 127556637982856) (lf 9297933718055750565916) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788193594314408036) (lf 1099000915765919782) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 3293515) (lf 97867943788586) (lf 5301723147)) (node (lf 129205167055019) (lf 1080971125435793466) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 9150512894450206359592) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986913395) (lf 1099000918181838922) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312389) (lf 3424633) (lf 8707755013380910923826) (lf 10537312389)) (node (lf 12013838485) (lf 7084252365015470014480) (lf 12013838485) (lf 12013838485)) (node (lf 16980336853) (lf 8855364996966898057270) (lf 16980336853) (lf 16980336853)) (node (lf 16712130793) (lf 882780298319200264) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1204363) (lf 17249050865) (lf 7748398204264028389396) (lf 1204363)) (node (lf 270363) (lf 1134996726496591896) (lf 270363) (lf 270363)) (node (lf 1441222253865320508) (lf 9150341748868272947224) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1908841) (lf 1004411577950584844) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3260715) (lf 134151425392676) (lf 1006739467)) (node (lf 56628540153895) (lf 1080958476085461027) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906463941) (lf 9298023790048298139676) (lf 15906463941) (lf 15906463941)) (node (lf 139104127590573) (lf 14966882372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898505) (lf 3391835) (lf 9002893906963499352106) (lf 44531361898505)) (node (lf 59927477723149) (lf 1135012670153392192) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916693) (lf 6863008545114027376684) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 630578718649188360) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 3441023) (lf 1044943972181000252) (lf 12282159251)) (node (lf 12282388631) (lf 9297915697060171284496) (lf 12282388631) (lf 12282388631)) (node (lf 193522637078560) (lf 8855365002464456196160) (lf 193522637078560) (lf 193522637078560)) (node (lf 8255135803) (lf 7231790286609372577804) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 801722102901522452) (lf 4630814725)) (node (lf 1237135) (lf 927848736091652124) (lf 1237135) (lf 1237135)) (node (lf 1459221260487139394) (lf 9297996766251510611992) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175145189) (lf 1004411578487455764) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624369291) (lf 3522871) (lf 8707908128071660404772) (lf 13624369291)) (node (lf 57727112241189) (lf 954858789453594670) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197523471) (lf 7895981175048344272936) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194343) (lf 1004411580500721714) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 3309923) (lf 108864805060676) (lf 1543675923)) (node (lf 11142328850567594852390) (lf 981902379597906006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1540295949585891350) (lf 8043645201829859950636) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712114405) (lf 6125057697579801018376) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893333) (lf 878287698908119056) (lf 7748542345840383574084) (lf 10268893333)) (node (lf 2040001) (lf 8855220860888101011472) (lf 2040001) (lf 2040001)) (node (lf 1925351) (lf 9150539936938691559502) (lf 1925351) (lf 1925351)) (node (lf 68727329366077) (lf 7231889365801174908940) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764917767) (lf 3293461) (lf 945837291111841812) (lf 4764917767)) (node (lf 10805813401) (lf 819747502097350696) (lf 10805813401) (lf 10805813401)) (node (lf 13893165191) (lf 7084306414808068325404) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 122606553006116) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 3522881) (lf 129753513033766) (lf 10537246859)) (node (lf 1400875) (lf 954870335600754742) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7084387486198430908456) (lf 1728595) (lf 1728595)) (node (lf 70926084153425) (lf 107757508788287) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 15944596496403) (lf 3375473) (lf 15570108496) (lf 15944596496403)) (node (lf 11289920813158002606098) (lf 6420151563962208682000) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136353804877976) (lf 7084369475098456277038) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712130791) (lf 7231889363602151653384) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107127827) (lf 927848735286345744) (lf 9002956972751445442630) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 8855301925681393827856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 1004384089891045384) (lf 7852630117) (lf 7852630117)) (node (lf 1056879) (lf 7453286323483111211020) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 155659) (lf 2105473) (lf 7748371182666264117268) (lf 155659)) (node (lf 10478020867438799962132) (lf 864780748853870616) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11658900734477227884572) (lf 6346382606463792283672) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047274535) (lf 1062972116733624328) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740061028098481635332) (lf 3309861) (lf 8560054952304818077732) (lf 9740061028098481635332)) (node (lf 88255274378863047984037892) (lf 819749701120606252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829174300683) (lf 7822239228152575868956) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788193594314358828) (lf 1004410480452206634) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731956871) (lf 3244369) (lf 115460130095146) (lf 9731956871)) (node (lf 8633913990596238000266) (lf 1135014320964337722) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 9150539916047970631720) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 134155384815696) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237015) (lf 3539321) (lf 945853783786258482) (lf 1237015)) (node (lf 2007189) (lf 8855139796094808195088) (lf 2007189) (lf 2007189)) (node (lf 16980336797) (lf 7600923351756606799930) (lf 16980336797) (lf 16980336797)) (node (lf 2040053) (lf 1062924286098374664) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597587) (lf 1157563659344281792) (lf 9932603412) (lf 1597587)) (node (lf 188431) (lf 774704900767768604) (lf 188431) (lf 188431)) (node (lf 17248559265) (lf 7822194189957278826520) (lf 17248559265) (lf 17248559265)) (node (lf 66527500738601) (lf 1004418175020449804) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2885804043) (lf 3457327) (lf 90165322678308) (lf 2885804043)) (node (lf 100617059377319) (lf 1116987276527599660) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906463885) (lf 9150539909450900865052) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 14966931530) (lf 1957999) (lf 1957999))) (node (node (lf 10035389081661512728588) (lf 3318163) (lf 11946033202) (lf 10035389081661512728588)) (node (lf 130303739076749) (lf 963883583041880142) (lf 130303739076749) (lf 130303739076749)) (node (lf 2007253) (lf 7896026213243641315372) (lf 2007253) (lf 2007253)) (node (lf 68727597867109) (lf 630578719991365640) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429905047) (lf 107212852977692) (lf 1044946171204288572) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 7084324422609508073488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827459) (lf 8043735284817523802176) (lf 827459) (lf 827459)) (node (lf 16846315739) (lf 738667308729532428) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 10000375941) (lf 3195149) (lf 1098959680723976212) (lf 10000375941)) (node (lf 8191210140627507527822) (lf 981891931620196380) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 7822347312344609701912) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803241) (lf 1062972117538930708) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 24740957888523) (lf 3506491) (lf 765703200144965670) (lf 24740957888523)) (node (lf 1333122667058085924) (lf 981891932828155950) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 113813078204559) (lf 9297933724652820332584) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 1099000916571226162) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3228009) (lf 127556503011396) (lf 5570453523)) (node (lf 131403384971431) (lf 1080983770423492698) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134423) (lf 7822347323339725979692) (lf 14430134423) (lf 14430134423)) (node (lf 16443547861) (lf 7231862342004387381256) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780629) (lf 878294295977984016) (lf 1044942872669454404) (lf 10805780629)) (node (lf 12953395353) (lf 7084369458605781860368) (lf 12953395353) (lf 12953395353)) (node (lf 1990891) (lf 9150666041026793046100) (lf 1990891) (lf 1990891)) (node (lf 14020102025499227553852) (lf 97865930522636) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 11208302727) (lf 3490073) (lf 9002956945263654748180) (lf 11208302727)) (node (lf 12953329817) (lf 864783498371137576) (lf 12953329817) (lf 12953329817)) (node (lf 118211393151111) (lf 9150341751067296202780) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 1004396186532397094) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537279629) (lf 3227973) (lf 882796790993616934) (lf 10537279629)) (node (lf 32438613270539) (lf 1080971125167358006) (lf 32438613270539) (lf 32438613270539)) (node (lf 63228026216531) (lf 9150422822457658785832) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242064) (lf 1044942872669356095) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10182728842672787832836) (lf 3482023) (lf 134154512400466) (lf 10182728842672787832836)) (node (lf 16308953267) (lf 7600743184681767469072) (lf 16308953267) (lf 16308953267)) (node (lf 1558312547387064394) (lf 8855301942174068244526) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 16577781943) (lf 107761266884616) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 1080953530431176720) (lf 1098989367538090058) (lf 10537361547)) (node (lf 1126004372998078634) (lf 7896134284241535614992) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564517) (lf 860280996443275272) (lf 7852564517) (lf 7852564517)) (node (lf 14093889000144529899582) (lf 891789696731414540) (lf 14093889000144529899582) (lf 14093889000144529899582))))) (node (node (node (node (lf 1138821) (lf 8658067521) (lf 7453232284685629177876) (lf 1138821)) (node (lf 86322065875085) (lf 954852741401444376) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 8855139800492854706200) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 1004393985764278284) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342520455) (lf 3227943) (lf 11006345252) (lf 11342520455)) (node (lf 11342749829) (lf 864785697394393132) (lf 11342749829) (lf 11342749829)) (node (lf 12175328519691862294538) (lf 7822257242551085383708) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104127639725) (lf 1062972119015325738) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892706443) (lf 3424597) (lf 7231925411090868355114) (lf 13892706443)) (node (lf 24741897609229) (lf 954868679756505152) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 9150666016837537234984) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1099000918718709842) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 3391869) (lf 891820483057057852) (lf 3691175955)) (node (lf 30239992635415) (lf 6715371526736136437776) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553096568988) (lf 9298023806540972556346) (lf 138553096568988) (lf 138553096568988)) (node (lf 2040041) (lf 9002893888271801679880) (lf 2040041) (lf 2040041)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 9932767252) (lf 1409359877)) (node (lf 1319063) (lf 878297595318222876) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 7822203197156533583896) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 1004392886789505044) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5033517067) (lf 3227955) (lf 8560172045895129923620) (lf 5033517067)) (node (lf 127005875364007) (lf 1135001672419401772) (lf 127005875364007) (lf 127005875364007)) (node (lf 1941645) (lf 9298239962830412316700) (lf 1941645) (lf 1941645)) (node (lf 7584210991) (lf 14094426194) (lf 7584210991) (lf 7584210991))) (node (node (lf 88520417976457) (lf 3473761) (lf 13153894460) (lf 88520417976457)) (node (lf 129753983303820) (lf 1080977173353726030) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443416725) (lf 7600896322462261133356) (lf 16443416725) (lf 16443416725)) (node (lf 13724918087124272316500) (lf 81372987424776) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 18143619751945) (lf 116561319460899) (lf 1098993765584617532) (lf 18143619751945)) (node (lf 2039991) (lf 8043555114444149587984) (lf 2039991) (lf 2039991)) (node (lf 876611) (lf 8855401031261475225664) (lf 876611) (lf 876611)) (node (lf 16846119099) (lf 8560027917512914272268) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221666949) (lf 3326221) (lf 8560172037099036901396) (lf 13221666949)) (node (lf 4362346525) (lf 1116999920441557020) (lf 4362346525) (lf 4362346525)) (node (lf 15369674949) (lf 8855392002071987912728) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 11006369828) (lf 1925227) (lf 1925227))) (node (node (lf 9887580933094851559428) (lf 3277117) (lf 97867675353126) (lf 9887580933094851559428)) (node (lf 11342766217) (lf 1116999921649516590) (lf 11342766217) (lf 11342766217)) (node (lf 1071978770998050958) (lf 9150368779262130241576) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 14965932092) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 3178861) (lf 127556637229126) (lf 14161191059)) (node (lf 1071961176664260774) (lf 1117024662070427760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761493) (lf 9298113870836938735660) (lf 1761493) (lf 1761493)) (node (lf 8121147495) (lf 9002749773083725561864) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780617) (lf 878297594512916496) (lf 8707809066472044118084) (lf 10805780617)) (node (lf 1531963) (lf 7084387473004291375120) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 9298276037806919712880) (lf 1990819) (lf 1990819)) (node (lf 16980599021) (lf 111060070252556) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 747687702123823140) (lf 11208417415)) (node (lf 319523) (lf 963877533915988008) (lf 319523) (lf 319523)) (node (lf 13356277897) (lf 6862963500321660567580) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 122606687060006) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988677) (lf 3162439) (lf 1062940778772791334) (lf 11610988677)) (node (lf 90068884478223274941366282) (lf 864793393975787578) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 7896071247040891846696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 1004418178912763974) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182981046451145187332) (lf 3195253) (lf 882803388063383602) (lf 10182981046451145187332)) (node (lf 102816619585683) (lf 8855121781696298680336) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698569931) (lf 8855392014166615818286) (lf 14698569931) (lf 14698569931)) (node (lf 66528440393833) (lf 115457848393736) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111123) (lf 1134996725959720976) (lf 1098993765584617552) (lf 14698111123)) (node (lf 35738222026797) (lf 9298086833846011674640) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241477) (lf 1004400582565707784) (lf 15638241477) (lf 15638241477)) (node (lf 2105567) (lf 1062926485121630220) (lf 2105567) (lf 2105567)))))) (node (node (node (node (node (lf 90117) (lf 2056383) (lf 9002893890470824935436) (lf 90117)) (node (lf 1286173) (lf 774708756306296856) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 9298122862643030704144) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 1004411577682149384) (lf 16443547813) (lf 16443547813))) (node (node (lf 13745036271623) (lf 3473695) (lf 8707610890496253411364) (lf 13745036271623)) (node (lf 1400995) (lf 1116985074618007587) (lf 1400995) (lf 1400995)) (node (lf 1613961) (lf 8043555121041219354652) (lf 1613961) (lf 1613961)) (node (lf 68727060930661) (lf 1004418176765280294) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973575) (lf 3162443) (lf 8707773021182350671910) (lf 1140973575)) (node (lf 102815948431499) (lf 963877535123947578) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 7822347321140702724136) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 122609103142986) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 86321931657349) (lf 3252619) (lf 8560172053591711318066) (lf 86321931657349)) (node (lf 1466533) (lf 6420169578360718196752) (lf 1466533) (lf 1466533)) (node (lf 138003407855819) (lf 7822284278442500816950) (lf 138003407855819) (lf 138003407855819)) (node (lf 1693423836756623464) (lf 7453286321284087955464) (lf 1693423836756623464) (lf 1693423836756623464)))) (node (node (node (lf 1204359) (lf 8657969217) (lf 7305676346494193844244) (lf 1204359)) (node (lf 10805813389) (lf 981891931351760920) (lf 10805813389) (lf 10805813389)) (node (lf 1564847) (lf 7600815246673852039192) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 882810539720867852) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342651529) (lf 3522857) (lf 115459727441956) (lf 11342651529)) (node (lf 1368103) (lf 963877534184423468) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 7822284264148849655836) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091565) (lf 1564732) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1187857) (lf 3490135) (lf 1062942977796046890) (lf 1187857)) (node (lf 33538124849165) (lf 1080971125838446656) (lf 33538124849165) (lf 33538124849165)) (node (lf 1745107) (lf 7822203208151649861676) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 6124949611188743929864) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 3359103) (lf 1098986069003108412) (lf 10268893331)) (node (lf 11437512784544503578646) (lf 8043537100045640073232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 23622975520) (lf 9298239979323086733370) (lf 23622975520) (lf 23622975520)) (node (lf 8255332411) (lf 9003074032256896827400) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 7231925398996240449556) (lf 4630618117)) (node (lf 1269903) (lf 864780749122306076) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 7084387477402337886232) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 1004400583371014164) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624254603) (lf 3424567) (lf 8707773020082839044132) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 864786796906020910) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806791) (lf 7084324435803647606824) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 15839518828) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970662170760) (lf 3195235) (lf 15570108476) (lf 87970662170760)) (node (lf 61026049810471) (lf 1080980471888609364) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834326425623) (lf 7600923344060025405484) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549875) (lf 8559955857719852957704) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261025489527685128) (lf 734170311808974864) (lf 8707755023276515573828) (lf 1261025489527685128)) (node (lf 16711606425) (lf 6862972500923845558288) (lf 16711606425) (lf 16711606425)) (node (lf 1990885) (lf 7896161339924160348238) (lf 1990885) (lf 1990885)) (node (lf 68727732019261) (lf 8560036924712169029644) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 7748542319452104507412) (lf 2617319431)) (node (lf 4362346513) (lf 774711499381112872) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 6420223628153316507676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255266891) (lf 1004410480049553444) (lf 8255266891) (lf 8255266891))) (node (node (lf 86321394720907) (lf 3440961) (lf 11140726822) (lf 86321394720907)) (node (lf 128104447385737) (lf 864791194952532022) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434513) (lf 8855256902879259574312) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186217) (lf 1004411581708681284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161436819) (lf 3342701) (lf 129755928952906) (lf 14161436819)) (node (lf 32439284424723) (lf 5756068777307456864272) (lf 32439284424723) (lf 32439284424723)) (node (lf 1745049) (lf 9150666019036560490540) (lf 1745049) (lf 1745049)) (node (lf 7986798647) (lf 7231871349203642138632) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959660571) (lf 864780748316999696) (lf 7748542346939895201862) (lf 3959660571)) (node (lf 32439015923739) (lf 7822284257551779889168) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 122608834625599) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975724) (lf 134149814779916) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 90119) (lf 1958111) (lf 6125057704176870785044) (lf 90119)) (node (lf 33537050976269) (lf 878301993096364056) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 9298239956233342550032) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449944167) (lf 122604673957896) (lf 7449944167) (lf 7449944167))) (node (node (lf 22541666230281) (lf 3195173) (lf 7231889378995314442276) (lf 22541666230281)) (node (lf 55528357437477) (lf 1134999476013858856) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 7084333436405832597532) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 12819185706) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301723143) (lf 3359055) (lf 11408998442) (lf 5301723143)) (node (lf 6862972516324592599178) (lf 1116994973108994106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929188018558074372242) (lf 9298086847040151207976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255348851) (lf 122609640030288) (lf 8255348851) (lf 8255348851))) (node (node (lf 14295474325) (lf 3449251) (lf 909824986633027634) (lf 14295474325)) (node (lf 16443138213) (lf 7600761199080276983824) (lf 16443138213) (lf 16443138213)) (node (lf 14698586269) (lf 8855392018564662329398) (lf 14698586269) (lf 14698586269)) (node (lf 2040055) (lf 891787497708158984) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335435) (lf 17249050817) (lf 8560054943508725055508) (lf 1335435)) (node (lf 270359) (lf 1135014318682636312) (lf 270359) (lf 270359)) (node (lf 11806492703664705601568) (lf 6862963498122637312024) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642343) (lf 909832137485139980) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812045835) (lf 3309867) (lf 882795691481989156) (lf 1812045835)) (node (lf 56628540137479) (lf 1080958479508570156) (lf 56628540137479) (lf 56628540137479)) (node (lf 13624713357) (lf 8855364982673246896156) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 13289119814) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143082815497) (lf 3440987) (lf 9002956957358282653738) (lf 18143082815497)) (node (lf 95119232770189) (lf 1135014321366990912) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416787) (lf 7084369473998944649260) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867123) (lf 7231754255613330292744) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 3506559) (lf 1062958370958917692) (lf 14429642899)) (node (lf 12282290327) (lf 6420241635954756255760) (lf 12282290327) (lf 12282290327)) (node (lf 843877) (lf 9150512907644345892928) (lf 843877) (lf 843877)) (node (lf 16980599027) (lf 6125057699778824273932) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9463472261) (lf 3391755) (lf 7748434233061047418900) (lf 9463472261)) (node (lf 1826967) (lf 954870333855924252) (lf 1826967) (lf 1826967)) (node (lf 1459212463387459588) (lf 7822284261949826400280) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712016101) (lf 1004413777510744084) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624500363) (lf 3359035) (lf 9003056033251550101540) (lf 13624500363)) (node (lf 57727112241161) (lf 954870335063883822) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920481182758551566) (lf 8043555127638289121320) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194319) (lf 122607492530226) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 3342691) (lf 111063828348996) (lf 1812111379)) (node (lf 11142328850567594852366) (lf 1080981571400237142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1540295949585793046) (lf 8855301941074556616748) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 139104664461525) (lf 6272631650169745866760) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893321) (lf 756683904920084496) (lf 8560199085085080240196) (lf 10268893321)) (node (lf 1384601) (lf 9150368766067990708240) (lf 1384601) (lf 1384601)) (node (lf 1990887) (lf 9150666037728258162766) (lf 1990887) (lf 1990887)) (node (lf 14020102025499227619436) (lf 7748398199865981878284) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 1062930883168305172) (lf 4765048839)) (node (lf 10805813393) (lf 878301994170105896) (lf 10805813393) (lf 10805813393)) (node (lf 15503909063) (lf 7600815248872875294748) (lf 15503909063) (lf 15503909063)) (node (lf 16846266603) (lf 1004418176631062564) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988683) (lf 3547567) (lf 134151559610406) (lf 11610988683)) (node (lf 32438747504683) (lf 963877534855512118) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 7600896320263237877800) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184976) (lf 107764957970500) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46730922074131) (lf 3408241) (lf 15838576720) (lf 46730922074131)) (node (lf 11289920815357025861650) (lf 6715299469142098378768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 7822239238048180518958) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 8560054936911655288840) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644171) (lf 954870333050617872) (lf 8707908146763358076998) (lf 3959644171)) (node (lf 102816351084699) (lf 9150449830861283524624) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 860277697908342792) (lf 7315693637) (lf 7315693637)) (node (lf 1007735) (lf 801717704855011340) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 548875) (lf 8658067577) (lf 9002749779680795328532) (lf 548875)) (node (lf 10478020867438799962124) (lf 878307490654584856) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11658900736126696652828) (lf 6862891440528599253016) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 6912794663) (lf 1099000913752653832) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740061028098951421958) (lf 3326245) (lf 8707628904894762926116) (lf 9740061028098951421958)) (node (lf 10773348921001831055364) (lf 878301994438541356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979607051) (lf 9150404801462079504412) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104396091627) (lf 1004413778987139114) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745239183) (lf 3162451) (lf 127554758180906) (lf 11745239183)) (node (lf 8633913991695749628042) (lf 927847087293972544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 9298113868637915480104) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 1062972121699680338) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677910035) (lf 3187075) (lf 8707809056576439468082) (lf 1677910035)) (node (lf 16443023509) (lf 9150287701274697891856) (lf 16443023509) (lf 16443023509)) (node (lf 2072789) (lf 7822284280641524072506) (lf 2072789) (lf 2072789)) (node (lf 17249018089) (lf 7748515291257270468616) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 107762072190996) (lf 7158066364012550996100)) (node (lf 516111) (lf 774708756574732316) (lf 516111) (lf 516111)) (node (lf 140750441922720) (lf 8855211858086892765208) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528037642281) (lf 1062954524816015372) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033287691) (lf 3506479) (lf 1044925280483246116) (lf 5033287691)) (node (lf 96218610196615) (lf 1116999921515298860) (lf 96218610196615) (lf 96218610196615)) (node (lf 1941701) (lf 9298113862040845713436) (lf 1941701) (lf 1941701)) (node (lf 7584211051) (lf 655423) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035389081661512728584) (lf 3375457) (lf 127555295051826) (lf 10035389081661512728584)) (node (lf 95119165653132) (lf 981897981551394894) (lf 95119165653132) (lf 95119165653132)) (node (lf 1745045) (lf 8855256905078282829868) (lf 1745045) (lf 1745045)) (node (lf 68727597867093) (lf 8559919828922833928200) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7896026202252887867526) (lf 107214061027363) (lf 1062960569982206012) (lf 7896026202252887867526)) (node (lf 1581239) (lf 7600833256674315042832) (lf 1581239) (lf 1581239)) (node (lf 876647) (lf 8855392024062220468288) (lf 876647) (lf 876647)) (node (lf 16846315707) (lf 7231862344203410636812) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 7305793440084505690132) (lf 11074117765)) (node (lf 1318945) (lf 1080953531236483100) (lf 1318945) (lf 1318945)) (node (lf 1745093) (lf 8855364980474223640600) (lf 1745093) (lf 1745093)) (node (lf 16175145129) (lf 1099000914557960212) (lf 16175145129) (lf 16175145129))) (node (node (lf 24740152582149) (lf 3522875) (lf 7231889380094826070054) (lf 24740152582149)) (node (lf 11342766245) (lf 1080959579020197934) (lf 11342766245) (lf 11342766245)) (node (lf 131405532684431) (lf 6715398561528040243240) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 122608700391484) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3309929) (lf 129755526299716) (lf 10134659219)) (node (lf 131403384971407) (lf 1117012567442522202) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650887) (lf 8855364991469339918380) (lf 16577650887) (lf 16577650887)) (node (lf 9298276040563618513108) (lf 7453223270889304653832) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268876937) (lf 774708755769425936) (lf 1062957271447371844) (lf 10268876937)) (node (lf 16711688361) (lf 7822239221555506102288) (lf 16711688361) (lf 16711688361)) (node (lf 1925315) (lf 9298239993616737894484) (lf 1925315) (lf 1925315)) (node (lf 14020102025498824900668) (lf 9395732492) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 13355786375) (lf 3522841) (lf 9003056024455457079316) (lf 13355786375)) (node (lf 12953329809) (lf 878307491728326696) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 9297915703657241051164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 12819152934) (lf 16040943787) (lf 16040943787))) (node (node (lf 11611021453) (lf 3260741) (lf 909818389160493094) (lf 11611021453)) (node (lf 58827831877675) (lf 1116999922186387510) (lf 58827831877675) (lf 58827831877675)) (node (lf 50033618214931) (lf 9297996775047603634216) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323209296) (lf 1062972120760156228) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10182981046451145187346) (lf 3506545) (lf 129757942218856) (lf 10182981046451145187346)) (node (lf 12550824083) (lf 7822104113566684741648) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 9150449847353957941294) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16577650871) (lf 108860778528776) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 1080943082922860560) (lf 9002956974950468698186) (lf 12550643867)) (node (lf 1126004372998078618) (lf 8043708236831480463376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778560549) (lf 1004396184519131144) (lf 6778560549) (lf 6778560549)) (node (lf 2105595) (lf 909804095509331980) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1204357) (lf 8658034801) (lf 7748380189865518874644) (lf 1204357)) (node (lf 10537361557) (lf 954846689523949592) (lf 10537361557) (lf 10537361557)) (node (lf 516143) (lf 9297861658262689251352) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 860280996711710732) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907717) (lf 3260711) (lf 107763145932836) (lf 9731907717)) (node (lf 15369314469) (lf 878307491996762156) (lf 15369314469) (lf 15369314469)) (node (lf 14698537163) (lf 8855274910680699322396) (lf 14698537163) (lf 14698537163)) (node (lf 15906726061) (lf 1099000916034355242) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745222791) (lf 3359063) (lf 7748434245155675324458) (lf 11745222791)) (node (lf 59926403964965) (lf 954870336271843392) (lf 59926403964965) (lf 59926403964965)) (node (lf 1531287650685304900) (lf 9298239969427482083368) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443662515) (lf 1062977068226936936) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659603) (lf 3416479) (lf 909834881834975292) (lf 5838659603)) (node (lf 65424633258023) (lf 6862945479326081286160) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 7822347331036307374138) (lf 1827035) (lf 1827035)) (node (lf 2056315) (lf 945830694042075144) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 115458653700116) (lf 2483101701)) (node (lf 1319055) (lf 819744752848519196) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 8855220865286147522584) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 1004393986301149204) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 80396297311661228071944203) (lf 3277107) (lf 8707745998485074772004) (lf 80396297311661228071944203)) (node (lf 6715398561535624495238) (lf 1135014320024813612) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129755929673868) (lf 9298275991627431346204) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449960527) (lf 14966997074) (lf 7449960527) (lf 7449960527))) (node (node (lf 720655664502898824) (lf 3490145) (lf 13288128572) (lf 720655664502898824)) (node (lf 1062944631225090188) (lf 1117005970372755534) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295802005) (lf 7822257251347178405932) (lf 14295802005) (lf 14295802005)) (node (lf 13724936101522781798484) (lf 6567707497755597504520) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330320810210796666888) (lf 117660831105059) (lf 1062977062656868412) (lf 10330320810210796666888)) (node (lf 12953510057) (lf 8855211853688846254096) (lf 12953510057) (lf 12953510057)) (node (lf 876579) (lf 8855419045659984740416) (lf 876579) (lf 876579)) (node (lf 9298289549712696230074) (lf 9002749775282748817420) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 8707745989688981749780) (lf 13221798021)) (node (lf 270365) (lf 1134996726765027356) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 9150539907251877609496) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 12819136548) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652990688889487364) (lf 3326269) (lf 11140562982) (lf 9887652990688889487364)) (node (lf 15637749927) (lf 1135002774548742190) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770998018190) (lf 9297942731852075089960) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 122609640030268) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 3195245) (lf 129755660517446) (lf 12013723795)) (node (lf 1071961176664260750) (lf 1135039058432458864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711868629) (lf 8855401020266358947884) (lf 16711868629) (lf 16711868629)) (node (lf 8121147479) (lf 6272640657369000624136) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319065) (lf 819744752043212816) (lf 9002956971651933814852) (lf 1319065)) (node (lf 33539064487979) (lf 7896044212248988041232) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 122606552866852) (lf 1597603) (lf 1597603)) (node (lf 141304224719085) (lf 9395896332) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 7231871364596804927524) (lf 13355901063)) (node (lf 352291) (lf 981877088682983464) (lf 352291) (lf 352291)) (node (lf 1908935) (lf 7084324429206577840156) (lf 1908935) (lf 1908935)) (node (lf 9224444023324234301610) (lf 1004410480183771174) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611119757) (lf 3211591) (lf 7453367402570055188518) (lf 11611119757)) (node (lf 90068884532266470469812234) (lf 878307492936286266) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 8043645199630836695080) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 1062958376529264710) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86321931657363) (lf 3228021) (lf 97861904072754) (lf 86321931657363)) (node (lf 133603213631667) (lf 9150269686876188377104) (lf 133603213631667) (lf 133603213631667)) (node (lf 16846119123) (lf 9150539919346505515054) (lf 16846119123) (lf 16846119123)) (node (lf 70926621122665) (lf 127552476479496) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627467) (lf 1135014318145765392) (lf 1062977062656868432) (lf 12550627467)) (node (lf 35738222026781) (lf 8855391997673941401616) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241445) (lf 122604673794056) (lf 15638241445) (lf 15638241445)) (node (lf 2105535) (lf 882782498147827724) (lf 2105535) (lf 2105535)))))) (node (node (node (node (node (lf 155653) (lf 2023663) (lf 7748542315054057996300) (lf 155653)) (node (lf 15944730714125) (lf 878296495538143256) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221912093) (lf 8855419019271705673744) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369543845) (lf 909832137216704520) (lf 15369543845) (lf 15369543845))) (node (node (lf 22541129293831) (lf 3490079) (lf 9002758795676143108132) (lf 22541129293831)) (node (lf 1466531) (lf 1116985077504344104) (lf 1466531) (lf 1466531)) (node (lf 15637979273) (lf 8855211860285916020764) (lf 15637979273) (lf 15637979273)) (node (lf 62129722662957) (lf 1044957720237375526) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3154255887) (lf 3195211) (lf 1044926379995037734) (lf 3154255887)) (node (lf 129205167038635) (lf 981891933633462330) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 7896134297435675148328) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663525096) (lf 1004418179181199434) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537345173) (lf 3375481) (lf 8707746006181656166450) (lf 10537345173)) (node (lf 1466517) (lf 6715317483540607893520) (lf 1466517) (lf 1466517)) (node (lf 9224371956382669815962) (lf 8855301946572114755638) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1693423836756607080) (lf 8560090965708674318344) (lf 1693423836756607080) (lf 1693423836756607080)))) (node (node (node (lf 1335431) (lf 1056833) (lf 7453250299084138692628) (lf 1335431)) (node (lf 10537312397) (lf 1080971123154092056) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 7822176175558769311768) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1004410478438940684) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 3162411) (lf 127554355527716) (lf 6198790635083801870468)) (node (lf 30239724216359) (lf 981879287706239020) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 8855301932278463594524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177901) (lf 1826876) (lf 16175177901) (lf 16175177901))) (node (node (lf 9346855575561) (lf 3539287) (lf 7453367404769078444074) (lf 9346855575561)) (node (lf 59927477723173) (lf 1116998271643877440) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916741) (lf 8855220876281263800364) (lf 14295916741) (lf 14295916741)) (node (lf 16309182643) (lf 76974940848136) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893319) (lf 3383707) (lf 909835981346619452) (lf 10268893319)) (node (lf 11437512784544503480342) (lf 8855193839290336739344) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 23623368736) (lf 9298276008120105762874) (lf 23623368736) (lf 23623368736)) (node (lf 8255266907) (lf 6051198665889813790732) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 2483200005) (lf 3227913) (lf 7305712375291212873748) (lf 2483200005)) (node (lf 1564827) (lf 878307490923020316) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 7822257240352062128152) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 122605479100436) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 3473719) (lf 1044925280483409956) (lf 11476787339)) (node (lf 1384489) (lf 878307492130979886) (lf 1384489) (lf 1384489)) (node (lf 61028197556295) (lf 7600833269868454576168) (lf 61028197556295) (lf 61028197556295)) (node (lf 110620845065368920025317422) (lf 16376127604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87970662154376) (lf 3228003) (lf 15838576700) (lf 87970662154376)) (node (lf 61026049810447) (lf 1117009268907638868) (lf 61026049810447) (lf 61026049810447)) (node (lf 1540295949585891398) (lf 7822284272944942678060) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16443662549) (lf 8707529810309797806088) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261025489527668744) (lf 878285499884830736) (lf 9002902928456405270596) (lf 1261025489527668744)) (node (lf 1581225) (lf 7084333429808762830864) (lf 1581225) (lf 1581225)) (node (lf 1876163) (lf 8043735292514105196622) (lf 1876163) (lf 1876163)) (node (lf 70926889558125) (lf 93467883945996) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764803079) (lf 3227925) (lf 8560199058696801173524) (lf 4764803079)) (node (lf 270353) (lf 878296496611885096) (lf 270353) (lf 270353)) (node (lf 14430101703) (lf 6715371533333206204444) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 1004411579561197604) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940491) (lf 3473729) (lf 115459861659686) (lf 9731940491)) (node (lf 15637749897) (lf 878307492667850806) (lf 15637749897) (lf 15637749897)) (node (lf 7583965201) (lf 9150404808059149271080) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 909834889686761540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 134153975529546) (lf 7748434236364146507923)) (node (lf 63225878470707) (lf 6198790635077291409424) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711852185) (lf 9298239971626505338924) (lf 16711852185) (lf 16711852185)) (node (lf 7986667575) (lf 747672310303211528) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 878307490117713936) (lf 945864778902536262) (lf 6107144219)) (node (lf 67623924949035) (lf 7896071233846752313360) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 860264503768612872) (lf 7047258181) (lf 7047258181)) (node (lf 1056891) (lf 7231925394598193938444) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 155655) (lf 1958079) (lf 90169885884436) (lf 155655)) (node (lf 85835946946058649289785356) (lf 837759151089598488) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11658630518499585654812) (lf 9298275985030361579536) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7986815079) (lf 1004418174752014344) (lf 7986815079) (lf 7986815079))) (node (node (lf 9739988966106397196292) (lf 3227941) (lf 765702101975515172) (lf 9739988966106397196292)) (node (lf 10773096719422698307588) (lf 783720904101576748) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979639883) (lf 7822203199355556839452) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314407980) (lf 14966669354) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5301985295) (lf 3457359) (lf 107763548586026) (lf 5301985295)) (node (lf 8633913991695816810658) (lf 1116999922454822970) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206032956583854226) (lf 7896161319033439420456) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 129755190755408) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295408773) (lf 3473785) (lf 8560199075189475590194) (lf 14295408773)) (node (lf 1351829) (lf 7822122127965194256400) (lf 1351829) (lf 1351829)) (node (lf 2072795) (lf 8855401025763917086774) (lf 2072795) (lf 2072795)) (node (lf 16712114409) (lf 74772159889416) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1597579) (lf 17249018097) (lf 9002776801278559600660) (lf 1597579)) (node (lf 221207) (lf 756694358065217564) (lf 221207) (lf 221207)) (node (lf 11806492703664705601568) (lf 7084324427007554584600) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 105012756348940) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885787659) (lf 3326251) (lf 891802890870947876) (lf 2885787659)) (node (lf 88859811084653856798556166) (lf 1080958476085649452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1941707) (lf 9298086840443081441308) (lf 1941707) (lf 1941707)) (node (lf 16980484269) (lf 14966898758) (lf 16980484269) (lf 16980484269))) (node (node (lf 44531361882121) (lf 3490139) (lf 11945869362) (lf 44531361882121)) (node (lf 130303739125925) (lf 954876376337989667) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916693) (lf 7600878308063751618604) (lf 14295916693) (lf 14295916693)) (node (lf 66528306159701) (lf 7305541231908302716936) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159239) (lf 3539327) (lf 1098987168514752572) (lf 12282159239)) (node (lf 16577388711) (lf 6715389541134645952528) (lf 16577388711) (lf 16577388711)) (node (lf 876645) (lf 9298086860234290741312) (lf 876645) (lf 876645)) (node (lf 16980599019) (lf 6272631652368769122316) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 3457291) (lf 8560090972305744085012) (lf 10000343173)) (node (lf 1564815) (lf 963877533110681628) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 8855301930079440338968) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241449) (lf 122605479264276) (lf 15638241449) (lf 15638241449))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 9003074047650059616292) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 963877534318641198) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920481182758518798) (lf 8855211866882985787432) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194287) (lf 1004418177570586674) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3178857) (lf 13153992772) (lf 3422724115)) (node (lf 11142328850567594819598) (lf 1117010368419266646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134471) (lf 9150449846254446313516) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 90169080578056) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253527) (lf 756694357259911184) (lf 9002920942854914785348) (lf 1253527)) (node (lf 2039977) (lf 9297942718657935556624) (lf 2039977) (lf 2039977)) (node (lf 1892547) (lf 9298239990318203011150) (lf 1892547) (lf 1892547)) (node (lf 114852675792889672658419772) (lf 8707628891700623392780) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 1098959680724140052) (lf 9597689991)) (node (lf 12953329821) (lf 837761900606865448) (lf 12953329821) (lf 12953329821)) (node (lf 14430036103) (lf 7822176177757792567324) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 1062972118612672548) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940485) (lf 3178821) (lf 7231925408891845099558) (lf 9731940485)) (node (lf 25841543503883) (lf 981884785264377910) (lf 25841543503883) (lf 25841543503883)) (node (lf 47834460741651) (lf 7822257249148155150376) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323242088) (lf 122608700489796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944596496389) (lf 3441009) (lf 16375513168) (lf 15944596496389)) (node (lf 12550856883) (lf 6862873421732043227152) (lf 12550856883) (lf 12550856883)) (node (lf 67626072694859) (lf 7822257252446690033710) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 97865662087176) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 963877532305375248) (lf 945866977925791818) (lf 6107389979)) (node (lf 138001260109995) (lf 9298023783451228373008) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 1004392885984198664) (lf 7315693605) (lf 7315693605)) (node (lf 1007727) (lf 8707664920497642422284) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067569) (lf 91269397528596) (lf 77978150488493595035746308)) (node (lf 10478020865789331144716) (lf 927848735823216664) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 532543) (lf 7084252369413516525592) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 1004384090159480844) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740061028098951421956) (lf 3162407) (lf 9002776810074652622884) (lf 9740061028098951421956)) (node (lf 10773348923200854310916) (lf 837764099630121004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175256455500754599946) (lf 7084387479601361141788) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 1004418177033715754) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892722831) (lf 3342675) (lf 129753781469226) (lf 13892722831)) (node (lf 1417261) (lf 927848738507571264) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 8855401018067335692328) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 1098993765584617535) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 3219847) (lf 9002956961756329164850) (lf 3691192343)) (node (lf 134152365310100) (lf 6346436645261274316816) (lf 134152365310100) (lf 134152365310100)) (node (lf 1745053) (lf 8855301948771138011194) (lf 1745053) (lf 1745053)) (node (lf 17249018089) (lf 8560172030501967134728) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1089541) (lf 3187075) (lf 108861583835156) (lf 1089541)) (node (lf 10551816850932691550222) (lf 774704902311346204) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1597507) (lf 9297933715856727310360) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 1062972117002059788) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885902347) (lf 3522863) (lf 1062939679261163556) (lf 2885902347)) (node (lf 127005338443943) (lf 1135001672419213347) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613965) (lf 8855401011470265925660) (lf 1613965) (lf 1613965)) (node (lf 7584211047) (lf 1564752) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035389081661512712200) (lf 3408225) (lf 129754318340146) (lf 10035389081661512712200)) (node (lf 129753983303844) (lf 1080977167783411747) (lf 129753983303844) (lf 129753983303844)) (node (lf 16443416773) (lf 9297978762848117375020) (lf 16443416773) (lf 16443416773)) (node (lf 66528306045013) (lf 6051198663690790535176) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1253401) (lf 95668450910254) (lf 127550328799292) (lf 1253401)) (node (lf 1499305) (lf 7822194185559232315408) (lf 1499305) (lf 1499305)) (node (lf 942183) (lf 9150539929242110165056) (lf 942183) (lf 942183)) (node (lf 16846250203) (lf 738667310071709708) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221601413) (lf 3260685) (lf 7453367392674450538516) (lf 13221601413)) (node (lf 2214830105) (lf 1080971123422527516) (lf 2214830105) (lf 2214830105)) (node (lf 1876165) (lf 7896161310237346398232) (lf 1876165) (lf 1876165)) (node (lf 16712016041) (lf 1004393987374891044) (lf 16712016041) (lf 16712016041))) (node (node (lf 24740957921293) (lf 3178813) (lf 8560054953404329705510) (lf 24740957921293)) (node (lf 92919941079177) (lf 1080971124630487086) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978770998051014) (lf 7084333443002902364200) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 122608834625596) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 3342697) (lf 134153572876356) (lf 10403094675)) (node (lf 131403384938639) (lf 1135026963804553306) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430036119) (lf 9298086849239174463532) (lf 14430036119) (lf 14430036119)) (node (lf 2023543) (lf 738665111048454152) (lf 2023543) (lf 2023543))) (node (node (lf 10268876937) (lf 878296495001272336) (lf 1098986069003206724) (lf 10268876937)) (node (lf 16711688345) (lf 8855256889685120040976) (lf 16711688345) (lf 16711688345)) (node (lf 1925283) (lf 9298276022413756923988) (lf 1925283) (lf 1925283)) (node (lf 139105067245805) (lf 107761535320076) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 6272640672762163413028) (lf 11208351879)) (node (lf 864779649611399312) (lf 927848736896958504) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1630405) (lf 6420241642551826022428) (lf 1630405) (lf 1630405)) (node (lf 16846250187) (lf 14966636582) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049477) (lf 3293509) (lf 91264834306086) (lf 95118293049477)) (node (lf 58827831894059) (lf 1135007172595253302) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757748243) (lf 7600923341861002149928) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132188991568) (lf 1098986074036666436) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10182981044251920580612) (lf 3539313) (lf 134155988795496) (lf 10182981044251920580612)) (node (lf 16308986035) (lf 7895891089861657165840) (lf 16308986035) (lf 16308986035)) (node (lf 1558312547387064346) (lf 9298023799943902789678) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 9150697582724241866934) (lf 111059801817096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 1080971122617221136) (lf 8707908148962381332554) (lf 14698127515)) (node (lf 1126004372998013082) (lf 8855364976076177129488) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906709733) (lf 12818907144) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 76971183144972) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1335429) (lf 1056889) (lf 9002758786880050085908) (lf 1335429)) (node (lf 10537361549) (lf 954870333587488792) (lf 10537361549) (lf 10537361549)) (node (lf 1581247) (lf 6346436649659320827928) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 1004396184787566604) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520453) (lf 3309863) (lf 108862657576996) (lf 11342520453)) (node (lf 11611185285) (lf 927848737165393964) (lf 11611185285) (lf 11611185285)) (node (lf 15772278987) (lf 9150422815860589019164) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 12819251250) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706439) (lf 3408215) (lf 9002812842170206535722) (lf 13892706439)) (node (lf 33538124898317) (lf 963877535526600768) (lf 33538124898317) (lf 33538124898317)) (node (lf 1531270608053633044) (lf 9298275998224501112872) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577880275) (lf 1099008066416705644) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175943) (lf 3473789) (lf 107757508788284) (lf 3691175943)) (node (lf 65424633258007) (lf 7084306408210998558736) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827031) (lf 8855364999165921312826) (lf 1827031) (lf 1827031)) (node (lf 8389615707) (lf 1044909887320621064) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 127553281785876) (lf 4630585349)) (node (lf 1564833) (lf 878301993364799516) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 9297942723055982067736) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 1004396185324437524) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9597722763) (lf 3309875) (lf 9002893903664964468772) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 819750800632234030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 6420241649148895789096) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 15570821224) (lf 7449960495) (lf 7449960495))) (node (node (lf 720655664502898824) (lf 3514795) (lf 13556596796) (lf 720655664502898824)) (node (lf 129753983254668) (lf 1135020368882270286) (lf 129753983254668) (lf 129753983254668)) (node (lf 16443416725) (lf 8855274919476792344620) (lf 16443416725) (lf 16443416725)) (node (lf 13724936103172250566740) (lf 7231790284410349322248) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330320810210796666888) (lf 119859854393379) (lf 7453376426261984362564) (lf 10330320810210796666888)) (node (lf 16711688375) (lf 9150359758868735950864) (lf 16711688375) (lf 16711688375)) (node (lf 106994141370981130044981282) (lf 9150666030031676768320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 6272640659568023879692) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3490065) (lf 7748524305053594992660) (lf 7231862348606289805445)) (node (lf 2214797329) (lf 1135014318951071772) (lf 2214797329) (lf 2214797329)) (node (lf 56630687948871) (lf 9298113859841822457880) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 14966620196) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997286160605194) (lf 3350935) (lf 107763280150566) (lf 9887652997286160605194)) (node (lf 128104447402121) (lf 1135014320159031342) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 7084369471799921393704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 129757338239036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 3244397) (lf 134153707094086) (lf 14161207443)) (node (lf 1071961176664227982) (lf 1135039060579942512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2040023) (lf 9298122878036193493036) (lf 2040023) (lf 2040023)) (node (lf 8121147447) (lf 91268592222216) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253513) (lf 878301992559493136) (lf 8707908145663846449220) (lf 1253513)) (node (lf 33539064487963) (lf 9150422809263519252496) (lf 33539064487963) (lf 33539064487963)) (node (lf 8929278100447367282850) (lf 122606687084582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050869) (lf 115458116829196) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 7305658340891777351716) (lf 13356032135)) (node (lf 417827) (lf 981891932425502760) (lf 417827) (lf 417827)) (node (lf 1630345) (lf 7600833263271384809500) (lf 1630345) (lf 1630345)) (node (lf 1941613) (lf 1004411579695415334) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 3227975) (lf 7748515307749944885286) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 927843788759089210) (lf 102816082665643) (lf 102816082665643)) (node (lf 133604958691475) (lf 8855301938875533361192) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 1062972120894373958) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268876947) (lf 3277173) (lf 1062947375842558002) (lf 10268876947)) (node (lf 133602945163411) (lf 9297843639466133225488) (lf 133602945163411) (lf 133602945163411)) (node (lf 14698569883) (lf 9298113871936450363438) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259515496) (lf 129751499767816) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111115) (lf 734172511369134104) (lf 9003056058540317540434) (lf 14698111115)) (node (lf 68723839311931) (lf 9150539902853831098384) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 882810539452432392) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 7748515293456293724172) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 286725) (lf 2023647) (lf 1062926485121794060) (lf 286725)) (node (lf 33537051025429) (lf 783715955561054232) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311917) (lf 9298140877041540218896) (lf 68723839311917) (lf 68723839311917)) (node (lf 9003074085041038983332) (lf 1004413776705437704) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 22541666164743) (lf 3522847) (lf 93469494558756) (lf 22541666164743)) (node (lf 1351717) (lf 1116985074618228776) (lf 1351717) (lf 1351717)) (node (lf 1908873) (lf 9150359765465805717532) (lf 1908873) (lf 1908873)) (node (lf 68727060930605) (lf 1062972118746890278) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301739535) (lf 3244363) (lf 9002956955159259398182) (lf 5301739535)) (node (lf 102816082649227) (lf 1080966176089964602) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 8855364989270316662824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 1062960575552520266) (lf 1990771) (lf 1990771))) (node (node (lf 10268876933) (lf 3408249) (lf 9002893911361545863218) (lf 10268876933)) (node (lf 2007219) (lf 6862891436130552741904) (lf 2007219) (lf 2007219)) (node (lf 1794261) (lf 7822347328837284118582) (lf 1794261) (lf 1794261)) (node (lf 16712130793) (lf 8707664918298619166728) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1597575) (lf 17249050873) (lf 765693305882492948) (lf 1597575)) (node (lf 720662262378037388) (lf 1116999920173121560) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047702560) (lf 8855193843688383250456) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 9076870068535266164902) (lf 891817738975625228) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3244331) (lf 129753378816036) (lf 1138699)) (node (lf 30239321546759) (lf 981891932693938220) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663173) (lf 9150449837458353291292) (lf 1663173) (lf 1663173)) (node (lf 16980484325) (lf 13154902084) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361898509) (lf 3359067) (lf 882798990822244394) (lf 44531361898509)) (node (lf 59926403915789) (lf 1116999922857476160) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416787) (lf 9297942734051098345516) (lf 16443416787) (lf 16443416787)) (node (lf 9224480056519836713138) (lf 6567671468958578475016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429659287) (lf 3408255) (lf 108857020432444) (lf 14429659287)) (node (lf 12282388647) (lf 9150341744470226436112) (lf 12282388647) (lf 12282388647)) (node (lf 193522637078560) (lf 7822347334334842257472) (lf 193522637078560) (lf 193522637078560)) (node (lf 8255266875) (lf 81373255860236) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 7453286327881157722132) (lf 4630683653)) (node (lf 1826971) (lf 927831143905607708) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 8855274908481676066840) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 1004410478975811604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476885643) (lf 3506487) (lf 9002956954059747770404) (lf 11476885643)) (node (lf 22542605918217) (lf 927848737299611694) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 7822194198753371848744) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 16376389748) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3260771) (lf 16375513148) (lf 1204243)) (node (lf 61026049777679) (lf 1135023667417153620) (lf 61026049777679) (lf 61026049777679)) (node (lf 1540278906820018198) (lf 7896071249239915102252) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980582645) (lf 9002677715489687502856) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893333) (lf 734172510832263184) (lf 909834882237677636) (lf 10268893333)) (node (lf 1581209) (lf 7822203192758487072784) (lf 1581209) (lf 1581209)) (node (lf 1876131) (lf 8855392031758801862734) (lf 1876131) (lf 1876131)) (node (lf 70926889558077) (lf 765688906493804556) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4764852231) (lf 3277077) (lf 9002920916466635718676) (lf 4764852231)) (node (lf 532513) (lf 783718705078321192) (lf 532513) (lf 532513)) (node (lf 15503843527) (lf 6862945485923151052828) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133265261412394) (lf 1004413778584485924) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95118293049483) (lf 3506497) (lf 127554489745446) (lf 95118293049483)) (node (lf 1044928033423917192) (lf 927848737836482614) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513271052884099088) (lf 9297978760649094119464) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926084186193) (lf 1004413780731969604) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1220629) (lf 3285391) (lf 14093533264) (lf 1220629)) (node (lf 11289668611578869858322) (lf 6346364587667236257808) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2039961) (lf 9298276000423524368428) (lf 2039961) (lf 2039961)) (node (lf 16712130803) (lf 93467615510536) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959644179) (lf 927831143100301328) (lf 1098987168514834502) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 8043645186436697161744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 1004379691844468744) (lf 7047258149) (lf 7047258149)) (node (lf 1056887) (lf 7305712370893166362636) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 286727) (lf 9445859000902036996286) (lf 7231862348601457147924) (lf 286727)) (node (lf 10477894764999764770828) (lf 878304192119652376) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11658900736126696767532) (lf 6198808653873847435288) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7047274567) (lf 1062954524547579912) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740061023700435124228) (lf 3260709) (lf 7748398213060121411620) (lf 9740061023700435124228)) (node (lf 10773348923201055662114) (lf 878297596391964716) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 50033081278475) (lf 8855220867485170778140) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590572) (lf 1004400584847409194) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956875) (lf 3211601) (lf 11409162282) (lf 9731956875)) (node (lf 8633859947400709554314) (lf 1135009371618508858) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056095482002) (lf 8855392010868080934952) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 129757338239056) (lf 7852679219) (lf 7852679219))) (node (node (lf 7822122132367603810436) (lf 3506553) (lf 8707773027779420438578) (lf 7822122132367603810436)) (node (lf 2007205) (lf 7895909104260166680592) (lf 2007205) (lf 2007205)) (node (lf 1794205) (lf 9298276005921082507318) (lf 1794205) (lf 1794205)) (node (lf 16712114409) (lf 1044909887320457224) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1335443) (lf 17248952513) (lf 97866467393556) (lf 1335443)) (node (lf 221199) (lf 878294296783290396) (lf 221199) (lf 221199)) (node (lf 1441222253865320480) (lf 7600833261072361553944) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642341) (lf 122604942393356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3359023) (lf 909817289648865316) (lf 5033271307)) (node (lf 88859811120682653817520134) (lf 1080971124496269356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663117) (lf 8855392004271011168284) (lf 1663117) (lf 1663117)) (node (lf 9298240007368016167084) (lf 13557555274) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44532435656713) (lf 3539291) (lf 107764085456946) (lf 44532435656713)) (node (lf 130303739125901) (lf 954876383787122766) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745093) (lf 7822239236948668891180) (lf 1745093) (lf 1745093)) (node (lf 68727329415253) (lf 7453115184498247565320) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642887) (lf 107212584542232) (lf 111056043720764) (lf 14429642887)) (node (lf 16577388695) (lf 6862963493724590800912) (lf 16577388695) (lf 16577388695)) (node (lf 942181) (lf 7896161332227578953792) (lf 942181) (lf 942181)) (node (lf 16980598971) (lf 90169349013516) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 9002812830075578630164) (lf 11074084997)) (node (lf 1826959) (lf 981874339434151964) (lf 1826959) (lf 1826959)) (node (lf 11953940565910645915652) (lf 9298023787849274884120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081641) (lf 1004418175557320724) (lf 16712081641) (lf 16712081641))) (node (node (lf 1155085) (lf 3440955) (lf 93469628776486) (lf 1155085)) (node (lf 1333088032240467976) (lf 981880387217866798) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 131405532717255) (lf 9150359772062875484200) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 1062972119552196658) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3211625) (lf 115461874925636) (lf 5570207763)) (node (lf 96218744414351) (lf 1135024766928781398) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650899) (lf 9298023798844391161900) (lf 16577650899) (lf 16577650899)) (node (lf 16980549845) (lf 738665109706276872) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780629) (lf 756683906732064784) (lf 945863679390908484) (lf 10805780629)) (node (lf 2039961) (lf 6863008529720864587792) (lf 2039961) (lf 2039961)) (node (lf 1892515) (lf 8855419056655101018196) (lf 1892515) (lf 1892515)) (node (lf 14020102025499227619388) (lf 9002776796880513089548) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 8560235087493820203028) (lf 10134560903)) (node (lf 10805780625) (lf 878304193193394216) (lf 10805780625) (lf 10805780625)) (node (lf 127008023109831) (lf 8855193845887406506012) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 1099000915631702052) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293082253) (lf 3195205) (lf 8707664934791293583398) (lf 95118293082253)) (node (lf 58827026571307) (lf 981891933365026870) (lf 58827026571307) (lf 58827026571307)) (node (lf 63228026200147) (lf 8855274917277769089064) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577312605488510992464) (lf 1004418178778546244) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46731190542357) (lf 3457393) (lf 127557442535506) (lf 46731190542357)) (node (lf 12282388627) (lf 7084234350616960499728) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 7822284274044454305838) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577781975) (lf 9127297032) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 981891930814890000) (lf 1044946171204337738) (lf 10537361555)) (node (lf 855786745484361882) (lf 7822347307946563190800) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564549) (lf 1004393985495842824) (lf 7852564549) (lf 7852564549)) (node (lf 974959) (lf 882782497342455820) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1106053) (lf 1056893) (lf 7231871355800711905300) (lf 1106053)) (node (lf 10478020867438799912972) (lf 954846689523687448) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 516155) (lf 7822122132363240767512) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 1004392886252634124) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907719) (lf 3211559) (lf 97867541135396) (lf 9731907719)) (node (lf 11611218085) (lf 878304193461829676) (lf 11611218085) (lf 11611218085)) (node (lf 12175328513094792527882) (lf 7600896313666168111132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484331) (lf 1062954526829281322) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222795) (lf 3391829) (lf 134151828045866) (lf 11745222795)) (node (lf 33538124898341) (lf 954868679756480547) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158293) (lf 9150566937645734903848) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 1098993770618060882) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838675991) (lf 3375485) (lf 8707908135768241799218) (lf 5838675991)) (node (lf 1499191) (lf 6420223621556246741008) (lf 1499191) (lf 1499191)) (node (lf 2072733) (lf 9150449853951027707962) (lf 2072733) (lf 2072733)) (node (lf 2105593) (lf 8707745983091911983112) (lf 2105593) (lf 2105593)))) (node (node (node (lf 872488965) (lf 3219847) (lf 111060607123476) (lf 872488965)) (node (lf 1319067) (lf 783715955829489692) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 7084333434206809341976) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 1099000914021089292) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033385995) (lf 3162419) (lf 7748515306650433257508) (lf 5033385995)) (node (lf 100617059360903) (lf 1135001675037114412) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906414733) (lf 9150666010240467468316) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 1826896) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3440993) (lf 134152364916786) (lf 79724190736521)) (node (lf 1062944631225090188) (lf 1080977171206242382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295802005) (lf 7084387488397454164012) (lf 14295802005) (lf 14295802005)) (node (lf 13724936103172250681444) (lf 6272559592575707807752) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13745439023113) (lf 107215269134371) (lf 129749620490300) (lf 13745439023113)) (node (lf 1499289) (lf 7895981161854204739600) (lf 1499289) (lf 1499289)) (node (lf 942187) (lf 9298113881832055013440) (lf 942187) (lf 942187)) (node (lf 16846250171) (lf 7748371178268217606156) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 882786896194338836) (lf 11074183301)) (node (lf 2214830097) (lf 1116982328255512604) (lf 2214830097) (lf 2214830097)) (node (lf 1613957) (lf 8043735262827291246616) (lf 1613957) (lf 1613957)) (node (lf 9150666052579048063144) (lf 1004396186398179364) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 80999653353768227677749252) (lf 3244349) (lf 8707628905994274553894) (lf 80999653353768227677749252)) (node (lf 128104447402149) (lf 1116988376039227438) (lf 128104447402149) (lf 128104447402149)) (node (lf 999912930287337614) (lf 7822203205952626606120) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 122609103093820) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 3441003) (lf 13288210502) (lf 12013707411)) (node (lf 855780147877691534) (lf 1135026965952036954) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 8855392013067104190508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 8707601867903835865096) (lf 8121147507) (lf 8121147507))) (node (node (lf 1253525) (lf 783715955024183312) (lf 8560235113882099269700) (lf 1253525)) (node (lf 1116998272919339160) (lf 9297978747454954586128) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1990851) (lf 9150666042126304673878) (lf 1990851) (lf 1990851)) (node (lf 16980599029) (lf 108861046964236) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 91270471270436) (lf 13355835527)) (node (lf 303139) (lf 954855490918711336) (lf 303139) (lf 303139)) (node (lf 15637995717) (lf 6715389547731715719196) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 1004400584578973734) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246853) (lf 3342661) (lf 1044926379994873894) (lf 10537246853)) (node (lf 58827026554891) (lf 1135014320695902262) (lf 58827026554891) (lf 58827026554891)) (node (lf 63228026183699) (lf 7822284270745919422504) (lf 63228026183699) (lf 63228026183699)) (node (lf 132507192107241) (lf 1099000917779185732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981046450943836164) (lf 3178869) (lf 134156257230956) (lf 10182981046450943836164)) (node (lf 16308920467) (lf 8043465042451602014224) (lf 16308920467) (lf 16308920467)) (node (lf 1558312547386998810) (lf 7822347324439237607470) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2039929) (lf 9127460872) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1116999919636250640) (lf 1062964968028782672) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9150512881256066826256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 14966390792) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 1044912086343712780) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1597573) (lf 8658034753) (lf 93468420816916) (lf 1597573)) (node (lf 88521223348365) (lf 963859940656201752) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 6420223625954293252120) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 12818939916) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268844169) (lf 3424553) (lf 111061680865316) (lf 10268844169)) (node (lf 15369347237) (lf 954870334929666092) (lf 15369347237) (lf 15369347237)) (node (lf 13893197963) (lf 9297996768450533867548) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 14966734898) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892968591) (lf 3424599) (lf 882798990016872490) (lf 13892968591)) (node (lf 59927477723179) (lf 981891934036115520) (lf 59927477723179) (lf 59927477723179)) (node (lf 1531287650685304852) (lf 6862972516317008347180) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577880243) (lf 5460866824533992112136) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659591) (lf 3506557) (lf 1044942872669356092) (lf 5838659591)) (node (lf 11437260579116744491030) (lf 7600815242275805528080) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827023) (lf 9298113878533520130106) (lf 1827023) (lf 1827023)) (node (lf 8389615675) (lf 9002956938666584981512) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 129752305074196) (lf 1409392645)) (node (lf 1826977) (lf 837759151358033948) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 7822239225953552613400) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 12819005460) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403029131) (lf 3326259) (lf 8707755005684329529380) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 878301994572759086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 6715389554328785485864) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927759) (lf 15571083368) (lf 7449927759) (lf 7449927759))) (node (node (lf 79724123619464) (lf 3539297) (lf 655420) (lf 79724123619464)) (node (lf 1433647) (lf 963886881576763476) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9150422824656682041388) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 7453151213295266594824) (lf 16712114419) (lf 16712114419))) (node (node (lf 1261025489527685140) (lf 136352529055779) (lf 891820483728162884) (lf 1261025489527685140)) (node (lf 12282306713) (lf 9297933711458680799248) (lf 12282306713) (lf 12282306713)) (node (lf 1892581) (lf 9298239982621621616704) (lf 1892581) (lf 1892581)) (node (lf 68727732084845) (lf 91268860657676) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1105927) (lf 3522833) (lf 9002902902068126203924) (lf 1105927)) (node (lf 4362346521) (lf 774711497837576227) (lf 4362346521) (lf 4362346521)) (node (lf 47834057990151) (lf 8855401009271242670104) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 1004400584444756004) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997285959254020) (lf 3375425) (lf 108862791794726) (lf 9887652997285959254020)) (node (lf 11342749833) (lf 837769597188259894) (lf 11342749833) (lf 11342749833)) (node (lf 7583965263) (lf 7600878305864728363048) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 134155384815676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013756563) (lf 3260781) (lf 13556645962) (lf 12013756563)) (node (lf 8781505959233624260750) (lf 1135043456478969976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761433) (lf 8855419034664868462636) (lf 1761433) (lf 1761433)) (node (lf 7986896983) (lf 6567788562548890320904) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269787) (lf 837759150552727568) (lf 9003056050843736145988) (lf 1269787)) (node (lf 67624059232307) (lf 9297996761853464100880) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876069) (lf 1826879) (lf 1876069) (lf 1876069)) (node (lf 17249050861) (lf 127552744914956) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7453232293481722200100) (lf 7305658333200028598407)) (node (lf 1351843) (lf 1080956280485314600) (lf 1351843) (lf 1351843)) (node (lf 15637995657) (lf 7822194192156302082076) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930667) (lf 1004413778718703654) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3293511) (lf 8707745999584586399782) (lf 1171471)) (node (lf 96218878664843) (lf 927848738104918074) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361377491) (lf 9150449844055423057960) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 1098987168514752575) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537312403) (lf 3309941) (lf 882803388868755506) (lf 10537312403)) (node (lf 133603213598867) (lf 6198808649475800924176) (lf 133603213598867) (lf 133603213598867)) (node (lf 16846119115) (lf 8855274924974350483510) (lf 16846119115) (lf 16846119115)) (node (lf 1693423836756623476) (lf 134149546344456) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14698373275) (lf 878287699444989976) (lf 9003074085033454960744) (lf 14698373275)) (node (lf 33539064438813) (lf 9298113855443775946768) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676933) (lf 1004410478170505224) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431)))))))
set_option maxRecDepth 524288 in
private def p40059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac4938929134a266c43a891d04224d961158548a6c720749a6825b26c324fc108887b91d621ea9afc2110652083a99fc267267d4d760f687a926b713ac2ba53598f5e0fc29abc30907e14d5636486c70bb94d4e12d9351903a16943be934f926e26264c58988a69b096c2d2534ba69636ca676c25919da0fec99f534b9b7213ac6dd53498c36195a302c071009a029202dc60500b54d1e21b804702ea4844227450b8e4a142a98ed31d194e32741fc8c8681cf07c40738226a68b20a435187e2a03b407488385152201468e7298f190a2a3bda828d051237214548d15343a2aa410428a91708a17058c28553419a22316c0458bfca67f20942d292a308594cf60f284eb0ae54cee22186790bb94c7698e8d4d07f634fa99cc05306620a8299bc5cd004e0b021f9c41f07e54cd60278071014922b632f80ad0b7a0be44a588dd11594cce0ac850ca663007c01380a4a65f4c84992532d809a063c995c02301494ca62ce8568a64f07ec1fa532580e20b02991c59b0b3a141a990c6230c3e203a98fc2fd07e10da613e8368a63b0ffc2028d96a6370ca47d75319888a056428553178f5e0fca98ac65f04f60c7c937529790524a5a989c4450a154c464a988479262211a987d15d22ca12fc8b651c5a38a473425f91d4a4670a0430d82bc915f48cc457530d820a0d321fac41f07e94c2e20f87af07e94c2633c80cb06214c1e13580ef02810d76211835ca60b3f147e9831f1fc14c0e2f28638a6030d6497fc6d50da21772225c43708954bf613d80ad05f54bee2f2844ea5f320543e752238876199491192f4a5ef010c22852f584f602e417d44518bd6114247ac93111e94bce0a780450a2e495c9288174a5e324c4434521191ee21ae46e886a80b7016c15049458b92172c3dd48a78c4a484244cc7ff1002119426a485b89ca099441086b9083604141ec8933127226944b8887d115e268c42d896f25de0d3409881330de21bcc174861100c602b401b865f0bc20bec45588a71262260c41d8945113200542de82af03321d8411a87f103be1e6c1fa52ef8d72106c082834a92d726644cd896aa5db044c0a052eb905610ca215c81908554ba641092e789ca169a972c27308654b8e21b85eb08994b860569276a45717a491552dfa45e222245bc4410b3e16742394145932622da09fc145047604fa96ec11502794b6e96d85f10bda478296dd0bb0bd242f296cd09b058e437296bc1630a1d0e8e20c83a2a5ab00f4226808d25a7210c47752d18bf60a8294fc415253d4b3e01e844ca59b110403b811f08e54b2e1d39210a59317ec963c32b258b014c15052c3934a22ba960c23d049a04f295fd00d058e405295ec5a7041e4aee49a8877933621da95cc7ad0f56177295bc273256b044c0a152b3a142438c1638f76854309fc15042bf85020afa908c28124214ac62fb878f0cad4abe1398144a55b07942bb52ab8d721bca954c6b9054a0d3226cc59f023e1362953c267253e4a962d392a391ce24ee49e893aa543106494fc267085d4a7620c82a50d720d3411883a4a537014491e8032a533107c3db92978d8e203a94ac59b083e1ee4407413b84e604ea937c5bd24de1a3a949c519029a05da948c5e705254a3e309806b08c54a3606385cf0b9a172418981f700654a2e16392898522023c943c88b1087265442152858d9a1c02941c32505294a063d7880ea4ff2574446527d84ee0b34149527b923626944365279859a0a4293bc037025a036a93ac83511d949ce372860f0d1649c62de926f92b2264c4a0525d84ee010492e526d8dca49ae32e868aa4d309dc18b8294a4cf197c190868aa4cb03f410c821f04a1498e226868f24c323c44aec98312b9497e3e4873a907320e44be873aa4bb0c9c14a49039206264c476525b8bde011c28c8450a4b3145c0a78176a4af17c414a525584b608d42d2887d134a24ca929c17724a3223c433c96710cd493e4818993109d49360cb875b03861e0c925c871127a263a924c6cb0e01491e33785dd005a0c42922c6cd06b9490e20c81950eba0e943c9c7830f0f23044d289848e0b030407e46918f0e1e4c407468d8c360b6c1d58079058116b634885ad0d191bfe37f87f70e09490632e868ea47f1edc1f852378b6618da003c007000a48da91ec15502a6094291dc8b7132625da26cc6d709b148e6211835aa44b167c36b84dc801300240019224a46f1c3c1b452358b3e1362484c89d11ff24c447f48a592122292919c9a512d123e64c98902906b20d447c5227800e0014913523191f2264c4a6522f93262292916c8fb120948ae3e4868ea4530024000894f8c1e118241bc837129d489e1ed870f06d522ee41c88ba91f720dc47d52258cba125a911c497107a22aa910c68f243f240c484c99312b1225e4ca889686af108c1ab483d907a242244ac9931129487645c921b9306229a90cc939242f25c442d5215835606bc01941a5835a06a401941a3834a068c0194433883a10ca909c7010bea1c0a908c07d0581483e2cd849b09b108ce119822f0f3e0fa43e8920d919626944cb442d882a10b2905c321210d0a4613b8290a4131fec3f981f307e5481e8a286e52285481689a86e522653e9603a807904a13c7e9028f1f006e00ec7d24f1fa40a3cd40208f1ea40b00e401f80451e41480e194831f1f89480618f8325210d) (q (ReplayFast.packedGroup 6 0x50560f68576a827027c9c8541180e20afaa07c06b0c26113493a8460a81b4f142d3540b8c360afaa04c85d0859501e0cb81c2a80b1adc2655403848604f2a00c79d0aed4ffe2f6832724ba4ff693f868ea7d7096c9f553ef81e209ac9f753fb893e03329fcc49b09b14fde078814084671e7c3e88233132e4b0c1a553f588ca135a439c16f04211fa607981408deb21cc49746ef8dea1fa437753f384b24fc6411842ca7df04540a0485d90ba239a9f6c11324714fae97493e9a576084a9f3c6a1249122ce49d88b2a7cb044c9e852a5904a4a9421653e392ce1bca9f0c1e304254f7e9c3873ca7bb23a44ba53db90e2239a9ecc1e50f3a4d6a9ebc6b70de54f562d38973927625ca9e9c11305fa4f463669238a79f1b5c91c53cd8a323ce242fc13310be1bca9e5c79d0ae94f264b2894aa78f16949e2c7d12787259449a53c1a5d24efe90c8132a77b0b2c85253bb91ea220a9dcc94312654ede4258932a76b01b40378250a76720ec44153b18bea195a9d7c23512914e0609886f110bf217c4ba53658d96136a9abc02101494cbe2f7938aa63f17d49a4531b8d961bea986c79d25594c060838132a5f71b2c38152f3a13617bc85452e1902e169296ac51320654b3e3529284a57b011c9c552a78d9a0d62950c8d3127d4a5e3e785e90fa1216e20f885a86ab108c1aa526580a24992456c27b1159498e21b926286b70a041ad52938eb64d92948c42326014a2e140932ea4d3096c95e5257886e4b52923c03b2515488e1409380935b20742d249ab8506491a4d4c415254d269e2119356934b00f497d49a38f5a4a5a4cdc0b924452666192931a932b106c986499388464c7a215c4150855262e13b92f288a310dc2284983886e4b3a4bec32125c125c64178700929f10e44a7496f808a495a49ec5f124d124c613b9290925b209495048eb808e4a4a1b3c27d06cd0a3613b828c885f1054217434b88360d2a17dc27b05f50be613d82f888c710e423143a588320e92157c279055d0ab613c82ac869b106c1a644978876125a1d0c41907410e7e20c839e8693106c1a4429384ee0a4a147c277051d0a5613b829486d709f41b54429882a10a2213c415084d113621b844c889310dc22444f9887a13e2230c43908c121f6475887c91d323ac47448d391d6234a464c8eb119122d647588b4914723ac451487391d621ca42fc8eb10bd08d649e823490f324f443c48dd927a24b242ec93d10b921c649e8870802b237400a48db91ba236a449c8dd1125216646e88589093237442448bf91ba22fa41dc9311075215e4988856907f25c441f496792e225ba486c971121922c64b888b0914325c445049199316246248fc98b123d02ee4cd80ba92cb266c4cc4929933624a248bc99b122d23364cd88cc928726944a1484b934a212a493c9a5124d246e4d2891a9217269448548cb934a232a460c9a51181255e4b3897c91b3259c46c491193062442483c983120d235e4c188d690a7260c42946c5932a1b12487c995121d221e4c988869067264c41949139326244a3f8c9ad0fe1252e4d387f0929326ac3f8494793521fc24a1c9a30fe11b164b286c48ccf255c33345bd928e16f24a0c9430b79221e4a085bc910b252c2de4883929216f211ac88504692206441823490fb221c11a484d910208d2425c87d046902ee42580ba907f213405d4015907e005241dc83b002920ce4198014a50709dc2f4928287cf105c1f343e9882e0fa224ac43b0929126621d849889f710f427d537984ce4de29b8c2d526e14db616b936ca6b3107c9ac533585aa4cd2992c28126494cee141933aa62f107c98b5333888a4cca965c62525954ba613292e8a53f209494f52f58cca4bd29bfc27325d94b5e39292d6a4b710dc92d525d8bda4972947c439251d49162119244a47f107c91f435988460d621afc42306bd13762cf84dc86170a0c185430f85060c3a186c2830619129622184a489af167c26b44d58b3e135226dc59f09b50ec621083b08a0f111428343f7883e0fda1f8c41f07e10fbe20f83ee85830a0416042bd85020af2161c28105850c4614183108a1f11142874509888a142215dc2810575155e2ce855687030a141c0431385060c4a239c44108e51436222850c8b0b166c2c2533988824dfa99bc60126714c8e2229322a6130a0c98445db8bb64cda9d6c26d25d51a36140868ca75742a428c909aa7531b3438153a7828601d415f53a5809602929d1c1bf274324dc437c98b10dd0d6e15d82c10c3e0d6a9cfc3570236044c052539d8afa094243fc87f04694e6e0bb9399a422113a434c93110d205d244fc98b113d4e5e4638923927a248a461c98b11854e5636686fca727044c9c8c26f02854e3e0f98226a71b022c7b7538b8e724e26227938791ea25fa80ec14d268d406e80d901ca70b09b4219427184e210ca9c1d2f112fd4e0603a937d057d0d56407835504a14dfe03e862508e54df608d81170065113e21b844ea6f7007c2e282a0a6f320942d25377904a05bc9a692bb26d543f61fd933e8a171114285501ba6ee406c28c90fca6ef145c2899016a6eb101499f53738846044c922537184fe013c992936f8b7e0a829b6c27f0c364b4400b82c0a6d709641fd936983c608428ebc5190a2e475a9b2c81d26ba13ac4938929134a266c499891d26ca16929b3c1e326ba) (ReplayFast.packedGroup 6 0x23e442b895d092e036c271868aab6b17cc02495acab5302bcad454b1a9620a52ad9c6e50d1556c605c8665093149de0579276ab5f23d422755adab1a0a52ad5c8c710e206faad4c89110ae037aad3c88f2b4b255c39b55a38e321d4aad0c8132485567e20f84212b3b058c3928380851b0a34acdd59301b5566620f84232b11565e20f842328c1565605680deab27214c4465591ab1a0a4aac7c9312b1b2244ac5c8f508994e5e9cb952aab13030418555878c1e01942315585808a05d49288292ab07183c98155818e26054427c557f852a1ce44ab888eaafb1c3c39c557b8842108cabcc071057555de35c86f0aaeb105c3cf8942a9eb08ec12194f4aae723a43f8557180921124ab7d441052155b6141828106b1523628185568e471c8ca46556b8f3e1f42a6dc03326fa536aab4c0450519559e4308174aacb19f425d5491821a5242ab1c7f5100a1bf2a7cc265020e53e42d4556181224a1e9438292aabf018c01e809125a6112aaaec75b032e207413081bf10da21c448d898f0a961e0caadc45b2ab318a424454f1902e53c2aabc10f022200ca42ec85d085d0f9e0f1879f07cd55563b883b0a967099427094b2aa571d940d083a4a6ff044c9bf952b256d554e0cb875b0a9155464498884aa9f0d84aa6c729072930be26f8c2eaa9717cc227541b8806506aaa4c937127226244b387830fde1baaaa3d53f2a87232449f537f87664dfaa1ac35d0fee10ca9bfd43526fe0304141811304e610cc3f987f706ba176c95b804b00e24c9401985c92a860c440fb954586e60fcaaa1c0f326fd4a6e06082832535550612d81e527d34fa42d254e584b65392a9fc1950eba0e92a9ecfdf064e42929ebc63327ad54ee0d88556aa731e74a06553784c2070aa9ac75b0efd34c60ca81971a6154ce0ca952caa6307bc113552f82c20574128418b8316089aa96c81d28a30984a28552ba4720d5c36a83c507664c92a94c41f03e609427b2c11d0d963d92a93c7f30f661edc90985dca98b0c3c36794c49b9703c409f4c09aa4e30242708dcaaa4f139426f8bf6aa4b1b5c08f84daaa3b54746b155238632396a9fdc11927f5548684c8fd30632442aa8fc0c12a3154762728bbcaa3702840a155198cde0c3a213c267084d545e3d49414aa2b03eca89c2970679544613192ef10464b0c46f842ea9cb078c3d483e929ca084a4b4c94312d1543e40a949784ca1394a4b550d820e095c270946f2a1748640985381904209949c0550982360adc1ae549da93a04c2a83c265287f50fc0995505809603f29dbc197276e16a2a81c063055d53ae36b94eaaa030d5ca7fc249076153f63ce87d0a9f7539410854f9899653de4868938a9eb03ec11354f384c253c62d293c30f9d53be46487f084670bac119540d902e5032a76d37d06b953ae08f835ca9d308c409954e789b24c249e754e3a9c6070aa0cd4190425539643c88d0a837078c3cf941b0425538e437884ca9c3179422654df80a21c12a6ec05101f94efe04593bea9b70bfc91c54d987d215dc46e88d0a9af07942ba54d5906e25029e7c11f279d534e06d885911ed534647b844ca99f20dc47754cd8f6e0c141fa548f883e523aa65d3b5014953269e185a4a98f090c0a154c58cf248d2a61c46909ad526e12d816f29364d32a60c267254952fe0ff83f29f3b247c49b4f6588d2136a3d6c7ad06213d567ce8f5505923d92a5ec16f041d52ee4948934a97313ac2b854b7811604caa5ac42d042621e447354b3820e04c2a58d441089d4e0635b8107270152be8b58325214152b641486a3250952ae259916aa8cf51ac17e8433046e08eca3354238ffe508aa54c23b0865529e48d89330b51529615b837900651c7e38f8774a94720bc972546383c6518aa50c1ef03e200caa4fc1f704a1518e2019462a5d709cc975549da42e22024b4c9690de1526e9d081c4a90b1ae4082893312724b0c90b896725de5214098549990b2258aa4bd46925d15256175910aa9271dac40754918d86132aa47c7b307e6523638f880ea91709b4a44c82f0865521e361834aa90b0c8437854838c72520641b888aa8ff24ec2d4547d8cee0c4aa3dc7b707e951e6174867d067151de4198889052951d60f183fb042551ce204842a8d83100c3605471820a04c2a37c8170b4d51b64158270a8d70bf43f987f707ea090ca1154699272259c90b89332586041435c92ab132a0b2c0995467a84651963ff83f4a8c71e7c1f454618cde0c32a2fc81928b551764178702a8b710b43e8818392ca23820bdc18302f600caa2cc82927cd515e17583e8a8ab03c4a0b4851906e2142a29d3d50de151462d4944fa742070a9e2c821278a4ba2a26c35706ba1b44188544b8d425072a24c5f3288f0124a22c44928870a4ca20c89311ed50fe90c85a8a87b10b4a1dd3db038550e608684cca86f1ee42c2543581424adaa19c25b09ca035497493eb127208bc90b8130a8631d94a17c1a10a9550b635286fe8d831e7c0f18417102e096c4998935119621dc4b283e907ce084410987d10f9e4a5c056865f0e1e05343458959245e051444382f906d21d8c3608942a857139495254278f66509aa14c1110285509e0fb837f07ed5096089942385fa48e29b3c16f0eca4d9aa10c87710fd507e352941d8ca61bfaa0dc7d1283321ec4d05417814204fa97dc65325f5))) (q (ReplayFast.packedGroup 6 0x2bc32e95b6ac070c8cb01560b82ee219c42a5609a4e256cab03c323052958161059258ac07082c9298294ac03178470095fda9020a42afbc1b50ad157d604180d6abe704b407055f1815e036aaebc1db039a0942ae8c1f50b09570e05795c2ab9f183c0328460ab87197424b42d78c1e0b5aae0ce09041625fc9789258a5fb197c19092fcab7f0e9c16055af8f5e1f8aacfc6112a0556463078638912f225c148558f8ffa1fd4ac6c74d0fc5032606480cb07e954ee3b9953aa44302bc32e9221092d55be020803b1e55558618181fb07dd0aa60a8836b05520a522d7c04507b6053417d88a9245e22ec444836b0b5e0a5244bc897111552d6024954aa9630dac475944588061cea154c14511110a9e13c82a705524eca9c4c259296948a62f98049052938ce2f980492961386e70d8ea29c4757044a44e1b9cb648a471180490be656b418a8317064a386cacb8e32a453396c9148ea6a6df00441b55229809217cc914889124bf23d4916c5f300921132914c295062a0c5cacc8e8a9e37197c3474f1791d22642786d30312a623d422448bf86d622fc44248d5828a2352783c81f0efe264477dc8e9085d35062048d409deb19f419a4eeba7121cea772c5c11dc317443a94eb98b6a0da2739c3692b5e22f24c5c98b0706396a716c32b2b31262e4c585f30be20e1c77a498b9d4e0e1470f8e3f13161ddcacf8e730a32496c47989571c5a1ce274bc65f0d15262eacf898b0a2a14641c38f1693170e1c4c58ec49ce70e1c7624e2d8e1a3ae24c5c0492b3e108420e8e2d07ae06d475c814f131605d418a88672b32223c745893d1d4538b602482c5288938ae03182c72ac1383e02495909c13145c386925e8deb1bd40e14e058a2a113a6f5c3270521379630780650c6e023c2718460920f49fc34542d780ca241a16ace732b7a0b5416b8eaa85ab57dc16a8e73058a0b3470242d7abee0b5c6f58de505aa179c148888b106e3ad4700c60f1bfb1b9431b42d79d8212cc16b4deb9bd60b5a6f8c08f262218da6f5c44705aa39cc7008dfd1bd50b5e16b8df11c3e380673983152b720b5418c8e8a9be3379416a95f70bce0a546f282d52bee179c44888f5089a3a9a16bcea71be2379416a95f70bce3804166956f05ad38066f88de505aa57dc2f38e731c020a441628e05aaf637d2700c2d52bee179cac64df19bca39cc7538df12af60b1416a95f70bce563a6f8cde51d4e39cc18a95b905aa57dc2f395bd089a23b447c8e2b1c0237c418d8e0f0962381470480b90cca12fc24b4e2b91ee224c6f282d52bee389e16689309bcb0b5402480411bca37ac7138ea69bd739cc18a95b905aa386c18d8dea9c4f0b540248e731bfb12dc25595cf1bd5379616a803b00820124afb85e71ce63794713890111260a3c162957b1d2e12dc6fe4e279ce657dc16a803b2ba2010402480012b7a389c7708e2309623b944838eea9c4f39ccafb82d50076574402080012b7a12dc2548e271c5a241c7154de59ce657dc16a803b2ba2010402485e71bca55ec162828f111620dc70f96012b7d379616a803b00820124afb8e732b7a37f46f28e011c1e12ac70480091c093a5eaeb8de4920f12fc23042d785aa00ec22642d59ce657d49b78e97120e0b5c73995bd2bee0b54255848885ab39ccade8eaf1d560b549b78eb5001312fc004922d2451241eafa8e7285ab4dbc72d89071ce60b5474bcdf5006e387a483c00305ae39ccade95c3095612dc7868f071e363bec25f922911fa241c24b86651d2e0cacadc55c39ce60b54af8536fabe6570c9b795bf9d4e12dc760536fab864dbc16295f305ae39ccade8e5b05aa3af47558ea71bea12ac03296031d6a3abc4a684bf2b7d570e9b782d72bfa396c75e8ec11ce60b54162960512a6211cb038df51c3e0194ae1808eac0f39ccade8eaaac0b39cc16295bd1d56580e30796018bc218dc3728eb4abff183c31b55fda6de57cc16b8e5b1d7a3a9c2548e7305aa0b14afe8e1f1ce656f46fa95c3011e210441a8eab1d6a3abc25f894eabfb39cc16a95bd1bea0194755536fabe64dbc72d55fba45a125aafcc8ab10ae56529b7d5f91ce64dbc2118421083e0af42e482bb00420c4c19c84b31d4d57e625a8ea6abef0b5c75e55f39ce657ccafac2d51cb557ce73984472be30b5cade84889bd739cc18a95b91d4e3b0474584b70632387a16bc4811d4e57c42f984211ce6108c91982d705ba37ac1629590abe31084739842324660b5c72d4deb809200f46f555ef8ba20c4aaf6c03d089e4b4c04755eb867a0ccc3378312abd3563414855e7836a4d1aaf2c8ff11054dbe21084230576005c210842326de0af2adcc41f0842108c18695b90615578e42395d885ab0b54abd55e191862132486c90d1241492e92581beabbf17f43f08752abbb15e428355db8a324072ac1c0492b060a4aaecc0650121575e16c957aab07222c41b9582abab030418955d3815a036aae8d5bd0842108c304860f058601c470055cf9006107c406842108460c54ae785c90cf60b0c010830aab9f107c211831506360c3474555cd883e108cae5c67901960c4aae4c03b12615356a6a8638ab8f197c44355c58cca125aa3fd47f118d570e0968eb4a907179ca418930ab83043411a55bf906a253aadec421084656ee312807d058556e62e48021058556de4448891111a) (q (ReplayFast.packedGroup 6 0x9dc2f383272b6e25ba5f9c1671e3e129c5f98ded1bce12cc70883272ce92fce0b38f1f094e093c11f966d1c2e399c735813d17e639a2b36c5e7059a59b4aec8843111649f2b36c2cd0bce14446ee81b50526222c41b8ee30c71597647f8890a8870e3c288816710021fe411f82470b3612d42598f01844e5a1277cc12d097e1b945fa4ee38eee4ca2061c6590cba030c73f4ec98b3a167c7714e759d5a167c2ce93391ce939f638685e5008e14549c54ddd8c1e3774b2e84751d59380e16083b71bc70ee42b44ddd8c1e1844b4b8ddd0a22146428a8f012c423be26eed6970c1e184430685ab0b6a16742cf8ddd1e021e446f1933908fa380ca2183871ced378eb4b80470b56183c3088ddd1e021e4422788ed028a18342da86091cfa378cb478e0328860e1c7645443808e113c4768913028a16740a6934706d206d40db83a50ad2231c29389231df2152c27c4de3872e0e9c764814d06d13776b4b8047288659b430786110c1a182c2d585b527161dec73a8047089e23cc4ab873b271637742ce859f2672378c4a388c31daa0e0c7644ed5808e113c4768145029a0da4a9f93469bc7167c2ce93390f823b526eec59d0b3e378c99c8ddca88716ac2da9442ad2f183c30885ab0b6a14ec720966d2c4a59fc0248ef91e02144ca21d38b089e18b4a21569591e25a4e4ae8688ad231d1c2cc4ef98b3a167c74193391df1380e2ce859f1c064ce46f755c9859a5722b47c2d9264959b62ce859f2cd95a26060830eacff1e44b3f568190922402b3fc1d70a724ca2b39c3911c8159c637286888187166c2cf80c309495826727961b1c85571e2999684ab67093c11f8142a99f253441a928ea6070754b20453d84f61784ae3453b871a39021c4c389095a14ec720452b8a56588229dc53d0a760e241c68ebf2c6e395c32f83210bc2129c7318043089a23c44ae95b31cd13a66a6793028a7b14ec728838d1cd914ee1c48ebf0a763a64b048e510a7a16742cf86110c1e59c229ed6370a7a0104b3f8e112ce60b3493c8891108e023c0968f0eacff179cb1b853d008259fc14888911116215c41b95d30c6e1394787567f80820b141648e8703a6181409195d310ae2244b285609ac123902923c063248d582674c83892c6e14ec29e8ebf050e033c40587f90dfa0cdcb0496251d75582613b85e70cbe16742cf967f1d5a4ce473a86112c1159fe32f860f2c133adc21e859d0b361b94b048d5b09e2357ab3ec4f127653a661c496371d1914f619383191d3114ee1c496370a760c64746453b80823afc2f3853d11ee113429d453d9d7e224cb28453b871212a475443899c820e24b4080411d7e179c13b8eb11d860c9c92e865d015e5894b3e85110a7614f4b3f568180823afc2f384b31d52113447b88931d4a0c8cb2843898712010cb40968389663aa2b40c03700865a0477984831c215a0675f9683006e120c70396811c155a0e0218ea8ad0300dc0048df708f23ab21c4d6811d865a0c3948e412c4a5a2472e83151002091c40380570c020a841c483f30e4e5a3c752831d1d195a3e405824f0cde0c344d582b506b95a2672084b32d063aa4b128ebf0bc65a22749c0a72cde3a4ab46c15106d55a2e25f964a9d2702bc0568e92ad133ac475d8e5d015e144c22788ed11ee23cc0a2885912ae037c752870d07123a7c39d815108060daab41d6831c815a1e1c98f1cad033904b4096839cba0e4c7635681ad025a0c75887290cba5a1c42c896324563a92b43c0af0ff219f4400859b01be080cb42c7e30b315a0e1948ea4ad0314cc720567f8876222444888f5089e3bbc77b965d0e1a221ab3ec59b1122223442b895d01be1a3cb3dc2030f7a1662b3cc61100c60b2c15656778e1a1f2498a56758bc2381c705926d12b2258447c88572b861384af852798bce49e2b39c59d0b3e019403196719dfa4ce4743566f8cde0c42b36c6110c1e395499c8e64acd710f428989a4acd3216406f5667998659961338825085e4a8c9bc566383ae590227bc83309ee221a5f9c4bf025a2fcab30c1d70ad1597e27081072a0d59762ce859f0c22183c771ce7b26723b8ab2dc45b09113c062ce859f1d124ce478056598086037ca68c85929a1595e33786aeacab2084a29565392e61bc2b28c5e700820a52b27c3db25e95876225961d11ed59364c48946ac9701ac3098460ac931c349c1925897e716742cd859f17e213ac5f9564784c220742d29645a69e1e0ab12c5292c49590e387873aac8314cc994563f832e098440b93a30b4958f62e08310916f01cc45b563b91da1122b1cc063106520e641c88f28a87150c0ba52638bd6498ab1bc59b0b3e58d606586790949150e43388f3089515060968b8c898f150c2a084c7098a4ebab19c02101f9042e084810b106558c64c487829dd7144c775562f8b3a166cb0d5383a7061ceab16c5ef268d521e0869486a7c74f8c2d3562b90161fe437e4845811a0364429884491cb239421756299042139497493e392e61bca472d3e311c9060e0c187ceac4f562c4a956258b3a166cb0f56238a2638c2b10c7192645587e0ac8508ac3b21ac0bb561b888a4b5a3e9c8170fa558663dc81ff07e9585e20484031885585640c879d28b5584e39989ad269e1dfa940c82925015846a678636a80708dca01560f80d60ab2b06c61b2b7d25be193896eab6f) (ReplayFast.packedGroup 6 0x5a8e02385190e1e4cbab50cd1b080e33f2b4fc1452d3b1c3c0a6836aac235844226569b8c2218dab4ccd01081631a2b4bc38307e55a460bb801101bd5a160a68dc4acff031c1875675886608dc1f9558d8ffe1fdcac656738b8616fc1d395bf00460e02b24c5172c910aa638982a8a9b755b4a6d55278ffe549a9dbc261276d529614294a4915b0c844564bf380822fca702c0471c0959b62f294469bfb17846fe562b80861132b09c8132c2557062f495c0abe700dcaf955718be655c2a7cc4e129f154f6a9e9172a703138c9c054f3902e53ca945d57b25153be630a8ef89d0f09947434deb808237aab11c04505254a0620f9280ac0b00fcb0256218086113a700c5e11c01580e2f59240a4db1784936560184c651c2afac40b286550ae132942aa553106c9545243903a490a17cc32105f14fce20293f2a4f300ec93c559f8596567aab7c0492add52363b5948c87cf100c1f3558b84b251caa37c25b28dd269e3db89a6a5ef10dc97b49a5886e269294ec75d25394b5e02792d6aa3f0cbca8f4e85822a4d92007c00f1d09560e11b8243028141ee83d9583161e0fec52d558387fa102451f507b95f22ca42018a42a0174214805851920f5556e2f289829bdf145c6f742f9815a197c17c550b8bde113aa7bc43b015e57d441954a7a89a0c2aa3ac49f0232135aa21c6150c2e203a1d1c75d07454e5e06080bd24714e2e2d394f709994c8e37f84b7027d4b5e17192d0a4fb20143ff872726a9494e33884a49df319a42fa85dc9dc716542c7850c9db301dc1284ed187720f3415e4ecd8c220ab274dc2d5058e37d2744c59f022a0942510c25f037d287e50f8a210bb91b3e36785dc9d0f0414272950b25d126a641289a89d07041c27186b709993a0606083108fd3045413987e89cff1adcb144e7b83ca398a73cd35d1cef52ec2d14e7184b60842734c26509c251ba731c25b0425398612c94749c33588c7124e0b903a54d2703c93f1c0723a494f4def808a59226f6cf092c6e3a6a6e2c70f06d1340e40e8261294e554a596c14f029a3b322a0c04524a60a4a292c5251d52150473a880b0ff2167c3148535165a0194b3984910072340c33e85e10df63adc70086e512a6371c42384e1011d340e29a9673165a00e42488483071e15042958d031e1639a4787814f0bce12dc71796031db1340e2488e75049e08fc25a813d1a0612fc2538eb09a0737742cf95cf17de20d409684e5129a385c2f38636965b120c3148b2d071212d46f34b2d890614d473a849116592fce1939600965b382c31484b31c2258ac3728e0b049e08fc2cf8dc7097e13847038bfb095604f24b7cd0309be343a2a0c38f2ce61494248854112de12d4731496f8a4a0b344b784b51bfd25be2418ea88a8315042f382cd008a14ac4b784831dde3b4c712814f2c0525be706814f12dd150611f824702ce089c1278e631cc2385c2418535041637b409e85411cd125be6fd96031bcd250626f8c6a9203246c4c245258a4a14ac75d48fb89723b0a292d67f1c82053c2924667903a5502292d67f1c82011c2f28491089e23dc43587910b3a05d40da84938a6215a2061cdc709c22fea007c629001e0e247208e192c4a3a0c061967f1d12144c25a8e7a818718a40078e410712386429d8e552c4a3a0c2f384931d12030c38681b5096a39ec5f9938b0eee5902249c00f2ce5030e314800f1c820e2470c853b1caa179c13b8e7508723774b128e831d121c34400859d048e166c2cf81d70a6631549948c5718a21ddc1c283b90e7239e473b83f3187e25dc622952b110e1ea41ed88c3091a030c35d8666801f1494744800f0922124c73d8bf30bca113c47b886b1c06166c9a38177036a080cb4893288a4b003c24884931cf62fcc2f2844f11e6255c2928e831c061c349a38739036a3b8a007c00f1d0e12442498e7b17e6179422785251d0614c474488f710d612e470c96051cf1003e2928e83092239d42498e7b17e6179422788ed0a623a2438688fb1cfe20d421c8ddd0cba221c007896f129d23ee73a84391bba58dc2568e710a7a3a1a249c4530a4a3a0c70184911cea120c6f78e810072129c73f84930bc212cc743449380ca10e46ee859d0b36167c25f8b2d1b863714ae784f1120223ec00a8493128114962488e7504961674403859b0b3e111427492d707623b4473d85251d024c8c28485d10052129473f84bf1b86361c3b281a1272e1522768c59d1c0612442f28bf30a4658849918e890e0e4e2c9a387772bed380e2ce859b029e0534741961b1ced2fce02380490a7639524b7c4bf1d0112464b78e752ab61444248859d0f2207742b4449192de3aa45f980450bce25bc28881671cea37742ce859b0b3e14648d18e89088a4b5c28493231da2051c01480230b961c1c2e884a51e12380c1b4839705820b14ac187770ad212440518e128923179c13b843900ca49f444488351066221c24895ce9c07562c45e4bf392de2fcc77c8e031cc614647374e038a22059c2ce859b288614648d18e031d11510e288859d0b3639ec7778e0385a6142499180230b96380a77ccbf30a2258841c78e6a97e725bc28a85171cc60e3c77b496f890614440b38e75049e08fc2cf8629288612d42538f1f17e65884259962b027a25bcb368e171cce39b477c8e6892df059c78f8ded1bce381c7098e111c16)))) (q (q (ReplayFast.packedGroup 6 0xe52458c8b11189603e11c8432970f0ff42048b86b01b3c5ca9a580b84ce16a2354c6a90bb95f264b287caadef5bdc019573b84c2168cbe4973aafd31ffcbf486a32b1a4d52b5cc81d0eb65ae2c04c1630a19601e4a187bf0ef957a62f995e888e311c403f580586e21c9ab46c70f2d19600e0bf8226ae9b1ffc402974cad6b07ccb5a83f2adef2034405815b2ded600606397eeafff173c2ea86d8affb207c216579988825e62bfdc159031d0e7e0ca839eaff3153424457f78c3a11cabb9c7ff0fee5dcabccc4432f325fd608a84d6afe7044403f528980764a22bf8c26704b6098460a57ef8ce60c4abf6c111035a01fabf5cdbf194a100c6ca57e98e864d12bcdc2392f350cde141827f066d5f9e079813e8c2b185430f82e69b4307940f18da0ad6717acb5957e58ffe20142eb872709fa00cabccc5cd2f315f7640687ff10161fdcbee40bf901a202c05ec0bf017a094202ac05501f95f8e00b801902415f86339830eafbf12242af8472afbb4c8416157db83425f32becc029031d5f5e298852324f9531e11b94c6afab090c1fb57a584725e92a79c79f080253cabe9c4870dfd4836906956aafa306441d856bdad7a4d32a8dc1152a355f3e257813eaf9b079492a57cb8ce60c32be4c935045a21dc10757c78042046ca2657c580de06cabe1c81304aa05bc399924aa7931e749e457c180a61c12bdfc7432f7b1ffc3fb84b90fc55eeebb0822d26c55ee61ba96b0af6f1d0c393536382de4d8a2c4c589040154061418281050a5402368c80503621b44a9d844125fe0a0414283b08da31b4436a8805088a5da497f828107615ed654c93548f0f1e1cb1857b389fe1c9abd8c26509c216a2bd7c259081210ac78b977a90eb21d449392acaf5b172c2e886d8addb095421688e311ce21bc43c96eca49706543ae924aaf57235420854bf86ea52fabd4d2c50542013c09f57a787e259feb3f83f2add707ec187484dadd62132bd2c24902815e8e93c965d2b0d5e8611b8432af3f0654bb0579d8d421bfabcdc24902855e662e986d8a7434e842d2579784c2584ab92d725037d5e5633486aeaf2707ccbc8c36d07e55e3e3399688af1b4d3c3c056edadda06fabc5c7ff0fee1f8abc4d5750f3e100c4cb87ceaf0f24a44a557858c2a195abc1c80d1016086c0c4955704a15e06394851e8d9f1b4c367577f86ea0fcabbecc8508123592bbdc8130e661dfabbcc16f0b464e840de577583625dd4a9d5777901a202c91e818eaeeb1c941d85773871e1f8abb8c44508822a8ca9d8a92aedf01440c7576d897204fabb5c37106da4bfc016944caed30a1422287250bb95d9e22384baaecb280c50285dcaec72ac455985dcaec309840b793a326995d7e3d481ed0ae91e1614182812d591e063c287e70f010dee1bd8726ae935d246ba575d8e661f3abadc12104a15d6612d8b88aeaf16fc3249743013e157c2ff939109120444239575580fa1222ba9c09f027d5d46152901aae9f0314187574d8b0a09042ab574b84c20654b9d57499ae61ccc6b7543d832e50f2ba3c0812cb55326a64956a8a83053c2a057458c925ce2ba1c6490dfd4e9ea0893a6ae830984b0987330fd653ca925d24b0efd5cfe40e85a8ae7b13a42ab573ba746168ab9cc69f0dfd5cde0d883b0ae6b5044b6f8488ae6753243e956c7813e5b1ab98c1a10a915b16b62944cae5f022ca99572d89ca137c5d9572ba5761692b94c81d1a315a0603295872d02023ab93c07309ad5b3eb67960eae4b21c44c79630ae4710643b294ef2a554fde13593f6ae430db41ca571f89d6152293dd27b03855c76204933eae37137c13086eaae330654a28571786da4c5ab8ac36d262e5c4e12083b0874706541d153e184b60ffc9f0571187fe33a2b87c81d2e155c363ad854aae170984a3f5709904216a2b83c195037d5c1641085a0adab5b54436570382ce0d841ca5701881234d2a3fd47f2a7d5bfe3079482a623019498895feadfb48f40d956fb81da0692375c8210dd616a2b7cc4650db111663a88458adef057c12856f58f7e250ab79c1ff03ee143244bc8972c1d5bc60248292abd30124af456ef807601247b4560f8c26583a3c9c7932a555b5646083a4a83324a447052878f325b52114c1e5283253f210bc03b00c60856943808e838b085411482168383071411581c0addb08b410856eb91860e8ab74c5191c655b9e99c92cd06ad5b062c28598a5db4bb4b6056e5974a137c5cf56c1ad820502a1ec25f2879116622c8606adc701bc2ab56e183fe0fdab6fc07d057d4b4e9698094ad9b01e4b6656dd80c65acab62c1172d8936a62708da89b1b065c0ca8d8cadb71d74b0952a5a54a33f2b6cc841011d5b5e3ae8195275d5b563c88606ada701c403783b0ada3207413085a8ac67005cb1956cf913a23fc94756cd87560b02b65c0391ea139ce387814d1ce55b2632f9262ad8f04549c856c581820d5ab61d3a30b515b0608a86d8a6234c4404756bf80ca5acab5ec7a927715aee01480fcad7359142d456318eba1e0a070c9370eba58c206ec0e100060372b5bc14f10655ad61c28226ad6700f4b5953bba776496a6a9c4e11aa55ace04792d313055ac60f983f2ad5f59343c1496d931225b2b56c11306ad1bae49c89670dd55aae6618cd107fa3302b54c11304d6050ab53c26b044d5a96680840119d1) (q (ReplayFast.packedGroup 6 0xe5205fc5890e8e0a6c7a381370272025cbbb933700960774406880b04a202fc9ce832f26ce4e7cbcc9512a73b3d1c09c80bf101a04dc40582510b121d1c14d80972eee4cdc02581dd273a5e64a8993669cfb0b2484d90a9201a39f4851583ba1ce43ac80a90dd1cfa43929cecf470272203409b880b04a2012c14d939f2d8a0fac9b3458985363d1c09b813925d6025c23e977703ba0f5c2c481b13075162640283d72e2a20344058251017e0ec40af8371273a08742c457778096077440687ff10161fdc945861f2d9a617c1d3825107724cdc3689367872a086429997768da31d343a1874f0da215a267dc85912c616b267cccdd19da30846748cf926ce33eab82c7ff0fee2014c3887e2aca72084b299704b0e361c41eb58758c3e0af2c04c20b194d4e761eb880530ea61e42b4939d301161f63a7838730e961ee1b69358b0f30f5cc3bd53b0ad161d61eb97370ad13f361918fccb0e7179c0328214b0e30e1c1d856ed82de5bb2c37c5fb2f0961b6c349172b0d732fc60e9533199d61a67be82cd214d619e26f8cc4b0cb15340b2571199fa31bc2028ccca07740ec9f853dda7be6194b329710a54b5954952503ba7ba40eaae2c0b92b89434ec158d4aa117422c18e8fb2a12b0a544448891245e23d422690d29a77351463f83fb1a753ef619183171f79423e84a908b0a26423ac14c80d101654bc9894f479e8e04fabdec4df18f94f7e6078c6f18d609847e1c4df2ca93ee67dc82c71f853d2e9ef844c9e673ccc790831d1e955ed603593b29e673c8c18c98289e473c8c1648f32ae873ee41658faa9aa3355c26f8d50ae6b0a0c13f8334ac9f56341eb50c18bde432a7a3c0f31e8d41fe86082cb20fd3d1e7a3964f05365d0c96292eb0d9a5e3cbc587432402599454d97b4ac9f1a847a3c0f31e8d43b60a78515268d434e86990f121da593c87d56ef9c663dc2ac6c3a707294a862f891769e8f12d407280f10972563414d92c50ffe5ef43a397851e8e4a84bc792eb298e48041fa93bd30c94a8624484410f0a4a827a3d6ef0c3e12247a39734b0cb330c63090fd198143262f585e52191618e2f385ed0be64772c30c113274d617e30f82beb0bb0b240249482b0b745dc28c903eb0b320d4b4558578bde495ac2ac2c929055ede01e932e9e8f1b5c7a352f3a5e617c42f991549e8f187c14087ff100a1104b7388a725fe15341b897b69e83615479e8f410a263d1ac2ad8550a3214547cf58559f32145c7c950c78a2a431a676cc6d19da33da10bc2c7042d614e3728f7cb0a3155c2b4558d8d4e5632c27c051306f14b4bfd53bda77a3decc1b8f4ca77b613c9de9076b09f0b3416390e6b09b4d0c28b8519229d60de16682c91eb960a67b582c91eb55f86386873aa1ef43dc7c78f4f05923d8287bd0f721660b2c83c50f7858e0b3487b49039206125abeed0b7201e145c85e57bfa2d60c6c887575586e20e52b7bc2cd042944168899143062e429286ac18f072942463a69090a18b1ffc3fb87e32b1a42463a193549eab20849f14ef99df23d52840d08105960b3483a5081a1220b1c86a4ef99df20b2c16690809df34314163910485373be483e829aaddf0d44bf056bf8bda085601d8214a5a7260c01e92d2aa270a14b7b507d81e6544a14dc0a1027e0284c1b829a8cab011c28c932e8c2b019403190de85373be430a87850536195477c86150f0a044c14d847b0b262014bcd93910ad219342ab84452f7d0a6e25a829b30511856bc7907d0c295ace3a387e2a0fb0b6cbaa46159df25d5430a82c50f7a048c25a84af0ca611ecb5f97f50db2196483e85ed2d6541f684d907d1e995acebee96b3051e0c6cb7757dd9122223447a895d245a1a3c18d910cad7f454c8ad8f7d214e17ccb5f575585ce12d41da97552fb94ff619393fcb0971c94c04428d815a0c641465849808a3cf2b59c5ed052551062f592da9c4f00f4aad94411c4d41f62f5803d13065acc47b806500c6224c149907cb08742841938fdaa5431ffc3fb87e32b1a4a82900d20130850a6e14d874d0c0d611e8529113063645ca900d201222a0c5c8535845a2160c848a25203863a480c88a5843a216451418d9098b08309fc14c8032a2473fe4891831921694e76406880b03624e74a9d4f17903e3c5c217583faa5e1422c15d82b190a0fe464d583d83ca39c277ccef902261e14353880501424e4409f979b096e60a432a97bf088a11042ab983b8b2615a2c14c48908825efebdf92fe9df30f2c350866901425e6409f84b730765eb4bff8ef9079a164cc14583b814204fcc1b80a1076a04fc258811509ae11a4bee847b05cd5b762f996dcb0731ffc40297b6b06f0e3cbde5835904610ba96ac75d074140ee41186f092e74b5481d46ef92e61bba9b0d3610b4922c61d288b1069160ce12a94bc92db25b437658318082520ac17c91f0a8d60b64b386ecb05710141fd8d3cb0531224b7c8568b04f5be424456fb81ca5beab75d3592dd64c5ac12c75b0a89608e07984bab043033c199581f8f3a535ac0ec2fd06694a863a192fe9b4b51bc9509462993b36941fe84091939369665d83fb1b495be630e96f8b0372e1c5f65801901a202c33983133002031412858198e6653c278bcf170f01605e141827f066560563149630b027204c2d24b87970e2e242018bd8a41b4834a3158118e86) (ReplayFast.packedGroup 6 0x412e8ca904f0a26412a8cac5190a2a4652c69c82f0df94a8e12d94f092534ba495198348fcf1f9c3f284eb0a9215d448ec929123963469aa8702b177096c9f45307aed64c1a0fec1fd3175633e474842cb19b20b44148752b19715a423298b4b173126c26a98b9246962d6c5a84dab18f07fca1b850b318d63260ff98c78f720fcac62c5fd0bee1beac61c5f70ea56306369846f09b562fe10d818eb17b193c38158bb83f200cac5cc24309a21612c5bc4d509ae2014c5ac2490aad56deadb925ca86f07fca1b47b58f621ed42ee58b38d9648d2c58c11509b562bec56880eafb30064bec58ad8c2e1dac2ee58ab90521c02c54c05301f9629e2c68508b14b16cc3444905921e2412c51c023031d6286192922ab13f0c54914589d844a5372c4dc52d266562661628e0e83cf056401940b5a45e02d417d81e71065625e3898368b12b0cb4a8c58938cba1262a8dd7091f3a152a451c409285521360a58149029a2132323c2732a350b46152963105a2228c4c8463f8c8e18fc2ee58918fee136a7d2cfa50585623e96f8294b1071b34922988306b162361d6880eaaff17c4abf54fb83c653eca31524d84ba022c926588b8042045cc44c2c12489621e390871d101d62163b5880f0e42155ac41c1170621244648888f0b1031c5c38a880eb01b098c40f980d085d61fe12b840b01aa084ac3ec79d0f9561e632786fab0e305fc0c4937cb09f20b4942584d87e605943dc87b30a0d48c6204983c8ecf238c473891f12765c34bd895ff2462253a354c7690ece177234cc6990d5160ee22d952490bb098c42e57ff8eb61e0a927d5f1249e570a42ec85d02654f6e045953727b64a7ab86c1972e194b9e321864b25714aae2329524a55318cc40d8105255622bc954477d903613942828937127226244b3877d0fde1bca282c26525cd02562828584812702540008092af9717bc475870f27055ee6310880eaf3304b47f15409aada00cc9be807106b90d7e140835ea4a3098c2164293808a0a4c92881709dc317f477086aea027404c8ef4135a81204d2bc1c5bf0b921ababbbd16f22a2145481e577584ae102c06a8228aed708ec12180ef2d4e600c0c49556ae2319ac35757058ffe1fcc37e56e38c82192495c56df871e0cd2b59d207227d19463ff87f30e0114962928ebe82f31944416870282e705e40028172acdb17d42e4866b0d22195ab33c23b24894f8e410825b27c546060a7814d2301319e1fe8c66aa8b032cae59545006557066508d91080636b2674cc691a02100c67454f787fa32e2a5fc3511f75523641088171b7d510618c91129c1317a47045439807e5702993c303264d43262f990c8a7bf0894c2753dd8cfa51029cec7732ee94d0e3dc94bea54b1b0ca1c4deb8bda37aa905c7b32f7147f631296de835706aca465123806e53da27bc43d09ed22fe13e88bea18f01ccb714f478886608a697d26108911b460279366817f1b4405f97d31e8d33e67d691228da31a8405f429b9a5e0a9469140bf817e1b4436b829b1e8e3eec04f880525d633e205fc7ff0fee02fc3f1508f896a0cf2845c2c91c1d3f1e5a58b5109d62d0a7d6cfad1f8d1b4605f87ff0fee5acc7a3809f0da25e64975908a9f5b0ca418f83251f593f1e8478fb106363f1a847c3272415422ebff829b1e8e3eec05f83d72e0a5becbd246d1817e3d1c04f829b0ffe1fdc9bf83d70da21f8a0e5c1cb04a13f3e42988b8987730ec1528c409f974284719914c9f930b24b364fbb80e2617a05fd2eb017d3ede7e48fcb211e0c747db85131f753f2e19183171f96144c7e74e0f8be6383a83ad867199941ce28b8ffc9f573eac18e90749f933f248455013a3fa14548394fc9862e0c8c7e45011a022431c80950118a26146480850aba1e242ac164919ea1ab477c16491009e97403c80b82c920b137be7e08fb305923ffa05fcf4703ba0a6c402939d017e33e63a3987c817f1ab405f4ced8bde011c28c8f4a92e761344b99342817f33b4bb583b90ac215743bb939d1e8e02fcac1847d0136121c24181dd0cfa020414d87bd0d624d9c67c83850a165a9c6f790d5254937bec1d92f31bdd4a96bf893df2cce4a94b88840510423084a4d8cf6a54b451c81891390a324a9267cc29b26ce5e64bd29583101a4c5c1ca8cf904d605fc74497ff2f0533e69b397fb19f2435608a9095895a135a67cd7cb25e619f435884ad0b1a33e40a99665212a3ebc85490872136428c18e85131a75425673e8323008234ac69082a5212939f67ef82c91f7d33e69ef93dd267e33e2676d76b0ac215743bb939d1e8e02fcac1809b012e121c24181dd0536044c3c2814104d61ab436b867d0f7a1ac49b390d5070a142c9cf92f3307633b46f7c1531cfa45d481e90a51fbe45bc1058dee99db4f7cb338ced060e0dcc019937514e533b69ee8ced309a40c286ad367262e513401490d4aed74e747a380bf2f4a560c04d809703ba0a6c40283d72e2a0ec4142836f2ed65e64aab80330d5a5f2c25680ccaed7044c35682850d4e5daa0a9c15322854e767a380bf2f4a560c23e809b012e077414d87ff10161fdc402928b30be0e9c1dc83550da209ac3569367072a14ccbfd9878a6cf180415052a592de4a922c4d0a122d20b248714153a1320b2486d40bf85363d1c04b933703ba16243a3855d077202fc0d9815302b6))) (q (ReplayFast.packedGroup 6 0x64dac9dc7df0fb2203a488c91109cd64e61308267189964dec43850cb26b0ff4ab5540d84b65032c99c6690cd6203ac98c1952a6d5d6e05e975ab25f1c641ca592db22a10caa1ac239049250d2c95c6ab0d361772a4fc34f293e59bac94d2ff0bba19bc91c59278bfa649638c98ccb24732bc6d9971d1ba5038ea50826b04a2050407181a4b24315e42cc591f8cd219bc9f657eb902e4832a7bccc318c25c746684da3afd653dc64d84091b4553de1fd94f69aa7354c5dd5863876e0292683c4e11a0d43261808334a177618c86490bb0bc242e2ad7c82b2b5d6476187830b0cee0fcac8dcd2f0b59646610580dcb22f20b4c6859058cde6412aedc5ef2bb5645611d835cb227011c2265911809e0a5c052590f8e1e0daac86c5e50c225842c85c8290e05642619e80c10669641e1959688840f081c0a5817698970384625536f8fea201438142fb87b64dbc17d5905acde0c34062835cb2071384629527b832e49ecb8659018d965fdab64c7c92d9163ee089835ca85f122c3b2942f0a92116c2b684dd0d62250ac78c7a129ad62e612d85a6b15f19bc1978e80b05b20b432793a8ae7f0994b9f490d8eb6065c27186b7020e132c4868548a73310643ae894892d725ac3764173a73205ca901d20326095f6e4cc90a706463f82b9bc7732e6d3a6674c955aaeff15e4c2555f9abf24bf2b03c465316113d6032843d106a20cc27a9586abeb180c15055e3858248cc03a9238abc3578c44854938af2143209ac263080a035409a5471832a57841d148a5863e1a3c45292f4a837078c2018212a7cf12cc3f15389863256d294ec3231c650aae0a282790e1e053444388330556371262bc59d2925315608993f698a31c8c1c048ad91961e7c0f19463080655d4ab592971cc61d843b188ac987f17c4b034c31819e39820f3c04d03cd305e20c819510f9286e39886830f95267640c81e527111bbe3b68371076114162d394bb0aed0e8690b89390b45038637783a116e6038460b899d1862286c62c95f518ba20ac1e28c250c6650cc28283ff0cfa31143d787e30e521df250dca1707422dcc0708c17133a30c406a8257143631440838131142e038460b83a116e6095c90b89392e7d286e4178a1707422dcc0708c17133a30c406a8257103a5cfc49c921728e230e49fc924918ae19f4350977518b9286640e97da942f0e845b980e1182e267461880d504ae107450c8a1d142e31744098a1b18b220bc2708c510b3e1b2c92497450e0619f434a864128365dd42ee8c4518ae1eccc4398b894370e842728b72942f0e845b98a1709ca316250bc82b142e4f9c6284a17874213845b9499d87422dcc4ce8c5d1056285c62c86a3143613849248c509437038460b899d18ba20ac50b8c59103a522411f823b0d460e845b98257083a286450e85a7126624e49619217187e30e49ca86292d72286c62a4c3f81c2305c1d08b7304ae041409880cf06720ba492498fa94371a8c366939524720c04b718649315d285e1e28c2501c2305c1d08b7304ae18cc2728a172d72315473f92ab18a1285e1d08b73184a18ccc768c38933b0f1461283a116e6267462c882f291208ec1d98c3f142e30e415286a524925dac62884e121c5285e62c831507422dcc0708c171436285ca339245188a229c3609365253926764ce83c5184a0e845b984e50c6614143e4913ea53b314462dc4e128dd26760708c1710260e845b982570b4a24dc4c4877f0eba63c2462c7b32efd0e861e283a1294631621d0cc250792316c319937f18721ae41d08c3101c2305c9f184df0fd231421d0d37f0792316c94e82e901c2305c61c82eb188a528cb0c8c5918ae206c35c83a118ba102c34383c529fa30944ce863330590e86a518c590d720f2462d881b253a0ba4415987b0f5e4d641e28c3f06c20e1c61282a50eba1f8c31983a10cfa60b446258ffaf064ec2c7ec07106b54a761d9929cb1f7521c62858f588ca5fd294ed29d25d6317294ec3c929463164c7a8c3101c2305c62d929d188a518c468893b31f3096c4d6529d98b630fc0708c1728ce30e412d89ad126e24cc46192c3078a4a7461258f781425f9ac7acc3f294631641e28c250d0e20541e4937f18b630e431982a50d720d2445786ecb1e7018c2f295ecaed761d4919870281c30384377c3c918b503869d68c5d01c230c43778c4508021ddca4583c518b2309434391450c665e0c9d8914292eb23244ba46efa9160f1461280e118624eb462e826d18b21a1c31993850fe65ad428280f116e5141627286ef25d1038613680e116e603bc50c8a1d2ed60502070c26d291231649d68c5d078a63c461286331026038428258f1876630fac77c7ff10161fdca2192b0b1db1ae4b1458eb90424ba42729484b1d315ec28355b78bda56dac73d84b2a75625e0a89896b1cb179c14756fdadfa0942154c041055147fe2f585e50bde47fa860c5e52181534602194d101b956de02083272b6d638e2e485c10cad638625f8902b1bf17342e28656b1bb173c2e3865686bf0a0c1af58db8ffe0fcac6cd4a1044d635e01f820b01bd4f6e2f689071bd51d9e4718989123e21bc1338929103a5c340cb97ff1c164f6ca9b85e300ca1d9ac6ac32d26cd5ed613d80ad10655cce13c97b4a9a7534c4c14903920648b2b10c5132c424e1cbf05195902e5cca827c70d09f5) (q (ReplayFast.packedGroup 6 0x95c270940d28de369433e893505d221dc19c80cf283529bea33825732a22bfc57081070776138453793bf28dd049e53283d128ce1e9412b9951004e17342218445072e10640ca8c5b024e2bfc08384e128de24cc42581df03ca2c142c287f30ffe0f1421982c13229049e0ca841904ae078c201881724aa4fa4093913e98b7095c59e8b11020e078c2708c17127e5b441e48b6094cb1e94ca88a65020e0f1c50a4a6587a21e9453283c7153b0ecc5054a65a8ce29940f183c7141d2996ca88a65127e0f1c50a8c5b1455299620c839728ce095c2eb80270b8a174c2e68441088a234c43e819103420f141608a65078e283c50f94630aae0ba454bc80506b12996515855f169d0f463d2825732a24b3c54e8abb020e29941dd8a9309c251bc49f8a97182e0f445024a97888611140f281e3154e50dc54b4a658f4a4b3c55d8a6532a22a74083825709c251bc49c92170266022c1e38a04a59f1e94ca880d5040600b400f80fd259e2cf42058fd2a59f03542708fda93eb288ca1b8a0e93a310fc22184ba933305e44e8946d32a21e9410189f532c600b400f80fd259e0f149bd882b04ae009c2e6933107920ecc21993e331be0b0411d899906ba4ef4358965515014b3e3d289f532a20f14415825704e24b3a7dcd743059a3ee29f1c0d528663ca4512808b15014b3ecb185d70b8a174c2e68a9d155e5d945328107277e4ba24fac3c5105610cc3668423047608fccab9245101e0eb42ed49d182f24b3c0bc882b086608e4a3694670f4a095cca885d70b8a174c2e68441088a4f8c067858d0b26658c4e88107297a288c51280e1141e39e43d488210d6e4ba420b89f4a97b52f45a08b43160265340f28821082e4952a5ec16f2e755086a1094bca7c710fc22186ad097527d650f89330aae1d544a149d18882111457f8b33142a2cbc73c816f16625d2ca9d8ae68f4b1e944fa92cf0f4a27d4417802d0ba6274418894a927a127463d289f5105e65b44e48443088a50dc4e88935291208ec922954727c64a12aa3c3bb07a62774aa389f6a7c7272412d80270b9a599c16089fb077a604c4fb49d1b2da27243d289f513aa4f8c2228443286e27bc0f2801f105e096c43b89650422398c4e889fb102e1e743e8867d064e4e5484c82e125a12746a36859313a14f8e01385cd081652244fd823b09da0f14adf92448f4b1e941e489f693a327ac0b789c4915b2774a9d89ec8f4b1e944f08417104265b44e4825b32a227a426f85a7126a259443b893b12661adc19f843527c627441dd89dd115a1d744fd89490b1a1ea44f747a5904265b44e4825b32a227a426f85a712761adc3d293e313a20eec9cc89dca7c718cc9f147a5888a110ca1b89ef07b21e743d287a113f60ecc4ee882104b6169c49b8989118610d4a3689c52e965c2cb1883a302d2184431788beb2db65444f48443088a0ecc4ee8419079227dc40e875d291627d435b84df32d624cc4a1879b2ba227bc3ce859713f565ae40e85a0aa8f2074417948904e208ec4e292450546551c9a65969918654facb3c81d10422d62cb2c0fb0679486690c94b2a59f20bc967596389c2139459c5961947a54ec526595f8fe610cabf5c4032fd5655e01685d30ffe1ebc1889238accf20ac01385cd0d46655ccaf84ed291256fcb33595f8062009c01685d30b9a620c188820105824f4411d824f04920eb41aa59578d4600b42e987af0622655ca44595d8d6e5952cabc23b27a15e86360946e89db20acbd0931682f305e436684ecaeeb0bf419c4a73aaca53f228ec441088a1d743ad8ae52a762c720bcd951162a279427684e104ca041c28e867d0d4a1a8454d8b2b102e169c49a893912ca485cbba8a4530f22c9c0bc89e502660f3c539577584ca205c2d3893510ee110c222840b30fe5dd4a0681df163e1e6c2c258798b1e165458f8b1b0e6661f2a29c0cf0975147628e84ed28a651fe4169878a8a7165c59589e532a22c5427085951636175c2e28b270ea6657228ed951162a2794276843f0886291428e84bb295a033ca868b2a9cff164c58d451d805a10fc00f844301fa12ea276ce7f1646654458a89e5067e655c41082650d6e138c4db843528fe1ddc2ae85670ac216a4a2994f9163a284c58d8937126624e404180891232242c90b89671d0652cc379845d015e178431c8e99129a20cc0b584ed0a3951fe41082650d6e138c4db8435164e51fc0da855f163a1d6c2d494f9126e24cc49c891f1216485c74194b300ca02bc01b80910ac6210458d967d9066066c2768548a8ff2c9c41082650d6e138c220844514265b440418089126624e4a2994f91216485c4b3865d1d0652cc37980af0c1e1784b3e853f2a765b3ca3f8ae4acfb284c59389b7086a2c742b48d030b0e2c7c279967cb2bb1ccc8b65957b2ae2792ab5c4032ad5656e2c68b1e9cff2c8c4f282c532a22c54cab8a730ace2c9c3198e7eb2af2c8cca899571629654636b9950b2b32bec3ce9437163d655e08384e332ab09949e05953a42e24e497459518882110c08f84dc94e72794509808b14e5653e36584d4a44b11042218105020e4892ca6c441088a06540cb9944b2970ff499f594987fa109aca3d20927096516574953b167d489659792251595650e3908506aa870984c0995430745650645394eab27f09a4a94593d87fa60622c1c80f0b06) (ReplayFast.packedGroup 6 0x554414a4a89902e5f32540c85b09ca51a2537c03b0bda241c1484a65817e4fb2522c5eb1305284e2f9829093cb30c40cf49b78d721adc59d995115b11f9e3fe87e28f4b18a437e455baa762d3209ac265104a156c2d48939242e04d22b2caf72a762d3a09ac55b104a0994220843f0ca612240408179283e04d42cb9301167904d6016843f003e110c07e84bb0d42297409a8aba8ab700b421f801f088613840bc8b3d283e1a8425d859701f9147619086c089eb106420d8abe833f13d42ad8b2b024e2b1420d843f0886176c58a810d0a3a165c522825b14ca067c25d8b1d0b26033c2af856516365084509419f833e24cc3d28a13032e14742ad8b2b0b1a2c7c2d287e71cfd1e962b389ad164d067e27a85db0a3a049c5628b15021a106c0cf884b032e284a28ec55b1656163458f81e50b2e29120cfc9271236156c595802709ea176c2c68b1f024e2b1458a810d0246106c21f85cd036a027cbef86290ac6159c58d8b270a3a2074275982514ca4d442cb8a452f9a10fc222822d033e15cc25f91f70bd21e867cd9257239d176e22084432fe9159622084452a76157c53744f58aca2c8c4f28127158a3a1c2ad8b2b32b6279409385651646176c1328ac50d72595427a882125d252142ad96290bc2488449992c3132a1844977865f124e2cac4db84350b2e49bc52287a1255913d64f285db04ca15945918821024e2b1435c81050ab62cac4db84352caa4ba4b14938b126624e4a4285e10c1e4b0c4858927242e4bbca028133015a199401b926f0d1e165c2c68959148a2c7c27a98f08acb156c595843f08861a8425d89e50ab62cac2ed8597148a095c0938ac5020a033c1d081308ab71594540867d087e110c2ed855b13c9176e27284e1164605e458a455b8976156c0788a448acb159440b85db024e2b1420d87a5151225223d2c51d0f4a2c9a540c565102e156c52285db024e2b1420d8a9b30f22c9c540893312861e963d2876507722b92540c8171502168254dca81102e267c544c93b0b412a062b28a811646205c2ad8a450bb6049c562841b005a174c21f844302f22c5427089e528aa03c425d86a50b2a0c3c54d937b16362a244cf89971276250c28e8b27079e284c57dc26125c12a2621f84450fa21f2c3948fb6846710041194a8195122a040938ac50d72594a540c4410886137c5404a89824e2b1435c89e504ca1394b2a4a6f95ca065450945db888611143cf99588ab715942ad8b27102614740938ac50836110c222825b0b4a24cc49d89492aea65622b2c127158a110422186b10d86135458a455b9512205c2ed8a6f163e156c58e8127158a106cbe681970aca284a544c127158a11042218105021a2794540d7f5162929be2c385db84b6205c22184451636176ca1b8afb03c6100c2d2893510ee21cc1e78a128bb72c6c58f85db0f4b157458e45db84b6205c9ec94bb0b4905e62208443329d049e3d2812702f24dfc5958a8115f61e7c52285db14de2c8cca88b15151203cc26f8da528f25032544c7a5024e4dfc59585db14de2c8cca88b150b8a174c220844315361abc34391ab236612fc8db4a818bb61e94093817926fe2cac5378b23102a29142e285d3087e110c2229437163e07945408a9b0d5e1a1ca7e899f10f212ec0678e629503049c0bc87a526fe176c5958a6f16462914ca88b15088a110ca1b8b1f05fa03cc19c825b09be19f4a9c45db824e05e43d2937f16562914089840308162bec54d942505fa0d5c3ff83f106da176c14b8a7581e60cca537c7a5024e05e49bf8b2b148a29bc201840b15f64f4c54d4a738cfa514a537c179024e1e949bf8a4504b64f941748b2b08861114c168b27302624cc4658a6f28c62c7ca1b8afa94df096cc09893512ca205c21f84430cce033c53947a5824e4bac0bc8a4504b61e94ca88b1514cb19f43508b2313a31adc7e14999814212223d2ce7f13a2033c0bc8a450a221e9412d9951162a163458f89991cf621dc49a89ad164e60b459184df2e112666093811332ae2a6c0bc8a45084610fc22083ff15f602fc1ae82a31332050ca639391091208fcb8b8a130c521a445729243164d266605f8031004e173400f80a1013e4dec160818f2e2e563412387dd31191e9609383d1887e3d1a0bccc55024f05e409383d1072e1e94ca8899914de522c5248a5d09c2205c1e28a2f14ca022cb8c4a6f872e26643d2995114de29d45248a5d14aa20541e29331145d29d63d283c9032a097420c839732a2009c2e68441088611149c29967078a1fd43f987f705825744a1a835d0aae03fccb185a7126624e4485884b242e29d4540972f16b129d662d8a7514f229f454494050ade340a62dc25d296d29be3d2995107920f1c50a8a25144e1adc1e28a6f14012666a368c5b275a26644ff4c5b9056009c2e68433078a08ecc4449998f4a65444158433078a4b3a1e8c12702f21e944cc8c5b07660f4262dc3b318b54cc6271810704ba022ca1f52cf84ba09b45248a2f14aa041c04599632781316e12e9951147a2b9c57b826d07922bcc40983c514d6022c42f948915e1217e08384e30d6e18cc42f499982f226641e38a0a94df18ccb144a65878e27fa4ccc3b302f10f469d68a3c824f05e43d2899907a229940938a6f07662bda537c1b532a229bc2018c5b15ce0eec998938d14e9316e53784030f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x96c0f28aaf126624fc5598127033e2b64a36841b021a289c2ad884a9567079457381791676096c5578939242e24d443b86a10bae17142e9843f0b9a110c55989f7267e1014bb184bb295a033cb008ad8956710fc221982309762acc06784051cc52b9e0bc8b3b04b62abc49a88770d4210fc22184e1097627dc06780f32946398c5598405033d29f625f8a7c955f4de42d1819f09c2528c4fb472f81662d145a981791676175c2e2875316c2166455789f70e5e13845a684eb151e15a40c28a78955f2d8421f844301e212ec33e86a515662a7654e94a3033d2a7640b840726f24f0ca7e4a8f887e11148e7851923f11cbe22084452a762bcc0bc8b3b13ee13845478a9d23f205e459d89f709c202cc5a2872f087e11148348655239d2a765798167030a5d2c5134a8f82f22cec734893512ca24fc2708265020e1e7440b80b3168a10fc2218a8f044a12ec33e87cb0a2606148e38a270ade305a547c179167602cc5a2843f0882110c54785170a2a4712547c0b3168a10fc540d06d0a26415a53ec43f0882417c289905294f31104221844520c641a425f905c94371464802822520c52816a36819e93eb0984b6140b38b2602ca4eec937118624cc4e489dd13ea212c08381051492654451c49f583be07b452093172e2e0d841d18a3c93bb105420d8127147126ce13089b1837e21bc49b89ac922b1104222875b27b11fa613298ea8e23175c2e285d30b9a1104222875b0eba287ca9d8a0a8d7b0354333458b878e067a059c563016507ae221844513e905a631997fe8167162c8fb81eb01665c740cf858716a6205c12d85a5126e2624461886f07662bbca9f99312c620b2c1e28a7c8207100c9b440b3902e096c2d2893f11d202ccac5819e8167109409381e50f3a205c12d85a5126a259401685d301660c54205830f27d21f44190910a8167109409386bd02da05a43ce881704b61694499892703ca15d49868937123e144421a87e90e220ecc27a89b101fe08c40598105020e040c4d98abf158e0054aa1942f122a56024d8c25b102e169449f8c1709ea2772388c425024e205c12d85a5126e21bc49d893f0e2226c44ec813b182e0ecc55f49b1902e096c2d2893710de24fc2208445083626c492a8c170322065c45692e50fea155c1d98aea93ab11042228ae72a762cc2456c441088a22b24d8c10d13611c46212812713aa1c44a518aae936303fc22084430276135c4f4413b846203fc079813b0102070a3f4c425024e175c2e285d30b9a2b64bb1841b136204340828b3b0fd227da4d8c25b0b4a24fc220844524aa156e60b81970ab62bca35ec81704b6169449a88772462067c09381e5126e21bc35e89b12e0e13d455f810513bb49540cb93d29363205c12d85a5126a21dc91889af8766067a35ec8170b4a24dc43786bd07665c1c4ee4711951e106c35c89490eb61d74bb846bd902e169449b886f0882111497287f5076606fcb1f8191032a155c575458ba3ee07ac40b825b0b4a24d443b8933124e24ec2888a270b0e288c3ce81e50b1615d44e286bd2462049c0cf8a092946106c51286b9153a252235eca27102e096c2d2893512ca10fc0a786bd081610241058a05033e03cc3f494a3142a289426f8a1b268e3fea35ec81704b61af49f4458b902e096c2d2893510ee1e740f2987f0b16033c35e9231307a049c50487110806283a388ca05135e10d421f84431502289435284ba8d7b033c40b825b0b4a24d44b2843f0886082cab287d08b17205c12d85a5126a21dc0f282032a82083c2048127033e282453c8e87105e28920f5c1eb0b2a27fa0f5c1eb0b2a29620f5c26123ee205c9d091f7088211140f5953b0b2a098440b843f08824efc52681972a6e02042d2893713120ab6aac878283d7098440b85a5126e26240f599310e2107ae1308817086a230c0f582ad0e2206543ae83a32c6254fc0df877f04fa05342f182cb0c22018c01c925910c222540a288870b4a3b342c589330d7a55d2388c59514790ab6388872b0efd07ae461891f04c2554c0f581bf032a4f4a0f5c261102e144401c85a5126624fc156814b02ee21840a281eb259e07b49e9858b8eba0e8cc87877e83d710d42218445286e162c52089b1147a07acb1c953e855b249c01c8511088611149e592cf286e162c52093bf147a55d43c183a3182e54fc1a3860b029a018416582ad02ee4bc444e52cf8ab22d228fbd1f70886111496781e503c62d5ca1b8b10a59f28ac1308b61103a169449f88e9126628ac2b28261259e2b7494f8126a59f106c4258105021a4b3a2b2c441088a065c0ca8564a7c724dc4c48e0b903a1104222877f1c164f663ae8564953b1d7454e53d38ab22baa9e0c441088a2afca9d8acc94f327fc504820b25ca2714a868e87142a05e45124a6b8882111453c953b14d54efe22084450eb61d74cb04e238d86388a9c6cb492a762bba9c5d7c912694dee95194f104c227fa998d3ad033d4b3e4fd85db1679490e204899c96371c4c58d521d9042137c35b8949127662e28fbc5950b2629727dbd95115953e6e0bc8b5c9e8f2d2ca5189ec9cff1ae459c4e7b858e3db2618c25903ca0842595c79d10321f3a593c8e92b152c8e123880e963f17ccb784b1d824e2b2a58dc151162b0f6c1b5921d25e92b960f983ee958b09dc02080af28ed2a6e13b85ed0cba) (q (ReplayFast.packedGroup 6 0xff42c54661a5261d6c39988130f3e60643e7826504ce265c4f781272aea176c56886c3166513be05985688427234c1e8814914ba21ec28e891501662d1c20b881d13b22d5c0f69293169e22d44998927128650542ba84ef167a654410944ef89de19849498b4f116a24dc4c489c1086a10fc22086c30d6e1afc2628add16ba049c1fc8abb1c161a9439a851324de470a469c3d1029229742c788d293b30f440a4858f14b9234e1e88b570292297443d851d122a02cc5a38417103a4a4c5a788b5126624fc4a1821311d2109c093421384262b7245ac9ad04c2157c515487b888611143cd87a92ba22d5a0a4c5d70b8a02cc1e8875307b21474018802d0ba6078c0a48b47103a096c2d28933127e23a443d88b5024e067c18988d3070227649b183c71455276621f844507c20f7c88c911d0a26446a469c9af116b147412d881d0b4a24fc47482aa90f7207448a84171286084c56e812705570fec21342138d861ae47cd8b3c8293096c0a489d901662cbc375851d1026084c56581270556147440982f5927e1692155c403319d084e201879f03c6105c21f84430d861fc44a5887b12ca084c539956a829327a44ec86eb08061474409879f03c6105c059843532a2176c0bc8acb13d62d0c12b81050d7249543f8978910f622d446987310426040c977834d07ce02b401f814905ea0aacab349e993b21bac201851d10261e7c0f1841701660954ca689e91596388c59792550bb604144f549e9a67e049a4f2cb2f0bb627aa4ecc2030bae171405983d10ea600c421f801f088a27640c7897293b302cc2eb85c507a21d4c28e89d9087e100c399844520a127663cf851d1026100c39987cf133e21e40b3936b0b150f462c683d0937f4a7c0cf49bd84be60d23d2c81f2dd91bae28e80b3088211144fb43d18a3a1bac3d289bd154e0f44351851d0166110422289bf033e52241e38971047215a44028556937f20744f781791666381cbd843d18d460f424dec81d087e110c35084bb0b2e033c52881e307fe62ea3d3cfbd1f551e9637586a107b21474059802d0ba610fc22187a50b2e292cc7c893510ee12ec06793e11cc22a7c093819f12e25e2c18996de8f4b165c28e9293103a05e435087a91052105c22084450f4e4efc5248a4d2a7628f43d2812714721b0c4a18933135a09842af89fe8f4b20749bc8937126626244a196310d621e923d3c7a721fa049a3d3c51d31f224d443b929302f21a8421f844313ca096c28e881d03da1ea420b89bd29461e9a4dec51d31f224fc12d81ed137a2b1c9e08107182e51b450449bd8a3a207420b80b30882111408297cd032226f44ea86c32d7a1d542ab946d0ad126f6c7c893f04b620740f684170eba305cb5e86c328da28523d3c9e913b222b4a36810d0d865b5c4e246eb8a3a02cc2208443088a659c3758b4316a24a4c5a589bd0f4e049c56a86c3316e2ce23d3d33f07f61e9a4dec441088a4a4c5a5953b15e21d7420b96bd0f4f165c52a46ebb2ce1ef420b851d086a1bac4de855b137e2cccca885db15a227bc35c826509ca4ba43f498ed12665954315862f0f47250c3d187a724dd26fe2ad84170882111435b84df137e250c3d187a7144e294412d81e3269a24fc87e8127033e2b44a36810d14464edc60b938c944f137c35b89bd0f7a4cc4c05893f11d224e44b38267086a10b4b2a86f307f218ac317926e937f137c499934d30164cc452846f189d65cc2375d9670de226ec2ed86eb0d6e1ae45639665024d1baecb3851d0166110422286eb137e27de3ad875d328926fe20b96bd0b2e292a375d9670de226ec4df84df0f52105c28e92930b4224cc4a1875d0b2e4efc37586290c6629ac4ccc43f08822662375c25b0b4224d443b843f08861bac33e92eb13cb279425d49bf8bb6105c28e80b3165e4a4c4ea875d2d7a165c52449bb8f52105c28e80b30882110c22289eb252627b4456875d1376250c499996b09be62dc4f449bb8d6e1ae44f4995113b11bc60f687a9082e1474059826509ca4ba449986f10eb639e44dd46f1a5d224cc28e80b3088211143788b3f2a762ba43ae89bb92861adc35c8fb7165d1bc69748933124e139413287bd0a0a15d427789bf13761bc43ae89430d6e1ae4598995115991bc6974893912ce24cc2728265086a289c4a186f12c521d6432e862f24de24a43f48127278126fe974893f126609942208445137e289c4a187550aae064443e8105020e27da513c6b70d7227de4ea9951278126fe974893304ca1d744a186b70d7226fc4948126937f11042218445316e2b1a4dbc6b70d862b522adc441088a1d6c3ae938c8a3b10fc221851d16b2659c513893912ce26fc5578ad90ab627dc7438a732aed156e5578ad9137e289c49c896712664b0c2ad8b530a3a2d644db99670bb62cec37894870cfa2acc343831f06422d84aa0859714b12abe28e8b59144e24fc4748aaf024d2ace2eb85c50ba610fc2e6844330465d8a557c267306926fe28e8b5909ca26fa513c51d32ce2d6497485a1137f27dc26f85db16751cbe27286f08ab7156c2c78a588ab716345b08445088650dc586851d32ce10fc12d840303c6532453993e88a3b26fc21a8443088a1b6c2ad94370b1a2c345b088170b1e296412d934d0806078c49994c927d2232c28e94628ab72d4c0bc8b3b08821114397859714b2) (ReplayFast.packedGroup 6 0x21f42b781e90a36147c88385eb008e5cca262c19b0a3a07ac9f1996a8337147440e81790ab607ac016843f0882110c22287330e6a1cb45888915286e2d5ccb589371276247c277848d03362bdc20c86f1169e1984289856d237e13144a44661888a110c0168b11286e05e42ad81eb0bae171405987530a3a2a3c2cc866114f1066e2228443162250dc5ab8435088254ec1b68b4f09d647942a4919108ba066c45f45658a9208b49e541798ab607ac2eb85c501661d4c016851d087e110c222817923aa47e428a8a810aca204c35f8aff286e65ac5998599126a08944b284bb0cfa61f235fc0b30882110c22298b72cc115962208443088a2c4459e9437316e2d5c2758b4e82f3156c0f5851d0882110c399873509de2cf4ca885db02f2135456e89fb16ba1ac43f48e8704ca4884b2a455b805a14740598443088a1bac5808b47286e204c5a0879d0982156c43d8b2e8ab7110c0f5843f0ab6471c2ad81eb0a3a02cc5a38445088600b45809437168265ac499879d10261bac26089430d7e1aec4dc84350aca02cc0f585d70b8a1d4c22191f08ab702cc28e81eb168e1114221802d160250dc5a0996b102624cc3ce86eb0982250c35f86bb0bae17143a98441098a156c8f3851d016626e421a85658e621cac443963a8ab710fc22091be8a971cc439593ba8983105420d8b1c83d700b428e80b3088611140f586eb16022d1ca1b881316821e742a58b2f098216622a5d95110f6106c56544c1888a110ca1b8b41087e138426f89eb168603c425d867d0d4a2a7454f41eb9382130428a856503d6152c2eb85c501661d4c016851d006210fc00f8441088611142cc9437148226ec57f84bf0ab6417a260c5650bae17140598753098115964db81eb938200b428e81eb0e66144c28c8b1103e615945158269030a29e41138b3d01e227b22b2c2610aca26c20f5c5d70b8a02cc3a981eb02ce111421f8972898311148b841eb938211042eb85c501661d4c22284c123d23c54101858f0a9610fc2219071044a402425d80af008619f40f581b503aa3e7c0968065108913062c789c10a96175c2e280b30ea6147428a84c113c213ac4ea44c1887e110422184bf1dfe417c11284bb235a19f42608b5709c2137c4f78b5129461a940cf8407154d1306260856d09d622b448a8b4f103a4ee445a48ad88821114409987d133e265c49d89430eba138426f9379115a067ca518f472a762bc24e0c9c10b1e27042a585d70b8a02cc3a9851d087e110422289d90e662d5c4f491c1097e2cf42ed89ed82f227ec2728b5c93d31ccc2208443088a145c2758b4f316e198453e8b3c93b3175c2e280b30ea610fc22291db088611048e289e109d614744eac9d902f227524ecc51d016627644eacb3d13aa2cc4469855f142927662208443088a176cc5b89d913d9278605984410886111459985db02f262dc4f789d989ca3f1a4e0c5d70b8a02cc3a9802d087e11042218445136e47142cc943715fe26ee2ed817913c2139458449b7816600b428e8443088a1ccc58894370b31152e2eb85c501661d4c016851d087e110c222854b23924734399851716224154a1b8b5709d62d3c2cc8661830a28ac45a82610aca4e8a2a5c5d70b8a02cc3a984430a9645920f5c51d0166110422184450ad254ecc5b86610a3a204c0f58a0b15de0984c3e93c3135907ae28e8813005a1d744698a1503d6130c9e4987c91a71d74bcb466194562bdc40e82612495152e33080b30a3a110422184450e661cd4289851923c6418c2a581852c5628ac2b488ed0a7e54ec45a883515ee24dc94799688cc3198405985988cc3175c2e280b30ea600b428e8031087e007c2208443088a50dc5888a410e6647cc28a90670ab7096c0c781d50abe122458186290eb64d422a5c443088a144c50d44ef887e110c22291c70a2647b21e8c7af2689084e3ae877e834f11042228b032a762b820a4c0bf0e0104eec9a93c326f100b609d81490a3a084c0598a4b0b16049c01683d90ba60c4c0cf87330bae17141e88753006210fc00f8445034e44ac8948515205a0f1c0c741a78292147410980b31496162c0cf87330f3e175c2e283d10ea60f64018843f003e110422283c7031e15a49bd953b07b60e0482591868277147410988130f3e105c059858f09de04ec375994b10f6049c0cf8b2f15961b0c4a4893b0b4a1684130855f142d04ee2c784ef0cc214741098813082e110422287330b16049c0cf826d0a961d543ae855b0aae2afc0f68191034e1c4413094f30b4a2a4c49b8933291221bc4258af1020a04ec4dd454b8a96162c09384410886111446998b7136e39fc56348d38b16522c0cf458b8f3e099cc9e454b90261e7c20b894713125dea277c2130a3a152c39985d70b8a02cc1e887530ba610fc2e6844509de162c20094f3143e0614828454b8a3a084c409879f082e02cc2a546618a3a084c409879f082e02cc22084452a7619842a5c6eb16822cfc0f6887b165e152c47389490d862b2cca481268a9724ec49188dd0b4a1684a00822b097e152a43dd9510bb605e456589eb16864ba435c93b88cc3084c28e873308821114a9d839710261e7c2778b4903da162c20098190f9e099c4cb81271196515c9e0458b84261e7c059851d154615a407d858b3032099413389ed033e027c95744ef8426147427786610b17))) (q (ReplayFast.packedGroup 6 0x4a9a016c1bb05020a0c953802c8d87114c25d402d837613143c2802d0bb627c42708b36805b0a04162827f0b1263741e481bb05060a041ab80ff0f0a09fc01689f116422094959808110b900b6410827f0502162431481bb05060d5c07f8785058a00749598081273e00b442e81bb098a278c589882104ca0f3c42f8b24805b06ec26289e7005a278a2edc1bb098a13942ed46bf93c6277c1fd89c68cc350aca6085db89be279a2ebc2671f85174e1fe8a948b9b173451983fb152917361fc8405147d15be54c8b2908022be228ecaab16420fe4583435f850a0a0c1f783f104861ffc1af44f59f723c8c79044ef87fa4942262c11f0dae0d7a106cfdb063242820ddc1bb041a2a3413f8283085a12e4900442d84fe0a0ca9041bb841a2a340dd8ac307f2101c560848f15b5083613f8283004e08321b2c27f05060cd4199867d019e08a2179c08b03810a2e327931a841b0a2c1068597146d0836145848f15820bcc0dd8ac315a6208c142827f04b2078c1fd839502ce10b4473887904190a2e56d81bb15860a2c51b840904b20bcc142827f28e6239c43c839502ce0d9456080b318622b3a1b2c1bb1586102412c81e3041b0834067981685170a2c56d42a781f6605a145c28b15821e7c0dd8ac307fa0bcc5698823050a09fc1538395030a281c12f945a85e706ec56182f315b60d9420483fd146e0a2c560436595a60bcc56d872903762b0c411827f05060d9451b828b15820a9c3cf87cd134223a4215826313ae03bc199436585e62b6c39481bb158613145678365165513160dd8ac315a60bcc56d8729104602cc560879f0f9e0d9659389a085170a141418ae483770a2c54681bb15b60bce13f828305e31ab419a42a784fe0a0c33e80fb067506ee2628ac10f3e0a2c54681bb04fe0a0c2ad833513ae19f49e286a515a50a2e27783c9058a0f1c50381bb004a09fc00e828b09ea528c28e89d6851706ec141910b05120a2c4da84c5158206ec1d98abd05e60bc42b785c506ca0d8c15345c5850a44b22b7c1bb0a370a0486d41bb898a2b04142827f07920f1c1e283b3140e2af42b78adb0a3628dc1ff8a8d0376059c0b783950e9e2b2228dc51b0adf0f1453383c7140e0f2456b84c515820a140128283003a100c2008a37151a09b42ad948913ae029456998dd011618cc7b583db1f0906ee503819515ae299c2628ac1004a0a0c00e855b13ae029404581bb10da23041d183db1ecd156e13f828314e906ee12e808b03751476052808b1e9d146e9d68ada89eb299c56b827f15a6637431990b289df0f1453344c5850a0a0c260c3ef046e657c1f840b383fe02ca247c28505064d62222c81d2c61110e00f930688831d740ca886f118626240df83a30efe059caa7443f8c360b74992443587e60fbc33b9688805b099c26f86b700590ab6bff89012e1907ae2d9969483d3179403596270c6e137c4a792750899069e30885e7059218e20cfc5f30bca42920c1c7690c4d05e640c8183085104d600f87b30f6e18fa093c82d317902ce14282830f720fda018cc6d19ee5c74689402d9046239200fc01f2cca067a00fc3c9003d009e3528334803f1114221802d286e009c00f82610a3a20740da81790166110401893bf14a226b449b886f118626243c186290ad254ec51e81952a7e64c44ee82cb133228ba018c59702f100b60138179005a165c52040278a3a207400f802d0166009c5809761003e00b40ca8197034d009e2228443286e049c013851d003e1054101881d01662d04ca681352f9a24dc99f803110de10144f59537153e0204bf34127888a110ca1b851d103a007c0598127004e13045a0994d15965f34082810d13c9009e28e881d003e06d4059843f088211149a6893713125d84a4d8191010215a42ab87550559007e00f81790a3a009c0f4862913322804319979d144907a6013851d103a05e42cb89ff269a24dc4c487110f05009e0bc801f004e2814220843f013e1224314855f0a3a20749bc8937131258c40f48aeb298e5c5a0f4c51d0eb605e400f8441087e027c2448629103a59149bc8a04804f007c0bc85db0b2e048c2c6802d0a3a02cc21f8441088a2c045208b05141e009c57f881d269a157c04f893712662c0c244891f124e1d6c3148545267a4d4c22f84bf0e6a1e8200fc1790b2e147400f881d135a4d3413289c8826b147405998f9149500c607f9224804f05e42c6802d01662c045828a0f09d6157c581401f926e262428e80b30bae00c42e285d30b9a007c220844503d220740f58a1f0e22063ca9d877f138a09940598a1d02f21ef43948027033e0f5c49481351449009e5058027087e17342228425078a049c1608a012ea228220f5c179127e23a4a3689be83d324dc28e881d0eb614fc4c480b30ad21e0c21f84410c520774244419b903a1dfa0bcd665135e14740f5855b098a65ac49b8989005a05e40cd8ae082f314740f5855b098a65ac49b898902f2066e3ae977a82f3111422194370a3a07ac262996b126a25940cd881d15de1e74c3e87cf0cfa05e40938409080e28f454980fb2ee905e62eb85c501661d4c0cd851d103a13142ad81eb32d624d44b2987d0f3a24cc4858937123224ec49f8179004e10d42e68441088a13d41618abf0d860434a4892a51292123c24687550eb61d5c3ac8aeb0abe155c505819104c2) (q (ReplayFast.packedGroup 6 0x605c1f180fb20f50f8e13f8283066a605c14090db2132442c0a982c70cca02e47b784b708fe44fc89c98e122750d96059802d08360a1414082831516298453683651032156c4e690db221644b4082826309de0d0c1f188e711be08d4aba8191073a1d541d88a688de303c40798a328ba7174c54c41798166009c0bc8a99156e298454a881907fa099c21385af91ce237c1cdc02d08360a14140828321b6442c89682a506860d041f18a912aea08d419dc7552fa105e6059833b02f10d9654583fd14d90cee01382a720f505e60bc802706760a9c521433b82f20cec1538a5a8677206421488e112ca20640bc80b304fe0a0c19d8ef50fa10cee13f82830f3e28fc07d833282f302cc013820320f605e40f1933f15f105e601380b3040641ec0bc83650736239c4cf958b0676205c12d972a867709fc1418af90f3e205c731833b0fa10e6e43c80270166080c83d817906ca09fc14198211cc50d96142827f15322a5440c958b0f3e078c47388e110f2259473887cf0377059caa64179804e02cc101907b156e09fc1418335095a44f2059c027050a0a0c05983f107de1e6c0ef817916522d540dd85771c0624ba0ddc17915161af457a83d9005a0a94142827f05020a0c2d790da82f30a1414183ef03e6077c35e83d9004e00b413f828102f206ec1b282a50736290c38885afa0ee433c86c92f50cca02e42d788a9245e405445d888907221bc487547118166293c496941928011bc6913893c873700b4013828505060fbc0f9817903761af41b282a504fe102454c839b066612e41ec827f05020a0c84190d7095e440c97a922f111212d491490fe8737009c2048a99050609fc77a436595c6102451d41bb94e210245164179804e00b40dd8179054a0d9453041bb850a0a0c1f781f307e21e6c35e80b304fe2b8c5488aed147609640dd4365850a0a0c1f781f3016629c453d8a2d103209641b241bb933a0ceca2f4179850209fc83c828321a20f640bc90f9095a12cc87990f125ea4b7c9144179850209fc01383d901660a1414183f10f360fbc0f990d120f23bd454c8aa5146609644ce81792c2a01042f8988f25f9009e1428283004e156c1e286f103761c4455b88150e620fc43cd839a8e631bc4013855b0e222adc40a81bb078a2a543cf839b805a298415286b908360f241e38ab114061d74a77953e837700b437886b9078a171c2ea80272946156c357828504fe0a04141839b01662b9435e8aed147629a457a8a910816205434390f9216a0b240dd439b8b8e175401394a30ab61abc1cd802d0de21ae41e280270ab6106c14282812e6e1c445308ab7152a2a8440a879f077a2ac43ad8947131205a2388c5c70baa009ca51855b0d5e176a378c5c70baa009ca51855b0d5e09fc141920115551af6142828105060fc41f787fd2e25176e13f828324010e6e13f828324022a42013c3c5004d06ee4b594fc804f06ec1cd85db004e09fc14083c931ba4ef22edc1bb004e00b413f8283139a29fc13286b909ca3a1cb2a833b8cfa033c19d439b804a00741e380a4837700b413f85c70baa0a0c0dd86af2402298455b89d32a1e2aaa0ddc02d08360a140128281050600742ed839b14c22adc4e986f1102e041413281b5014a06ec35e8a91054a06547af8f5b07b62a540598ae5154a5f3451946bd850a0a04b9b8aa10cc3065c40b93a12a6d06ee016828504fe0a047b08f4f03760a94164864f15222ac4b9b924d15410e6e1cd85db005a009400e86bd078e02941d987110e620a943308a8a8e632bd42008ade8e2309fc14082831e920c5c7ad46bd805a0a1413f802b05020a0c00e8ae507e20fbc07e87fd04821e9c1d886bd15160a9457a46bd805a198420582a51475176e14282830d7a274c4fc8711081610042ed47118e62273235ec285050609943888a61151619841e48a850e6a29b40598ae514f61af45164735805a09fc141879f05d660648448a772892114c88f471181161bc43988711078e28a2398c82f0a391c4620584010e220f1c4fe4711850a0a0c57283c714191bc62ec85c70baa173c1e397648dd708dca4446bf947e03544ef4661850a0a0c530840b080229b45728a2c8bb7277c57289c68a3b009413f8281003a09c484c90db014a13161638f6e804f09fc141802687370c54015801d291603f4216435f8c661bca178c7f7295106ee13f8281277900b60dd802d0f0a176c37884e10dd627c2016c02d03760bc4142828105061e14ab692a706ae273440286b10ffe27c407f82432a020fdc1e289df104209fc14189e304ce0d7c4e983f9221e428418d903a86bf278c13389df13b60d7c20c828505020a0c8bd9121073643d21afc2a70d7d0bc6178802d03760a04141956d06ae1fdc11d835f086629c21afc1bb05e255b4402950106be0f14571435f83760bc41418281254e0f14590882104fe0a041e583cd14222c94a9996d1010224dc173898930290bc609181bb098a0d7c178866106be0a14141913107b6443a178c3d9084a09fc14186eb29820ff428e82f116b50d7e0dd835f050a0a04141956d254e0d5c3ff97d5160d1bc6262828105064a9c59b435fa982131413f828306be2bf43788a95302e0cd4067867d27011bc613f82830de24e0418f832521191bc613f8283063a0c8c846439b87c60e661f2839907364eba375c2810506) (ReplayFast.packedGroup 6 0x43742f980490dee17d44f090eb0fc25e5418a95ac93c3436c83b84b321ba012425c84ad1f7e438487180af0a360c8c448885701b604b42438f5c93bf207ca1e49dd84ca04c24edcf1b243e56c24ecc5f50d5d192e03d8ed88c87192c32185dc93af07fc3dc979093ab032c33c830e93a7047401949cd880a530234cc699060a563c2ee49c981e25a9a4e3d6f3262d27160f2825b0a09270e27299548003000400681749383579423044fb829e13ea2e7c5cf0c36186403f8032937f12bca1b49bb8f3a250c49992e0937317bc95e463d8a5a4c6231dc0e5027916ae31e85ab0c75245e30e97b892132424b07451f8f02147c48b8986803f007cc8b49b7803e55124dac01f3251038e00f80e29363007cc954699803e1a624d7c01f29d9079e00f81e68f6b007c3da49a1803e62b20fec01f03f9267600f98d89333007cc68496b803e50224a7c01f2941251e00f92e68d53007c3544929803e61c248ac01f2dc518fe00f863e9203007ca8948e5803e424245ac01f218922c600f96fa915f007cc2048ad803e5fa2367c01f0d9d22a600f97d690f7007c93e4873803e536a42fc01f2aad05ee00f817a908b007c94d47e9803e4bfa3e9c01f2a4d1f3e00f94a48f9b007c91147a7803e4d523d0c01f25211e1600f92b8834b007c0d241a3803e068a3b4c01f242900ce00f80328bbb007c2ee4735ab060332398c197104a5142287c7210af6143a397d1130592433a388c03f249d0a2e416828a8d7f17ac92b46bd829a1c3c45f45dbae6e15a2138c2710975174e3ff87028b9b0914591413b903204ea1f1c25b07c5098e131842e8b8b2034c7745af8092284a2b7c8253015156e39098e88a3b3a6c72d451b808230fa277c5f3218110b641792848857098cc1a409583f20252214c8252919109e00f833f005a4df21f2c4192dad0f8e40b94c887c31764bf2439b84aa5de2146c04105190e6612a887286cb2074bdd43458d6e5c6a1a1c6ad20f90cee166987285df0954c0942ed83de600a175d6c72ead0a9e9e796e684e3163c252420daf7e42820e2c20d221d06ee2f5868882f31e6432b40ef822a48d2059c2a51eb900be7e283171f5d00ae1318928804f5b442208936803b00742cb8026803b007401386ad2e6a007601782850506009c9ac802d0502007454a8a3303c6096c07785c521b60f941a1834101662a440158a9910564bac1dd851d14c102ce01683410686106c152839914c2209405940ef9466096c1428283004e4d6454a81e3005a106c13f85cd07b60f8454c946d0792280c558881d07662a443ae844128e20d144a3402b805a106c1428281104a109c47388df046a0cec4a1401d805e0a14141802726b200b41758a3f05da0bbc13f802b003a03bc2028317063a2be497580fd1f5d03be141827f24020a140139359085a06ec25884b70d4244f489c8b07227e137c48140b3878a2a62017c0270056007405980ef10564bac138817901fa28cc013802f050600748858fc50416407c2c9818e81df02cc1428283004e4d640bc80ef153102ce1428283004e4d6405982a7038a2be2153c315050a0a0c01393590056007415380fd0d7e3f12059c28301660ffc88542a7a5d6009a059c2a7004e00b41b28a530d7202cc1fc8a4328da0f241e283b313fa295c5168a3b054a06543ae88b086cb0c541428283004e4d64a5180ef14850a9e18a8283004e00b413f802b003a03f47d682a7138e0d94529839b0d4209fc1418fcd21250e6e013827f05061a8467c43658d72208497788af0e5d0a9e1ff842c838b0c541428283004e4d64077c5cd221502ce141910a804f009c25c85db0165009e013842d0165009e07780b3062a009c1428283080e102c2b78ae5148503be0598027050a0a0c59480ef07f210145878ae514b503be059802d050603bc545851b054a2bd435e9495161d03be0138b2904fe0ed41e583cd073502ce013828505060d940778ab70166174c20483ef03e628ca059c0ef156e0d9405985d90b8e17542e781c507965d920e2c3b504be10ac47183cd1562206413f8441152103be1b280ef016506ee13f909881df09fc1418335302e009c016841b050a0ed41e583cd0376071440c840901de0a9c83d89fd14ae28ec1f883ef032a1d74258879b0ffe077c1218e23246a291a0e2c27f15ea28a45af825f103e071421741bb84fe06ec1cdcaf514522d7c12f881f2ffa071622088e2837709fc14183350cfa605c40c81bb01de10ac47188e1073625940e287cc87370a1413f82830f361e7c1f88a0d15be110458541c5b02e06ec0e280ef84c6097c4e180ef13f907160dd81c5054e28ea0e2c42b11c621bc142827f0e520e540b382a713fa065451041bb84fe0a0c19a867d302e033cac588e711c221e44b2828504fe07140dd87d286cb009c54c817984fe0a0c19a84b9302d02ce013802d004a09fc141801d016605e41b28a7115322be4c0b839b20f603bc1f182a515c610a41ed9087058e618c7b34429850a009413f801d212e618c73d43e3850a0a0414190cf07b643621cdc02707c629c21b2c4ef0ab600b41b280b3004e176414285c70baa0a042e78283156e2a542e9881921b6442c1528343152210a4b9b88e711be2a841cd957504be1d6cbb283cf2ec513be1b281790166009c2778ab7152a274c2e9881904c616bc92844ef804e)))) (q (q (ReplayFast.packedGroup 6 0xc6c75f8e411bba0b340eb899f2c810c6e3cc84812cc6391a13ccdf7048e5a0c13c8e251c6a120423a8ebf1c5238bc16695c92902380213cc31b1de6120423a8ebf1dfa09e4787431b8076167492e832711224bc442b831b0406165406e80df002205c40da808b0ad21ddc3cc8ebf1bba520a18dd25d111620dc2cd831b090214bc2538ebf0b32377416687bd1bfa4ffc32e8f0286374974448885725e217b4193803b0b360c6c3de85990a22148c777843d029e27e47738ac52be2020c0ba49f9ac6e3a444be8eec86374974446895d0bda0c6c9ff8e910cba58dc77349f19e26496478e4247848e3ada4cfc777290523ee8768f0b0a5658bc78895db1d951afe7138ebe848f091c2578eb0848f12d409e859d0b3e091c75f848926724ef447d8e0f0d7d23ee09e8e5c8d7f37746ff82cd2b92222c41b8dfd09723bca123c4b51d5237dc23d8ead027a56cc35f8e5d245a23dc4499229062a21ac47688351c1e021404585f3007a12fc23085b312060044053989d1c8205d412385191d8d1afe3cc847b0c5216742cf88fb1cca019425f8bf117ee12e43ad881d0f0639b44c786bf127609842d248fb8f32033c2ce88fb13e201944cf86bf0b2a57da4f8c47b1d59267e52288f7112648a419288ef121e19742cf8065097e1afc48184e7036a02dc3738687265262ec2c98cac932f222c41b95fe8fc3170c32b46678b3a166cb0445bb9cd6589471c44f78076520a264c59d0b363b1c51c870f0e1a27e213cc12d0675092e01d8e2a847f3afc6ee82cd290507862708cf4827b04f416282e10a760b4c007823f1d7e1794023843704f237746fb8ddf13e2091c76385192a1657b447688f711e623bc44a891310d621244ab88371d9a567c04886390c6e1ae4082875d036a06e40db87770ef62134994883302ee148c0f08ebb275e5f843ce904e848f14ac29887911d764ca40a785152bcd08fe1c78ea909660e3425a823e827b0e3c1258247027a0e3411fc23f0a5e148c5128ef68497091c09e824b1d7e202c40087f90b3e12d41c78ef31da637fc3f18ef70f9212bc37d8eed1dce1b9468d8a411b99091e1258ebf0a7604f4123838f0ff220043f184c90a22148c27b8a431d7e179429d80470ff220041c787e30992144422788f312ae23dc43588ed028a033c2238177095e16ec76e8f130e1a51141b583831d9d16ee478895d0b763c1476d8f0b0cba1f24b3845bb91ee21ac0bb88f312ae23b4489870d1c12413c3338a3a89ef17940238e131e3a3c6476f89a5029e23dc478886b12ba05dc2578f111e121b94936865d08161a22264c38f088e0e342ce859b0b32080c07d92c50706170c4ff8507144614648d14247827a13241c6838f047f20043fc823f048e166c78044c984963afc21b813d1bba144429885230992379c71b8e351c62269438688ed0a7a3874b1b976689931324b1b824b1d7e04f421b85310a4614442dd88ed0fc227c429d804709ee053cbda8e8c8fc337747098e0d1c2237cc386853c8b77269497b8e108993092c29d8ebf027a14442988523099113de2918eba8993011c51689f1134a23b447b886b10b2132410581770022053cc6b83291e25132648988f90bca011c6ee8de11dba3b5c76f8edb2b8602bc32e870d029e588492c904f09f213dc32a817510261efc12a820504f2131c73a413d849614ec75f838d0cfa12b499b84b31452388409e84370bca1f8428885310a4628b44f889a511da23dc47c891310d6291c6f08ed71dbe3b6c057870d029e588492c904f09f258b432a883310261e7412a820529fa06dc3ad85bb04f2267c4cb8943092e39d42648234948f082c0bb8a43829e3aea516cdfb1c263834b02921114591f861c6824b0a764cdc259813d086e3884514823f048e089c300859b095a3afc2cc87e10d5a538415088ed11ee0e0c98b801910d627fc749966f148627c46fd8e131bf2082c4754a4390665ed413e8e8e827b08fc12382270b3e12b475f824f1c423b4c6ff8ee7041604f4776812d16fe2e2c520c2cb097e3b22125c4810495201e9a483b0849708fc1c6879907060e3c2fd827f0ff210cc12581b5100d28967698e471c4a3bcca1c8eee900f39047548ec72bb63a7a125c80b1002092c3fc880726520f5c29183b10e4e186c5124a3f8d2a1c0251ec14d0416288a51dced3265e3b7a51ccea9265e3b1a51bc5950ad128be16d960c945b17947024a2b80520c42514ca29008e00f46f44a299c8e00e46ff431b86363c6a513c325245128969a481d90e0105ce02381729447011cb0e4a21808255fa50fc79903ae0f5a50ec12d29a5286e2948a17870a1c9a50ac5f12c85284e0c0803294171c343878a0b1cd528462ce859b1d9e586c7894a0f864a0a3c447888d12ae2574506c73b0b6e48aa505d62f1cbd27e64fc8e9e941315842b183d6940f0b2472e4a058c8a1772501c4e11b4d2806022985493ff16742cd81470a122cb24fec6a128fd27ee49c921713b927e6b0d8eba93ef065c4fa49f180c6019473a49ef8e4e17724f6d61718260ff460a49eb8fd226ba4f4c7652e61076634a869f0bb9072e00c8021018e02940ec81ca8e93012ca65473f8e921cfc2ee48ad90521a8c456870093cf1074417988693cb1c3c2f487c90cbe1cec4bb922f028a0bea27cc14f0a2a13e24f1c5f300923baa4f0d0770966) (q (ReplayFast.packedGroup 6 0x44c1284a07a67619bc25d487f860e07eca3292388fa301e403a825086d31464022950b11e6255c4768145029a1c3c5038a152b420da2102c2cd2891019e2f780430e1e10e40a6851924b6576c47588ed11e609549978205028a255cb42836b0e7606543cf88130fa248344b297b500ce21fa512c70d09f1287601e8a1c942301bc04b806d092d282e1f58250940f17cc80e49ff8a3251224fcc04f2be923ae28c88eb2422542a4f8c11f26c9279e063825093c71e7c20192a2937309b49c749a3a15245d41668f7e933f0d44bf749178bda0a3a000c00113cd192e000864a92070004a65474980021d2245bc001122d072e00081ca908b0004a4f483d80025d6a407c0013265160e000858290170004c9b4801800264fa3fcc0013275038e00080e28e730004b7e47238002575a389c00118a11bd6000983e8d230004c4240bd800202f2333c001310d184e00098808c0700047d245bb800259b22cfc0012885167600092808b370004391454b800254a229dc001108914ae000952e8a4b0004a4744c980024ed21aac00106a9125e0009264892b00044d1449180024c821c9c00125150e2e00086908713000494c42e3800248f216ec001101d09460008250849f204cbae424782de492a0a5c4d92989034600082810faa1f6c34b93210bb901a60a5820502ed003e2d984968003000400782470711003e000883d088e034400780691c2a589470c8e372606091c3bb8ebf0a7614946ee985d1c2d01a612384af0a22000475b883d086e034475f8e410a76179411284b900d25dbc0ab824f1cce16ec7368e5f0e2611f42ce8e64849f166c0008e41044a12e42cc883d1d7e20043fc8e0f059214943f14069800239040ea80d0801f38841238ebf001e20f44cf8525009201a4068844705ba1322034c0011c81003e000883d01a2003c2f285eb0bde3afc0348e3913e23942034c0d100d20b8c99b968680d312e4736400f895e000475b883d01a2093c720853b1cce112447688f3106a23e44ab800f1cea149425f8e6f00d21ce416ec7772605003e41e8eb7000214ec22488ed106a12bc73380d12d16003a127c0d108fe12bc02580011d6e20f4405838b087e23ec1cb824f1cca399c71c85bb089212fc476814511f2625cae28e5f1cae055c060896a849f034447d82dd1016093c96492388717034423f800109220e2c72483931cc912460008e3b1caa0e4e1c98490871712bc00080d10c26125496b82e3266e4b2418a838b0a5612447298e511c7a39144f286668a57000429583931c9d0e2e06892d7062a0b8c96484af0002152c1c583931c86392c71e8b1b1c89152e06882e325924cdc000883d086e12447288e3d1ca659dc72244959d6e20f4733844924ea5a2a248c22501a220043fc859b05c64cdcae340698b6e16d424b800b08c10006068848713c620f40238ebf29c223c44ae8001091658dc25684af09220b2424a851900d1125641e85e51d6e152c2cf84951e3a0e3c736459f9c2e0e3c71b454b9bda0e3c72b4491800212bc256848b1d6e20f40238ebf29c223c44ae85e50a4a124478e8e371bda1256372926689233afc2488069800212bc2569637107a011c75f94e111e225744f180d100d2152c0ee84948a9700042568eb7107a011c75f94e111de20dc2f28ddd0c6a26e4372870f1421125641e85e50eee18cc99485231c623a549338f1280d30004245883d008e3afca7088f312ae23dc43588ed122617940688081029e1c3492c904f2fc243b427c8255261a065c37a40019d623afc4f180d1092a000473a82c9001f11f4732400180d212542a58eb7107a011c75f94e111de243c47b886b11da20d46ee89e3058a111c068968b097e003c248846109ce01c400084bb024606d49d2454b9d6e20f40238ebf29c223bc41b88ed106a37744f186e50c6639b40d38e750a4a124425f8f1d08c226e400585b71205125603480d1009e202c3fc8eb70df620f40238ebf29c223c44ae88ef106e17946ee89e3058a10dc2cf8ec30dca49b432e86890c6a0c5415085bf0c0622dc7638ead0a9612fc59a4069907a011c75f94e111ee21644f182c501a23ac403493370da2388418a80af31ae3a92034c9f91d7e278c5038ddb1d6e20f40238ebf29c223cc4ab88ed11f220d42f28ddd1cea149424884bf1cde1184505800b001a01a4033873b092a2a2451149f99d6e20f40238ebf29c223dc43588ed11f220d46ee89e3059239d424884bf08c2002c006806900ce000424a8a2304aa079406880811bbe538a4f1c83d008e278c12394e11d7d278e12389e311de20dc4fc8ead1d6e3afc7008e5d11da23e476180d1009e3adc2568eb1097e0b7cae298d51d1927e623e80d093e30b8c99b49e39c1e20f23afc043265d13c6278875f0a91267e7e4883c91f701c416e940a907b3aa424180d08d7f566cb28459d8cba12fc068880b0ff2167c2438ebf0df637743728b351106270441e800b092d0c6e0cb8279a89e26b2123c48701a108fe38689e2827b312c62e83fd1889034609e8e5d1bee09e412386bf047e598c2f98437007609dc23d8ead00ca0c6c28885310a46552c71988ed11ee0c9c4358e410b3a27c478980d12d6d167629184ad1d623aec05796b686374ca40da831b11f6393218dc12d24ad091e1238e20847f00ec3bb8799047d09e66fb803b04f2) (ReplayFast.packedGroup 6 0x34244ef8d048d531b347dd41358d5204d270ac2152135384e96c8f709c233f5484d83192219383681b9035120a407a705c6a115772aec37f4e0787060ec2702c0490c220b245454df78bce00ec6fb41a3834a068c1eb4a77859629da701d07f1ea5379eb3f8de69bff16fc2e587529bef0b349884ca98b02129255dc64f1575244648892e2957711ec55d4905897e139c48295c495772aec8ad848115760c546ca8df71692429c8b586db0246454c91688ef121e139c25f84af22c52aee23d8dff09020c546fb8e850c92190465483151bee2aec6ca8b4921421b6c0918e03090e3d3255dcabb1bff365418a8df71692480255dc4811575285650a93a695770c546fb8e850c92190455d8ca993aa2aacb1a933b0226161c27f94130ad12aee09186db064a37fc2438ca9227644f455d913899533dd47b98ca91ee133e60768cf89c07426c84e8abb213d37fe6fb83151b2a2d2464f4cf981ca068c45883d68173199405c84bf2bf65a2a654c4bf122248b264fd0a1227e0c948b54c9599f2327c64a840119512aee25f8aba9bf719dc16e4df9897e570c48284e69bef121c09f4df3818e00ca6f8c3ed15cd37b670f8ec1064e396a6f4c3832e6d379e186830b0b8200641504de1a2863dbc16590da9bbf480cc22930498af42648a18f6f059a315a6eed09922860b347b74ddb86da0ec26ccc0c706220c3c0fb86cd12d53656a0b84b92839327e1fc8407193d306e4f68c1a99f3101420583ff1b3132b641487e298bb3a2c18f8ec098af42648a18f6f2276179c01d93109503426486d8f6f2dba44e2500c611140129fe84c8a81227110fe84c90db2272179c3088a7e86f310fc1bc43179d160c5c72d4c518c26166c1ca4c45a1420c5c887402faa4200bc191831d210d30fe84c944722712fde18a959717ed30c6349869d0f0a2cb260ad7db21323f4c1939144829320a40a44c13905202fc3814bf79d16548c70f4bf18bca17848a94b61808e40325afc5ed25412d76850944722992d6e0ca95ab2a7d2d66124868d06b92d5e18898830c36622a5aad4ff24892d4e57883b096a319ec2ee44fd89fa1c9a3dbc7b70f66190a5a7c5f516852d362cf92b09697025ca144b498bf64b125a3c81b0f0517ce2f785f327ba43325a2c5030bb90836b44820c9623509c0194389883e0b741c48b1096831ff45a04b43901e1aba5a0c67b15e12cfe3dc96e0967b203c3dd4b3b897612842cc46fd90521bf2503c5d10b92120c50341cbaa3219bcba781ca8bab1a9c34b8af08b8f17542e386ae836700840d94b398cce4c4a59bc49f2469174e3f985d2966b1224229856896671f4415d4b2f965e0b9a598c75d2f5d2a3654682e6965f56ec2444603ab7208ecba785c90c050a4e2f38292965b2bc416e4abd80422af2595c34f07612ca6366833f005a108c41686a905b92c9e24882c0964b079c0c09850964709d41eb83ab04a12c86032860f27652c760b28032962719ac588c7b30bb92af600b8abc961f315c3b785dc961b2e345f1971d17fd2c2e23586269613148c393450389fa140c2b44b0781ee0172582c26116dd2c0e153848896031ed4bd94aff8ba2281a57ec5792c692be628a8519201122be0b288ae95ef5fe42b44af5aa4a58d2579d92109752bc63b8876d0bb92bbe2a9933895db64141ac4aeb8cde17720d9c02903652ba61218249084e61949664ae78f161e5c16e4ae5b20e17049624ae3803a1e145604ae1847a09340a14adf818a048256ecca507fe365256dc269044d2b6601c968095af4e0c0bb4ad5ad262542569c55509112b46a0196a6959f0304566c43506152b2e21c843b23492b2600e8829122a1f8a494c243047624a41134ac78c02595a562c01d105222d437e4ac3901e1772560c747157f209c3f14abd804625aa55dc5eb1222260a559c223043a0942558c01d02262ac44da4aaf955e101c2028cb295631b349f294c70a4a62ba557cdb70816328a422c2db2691125e060849729b910fe3669397009625ac211801d315e21140fb81a502b610fc1f987f30e052aae0608679261226fc2524aa7ad3210142038c72954b0fcc9844aa387b259ba550c8c503b1125e0608497043e01e429d4a9f836609421bfc37f0bb92a7607684b70f9e2a56453848895271f6c3094a75803a29d2548c2d928212a3e9918a8d94f21222545c5e52c212a062f38a7f8c6e497c4a94a6d8bea0074320882f0dee29b253ec273028129ee1d395ba94f30ed4add4a7780c618446f84379809601c4b4480c10b920de41854a758fa60fd2539c491058529b629285dc86f3007401982c303ee0de421a415782ae00ca31fd7a90bf65ce22a3c69f0d2a18fc00f4545926e24cc48f89270a8a151c3f58a6c94e31e7497089371266247c493854714db08b42ba4a6b935a3e74c124a6980da5c9a533c7b51485297620f8373017a00ca52dd84322d529663b4855694af42847ed8323227d295611e824d0281294e42f80cd006529463fa88050e01293e01f92f110ae5a42526c15b0365292e2f8962291fb257447e4a498826236442a4a4781ca00ca3c9c75d0f2528fe3638a3e948b00fcb0580dc948719d425248a58cbe229209ac41f026a0b72520c1412b06059442f4a3b87060cf20fdc1fb147307dc01941a9835205923c9c2a50f2528b670396d094535864c254a1584de))) (q (ReplayFast.packedGroup 6 0xde4086834d07720ed41d994f704d62d2c09a86410c9233445308cc3199e03c41e1813f0ffa194404d88b2869b04d4329834c9163359c1fe8d3e8c7f2cf4616434d8c9e0d321f1c40307c504d609a976d0dfd04d609a827304d61bfc350810d06f20284a7b452d985a30d4b8e8c10826b1bfc350813507720284086837919a204341bc8ccf0ba60ecc66183c386f20434b8e8c6101e21654b5a8cc70b16330209ac0a106f2043460e8cbf032a020409a434da9460f5a09ac6ff06f20434130953710de24dc97086a119a104361e1834d021a0b1409a861b0d1a0a8c16a826f298e2852262c26f30c2504a09ac10d076e04d2175d099098a436a09ac3c3021a0b1409a8b492ea504d62969373021a0f1c1a6851d2f3604341379753017a531c5a582eb078618a409a837901da22c438088110abe599431f48b1803a00cc3d3817d06ee0e54378c71902c918fe6958d211a9a1e4c6a3452d87861904086834d2722044409f851d2f3609bc05e86f90dee17d40768695003a1774019817d18a10f0e1a6810d272614b416291fd069a2d5a09ac2c50c7e04341e181348c7f193c296c34d058a2a6c9de434d813e04366a0852d0d9a1bc409f979b069a043416288b10502617c07891fd002e008c31f97450f4e0dc454c85592a76063cc974a99915215a2458c6c90d8e20141d88e070dde0a149de87cf8c921772378c10d076604341bc87cf2f4a1bc445847cf8a5a1b341628fbb100a043437783b1050a5d143d3452d821a0ecc086834d0f9e382c162863f027e039407683790de22a64078852d056e00cc23d85010a6214ccac645018ad21664280953a956f148c29981a88a5b2adc086834d0f9e382c162863f027e03b41bc86f11532190432480f1298e502c01182c523fa19443808a511c6a38bc2b49589095e19ec2ee85310a5938d62ac953b031e6494ac64ab79c165db254cc641027e03b4072979b0dde11ecbf681d9006629441b783b08de32a6455b971d0de136666cc90989c17121c3e74a9b8dfe4cdc09f47cf8f9e2a6c5abd32309112a6e16287cf0dfe04fc99b93bd021a0e9ca6385d323fa4f949cb83f32cdd1f3e3e7837928ba0074381936f01020434210809701362a6c3128b57027204dc07888b101ca094401981612a7629d6bf88a749b3338cc89c4b578c4a043404d80970b960d34bd289c9003a0b1437f86d126de294cac685332fb22c940c74a75acca30b453a8d4e8d7f450c7e99099221602b435f4a758cc2351a4e4d583139216542c7933330ed26ae99f8a748f9f007438189ab058a50449f286ff021a174c04d991f1b321f3cb378029003a025c210811301c60d349b79739136a1b4423e852d14a714c4c9398768a5b0dc4ac687270a5a063a2e6c5cd185926ae37f809b012e4dbc0869739116604e409b80e51c4922cebd295830dde376c1d885dd13560dbc3368a5283e707d40f9434d87720436a518b570c9e20b438182c5026a4dcc1e486cb06f21ac4b328c2d1a4234ac6a18261054a043405f834d1a9e22cc9704d958f5e59ba6a0c6a102912d5e16283d6826b20b4140976b27ca1b34c27991f2752484c09a8b569a6f100c69b4d2fa3fa122262bcc870812359a62ac3fb1a8130ae3d78cac967b30d41fe8c2a962332042048d5c957705fc0c480328b9b30d42048c1083e709142e681f316792ac67a795b51f11061e0c3817d00652a960868a88953b17ac697868a8d7f010435f4a9b88fa189a540c2a3057a124616a849094ff10ec54d4a759a9a30b46a797411a890de618a8d950c7e0de247dc5e314ed151e6c983ff1945139e20c810d14310de655d86a106f111fe578971486f32aec2a38379298e1be42fa84e729461904558951f14ea2a9455d84e70a8e17d41bc86f90c822ac4a8f8d950db6048c885913f14fe3dbc84c847723fa2a0416390da86f3151c1bc93e511f6139c55d804b2946007404b864108fe12c452e80f101ca07645888c9494bb442c89f90db227602e489e45478a8e139c55d8d95062a174ca638a5d0cde547c74080c126e62a741f94a5d8a8e531c2e984e72946365436d812327ca44141fa8a5d154b03c464a4a5da1323dbc62b85e7007647f453b90da8a8f151c1bcc4e702722aec18a951f06f24dca2a3c547012e139c2e981390096528c078801d192a0fd41f8824114b9151e88293e509ce2aec6ca86db0246442c89f854723fa29fe258913b120a44f22a3d0990bce139c89f8abb0db6436c0a986110c6e253441a8547227612c4b45913c8a8f1b6c23c8a7e89cf04fc70584e7157600bc33794a3003a0c54ac185470bea1be437b86410bba31542928c948a8f560cbd2975309ce2aec017866f2946365418a85d326de315464a83f30a8e52fc381882d06da0f5a2a3d4a3003a2aec6ca83750a8e243e6ed83d68f9f0fcc18387ce89cf121cba98abb2b062fdca518d950db6048c2e9847d0906450c89d913f213200bc18a9139245a381447790db121e52fc2738ae7097e0f5c89e83a71549315662a974f27ed38c612080cd034938be1b684349c570db41f74e29a1ee3ccc840831d1f71389e2fe87529c4b10840d2803304a2057c1d84e23872a4e3c1c04e21902e4f1a70ed01521ba19548754a9f923e50c2264c4c9153d386630987528edf1dbc3134b0b8ede2c2a70bc5850a464c4a682cc2319ea) (q (ReplayFast.packedGroup 6 0x1fa43938503095a1cd2280d50910e510fe1eb8501087e0ccc3378315003a034400f848308fa121c7278e5f0d5a1afa6a0c36d07e61ff46ed46bfaf4a1bbc22186ab13622bc46ed86271b462a6c36785890c66327426f8daa887f14041eb80d1003e120c23e84872b0610fcb8b80bf320a397221fd7a52b060f5c091843f070a5cdc1d887fd100a28dc1f999050d7d10feac183d72d4e3974b2b85fd072a0db46a08e4f1cbe10fca7b4d41992a054c4e4d0991c1e44e2280c9c90d5a272419994bf07ae0074068801f08fa026c22186ab0a023502730c5132145397e84c95b5227114062998501031d3506210958d0a6234164188e1894a7032c01949c987ae0eb421089c901a202fc3fc49c989060f5c1d583a7075a01c400e80d10246007cc7f97832822647c35785c30bfa5634026847d2b06272435f8a53060e2c940194a53acde14ccbec46bf805e0fbc35f94f71c9e10fe21f931c9383112470788ed213a41dcc2c909e8f4b4274b45909e81a3034436886010d36351a23fd14d226245b44759038887f18cc6d140d181a20f5c23e8483090e32a400e801f010211fc18a86ab0d361ab47278af114a627041c397370762090411c82270a621d4c6a088c52a4a10fc54d8da31cae18ccada8c9d1f5e6024806443f9b32054c89f87a5087e138c682447f81a211f4241801f08fe397601784ad0d53304cada9149229643748a680b9221911fe1eb8ca9003a19bcb3786a90bfa11fc3574e57a1ba0b2484d4e55872a394e28589729c9f4544ada90a481a30f5c30280d10d561ab47278a910b965634728c5310ea5393e00f80d10d5a20c41eb86050842007415c89b1066652fc62840d187ae1814210801f1c9e2a442e5978301a25632727c605003e393c1eb82b9074e007434b86a730221772727c3d7075a1084418880f0d5e17f4ac64e4daaf601c4abc811306b535063b685cb282257ac6a083b09b9318cc5fe84e31b9130fe8ac90e722d2444c05c91609653006c99549c1803a2bc4ac6839506da0dc4af585dd0daa189a487d1fd0c4a0a9a35ec153187d1aa665486d107ae10840e5966f06da0e540268a53014a2014a8446658e1e425a1d4d1492296443489c912f22aa10e433286bc803f5f4c256801e80d70c648a4915121ba3f5430782c93061007e354848726de174cbe982230d2a1a7c0718ca9003e5464b3786cd16524914a2e8249121d007e24183a9003a121cbe9869f003e1c1c11186a90da201aa1d4c6a92fa6088c368869f090e00741d483d7105e2664383806b88fa304c0358319863256d2035c27722a245248a590dd221a45342f384390c1e12fc03586651381294e02680a5070a5b4a1d4c6a92fa61a7c00e8a530f4e1bbc0d88569075222a2529c4870ba610849b782dd0d525f4c23e862714a607649ce86ef0ad2148c1d487269c9708e41134497ab72125a508c0211421091e12a824681a31a9c06844f7859a13da4dac01d1369267600e899c8c070d3c30148eb808e23aa034c03f00d1084e40f82128c77043c31d49afaada26ba724c5192f951e8600e87a0826b1ecc09a4e4786565f02572c25b25c12b1e1958ae490ff0cb45634117822e21fa0ecc01d03b102563d880949c8b027404c801d00651a7634e86931c8700742ee449185461242311c62305b9390601e94d29c7b206caa44e3b883251c205ac27b0169213620c884c9c7307dcc264e3781c64bb22ebc6b70bad38d640d93d686430c84afc4e2f8bca534250cc4191431384619393da9c17100ca7d45bb8cd216ea45ac01d116920b629395a28e9313648fe46a981c611f424386a90e06517430297d304461b4441683d714a65632397d165261e571488b43199c22383c73e83190e5d088e35297d2843b088c10e87489c0b431c2b446bd8bc60f6c35e4d47803a0f5c5788ce89a8309044624ce987ae32a400e804f266a068c70347a5974e2dfc5ce87a516c932a600c935698e7315c6a64b119622351a634c0c12baa319e019837f83ee0dfa61ac65f15392cee5798727167617722a1c0470a8530c6ace83052ed1304e84e909f20ee428405c908686f300741bc4b5792e21b1c3d39489067a0cd411b88c52ba92d4665484ba967b12ec2c384a48de31c6c378417b803a05ec56d47358066217c39a437f803a0dfc1fa4b0f82be094209ac37507e1038e09a80e2954357c4a4c926a826b121c09a4a9b953633a420483fb19e52a6e6398c6718d12a661b983ee951f45d485490eb1c0a455250ac25928bd1d2e3a587a686ff0c141bf83f291670fb41ca44c5ab96231499d43c3ab760b9a1bcc7a716a10d3606383128293205c9c585a681c75f9c0714135a85a038a086cb0f05b9038e09a80e302920b6416d83bf2722044c0864149826a038c0a4861b0989052609a80e3013e13143128b5681c7528c071944b026a038c1408c1302920d32071c1350502038c16c941d027e531c1bc93e5056a2a84c574379826a0b6c16c8a8e821b56ec5ab40e3826a22cc15182d5050204341bc8cc307ae333ca7b826b16960f0c08996a90136038a1e1c10d06f2334409a940b0ba60f0a459c82d07720f34c16976a826b350409a83c7116604d40868379076e0f2c65f8cd1021a0de46678cc3026a099cb6d8563198d22ce2b381359a8204d20a4c421017e20a43208c3102910d3632783d6826b) (ReplayFast.packedGroup 6 0xee40358315003e4c942eb866f10fe1cfc23e85610aba120c39a92f31cbe26c40a98e55265a482caf594eb081a33bc261831882a71c1c03583151c9e1cd4654806707921ddc00f8153265a482caf594eb0519054e5478e1d02a642a4997909a8baf019c1dc9325165201ac00f81cb009e64441c7939f00e601b42418383071a00741e487771b5615842ae878b0f2e1a6c4d887071c3a175c3ff86d90e4e135c24d85088baf136c256828d12e6199c2c4ce8b1d5602e4757428d81861394135d66517c5072e199806a82a718441648a01290601047d3406b890e01aa0a0c5c30d5d01ae0338141077209ac0358a55017e054cc8287af15cd054e0338141077209ac146806b80ce05043a383b904d61ef43688777003e01acacb81cb29d6120c0a9840d0a97295c39a4153a5e633bc0a98c131f5e42a4b158ced11e640344ab83850cca1cda035c06702821d1c1dc826b0f7a1b4424180670eee11f49798c3b00d63ebc843909b0ac2010cb158ced11ee403442c932d005e080caca426b904e1f641c941418a96007cbc186d100ce19f41dc83c9264a2d1433796570bbe17fc2c489c9028238dc13585c7954e53da0a0d8fb13aa5d3c077814104d62a9c6618cc50bae33322c4c06707724c94368858919de11f40a98c131f5e010c18cc4ad0f490a3609186d10906034e06983191faa426c8868e5705190c660cf83191f5e421c021962b11ee216401795d28a972ca4654801f2f06171c368806707724c945a2866f2a3259bcb2b873f29d6177c2e185ff08fa15842ae97c526260a24026932d084e08842a5428992e62d7435e8589095a33bc60987a5214a0a242614cef9cae45423d2c44d11da20d460987a520ed304e73195b496bb10345ae4b45803e5e0c03383b9264a1b443bb847d090601ac2568c1281a3067c18c844d1f5e421c80688f7015a082cb344067890e034467786d100ce4b943fb87f507060e34300804f04fe4dfc1d982732f4a0504520869b10be55e423e8627168936ae21f913e9b2b082c7174c5398a6450a6c4ccc719a230746678cbf2f8631825facbf518c133be068806704e64dfc67792e50fe60074ac18141021e57ac1f983730136217a677c0d10766019c9bf957904e6050408795190906365261dd0a9222e3f8c9c4915497eb33441f18cc081a73f7c85294411c9d019e06986d1322201b40398383071a0e3c33e801f17ea120c0338dab087d2fd661d80d101a61b441c1804f31aa64440368073266a1ab41c6838f076619f400f8081090e120c033843f17ea42546044bf598a618cc5fa4c539fbe40f41058cee97eb425440e843f095a30fc3168bf52cbe371c6e68d8911a6314a5face0d17ea2fec1d48519261d30ee06880d30da20e0cc88806d00e60e341c783b30b2a114c02798d5266a0a1c33e801f00ce10fc2438559187636ae84a840c9b1b13945bf4c3b8982107484a8c3a9a0f306465c8661196930ee229843f003e30ec6044cefa2a244cc8ba88eb207932ae65584e1172130ee40e939f165232a404084ad0b0e30fc10086331206094c44fc5a5126e21bc44f82cf18762af66c69536912f31bc68d83e319dd1c566388d1d1b4a33c2206d6e5081a341a35fc7f7135e57aa206c4e52dc9034e24384830d7e034c35580d1195236ac594801d003e11f4206804d07220e14052806d0e2a2af4af59947112d394636784da957b1fa41ae4715809a1c5455e95eb2416225e299818e8e2b20143fb87ff0e4e4e14c1b440d862a1cd472786ad0d560ecc00e8425081a172c38a8c092a4a57ac462823704866244219440d9ca22a3c72f839525e60e041ec88971faa426c81996510416223c46c840c912f56d42268faf201a23dc10588db08191c5633789b10e2a0c5444b8a8f898627067ea803f2065130eada84c28e2b26c435687450e2e1c6438a85690aae090411c8227095a5b0244bc3150e6a397c355839525e60dd4bb495eb12e60cfc54784ad1382426c8a4889721b92a3e9798e4f0c66395c54795b5089a3ebc80690a311ee082c43592588e6b4284ada914c8d7f034c35686ab01a20ecc59486052af24c94a3385cb070239441ca40d381a232a46d583b316520074a8c966f1cce034c353882b0d7e13b4c9683750fd1034e654966f2a32007cc7f97832cae4c942ef85ff29d6007c04080d31c9e39a443987349cd354742c48cce81a7007c52b8c09103a11f40694e67809a0e14732c96b0fee1ffcb3a40d383d226e406941e99fbe4294191914281a707a414496e51392034c7328fae8513395c14484c380863eba0f4c4c31392399484d9077213a18440f44e658646383c7ea44c382a618cc72b844d11da20d47318faf20ee4274806964b2d16082c26194f91721398e1918e7c9cbb20aca544dab890603446d5802f076610744158433047663f42568e5c9b5703441d98333003e5e0c992802f1b561abc33684831cbb11f43544dab81a20ecc199801f2f064c942ff8d9588fa3972439cd530c66619a39ac58930d51afe4158ca9072636544158b29083a1814abc94bf0726519c38987d50729019e7e98ea1227640c48a3912d00ce44e221fcfdb2072082c23f40d1887e1b4402798d5070603441eb958307de09fcbd28097071a0e3c300801f0d361ab457888311c0e1afc54885cb09221eec2bd81a90afe1cd235fd3ed0ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5cb69955508421bbc5088219265a26c422c833515e20c1413a8a7d04a108660258219043e240a548cca9043a541207ec01f01fa09d411e821c94eb20d4947853f0ad103f600f804b014a01b403783d70842094407e8a750ad12a3e07d801e94eb01c403997372a7615f4c2540fd803e012c052806d00de0f5c210825100e22ca4654801d14ea03f45478e47053e381c19883831a8e20145a0923f09420802547c01f009602941eb806f14ea01b4210825114fa0db4298839494fb32a45948587040129d600f84210439295672696ac94a7184486f4675a13255c489c46718ce219d4527c38b31c5290665784e5171928f6958882b0faa167a51dc50912e5288668784e517410df61be83b0940f15e428449c19382011c0218fa6834f069c2f395fc8a1f1e4414689730a1e4c4cbd68ae693bf4534850916d2dd240e24b5cb7909be2dc2496c4d709aa549411d82493001209e4138bb4916713945f740678092019a3d2c42116591af6b2e928e8c0b6504a92455ba1a61af219bc3eb2bde0e02069c5c90b822bfa068c8593231026e33b88b30621019e02080451f51007e04d8067003e03441c7838d0c0a034c288848312e60cdc2ae855b08862b0457940d381361e64068838d071e007c0338a3b062a034a39ecfdf207a45d4899915104161f2472440d38eee120c069460581361e64068838d071e019c00f8a3b062a1ddc59485610aba120c06989730a1215e425d40d38306314c3d28bf10e790346033833d003d013e8b9903f214e2804874401f8906121c04d83c90772019c00f80810c0a013c4fc838d07060a849b88dab0b8615842ae892d012e560cbd296a70976577406989731bbe0fbc06840d3803a032c0699308925b170c04d83c900ce007c6548b29014a4c4c0368973051a53aca628ddf113f59946a24605982a1814439875f0dca34cc6a58c33327224b40ca943a90e7296c39a482789ca355a18cc7f3136d026e241809a81a3355c69d920681370074033809b14760ce419e804f071e0e34068841d063236ac2438c5308fa019c19e829f0672007400f8ca9322201b450388270ad22cf429184db100a1ffc39386ce904f12ec2ac88272a4a136cc6095cb100a1ffcbc589b91675209e604840d0cce18cc4b980c28e7b209c4bf873d2afa1f2489a482791ea11247ea90330fc3082c52747a59fc6410489b8a3d22a90c66ac197a504e63a243d240d180ce026c51d83d7063203423d2c667148119968a390310a3244e218cc01d2f4a560c04b8067067a013c19c83190ad212ec55b8a52863311f43b98de90aae52fcc58866681a3019c04d833d053e0ce45038d46813700740338319083a0ecc04d804f071a0e0c15085c101a24bacac197a504e629f4b538a411d12043c261cb3d15e5034618c83b30136013c1c1937101a20a842e0848713f20e346298dab050e11f4033801f010232a4052830f00da377ca8e86650976126c26d87f72ee64e14219881d0b32094c2ac84c30e7f2e542728ccc898718cc44f40d1a6fe32a459484270e7d026e23e8487003a019c00f8c150c0a397c39a84bb0fc2199404b809b26fe5e941398a7d2af22754219810f10be1e943fa8b25098603423f0c7350c0a42ec25e95252af21e94ada84c3213a503c83b47a5a2a6426c7ea914919de2fca39fce6528990c66033801f0632121c23e87a513f20e341c18dab18a60f5c02782a10b7e2a446f485c107060e34040873f2b065e94b538d4107620c34ac78ddf14e91cfe02782a10b82007c6548ce9014a0c3c402806d1bbe136c332431987ae019c00f848708fa54943d2804f13f20e341c18dab0632314c09187e10e7e481c3728fe122a6365481f47e19bbe12ec98498c92c691e9660a86050e6a1cfc372875fa14e56d48a9473facca352a374d1691fbe56dc8b046e189ca2eb235ecd4b1ac630cc4ef8d5a8ccf2bf425d466590e63022302d53d1c9d0c665948ca9014a25ac40296d28397172c3f04153848648e2035d01521ba1454872406780ce1e4403540d39c7200ca035c15300ce0f240358777003e034c13f838d07060cb42b0855d090611f40c18a552b06110c6d583ef039625cc2ad8ae7017e368cc90966509be5fd4ae041cbab061ab4c9184df03961ffc2cc84ad0b0a6484b3297f51b4d072ec588318830744e48a390312d4644b2069c48702a6026c04b806707920ee40358315003e15842ae848308fa1e2c3cb8a552b061cd440780d30506110c72f81cb070a5f6435686052af20c4c46283f313621ffc0c1460585fa54946d184df06335994ae041cb80d60c5472f82830e6a393c979806707920ee43bb801f151e39540e5870706321aac35689b10062060c67787ff0fd226dc3d24319854655e459382fd2a4a1e6c3568da30dd21b8426f8dc32e46361a069c1231c9a034a144c28302c65674181803282a7121c0a941cb83963ebc854875f2135072eada8fd5144245520a9c06b0d5a2ca4654801d00d6019c00f81530b7e17242e581cb10fe11f418c81830ffe1fa436783130ac21574241879126264bcc14483852d624cb218ccb2907721814abc82fd07021e441ca41cb803e054c2df80670b962ca400e83c908fa0c640c181cb0d9e0e3c1c683830ac2157424193131b5617fe4b9828c8baf326465983fd19450c6603593350665054e654801d00ce) (q (ReplayFast.packedGroup 6 0xf8c5cd4c1ba67e2e72609c75d2c8d11c608e847092132424b254c0f973a2dfc2048ba897e756646fd8e8097e349842264bef849238c2526c4e11989032625d80c916a20fd2505ca4d141507ae22681eb15152e7eb328cf6970f27b4b23821e96bb099412d8b62837749840dd4b458bd65a549714a399472313c2008c42968300cc120807f848601fa483c5ed120e0a52280c6cd0a012cee07c805c965b1b344d74b29893616624f6c9ed1836313c1fd8c48843f327410f4b2780ae4d9a3e8c0230fa12c963d38700961f4284af4914c95ff5bbc7a64afd985e30ca56ec4db023a502a523c0ed148d2b1e2cf85dc9523362c1a28d86951f65746354a7d974a2d945cf826132b929a66148b65181e308cb9f80d524312956a248f4c9487186caf14a39880e0fe46244a1385ba22dc3ba47d1804208043e84a11a2a644e41948fd494071a5c2ee4a0182b60e024fcc45701da0172171c2e32edd1d263a49338831b063450949e38c223a624edc7d1281525d635c82a50dda25d41d2498d82265d3a481c533317d1b3e36784d491fb2e4c2728cb69167341c5c8825d183122862728ba6860f0fc41f983071471087e10f8d9708063702405c1b12a7609442be850c8ebf12ec2bf8a42828317440a045d78ebe175c6db84031b25130e6c28cfd054a35c2138c2710985019eada80672b2637bc7a598d7015e472c16490fa8ebf175c20483fb1b3d1cbe80897dc8bbf368c2728b868ab7280c5f142cf859e137c2728bf887270e4c0614547809a088410d89028a5720d4b25450fb0960e521d4c3a92b6a46648cd90f10172447a1d4d0ad211241e405c90ae8727137c459429b83e6089a111cd45081231fa10fcc9d194d060e31982ac80cf019c14a41698fb61f543d2413989c2350a07ec2411c95025e26c933880e312c4354406f808e5b22036c1fd0b09013e4b584e53205007e243806f0792120c00f404b85aa38fc75e8a011cb5007e027801f01e601b400f804f026e04e4037804b00e20e342b0818f05c656647538ea3062e56d472d407180de01b4027801f026e04e404b8777009601c413f933713f20e0c0c1856108fa1e5c072803301fa25cc257852b1d5e0b54acc8eb51d5602e474540fd814a1f8c3d78d3b2cca151a052caaf113d01c6037804f003e04dc09c809700961e4407280cf1c360074019815b072901b607e804f80de0f240b4806f0ac2007c0258b29009e03ec0c7404f80de05a4111855d0ac2120c18a801f009602945948071151e013c99b8e47070601b2039c6e5229901b63bb8791030601b41ab8073095e29a461f8bf107522bf439785191c7e143c81c404f803e012c052806f00e205a41118483062a1ddc25c88fd009d087689f916d2262443c4f2916a82d301bc2ae85610906007c0258ca92a0a080c59487770f220ee40b4838d266e0a841c197d30b86060c23f931312e6288410f842305aa566462e829a82d3120c00f8ca92a0a033c70d821c813733dc51089a880e3007c0258071014a03cc037801f009601c405287910f2e0ee4abc8e4d26e20e4c0b480c1013501be241806e8a7712f4b254449b1ce15a2167cc0b09c237320b4c1370272108c29d8a5480df05a400f806f026e04e404b804b003a11241eb841d059d11260b4801d003e01bc09b8139012e012c21082cf85c6291a153c047273505a6037801f01e601bc0b4937f076655e4975841d003e04dc09c80970096007421987f309720a9cbd4838f07062b1c2ef80e5006614ac16744318ed211f42ab42cf92e611f42578a5d187e0ea457e84490e5e23b4479883512ae2a4418f87c92fc24442153c01d003e04dc09c80e300960394078803302b60e5439482a7159e07dcac442a7a4020a9c1f8875f0e6a1b946428d3d13c635920adc15b161d0a9ec238e4e82d301bc00f80f302d10866899916122262c6c8b741f9b0562b74869416980de025c07e801f026e04e4071804b01020f5c210801d01ca33e401982510a5607dc1b784b9043205a47129555294e20140fc97a9071e177cac78973095e03bc2398c3f14ba0ea464a872e83f34804218416987ae108400f806f027204dc0258097003a038c07e80e5006614ac10c8cf9097209440fb81f902460204151855b050e5ea42df85c128220c44a7393ed054e129405f880b263a368c64a8b111536206c16788a1131a05a2405d13f2276442c89e92071209156e037809707ae108400f8139026e012c00e80e5006614ac10c836f09260e52218ce4f0ebe1cd4372855a843311f4a9d40fd81e2007a037c0fd00de007c20e82190a664cb214fc40d0e6901be53e801f14220cac14f831501fa0e0c99b838f009602945948ca9003a088c547807300e201b41ab84c1083a12bc5348a5d187e2fc4037843107521cbc28889730ad2153cc2d880b2f5a14342b58afd0a321f2480f89db206d2bf68b68aa7a2ba43ac88b80b922c9202e585880b0f6a0b72397c72f08910ea68a490330c1e0ea2397c8ed11e623c441a88f912ae25743978a910f922832548d16b22b643a4b45916280df1074036806f04a210cc10087f50b0e15f47024a7d94220c5400f804b014a088c25c875f11fb12bc39a8e4f00e201cc534840d19de56d484e9077213e49b447e968a942303f420e821f9522007a07ec0fd003e012c052806d00e201bc00e838d070a) (ReplayFast.packedGroup 6 0x7435684890a66393236cc13d07660f1454a461d9166022c60c43c387760f0a261c9fb0b410f065b5943116e906ceada8e74812f025c244416982d20f5a0c5c03d008e3cd209ed7e7027a19bc197832d05d20a0c356818b101a2ac426187770f22159c2b0855d091218741e086d923fa134c9de8e71136206cc7344a3b89ca2e720d9c3b90366482c9a18598836757ac54d80290366163c1108a3a8987062c55886ad027a19bc197832d0506122430e96f90db211a426984c313622c2450485310a665d52584c80d0ad207340eb81db0e460174c00899d19f1130e244818b156204f4337861d0ffe2014196828305ce130c53d89b10a622c22558c13d065a062c1a893bd05ce1b5c206837d862a1cd20c5c18b0d5a0df42888489027a0cb418a85310b2a14cc53982e7277a282433a89df13c75c84711418b8d5a0df42b088310ab2122409e832f065a0a0c18a842305fa0bfc0c5846708d20634292cc511361062e288933905ce4ef41ae840d048608ec0c58a9b1c910df624486ad027a0a0c55885252b9a572c355837d0f2e1e2c57392951626119cb1a437d8d5604f419683151062341470c837c8a4b2ac424486ad027a0cbc19682831c6e1ddc3cb83c123fa4ef44f1840d08ce48d44d88243018a1494af543c187820b9a71bc6ab027a0cb418a88311a0a47f49de837d19d238621bed1fd1c3a1cd41c2837c9a0b04f41968a7305cd0f061e095ba956312b421186ad0d562ac43c88d04956304f43568e79065e136417e832d062a38dc9de835d081a2ac43bb89e295634ef470e8ab1070a2a5c54d4e37884612241968283114e4b2c312834f26725b3471b85990442563273cc6ab09b2108c244832d05060b9c15982b5069e4ce4bef89b10aba15544188e190b360e541108e4c9ceb426c8a882cd1ee139c666b8cf71a1e54445d04e65a1521c86ada9154898720343ff87f705ce01f41a895bb2df21c842614e1d872a075c2ed4a9f844238ba09ec4b9027929e61ca8a2912e529ce53c91fc8e430b9c1df8a72827b04fc738813c8e3b135c26a811d30bd130e1e0856886fb0df44b9854d0a150df651092cb277909aeaf4914883df42a4af4915482f7153499c413d86660e341c1829706fa1224720845b087e1ab409e89730e421534711890f152e03f41ab858f0a0e1424383871d0052008c17681ef076205ec12983d70eee3874b3284c308521694272893717ca2a7c5e8413d86660a5c1c1838d053a1ab421f801d14420e4c2338469136204d42eb8203129e38c4732826b011604f2739c5992c32388a4f1d14d22d23ddc4f190e286fb0df4738c38f066539066838e4086fb0ccc14e838d07060a5c3008511003a15842b183d7072e0df44e08e6f0d5a1a6c2ca8af10f7610fc1d88e6b0bbe09040d293fb059d39be8a39031228644e489685e31ce50df619982970ac2158c1eb829d0c020df415c8b029cdb3ebcab88fd49cd755847234e69a2863dbc89c89e321b50ac615882e6960715645814e41862a3f4c8a18f6f221644e405685e51c8138c679c8f711eda23ac7bf4a97848608ec113437d952e0df2701d0a122d20b347bb4dc7aae242825f0d0db1ede557c89c437d8f420d5c124837d084d287626f84e517c113d68fe82bb30ea01d426e40679e3e43dc27a8ef900ce371c70180af143a635c105885510b2219c47b9259089642da711cda309ca3606b32981a943b3d2c50e8d811e860b2479a4dc385da388a4e9c81d102e20846ec41198232274a648d0f1058e3e223ddd3491a5d15ee390857b0f75306e6e18b7e956343dc6488ab1183657a47184b8b89be2e2a3b7d55507ad11be237876e9ccf02b4c6b4e6583ae2b6a50ec4ef14390886110821b04a1398e272974a9caf4d04045881b17a60b445e34d8f98262a426c0cf632b6a3d22649cc931b1e100c6c0496d903625b45a34e4f8496406a726c5691c6e1662725c59f276139268ce95712161391e0d283b0961b2c3427299229c7313bc2f885e723bd38de355855308d62c044d84e319f6204b4858480795e2201a390d61930960fc41f787212de5176e2ed83d69c5f005cc514e25935233da706d0bd1f320b1c8804e058ffa20140864dfb8af64cca6f7c557316a0644b928a9097fb35ec5fe98ed1ba12e365208b8c9bab15ec2244dcd97fe35f46ea8dd30c6663b26e3cf5921960b2c8424dc39752100c5cd4d9faf5a31426cbc3a92161019eada90d5215617c40334d95879e007a648d0ab081a4672646c7fd100a20240864c6d876e007a514ca292b392e366588caf192232345c692a918d928aec25992f0a190ff66aa8d4307fa34e2345cbf10d151c4e80991d720de144c82c43ed8cee0fb451587129b27006c014963d0541361e3da858495f32be483990029a8f56743dc984a8f0b1e143f1464b8c9634ee12880c50065343641488b50e01341e7e9913f025a3dba67cc1ff0b3133bea9289d493cf03144f34ce99d4e383c72d4cb78b5a49fc48b4b2980365aea0e4cb29097502f60e480bd29b932a62a98a12993b34445d08cf7301a34322c1c54f0b05326640b938b25c131764d48cc288e32e042708c7c835f06bc2384c53ab4a257a228c26525c106ee0dd8450840b3ddc8509169040a4532627ce0f1f5d31268a68e0f2141310e1308026987f2e745d4994b173530ee5bf8c2f9752))) (q (ReplayFast.packedGroup 6 0xbfe04e8e4505fe1b62310c03302322cda2e7c6210e3d16ee8aa8e33215116be8a8903d22ea576c899457f943a2fa2181c30306e639122bdd1512bd2429228fc70f0a3d13fe36b801d09fd147ead3828e89ff1ffc36983331562135c496837f023106ae04e88b303560bfc722437d83ba007c16c82df058a4534871915721420df42d7851114ea22221bec2c505be371a1acc0a1013e007a1abd00d1c6640ca1a6c7d1057d0cc64c7898510e223040df970307450c66462932706fe2d02178d5b51cc10bb64b985d6847f42a487582c71efd06be8b6914d047e459a068c35705e20d62062c0c50f320344258832f0662031418a847b035e4c7c35441af818a11ec06884b1065e0cc418a82db0d510346bf380d081cf26e45b140d181ce13fc35680c50bea19f41e383c9078a0ecc98f93b12f0a165430c80d1050e0e34196838f07060d6426081af1b560bb43148c09059e20742568a5d0632139465584030e710c66604896b1372100c5e182d1179d0bb69d88619039600742fa8239895a1b3a0d7cc3b112e0d3468340d1818a13fc1e483c52762186407381cb0bea4c7c288801d062a06bc14f87350a663c7c72f8e132b6a112c8068f4d1f5e23dc09680d0835f0ccca7586cf28ea394408e824304760634219805d0631039e0d7832d018a0e342bf8799276211ec27f841d0b761ab41e383b307060a7411c826d05da2a5c07380fd0b9d08e6260931f0bea072c3d093b11bfe007420e86290cfa08e46d5837d01c22e345fe8dcd103a12b43678a5d01862a44201875d032a25d46b6437d9bfe25cc274857b0b3e204400e85f50c5219f425686cf18120b3c39987810a3e261c4b287cb0fd61fb43cf896d193605bc62342399876225c2728daa835f03143cc86ad0afe4ec46ff8617039617d4bc2931f08f613fc31483150cfa0f1c1d983330ad206bc9c2826d05da370c0c488110fe626bc0b396b5095a3b8c496855703220a7c9598c09059e168407080c3152237bc3ae897504ba2f1a0d7c4ff066603143cc83c70ad20ecc356857f276237fc98f847b04724acc1be839506c206bc07081cb003a17d4314867d095a1b3c60482cf2a862a420d7c05d062a25cc14481af18120b3c2d0c7331cc90df606284ff0afe1e6498f823925660ecc1e381cb08f60df4070801d0bea18a433e84ad0d9e363c604437d89fe0f1cbec838502ce0314356857f0f324c7c9d88239256615a430b81cb0bea5e1423d801d0bea18a425685990d9e632460482cf2bd61ccc5ac973d0a3d08e627f833305d203143cc83c70ad20ecc356857f276237fc0e5931f08f600742fa85a100ba0e5411c87f306fa1034a7586cf035e4a344db42398c2e10742cf84331a8e08e22d0c7990ad24ec40e583850f6220440e5801d0bea18a433e84ad0b321b3cc64840d112e1c5471e85a08f63185c20e859f086637ec11cc2390aad15fe1e284ff827e03143cc87b1263e17d4bc2801d09fe2824c718af10d5a20c43d293b113620e0c14e8b4d1cd615fc4a249b18b2a144418a8fcb1b3214cc29889e28f630c5427f8511018a0b84322801d0d5a3f2c4d885311cbe1654299839506ea388a2efd09b1ee2092c86e44ff818a17d43cc86ad1062007423d84ff31c64c7cbc285df0abe06d49d88dff161a1e640e585f52f0a20c400e98e3263e177c0ed93b10c2e075c14d8dff062a1ec419683831ce636aa586cf6f2272341c8a3861530ad1ec670e87350a1625cc58645df8ad20f5c2ed953b1baa1e9227fc0c505c21ab42fa8315066619bc3d88645003a17d433785dd05c20b1423d8799079615a427f920b0bbe27eeae5892c89ff19bc2fa89a119d2177441884fe8f630b8419982db062a53ac17e85df8c8a00742ee82e108f61e641e58e5f0e6a15a41c98c09059e26840d587330bbe39942c7839113f513fe25685990f6213fcba682dc8e63022c3984b4d865a381c14e8bee962757a472d4b098842166ca7f9234957b1f545a64ab1803a572c0658c66952b1f543ed8b4c93f703f4515855693a73a9c28e95711cb526e65c98c13170923f66e480c2818b5f9c25c80c4827b1fb4b2a40c5827a0f1c062473989ca13846ce418391fa20740c189b909ca097463787391969060e0c18b7e9373139460c48b38f4206ac36cc42706ad10fe871916905963dda10cc4670911031609e83c507660314196838f07060e3414e821909820f24244861d0912116c356801d1c9a1564720843f192623f44e9825b0b4a24dc48f94311bae13946004219865a0a7410c46bfabb63f5210cc4c10792122410c861d8b2a09b42b4846d13390866244845b095a1ab440e801d062a19f472685230ab21afc30e83c11c82095c10c86d88e73022c93d46d98b4a24dc437891f0db2022c55e46d998be50c462043c1903a096c2d28937123e0f04b868bdb07c6300a30ec81d062a060c720861d043318cc10c4183971e2d8c0c18b908d7f225c61d8e41069b139421f40c58db204f41e280c500ba0d349c2826d1372039ca9886be869b4ef402e833307921aac356801d095a12241a685312bbe568c2cc85690e2e02542c2846d1be50d36356801d0cfa0e541be840d08ce26c41ba88971b1a139461740c58db20ccc09e83b307921a6c20e8391070a22cc9c2994704da05fc0c487f7135e57ac1a68021018a094456987389167) (q (ReplayFast.packedGroup 6 0x1e4292801f072a0f5c22484b309121634c7f40e988a601e4292801f0912164cc7f4079897212cc03c409d995613940744079813a01e42b480f70a9a0b7c170848881ef027417080c300f2027425682990c0215a400e80f708da11ac2a981fd0b320e0c07040f7813a0b7c24440e9971632aa04ec0790ad20b1406184ad096614941da809d0bea191423d82db0a9603a4bec83850bea12cc256853f19d203dc2a781212a32595c19f87f913c25b3c84e8e0f2291048601786a881ef17d425984ad003a62dc14680f7005e19bcb2b89a101c103de3548aa3055103a61ca8189145219bcbb4409d818601e429284ad0ad209d400e80f71c5e5f641c280e9013a11f416c8e4503ce1da42188155316e1ff4402880904a20fcc576812081d303dc1c2816701d20ed403c8525096615a400e848905ce1194235854d0aa60a8c07081f3058503de07483b5018601e425984ad0ad20b1413a839501ee026404e847d003a33a40c485511452612c0b1857d1a750626c5b85fe81ef15a424484650a9a17fa074c4b3058a3122070c6970d4e1f644f74079818601e414b83b5070618042ac85932f060504418887f0d5e1dd45a1923f1d46388c75a4079876a114c0388559018612b42998593072a5e0c0a088310eea01e42fa848708f6595c0178b0e80f30ed40388511058a01e401483732cde00bc066407980e2156428882c504ea0e0420f880f019a00bc1f683eb06a609442648a0b00f20b9a066c9b70e2a19d41058e6c8187033407b80c3078a4cda061c0f70c020a1c066826d0a4a16542b4820301d22c9c02d86d1152e54c425685970b1e4fd4bc181410a1a0ecc1c189b508fe38c44b9840d01c223f472b80c282ff354c2728b6681ef12e425980cd0b2a15a429280e9076609b420e801d0b2e5e0c0a098ff1b8606240bf89b90436151c12487cd0232122432593bd005e0a7a074c3c5019b14942ca8569003a03341eb801f01d208843008b2700b637a454b859715221eea074c56907ae06c400f84b701ee03a40d4848907c263fc2c88448835311b42a6894f00660dbc0bf81a8844312cc2ca80cd07ae12b42cb858f0ede03f452b81f385fe25aa07ec73505fe3992066c4b90a4a16542b482210c020e341c182df05c22a5c07e84ad0966165c2448141106221fcbca846d0a9a154c0f980cd115d088629285950ad20df4110848308fa0b642d0802f12d619bc256859712da0bfa2d0d51d095a165c2c781411252626cc5b8d53059e16845854929952e0e549fa984b1aa625cc585422189660882161cd531562099c50e42218a4a16542b4801d058600bc5fb866f076a165c41889d905ce12245698a7306a2154c49483ed04420e52161c37d0a4a16542b483b5003a12b42cb9783161e11ec23684650a9a155417382c31aa656f44948b0b044225ca587c4890bea0b6cb2b86a886fb295c587848308fa0df2587ca57058a16542b4853f189211d4240832e864744e41918fd49563354c2728ab0961713945da4ab196ce2eb45ad8bbc95235e0c0a089b494eb410489b814d2082288c8aa476f8ad213fc3b7973693c7467470790b08c4f0b6431349df8ed61c9c2ab87f3301d26e62a38ad3044106be0d790a0936f31ec642802b17010d561aa8a72936319bcb759460935f26a46164987935234aa287c50f091125d61ca83d72b1a0db4a75946087db0fb416e496da9d65d3c26b496ba152451c1918fe291831cbc7278f409167058c4b9489784c22d721a9c3532e9d1f4652b89de8f431fd4646476f8ad211942244739a692072c3d0471d84ca5d6234dc1051c750ea66cb83a92bd24672126c24d101a48d20f8c4670da61352066c1f10199149625980708a1f229c77c44ff89b247f438e44ef89060b9a249cf671f8a04b488743e1a7624c7c3b7432f9eee42848ab97a322d107bebcc916c818b44dc8b8911716364592038c0c500e20b9418141ab9c7213bc85e85e3217101c603880c503560f1c00f41ab878a01c60628303018a07bc1c7807103561ce404c809d0f221aac40687f7097214c4aef84ff0722367a181c1dd003d07be06287d1018a1ce40ee801f05b20b7c16284ad06b21ab418a8b0f03de144429985950d5219d47118303072907be18a80c50e72077400f82c505be01c458781ef013a026425c86ab06b21ab427f82ff851a0b3c3998c08835703140ee8739018a1aac038801d0fd2007c16c81ab05fe1e4424942ff818a007c16c82ff0052027404c86ab00e200743f4832f06ee0f82197c739018a007c16c86ab00e200743f481ab0fa215a2038c0c503ba007c1e2832f018a077400f809d01320b7c34d86ab003a1ce435687d100e203ec4ce80fd0b2a163c11e88311c32143c44b4071818a077400f82d905be1ce418a8071018a1ab429281dd003e0cbc16f853106b20c5419983950606277c7118e5e8a4b031435681dd003e0b7c16c832f0fa20b14674801d106215a45858524865f03140ee801f078a22ca038c32f00e122ce06281dd003e0e443e882df058a0d6439c86ad062a12b429984d50e6a302416781ef0e660a3244bc8310ad238142ab45e58bca3c323e8c3cd1b291f2e08c84da8f63144453c473988fa031238fc51521451c568068e0f20650bc628a914c85534bcc0f782f1213644bc8a782a91fa91b661ab8e3321da428a0fec1fd1b0d) (ReplayFast.packedGroup 6 0x100c1688d288aa7349c63a83e31a3d060e5d9855301cd0346013847b146e009c2fa8641003a1be437b83f70bba11a415182d50db616444f885cd07ae0eb43d2838908fe0e34068939729b903460b3801d0bea1ed43cd84690cfa14ccbec966f005e03442378e5f1b0227b410f808b030511fe00e879b08d219f46289367266e0064533966f0b9e11fc23745cf992a038489d913d2216341c482447fafe214b423f8d55177e35746a784e10e6111fe7108d8108fe2c422e6c6f90dee0fdc32083b32912622c521823714da59ba2c8c2a305aa190400e9233057e0ecc1d687a50042008c03a83890f6a080459143f785460b54337880f075a290a01ac4e118d633ac1f18d0a804f009c1eb8489003a1a5434f8af1006a28dc235854d03b20dc42e98726806b007401383d70d3e12b425c8489006a17341fb838500ba16421fbc02707ae00d42e6801d07ee12222e6c4ad0972122433e85590a661d241ca836d00cd00d600e802707ae12241c1838d006a0fde1eb869f0d2a2bc42ed85690b32189458081d8806b11a49b38035003a1a7c34a8af1095a12e424485110ab21d241d8824931660fda2d0cb112cca353c23f8bb087ef0ec412083970ba62d546f383f71b5639bc2c4cd81192a599409c4067a77a11ba013c4b90b121224033838500ba187425c858900ce0e1402e8027095a1a7c244801d0b2315a410cc46b08da153422b4067804e162434f8489003a0e54417945d270a38bc0e240278b120ecc417841d0b2a14cc25c869f0912229c234801d072a009c36685a0804f11a424488a70d3e12e425685330a4616542ac83950b9e16441b0859b07da07640338027043213846118cdf1a12550c68545a18cfa26649de837517ea51840174591872a19f400e8999277a0dd461d45898d3e1224234801d26ce0e0c00b81c528b915566b38d5d1ac2286469a44e789ce2dc45fc82550aa9139e44b855509ce2f5a2aac40b1c41139e6018bcd180e139c6064553975a2eac5df8bb9176e10640d08aa4838b21ec2a6990080cf25cc7148066804f3be40e280268aa319ac654880e8a97107451e98fe8a8f3c941658fbe8a4b0b542c48eb48a1f10dc21c91bc89eb1a9403842198c8208621bfc02906fe0c4a264c7910bb5130615e9875128a188a254c56907ae00044ef448f97322e845ce8ba9174e1d74133961288ff022c14f43c3a8ba1b341e1446f98762a6c68344698d4a149222bc1fd0b31025604a859888630d3c56f43e193da022c6c043c1895a361c2cc437d88ce3942006c847001a0242154c7c9055105560aa8902866f031c19b431f863e279208ec11d29850d6e369846e86ab2fdc6f643538486180a198c3592fcd0c8e339835286330ed46364157850a055a141c28315d50bfe409980685870a0c63442a98bd2283a150c48f0d310a7e130866084471acc35a8886804f31840138cce844317d4502421b818618820e0c32321350626322847d0c4d060e2e68b1103821d6c43688711236263caa9977b09d63582068cd5918fe351450a8aaf0445030e23487ca80f3007403c841d01d2180406186ad10560f1436882a100b610cc1d98383002e006411d84ed2cde0d6c06886970b261f642b48e4b304e0432061c0e90c0201e420e80c30cfa21fc14f83c5003e4cdc29297112f2a5e0c0a086af164e0a84c7f805b0cda005c00d83b307060b042608183013a0b3c20681f3081637820c1c01f0912116c91a8465048615a450981831c2e148c40881890442086c1e080d51fc63c947ee8fd51f4e17bc04590ec843730ec10d8d06844308841e0418983125472070c0e1227d0a7e07484b309720e34146c3831b5507ceb968d52831336840f9818909ca62ec2058dd88443095c4d684e51552359455686c11a7907ce06a818997ba0f8c606412187c634fa074c4b30a4a01e41d981890242007c20e80e9081a05fc2fa865731fe5e1430b87f882ff122445393bc81d3030c090801f031201e41d9852502fe03a4959931f0a1d05fe39a840d013a30246a9817f0c66206c37082552c6206541984027997e307412d80268313048403c80c3096600741d9818903e6181400f81a90912079c22d84650e7e15a44e485930437060c2058d1b09ca2ea20f9c5f5039611ecc7f8e5d1ca1079e2448a73277906a639a913f14ae547c62241898c0a007c355807108a612dc23a8457095213d42b483330d9e226449685cb0631009e40e802682430f1403c40fd9afe13945e740e98cfa29a453e826101d2035425c8ffb1c1e3ed2074ca8f18dd03361d98ce280f3030c03c80e908ea11ec29280cd164e4cdc1c18dab07ae1804150801b0032270400e84ad01fa19bc43f98952cde2bc42c984d92e2a05ec2ff40fd87ae10841cb8275003a03f49ac85d50b261f642c687df0ad2176c100855506a903f6418971116860fc42a98e230ad2144473740e19fb60c7488740cd897203a400e80cd072a03f44b58a570a6615a4232846b0a9a154c07082fe81fb03341ca80e908ea0074299856908ca11ac2a6855301c203f2066c0790a4a03a423d847d08ea030c1c292cb0fa24ef4206846512ea15a40178511019903a603c80e90c02149402d86d10912195cc3798ff0c2e0f5c21087f881ef5c441f88c9481d301e4061801f01d215a407b83d7070a06c4a9d83e1306e115c24440f781d2)))) (q (q (ReplayFast.packedGroup 6 0x8400083cd079601e203dc57f09ca36a203bc00100d70f341e5838f00f1019e1328b04804300041e680010ca6008417385d326de12241e58383071e019c2b4846b0a9a1c9c0ec40678002194c01082e7071e0e0c14c85d326de122400e806708ce1b2c10d84fd03b1019e000865300420b9c1c78469071a0e0c14c83c52e8a174c34a86a10db6007425c88a90b2a019cbd38dab1382162468390db1ede450c47d914680430004329848926de174c256806b0a9a18940ec80210722285a010c0010ca6122400e86a12e8a0b4c1e1807d095a01ac2a684650ab212e431281d90db60b14234867d00ba086490580770e52267412981a913921c54062977700420704707871e8043008409c81ab11621d64783407781a21f42035c489012e29ca033c35d0236074a013ca551ee100865df8bb102762eba000c0010f3200043c88001079e0004234801f0ac212242ae83b9114e1e5c3c583c9003e1ddc01080270d424ef404d8e5502ce599467e8cdd1842398c5ce40278f7a00741c680271d4e3b146768e3e804f0e0c30087d9116e203c3fc85dd01ee60e2010c3b9114e1e5c3c583c9003e00842568027277a312439f89c92cca28ecb504027af0618049b38b43002e09342394021804e019c381880d0d961b34bfb8b9f004201ec03b9519153e1ec2033c8a7003e4ef2013c01d0c02038438140018606009c00080670fb601ac55e838f038901ae013806b00ce007424487db0faa17f41c78743076e05fc0b485dd0cd233a42a8416999d222da035c067004e17f40008469003a01acc7185c50a9605a20d4d0a11eee45a41668c4880d7122401380670fb61f542fe801d070e1d3c3a18a030c4a22dc20e85da80cf000401384690a623b82013c30308d2019c01381d70ac6157c035850b01ee0e52033c06708d20004bca860102821fdc3ff880d1c96122401383c7076e075c2b1855f03b605fc04d8c49081a25cc269982880cf0c0c0008067004e158c2af806b0352072c2c685068353009c1db8489114e157c2b1806700d6142c1e384691c3a03de9b3801b314d01ae00083c7076e06d42b181d712e6026c4b987bd00021a9c03593b1039611ec07b9337096206bc0f8839281ef03dc14687d081ef007411c839280d711a4244817f114e4cdc1c1843f1bc216bc41383930a8e53ac18e89b12212407c88695db222d019e00084690cfa5e0cc7f81410912009c1e383b703ae158c2af81db1062229c3ba806b12e64c4c28384b90036163c94a936700cd01ae24488a708d2050404d817f087e180499b838310fe209c14d80f71bc1009e03c8001860600041c780270d9a17f400e88e503521e9c3a283910e361c6437b87290db612240f38a73035a07841e3855f091e01ac64e41ad900a5cdc1d881ad3201078636487f707ae4e14a4482370781009e000802710521d0c38186410d39009e181802683a70c1c576402780020e3c01386410df2076430981c58a3a33a2013c001070e0e441c785fd0e521b6ca2e8027277a14c4ad184c9076e157c2478c9d189201aebbb806b0c2212e40d5cf1f151604867b8812d1fa9009e38187fb28ba174c9b7848900020e1c1c8838f08d229cc4538625076e048438387190e8a632c25c85690a7e229c1cb862500fa007402e8ae9060e48e4b3780c7014e2c8c1018027187e341cb558a572cca0782013cf1f035607040f4819f089a23b40a28913004e0b3479c84f91ef106ae73a819f2b6a59647d741218bfa0a0c581875280031a8400040e1a6ce0e0c00b81c4806b074c00f4001860600042af8469000200d42fa86410df21bdc09083b703ae06ac070801d072a142c168959712e63a8c18b89d285a331443ba8ac281c3075c1e380e08357000401a81d702420f1c0d586f70df219041ca850b12e60764018851d0b3506ae00e846900020edc01a86410df21bdc0eb81ab08f604841e381b507060b449228aed04861f4c1f942d188d24d9c00d8019266e1904c4a8dab03b22c3409a8d810bae3254270897307fa281cca741ab8bea0a8c1fb936d05aa31442ee4121876e0f1c50440e7975e2ec45df858b177900d6000855f0ac60edc0eb83c7036a00d424488a708d203840d5817f072a142c4608cc71a2633dc2038be081c34d9c99b838300362a5c256858f316614246d580d192e60316b32855a8173330c65f8c6119a22cc466740358002157c2b183b70912229c22d81d7078e06d42348035035605fc1ca80310a16230201ac6950cfa4cdc1c18035310663242cc40358ba6379c1f8846f1bc2360464a821f0bae2c44132897309d229aa013d097312e428a000c02708f6007401386410df21bdc00080350ab207649ce84a907ae10742cd40358bea0a8cb6683f705aa177423d86908003009c23d8a3701a2009c37b86f90c8217d436d8469003a1a540ec800107ae108457887a50dde0e24124990526ca11fc0b3838d006a12c452e8c950d5100d60178e5f13da087caae8b108003009c32080d103b21a5437b86f90c5211a420e83b329120004c968237047629b49b284b9320a15a433e80350a6664142cd867d18a20a1c2568587018a04840708a5d154e1f0405c80e707fe2f7a01acc3b17ea00d40704121818a038452e81210173124c18e8fd71fb202e47df412189ce039a062c1830aa604146d584710aaa341c06287c70242) (q (ReplayFast.packedGroup 6 0xdcc4e48973051a312207bd01b1e82018c07b40a5814a07160788ad081ef1cbc10a8f40814b0ea41e283cd076a01fc09f80a5096a2cba052c0e3106204fc07680e505ce5f9c14282c5056600cc1b994e701ee11d457793390ab207141a88a79014a27220e2c3ed27d903de09f809f01c6048c59a84890a7e12dc1c480f7038a0d740fc41d383a637042058ca686bb1b941ae4389871245a21d4c07f07290d761ae90a6871342847bb833b22ad07167bd915900ca07121bdc3b5013e261c1bd881d188626ba1bdc9a91a990d767be833b22b50d6ebbe8d4a869b14b4639970f18ee5c04695407f827e12e403f425389be094c1a68c9707f232821a6c3ff080a364207bcf6f228640c456c913a80ff04fc16982c5052e0e0ca63835b01ee114c28894c7159e048c03f834c81ef04fc25a80f686b70a5c169811331f65b143ff969681ef0e0c1e6813f00a609fca63979b013e0394070c4890ad22bdc2368b1c80ff06a407b807f31e603821a6d13f21b63dbc8a391432062481c01c88fa863f027c0718afc862f34dc6a743078b7216c4347426f8bda4ff46f5409f8662027a07bd11322ea44cc8a89173207a146418f409f813e159c07b413b92e6331a07bc3cb027e09bc0a18111022a03dc02d92c5169216fcbef40f7878e09bc1e580f70286044495a813f01c604ec240940b31c611ecba78168827709bc1e580f702860454a6392b515c2038c09d93bd076e2cca09dd07518b903de1e3813f01da09bc0a1811502224ad457081d70796158c0da80e301ee1204a0598e331ba5d3c42f8147076e0c1c3d882991c26150c09d43078396630c54a920081ef531c13792b515c20f2c0da8123076e2ccc9de831701ee0c1c2ef4317827e03b4a63826f256a050c25b801d2402217c56783732b110c1e70792d31e990b462f086e515aa380214dc5f325b50a664b78e24851b354413c982b07f2137c6cd4283850201f401942799b4e137c6d942539a8631f41fd8d38849b1e842ab42398656364a070c0e11ef908868ff822123be17a48ee42218bc2178c8f04135a47e04d210cd09922720baca2441e99362595a0f3c9a918f507862f7883883a7315c2038405197507167bd91732d7e429209ac1350bb9070636e96f4835b21bc48f94072e8e5c32033c26700cd06ae8a99177226a23ac81f41a9a2aa4434897831f22a504661248165023101fe86c90e921d60c7c867406d8b0a01fc03641a5860a0cd20cfc9152e0906260b9813ba57e3ce2064cbad177a1d740c48b66805f0fe42038cf2804316542b1802f000203243fa87f3105220bc01084870ca619043248a09033e2d2436d8511003a14cc29198050bba196409d89c92b1a0baa09dc3952b1a0db464a8a9b0276384a0cfc0c9105e00843298a090c92190441487f30fea20442b18559005e000429185870d86122c0cf930906f64cea0cfd7f1033e377c2d2933f1266249c6a48d4f261a31ea0cfd2030a5a1684a7b4183acca34aa064c001003a032429483850306192443d80010e01060e1c695632e0a1bec3038a1b0f4d03260178001004211ec329864901922d240c18a09003a0e541b88b2483072d24b19842d07660aec380978f240205a625786a88193008432486530002007429180c914121c043d3837110f50326000842d0042194c1d992330d8600bc4ea85590a22161c29185930c92121c31485610ac61b6c00e86510e02492451f8ddf10f603240b481830706384c57f92f301161b620c4d647177905a660e8c61199e297c5318cd119821b04177413b9c662a7485a83e11ead03f6803906b041646da070cf671ede3dfc18f8f6c805f0004be9941f0ac2158c000801d00421924456859501c200bc1eb83150a223664299958d2e422a6c4f68d811c26022c7198f4c81c300040108a51003a1924320847b0ac2158c14e838301fa0f5c070813a8283451461a910a8277158c000859504ea15841eb8a510ca2007409d832b01d60fc40d28e07028214049e88243156d05062108587069904ee19c85872c6a1b0a07ec8a912e103867b29365023e0924a058e06805f10b45ab40218dfe0006051802f00020084234847d0aba15640708ee1070e0b64b9b87db0faa17f4394853f05be0b94162801d078a1d0c09d869719d227242ee810d06b61b540f9807b18125e9c1fc82671e0e1d7407e40e1805e157401080e10147000401082e505be03dc16c802f0db614fc162847d014503de0cf909b0bce4542051c14101462c7c444888b106a20dc07b9159251e439a051c0a3214905068a490dd251e23fc4a995ff22a104ee871914d2142455c08dc6bd163d028e84e80a320ed03a68aa94492151028ea6795fe805f00041e6802f000200840518568805f00041e6802f0e9e03a4350802f80020f34298802f01d30084070c00105be028c074402f81c200ba07bc6372bfe294a070c01d00020084172936f0e8a03da017c001076a0f1401082e526de174c23e82df05b2028c04082c508d2046c2e88a1b072a0dd4c419461146e12b425c802f07525fc429680e12639046e000802105ca4dbc00e80f78d3e07643d3818881c334c413c409b862e3a8a04bc6152bd901de23286ce8043026c04b802100ee00043a187d50fb617f400e86970442177424882e681a3313c7ea409b88d2008404b814100020f342988e26812f) (ReplayFast.packedGroup 6 0x4cc1de8c77054a5c2449b88c32a5615746404133824e04ca05acc61024e321413080a10c66066463a86b906c602d47aa4199836a007c0c98c89024e3214630863304c20c7c63f8817033224dc4c497ff0ab232020ccc127190a4ba495b8b80824f02840cc8127190d06660cc829f03cd066614f80e3170206641fb42638e1e053456b419383260fe41908c7b0ade24fc474882504c62e02190c3f703260fe45c0808b0642321441092e91272485c62d823128a10c860c983f90642321c05089fc8643064c5c08199ae5e0fc20c9c0e3190a208413081930b5224fc47492eb253e31ea0c9c0e30267321405084df016b0ff463e40a1814202d42b38c86816b028405a809f08e231f45c0810704ca11b40c981308143028460840b58abe04ca050c0a10332321a050c0a1190a1b2c235840718f902860508b8125d2139449c80b5242e064ca5940a184c2038c0cc83e1190a321c630863306420d8c63e811527ea15640508c7e86c7208426f93d51c690c8664081332f7a5ae2099cc81097a1b2c642813309ca2e0404f8c1103320f846438c610eb618ccb234133990a04cc3ad80b51702027c60896d107c224dc6308989055f18cc5a34133990e04cc5c0809f1822066621f84328267321c64281990ace304205ac3bb04ba31f436b8c75020a1b2c642881b0d6228d451896d12caa63b4499893928d218ac961921725de26544ee8133015a197c01b806301be0c844278895106602d415783631c750eee63e86d718ea04141dd846d13b90eee6088c7d0dae31d408286cb190a206c35882650abe3204b9f98ed126e24cc49c94690c56247c961921718c226540998063006e02441df884118ee20d42309430832709942369301006e041c40e86b1146a28c4b9f94f9126602bc48584cd00ca11bc6088a2d011631ec06f884f1066064c1dd884d13e90eee63083bb18ed11beb9f8937123e02bc01b8a351462157c2b18c8118fe1d6c06f967d109d11b690b89392e7d10fe21f877704c211ac642819909be2e0463e8115017e322497080a1126e5fd49fa891f08b63204a1883b918ed11ae07186cb08e110fe4d483c918f510ce2b08c7e87c310cc0718c8509be31f432383e0886710fc2198c86887f28b41e28c7a8333098441086b1146a28c427292e92caa24cc49c893f2586242c90b89670de6178421f819918ea1b5c63e965f29f23a0ca598089015e564442880de833317842728261083604144ca92ef13ba04cc03186110cbe00dc0568639129a225441980b52a06066443e443f9272485c0459469260231d436b8c7c88670f4c0f3440781c62e0440e8a2d2cbe31ec04583f7878a3182050c09f07ee028400f43f78936320c24586cb190a208404f8c1104c2169449989272a2e31e436b89d5099e1ffc402840701da0fdc05f8c8887ef126c641849f091628cc3ce83f70ae232042748a58880f500c1fa43fd87fa126c641829f190a20842728b81013e62c4b038c1108b6320413085a5126e151448f84eb2e1a31fc2b08c8687fb03bc1fccb8107db1394642829f81c611c414f8c110ace321c2af8c810eb620742b18c7f0d96038c5c08265135a24dc4c483ed3216584c64443f78916126c641879d29710fb63148782853f038c5c0826507da3184045829f1902157464389ad2cca24dc63d886f32620fc61d98c76853f038c23883ed0d962e04630808b024e321c40e924d0c52642c14f8c8887db038c23886cb0ca651741f0d66518f50f0e3b3929e8783207440b8d6686f7027ca0b837a86bb027c00f8142809b0134112835c82ab2084b94404d809a027cc1b853302aa09cc00f92eb086616643f997cf0b090ea604f837b803e04fa1aec09f003e4aba026c051009a04fa1adc947157d08361068a5a86a317a445c88bb028a25742de89770d120d36315873686870b9401a432d85b200d218fc7332f1a4b82187c04105210ace1a7849680d70cb4035805b05660c2e071800085670cb4035805b00020cb40359367003259bc1c186012cae4c5c3689337280501ae15982df05c20e341c78383075201aa159c2d305c219bc19692453106090c2e99696851b44cc7b682cd212d094e1eb8df1070107f612183f281ef0eb415e40f1903a310a03fd66519f9009e1e6976d00fe009c09f80e52f36531cbf382db071a0e141e2801d01ee10d4567864d0c8a07f409f8051013e03c4bfd9201003a5e6c314847b0ad2155c3aa87f50f0a2e1c4d541fd831a11ecbf941f9895e03ba07bc11331f6636cb62407fa82e12e4a0b83c5298e03c407280f3004e0144162809f01c60e141c6801d05ce01fc9008acf056a0acc019818d02b212d43038c49139215a49558aab03fa166498b809784a607e203fc38d070a0ed40b3807f096a2cbc1da82e7054612d4079809f298e03c4bf885692556025c98b80f70306397c18f8b5b2639025e04f97f101c6025c4d5852d06b631cc26f8b5b1a5901fe17380e500a201fa10ac30f061619dcb5841818cee0c3a07bc3c506f5025e1a689aa80ff060414185370911009e01384b9282d009ea0b807f05c20b6c162979b072a03b4072801d0246120423d829b2fe600cc0b180f7004e185404b8e14814b0304a62407f838a04fc05283a9078a0f3403f80ed01ca0d0c05f85930b1a12d4257984b01de0a14162809f01c615a4244846d0066))) (q (ReplayFast.packedGroup 6 0xe3481c4005871e0e34820819307f2010c2f4844d0db60e3c1c690410aa21f24004819307f2010c002834d0bd20e0c47688f311e220d44ab895d015a1cdc34787770b6607441fb8193071e0e3482085510f9200241fc84990a2614442238007000a19f417085fb0396195c9a4861909a6408c8148f3700ca118c29dc53f2bb9134e4b99035202a14ec33343f78dca111c39e41d18dca0e3c1c690410aa21f24004819307f212642238007000a19f4243847d03ba1c4c0e883f719de199a24cc5e90e764e1c97b43f9871a00147d3432ba6122754c648af483a3409c372902a83270e3481984a7000d00261c7838d20820e0c2ad4007800a0e3c1c690410aa21f241a68555000e410481c85e91f4e49044b0885724ee3ce2003c38d206d001625a84af071e0e348208551069a0e0c0028557205e1f242f482fb204a4084b01896111ea121c4c18f36800b12bc029838f071a41042a887c9069a17a4269859700120bec002906520b240acb01832b0e0a25841ac88f513063d0a002c38f071a41041a68551095e002417d870f04fa19f426985972f16642c02987c90bd2001475390552042415c21d865d06561c1493686e524de101c4af8ccd12ae18b439b4005871e0e34820834d0aa212bc00482fb04fa19f426985930b2e014c3e48383086e001483081d1204a0fe432c832b0e0a144c740809f06b2418c3d78ac115ed001621b870f04fa1f242f4865d2c060d44937895912be182c30688f912ae1cec39b85130ef618b431581eb000600140038499321e10641ef97872ebd00261c7838d20820d342f48383208e413482190490cba064c01e80091e7611f482244d3871e0e348208551069a0e0c269832b203e40bc17dc7c90bd2197c78d8959245e051417d455387b62292269c4af071e0e3482085510f920d342f483830ad61a3c4b088f509a641644c185551e85134e1a6838f071a41042f485510f921a3c4ad88370706134c2da870f2092154c372872d0c69134e2f4868f12be255c55c8ab50cfa49bc39b862d0c5633442698d6483a317a4347896111ea411c83290550e1e556c9378f3f0c1218440e890188ad719f432c865d0cbe419483090250dca0304c838e811aca038c9ca92093151156e387902e8aaf0b8496442fb8e1e0bea2aac2df0605154e82183f9209115461c69030869b0e341a690308a971cec9c389a4869b0c542a8805b071e0e3482087c906520e0c8178fa7206609f43878b49207a0d341818f38869b00f41a684af0a9640da2a8c38f071a41043e4832907060b1416982e105be40bc79c903d1f4e405413e870f0c22154425a90328aa300f4545834d886e17a4340955b11da23cc44389570699152e32e8b4487573d147c38fa311d63e5a1afc3ab16650b468fe940b0911035e40d835e8127172c1db82c0811b1974168400b806e05c4432886310a6210c049808d058a002c02d831501ad00360228a4b2b0a00344484461829a1c3c58a41ed83324e9a061c7a903d902f626480bc804b009406144318bb211820fbc1f715310cde03a843082bf057c19b454786b218ea287c43b0a1d099e13397f1013e1c722a2c421101505fe162817e83d717840f542c385865a22296c76d161114ae2c18b388a3f205c4dd40c3802e030a28ec5f10a3d11862e584608a13307404f8b9481df126c07745058aea2474aa943798bba12841bc4501861a0c445ac89e689fb193450244fb89720dea119c815046513e67bd812d22d1139e093828a89c700ec14892471112138c29544d78bce1b9491b8e1089ab04b494444d385c21bfa266d18323be5a7482c44bf825a23ea230c76b1601003e47c883500ca12fc0078460849b1da412644cb947218fa10ec3930439132606784b50992396c2578e2d13163a9c1c884b91d463b1474e8e8b1d823abc2f783db0f922292264c287095a12d47078ea689630b9400f44ad858a00d428e44a99006107c3fd841d1d464f9c54d41ed83da536224fc80d0fee201437b8b4e8923135419184d6891f47648f0851720b50b262f7873a834f197c9388e968083010416481a6891b0b042e58a0084671ae43438232805f00bcb5540f78ffa1fd424880f688ff508c4c94473819e0cf2215c823082a1d74ab9842a88e31acc915446fa4ba224442b888911f2010432e80af09324ffc06f856b2cf511b616c801e86335644aff95cf2b0e2434aec41d186325a3a05ec1d1017911ae2f382cd132e49e205ec09f017910fe0359894886717ac34540ad815a486c429895d25fa037c2018f1a880f0b7c01340a381c6120405143fd8f3e100ca0643f98bd61b94c8d43f7852e007a1f8d78b0df90fb63fa87e686b700741ad43e188d20cf21dfc7dd0fae1d1c2cf8656877700744a38ac0861f0104ad4830e86435654a4c8f1a85c7053c01c860f106a244c11188872b9e13ec246810b09950a7e41485f70faa1a4c37b8a93158d064e372868a8043038c010413383ca4d6a093c4b30001047e11282e281430284608809f17020fb40508c1113520f1c63d40b58dba1e8a050c0a1078a02d2050c0a1016b31ec09989a8814331840938c850326322440b8261014202d414f8b8109ca022c1908c7d023e48d4907848b19061e74282822f13850c860c98c89102e597a14fc0b503cf09cc0ccc11306b902d605a8c8718c2049c642826118ea) (q (ReplayFast.packedGroup 6 0x29c09480d305a6229c141839706ce625c1ec8239034646e41ed912a83470b4c2a6890e825300241c7917481a704a4004838f000a02ec01c916d01a60504875412f828a0e3c05d806321d60024092855509120e0c1c7913705a6229c1cb9897001204942aa848905a60e3c8b8854d095e1d22094c38f000e45da092c007071e45dc002838f024a04a410584b51fc504a61c79146824b0e3c8a384b50012001c37f8129024a02ec0028383071e44dc0a6827d0aaa0e3409781c50b1e3f8c3e180390652068c00580dd177627cc602884f052e2bec5d28933010e249c41980af015615da0d1c12d22d904be09280bb071e15540974129824a02ec0048555000e0e3c094978b0b2e1bf4097c13f03de2e42094c12501760e3c0048555000e1bfc09f81ef181504961c7800922da034e372917481770e3c2aa8f7e810b16b434483150cb2197474084af2249020e0a686e50f9200e42f18129025e02140b881b70116020c05d894d12b262946fe40bb8e1e053413e87c90bc60514b4e9685082e0f6c1ee82351102231c05d868912be256c4ab88370e6e5a6ca9f40bb8b72197441f8832810b04a4387814d04fa1b943e480390bc62184432886325e205144ae883712fe5a743448737082e0f7c1ed83dd0b6616e432e865b0ef21dec6fe894b010a02ec41940cb897600e42f187c92c920ca419081931dd245fc8e79127029a1c3c0698667019622f445c814525e2215c46b895d12ee05c406e80df0822104c2d68737036e06e409280ab07be208c36e8779275d032e065969d2d0a0f641cb831306220a5c30241938dca33ecaf94179a3061c3c3e48ef10bd20ca4af9884f10aa21640a2895712c61334b428737245616b41ef875d10361e0c32d964c811f556c47b884911da225430882cb00c659e4acf85e52abe1a6c04741418596643209ac519032504663e4870f0e7625dc08c897a824f09f409a40ad8f921c3c0a6827d0c220b2c09380ad095e471c21d865d026b22fc1ff926e824f1f243728dfd129a254408cc14512ba5a741ff85ac802b21ac42c8171002a020c06c40c9a2fa082c7f640c78c1655d2004c47b0011006601f8018801317ec1708007000a0e0c1c78009258e4b140798315018e03241e486572692182424084af03e2297408c8c090a1e2a9c093911522c6118489a41278f9217a4167859307261cb428c931522190466898910f22d60bec8b640c98f3209fc1c6838305c217ec0048053258a03ac063831501e64b1c0038005071e072c32b986f26921ce40d186171c8e0f5c0da855f090228240ed80c912e612bc98986cf0a4a008c0b0883c81930874093821b028e150a063c2e10bf6002496292c7000e00141c1838f071a09fc3cc80fb15921904240806f026a031c1e389710ad21e9c2188598818f01bc36d831501f6031c2eb8141024d031e33286db062a12bc063851922a644bc17d910c818f45548b29177008e1974219406f88a60082004c4810011006601c80471e55002613f838d071e0e0c00385fb001201bc00c8adb00422b2432084bb15e6166425087b50bba2944393401984fe0e341c78383000e0b842fd800900de193c0108ac90c8215a425d80c70b322a5c064936507ae58d4a9d81190ba2129400c831c82330b84003834d2925031e25084310bb901be3cc800905c2001c1c1838d0396031c037809f0abe12ec0e6856303b657740b282e10bf64d24c3781cb31c6001c1c1838f071a09fc08c84230e7227ac14e85008233572c6d589730672377c413406f871a002408c80c90766031c2aa8007000a0e0c1c784bb02f24c2409f862900dd0326136822680df377c6d580a101920484683849304163f840378fe282f30b8400380c70bf64d24c3781cb00120e0c1c6827f053a05e20d5cc17132258c20bcc4bb0672572ca9289eb16b2199c0b2411985c217ec9a486570396638c003838304fe0f5c5a98de9049212ec1be8569167a0064065831c818f0b842fd81cb0012001c1c1838d097663241f7931704fe58d419580c71ca253d42cc40c787de632413f84bb2c6a0cac2918e51053a0462004c2e1000e002400c80c70639002612185fb05c2001c00485cb0ba22d4426d86cb02f1002600384bb0b02091412182370bf60b840028383071e0e3413f8e512c6a2d443388021035606d42af86f51bbe25cc00441ab85c217ec122800709761604121827f1ca2494c3af838b16a219c41c780212c6a0e0c91f81ab07ae07a41a6c01b063b0ce496841e9848608dc1008545146d06ae00384bb048a0b845a886eb0ce102b67fd820b23390026056800904161f8453a81ab12c225fc0d4c7c90bd228320c9c5ef029a1c3ca584127835244e2056d147225a576c89c40099fc61afc7e8400788d2001c16f86d0800f11a41c780ad00b6001c004800507063dfc7b38f6f1eda0f6cb4e88bd10ae12dc792831d1ccd02b61c780ad08d21804bd480008013064c00483a9024d07860f0950a801312cc040838f001200020e8c20b1d45064e2598081071e4cdc056c00115c2101a035d1471fa612fc86d4009a582101a003c2e1052e18041c1843f00d6031c0f494610ba60fca002c38d000a40fc003838f071a12cc0008e3f080d001e003800108d2016a003d337075100161c7838d208217a41a685510f92064c1fc8043000a2fc42d64005800a) (ReplayFast.packedGroup 6 0x12bc0078053000a0e0c897807322961f2432e870f087609f41a8968500260f7c1ee83d9082e178c2a9808512b225844af88f9110e211c4ab860d0c22182c70487370ef618b44a487f111ba23242ba83a52a7e624c0ce800301223dc2009c65d087609f438783512d39003e00584b500124542005c0090016003c8a180050012082c7ef400f8016014c2aa80050706178c007801304161f2400a84a700323fac7938fe90dca020a00cc475000a014c387814d0f92082c2f18fd70872183c093865d1fb10056002820b0aaa3cac1c18fe5001e014c2f18009071e02b42448ffb1f821b9416988a702320edc1dc851115ee2be2009c00b001e44e402985e30012155400280131e523fd401c84a70dca006c7f9809324d5004e02980090aaa00141c1803f0036004c00a86e5007e178c253806a802b129c8d7401388ea197421d85e300263e047c68f8b04fa1c3c9394013815e197421d803f0bc6004c8bd91a704fa05343878b2080271b940968aa0801f00242aa8007000a0e3400791a11ff23e44253803f01fa46cc00d812d015e01f406d400f800a001c1058fe080170064014800900163f7c0048555000e001401f80131f4247ec09684a723ea02bc06c8475109e003c8f54013800a002402983830f920ca4065801300b6021c427885510b205144ab8963002a11c42d64087865200242aa84f901b900562f487c90e1e1cdc070841707be5a1400a875d08265abc46c86e712be16b202dc4a72319005638780e107be105cb4287370eba207cb574013894e47ba005c02900a6155400283830bc6016c01f80150f920ca40658087032602d413e814d0e1e03841ee83df082e02ac00980a90176002c09580df0ef2049439b923b1b8904ae2f186e30ef6314c2d641258f92038420b83dd0e1e05342f1875d0ec60e74425873711be25fc4c0897925e2236c41b8171082626f431a400b837204ac00540df807e4ebc0db87f102e223a443288d7085e104a05dc60b0cb649ba055c00500a61f2419480e107be1c3c13e803f0bc6635c427885510b2255c43389630e6e0c1c2d687790ef61b7405540b5894e462a055c417000a05341ee8171106606dc0dc8061275d021e06583290f9200fc2f18087029a1c3c06f873701c2105c1ef80ab07ba02ecc6b8fcf1b8902ae3e4832901c20f7c20b85e30e1e00fc06f8737029a02ac05a80bb082623546e240e1af565a7205ac4150156004c2f187c90e1e00fc06f87370ef61de40a6827d06520f7c05d8dc5117a22e41a892f112ba16cc0b885ad016a237c4de40df865225fc4c0897b10ae236c4ae80df01ba104c2d680a910461b9442e40bb86521f2401f87790ef602ec0b8886510a6235c4ae80dd082616b436e842a81770ca40ca80bb04ba097c52480dc81770ca40e1886d1096250c05486dd19f6635a043c4a71f05005600a8555000e3df200ac00722d6001401f8007070604b400a84a7231e02bc06c884f001e11d48c44015825a00140298007029a002c00a84a722c500560dc81b7029a09f401f85e3087602bc00a80d912aa213c0a288332d3a5a140318061010e105c1ee8235118e0e94a9f87630c71016e0038fe1094e014c01487c90bc615541c1805b1e623cbc79386e50876197413e870f0d122564443860f08ea3cb202dcfdb00a600a43e485e307061b9402d8fe9010719743448959106a0b5c23a8fe680b71b9400280390052014c04188fb01760c5402d82d31f7d02ee3e486e50b5a258c46d9665082500a60048555000e00140148f291ff23fdc01c84a71fea006c7f9926d0127256441a82d708ea3fc2014c0090aaa001c002803f005246ec7c884a7236e006c8d9812d01ba02bc03ec84f001e11d48d54029894e001401f80090aaa00a48da8f8f236204b405780d9109e003c23a91a88053014c2f48005007e00242aa838308ea2b2c00d806b0dca3e348bd91af234e09f40a6870f005101ae6838aa12279006e2aa8007071e0c5402d82d31ede5acc035913e8033006c00c40298cba02bc307801511090066002838322f205347f78009233e001c8d085551f1200640298489233a1b9409688fb21e20b4c03e862505820e5c6e288bd10ae2844af9401b800a155400c8007071e0024110805307060e3413f80bb1fca3ffc79590010f9259241318ffd0a2212ec2448ffb0a9a1b940418a072bba23ec00d8029004605740b085cb1f820b4c16080930772038205dc0050aaa014c004800707060e3c1c680bb0756461425d814d0032088424491d3025a04bc3de812502ee291443084012d3d04967538511091e15e42a699430a0e281c2e8802902c20494138412f9d4e592413191d90a2215e42a699430a0e281c2e8802902c21294092c4d1099e1c8c5738af6817700142aa838f0012014c1c1838d01763e540bc91d081970ca432e80af24565264c6b40bb8652001c1c78009044200142aa801900a61f2419094391d4e0e0c25d848901963e4c7b486670a4615e42a684d1099e1bd4ca18507140e076c573850280a70e3c0929155071e451c1c78005000e002405d81250442014cc8988f710b23f8c1059177065257cc8b64053800e0e3c0048125044202ec02988ed0253260c8aa4053824a0e3c029915481a70b4c3a44053828a002409285550912014c00280bb00720e0c1c79137029a09f421b812f1066))))) (q (q (q (ReplayFast.packedGroup 6 0x1ceafb96651ade03c45e3819d126e21bc039808b033501ce06b96651ade20bc0788bc702c601cc2708cd725f635da0b1cd7b01e22f1c40e9537024b08c4a834073858a06d406b96651ade20bc0788bc72a6e64c427081911ad635dc3b986cb08ca632cca7812502c60ec4039945c833b26b46bd40d781ae35bc6bc80f100562f1a06bcd7901e22f1c974893912ce24dc4c484e51af60f1466b863301ae1fbc5a3419b878a335a0bcc629010905ce06783a882870d646e540418082050a084c35913f103c6b3280f102e6027c62583c91ade044c0718db304c205e40cd8da704f25c2449b8935123e21dc1dc8d83013e312c0ca841901c636cc13089d10d0e36dc2c68db10d021a144108b19162e15749fb8daf194650c44f484f103ca5f3422f845d09e6220c9af810902da20ea0cdc6d73162116c0718db31042044c95593f71b5e328c9a689370772247ca188d8282f303c40b983c902f10606343965481e3027c62580f126fe0f14139818126fe4bac6be80e31af219f43438d2301e6064e001833c8303335c0718d790c660d146bb811506b903c66b780f11b5e064c67b809f1896038c6d9881b0c660ab422d95250301064e1ac80e31b662c6458b809f1896048c162819304f204fc25784d8832709840cb875b10365c24a8d9451126e24cc03289891216065c3ad82612a36340c40d95352d7227dca28870d0c5e00e417196d881e3027c62580e32556000c0c983b504f203c46c1419399ee06060718db31b4e027c625826106c505e61988d4482e736d49bf8d7a82e3099c9a8413982722ec20b0c0a104b2095c5d8415dab9200ecaf0401b80360d7a0adc01b0919047e00d811e82af006c14f413780360efa013c01b004d04d600d8252825f006c260412b8036392a093c01b153d049600d852a8233006c55941118036276a087c01b02b5043600d810c8217006c59940fd80361c8a070c01b0c25037e00d8e8881bb006c2cf40db8036125206cc01b05b9034e00d825081970b1418140c986c21ca40b38082818f096ca3792bb283502ee64a80a118aa0c5a05ad0a5064a45ca058c01b071502b612a970681571d0c3a685dc8153255c4ae81a8813712bc84f4085858a0c0c04240939faa082c89c408f89361372043c55f0a15021600193bc8107000c1ca407daa4a275424840738d96549456e406b89ae52046f54061803a177418987b306fd016e17e83ef048611fa029d1690c1e455a020c00300360c5409b8113021e038c9008323131a06040208053004e0e1c18a92010226043c1218acc80a7006c5274041862a4804089810f0486010485090a7214a1b942f0991d00a60e9c1a94053826e3d348528111021e048c83b8a7701da00e40ab900c8083012c09b80411efa0c947b7404b8bda179c8b94041862a48044c685c90476012c02d804100c6014c87440418082012a02dc3150246018402d821721c50186192803b062a044c087824302461b9453b8df7323a44ec53d90da80b726342e4823b00a707b41da8352809745cc19291428083048cb7b401b8006006c2418e5b0082014c75e85e70eee0b541518421083a37d417383d7036a092a020c01b0902012c72d84ad09920d54020805b00360b541518421083a075c27783d680830b5402d8ebd0992387c3bb804080b7132470f801b05aa016c3c78ec50be212146fa8eb500c6135202dc05b00c20b946fa40618992387c16a806307223b142f884d51d69016e00d8421083a0f5c1c881850951014e240801a80531d740cd401b80363a9c20f823d048a108c7518e8b2b963abc02994612b320c347608e1f0cb217ac19480290652107c20e838d095a396c187826f081234da029c00309ea11cc70d401b8006014c174823d048a386c04d80cf044e0ccc00d405385d23a9c00184ad01362c4a014c227003702840e88e3e80331a841f84015a01e3d2c80b8487058e3cf2009cfe1025a45aa007c2e90671002e20c875d2d5d0026071809f184d001e2f4870f0072078492d86550f8a1efc476801311dd0016023851903c1000e2aa8007000a0e0c1c7800900a6000c8ff800b001e44c41c180050012014c0018007071e47fc0058555001e005402387c90a32644c4798957059216dc90281ba802b00142aa800900a6000c003838f23fe002c00783832259003ec8988f312ae23dc43588ed11de146438782c90f7e55f440981452d0a1d74aed819511d60954b4e81e3026a10dc0098f8f001e070c1f4886d018e14f2009c8eb2bb609540a2969d03c65a14387814d04fa14640238437001e0fa432f8887002606ac30583e4802701840588832801f1d7420c8195029a09f40238437119e234446688c3131208d44a58ed52c62042c30586dd0cb60d1c362400b871e0e0c00280070006014c005917d11d600248ff991311da0514b4e851911e6255c38783e30591002e0048007071e000c8ff8005322623cc4ab88f710d623b4489814500a6146402384470aaa0e0c09a8207232e3e1c00582090192023c25790ef0912034c29f854d144a464a005d91311e6255c47b886b11da051409a88350a32011c511817324b2051c0da91930a46002c00786550eee15a429f854d2b0e4622007c5230e0e1cac77193130aba32c2005c54b0e0e3b8c286858d1965000e0058003096a44e2001c00b096a001c8a9800b0aaa) (q (ReplayFast.packedGroup 6 0x14e81c80630a460164162800321420194253915f00a645b438c87912bbe12d48b58fdb035e0942029c00321420b247bb803900b20b1403184e91d6617c45258889111620d441b848122d211d48ab8053014e0572032d0390006428402c82c5229a019458f889111ea0a7c8a68059058a2c7c446895d05b6438c3cc80630a461c64aef98c322d644fc3de83252c0611ec8af853b016d019681c8003059208140578064814f5bfcac395cf2bfe1c2c384877b2aa61adc13740698e1e014a02cc0690972016403482c9090204fc0004069814e01a402c848100c621cc0eb93de814f0e34034c05909024534034851100c640e428c916d0e321e342fb80a6816f455c08d914c80b3016400180af85923ddc8b490a12b92224423a82ac80b301640348003207201968b490a10bce09dc1648e031eee455c03284390072018c2748eb32b920e240ae88891122222c12e816b036e20d4423883710660c6408080b7015e527202cc0032142035c0288059229a295cada40d7872245b40eb800300c605640348511070a063c898870f00a615342c7961e80a70b247bb91692142572444588371122211c44488350bce00ec13b8e0300c613a4759915700a60e2421c95912b9e57fc44383190ef21dec35d865d0cc625a2034c00301ae0b2470180692072035c078805900c614a40ac839103ae45b40c7913f0b2e344c3e494aa81e30b240a740d785923ddc03490390902453401e8391071a45b485094b511ee224c06b913f253a24f4a248e331fb6443c95983152a3e13ec15940d785923ddc8a6803d22d64a0c89f406980060b240348799214212048a69449256603c48508c9f1c6501a61648f77028e06e40db806309d23acc8b480032142035c0a8886722ae014cae4838909ee222441a95872b9e554c0838921124a485c43e80690261054616484750409053e0018204828f0b247bb80032142059c8b68147001a45a20a3c19d00c60b247bb8039029e219c0018175029a44c40a381e10a16054439282852566186c1d385dd070248cc1848a2883c3148c031419d8006059c8b690a105923ddc00691690bea17e48b5914d040e5ba20b3c14f10ce0b247bb803902ea05341c3913082a3157c612414f8006035e479888f05923ddc85080d72b920b4a06bd4b52299029e3a995df1a1a04da031c0030592018c053916d0a6a14441028063014e45b429c853502ce40e2053c0630592029c00190a101ae14dc81c8a4b0902380a06bc0030e52018c28882c90a6640e406b820481e30c2c98f40a78006224447a80630a220b247bb90a1007617c4053844f2299029e2978063a2ce0b247bb814f22da1c3400190a10076018c81c8517014e224447a950b229a12cc25384b508ea12048b5915f14b6014c53f40a780c640e400190a1029e45b41648a4b03c2380a031c2c91eee000c85080f122d257240789169029e45b48b382c91eee222444888f500c659ac8a64063828a459c0a7800301e2018c8b6870d087a0e1489898972d1a0e1489882c91c0645a485085f104ee12cc8b5913f295e1f241ef851d0ef611d4197819d04465c8a031c2c91c0645a47bb838500c618448b690a10be200ec13b870d087a44c4ae48151111220cc44a8145110e029c766968d0cb20bdc19f83d90626443a078c2c9000642840a7916d22ce12048a6851301e24acca2440f18006053c8b3916d0902453428990a10f320b6c719827d01c603c498f98e3067e07ba13ed14d214238cc0008c9e83c3120406b414f83c2459c1648f77072240e428a814f229a120425a838722d23f6c00181af14ae44c48508e0324f209f414988891122215c89184a722bd078616481e1072240e40018e030902059a0f0c1e1072240e20f0d16703c2453416682d3890245a2166c1e1229a000c85085e70a8212d40d742c98906077400f82df019631220f0d449000642820d7cfdb041644fa0b3c48701ae1e342fb914d22ce14540b390a128920b149599349014606ba06bc1670006035c2fa81af83c244fa06bd16d22ce121c7bb914d0bde1e6400190a10e1a14540a78629289206bcbdb9347058a0b1c04592b306d24d2489880d701c600841d38bd2855b45a447a914d2ab63dda14fd25b22d90a76459808284ff0e4401340058e1a001213cc243084e1bc40fa418b8092062a023c047008a5b2a138d53b1bc509be491894883a7074c639426daa4a27ea017c02f2d4a5aaa131c895028a3ae4a8141f586ee020a097c10b03ea04ba12bc3d5003d094e20494c084a317b4193830e84970b34035424591ea4b8a03cc0792b5d08f605187028087010c01e80491e4108e60cb971e844f1fb41a542218eba64c40ca82a52da900362f182cd0019087690080bb1cbd086e00e8620842f00ecc24420d83560d5a104d1b721623fd452d846f235d081e192913e83df0c5410641ed8a6607a6594976e83c3459c81c94af05e23f2a0e8c0c12a090496272881d01160494a9641c38ce603620ddc49d0d9d055e00e87a6805b0cfc01687e882571f543ed8157025506ae806903f064a40c207bc0f70109068e0d18b612135068e024804520650676850916922ae11ac7bb419b8c1e437a0c8c3a7150103862fb80e10bb9058e22d943081af4b54409878680e759946b783c900e501c6038833c80e703c45e382652cca35bc03983c71871) (ReplayFast.packedGroup 6 0x1b0a030c59516fe164c5d48821003a033c07580f92a82306ca33806102a3122c986892712662b92030c11d03e200cc0c681fb03ee0dcca6680610ea2020a07fc4e50b2603fa086d58b28324c3207fc59501fe122c5ce8b7f04b21b6c206849b17462e745bf8ba9181e4c3449788e927e103fe5ce84690b2a2dfc36180cf0b26161c5d49243174501a607f810d0b0e16340a880cf00d20ea45ca406982a2033c66880a104b613945268ccd093601a40f8994f0d96116c2328cc925c224dc49f891f11d250c4ac58cbf198620bc29681d9263611dc0e4415199a2028412d8151172a13945268ccd0936653c22d846519924b8449b893f123e23a4a18958b197e0ecc661415199a2331c050825b024614240b7817515f5043607f810d198653042c685c6821b03fc2c680ff021a161c663410d81fe04341e38c1c821b14440508cd128de24d443b8937123e096c53081b502de040c66083b30f7207fc9a198c91b1232fc1b98195073602042ae8e171992128425394310c86596a07fc0a1199603fc0868b950a1205442c98cc682a3038c666882103ca4d3449a887702e660ca086c10d036e3332086c0ff0d420434661933f198602841fd8cc1116a1ebc615859d15821ca43aa800f02e218a4562410d81fe1a8441480a104b629840868a4d26361b2c314828b122a003c06c875526a21ca4564410d814203fc0a88cc70d42332c12d810d02c60f1c60e85a31266249c0998cc90792003c40e8181116a05aa0c0c77307da32fc394824682d71a8441480db01b21eac3eb83f114c204020b1c16304b61f943d4856d0b4e330449b95af12325e02086c1630d4220a412d8a6102d6033c0c085a7138a24dc499879b0fda246449387e3267a1ca466494f90a42331422386cb318a12ec24e810c8303096c3f28e77255905ae0f2825b24d2083c3f2887482c705bca368c1c82a3164c07fcccb0b32028466880ff02461564664881704b6058c2728a4d199a01bc273872902a2003a0b1c25b102e169c49f88e92b16330c07f855919920ecc0b18cbe81ff1564664825b172a03fc65f92e1127e23a4ac5816b1985058e0d0841904b64b845448937020a041c48f8cbd198a60eca1840ff83421d9420c879d04b6038c666921d25c2147c5448cc5126e1ac407f891f02c6136a0b5c0e3199a048c28481e7197a106c35c816b077a003a0b5c2610a3e1d6c2ac8cc882cf638c4034151aa6a053e9a789ac828301bc5da859701cd012601e80491e9904fe01e81408037090400d41318092085a012c023004903be00e837881bb09ec0d340a586d25a8a03cc6e3038101a624d84fe801f063c0348d1d030231c400780791a32038c5d38ccf01aa54340a8407980d234740c08c71001e333c205881704b604fc34388a109be09cc684854703320d6408a92dd014a336406780ed046608a46788d1701de126c59f811d1201003e0c08c7100d2347403c8cf101ba34640b3879f03c6100c9f593c509ca033c33e800f1b4903760c7818118e201e467880691a3a0c545438a830db620bc35281bf2f4101e60c080691a3a31c403c971d19fd01e65418a87062a01e466c8331174e053c68c9489046e2a14234974512e223143d3407980d20604a33816a80d3037403481af1a3101a604f8079199e4bac67f80dd1a320604638825b03264a7c46f92c3017e509466c86b900d20d2415183d72e2a61ec1d787710dde0a82034c0bf284a336447188c311ce4bac67f8415013e30a4174930b26b261ec0ef836119ca0e7c0ca806880f3064c06e8d19030231c412d81b9174e228406a92e9139a24d449c8cff10ee485ca368131185208bcc198d110e9e01e20dcc0dd02aa34640c08c7104b60bd447493f325d633fa0c9c0dd02aa34640c08c7104b633c40f185931a22064c66783ff28662e9c04f8c2902de4d820c9c18118e233c406e8d1903722e9c974893f11d2064c1558cfe8327060463885931a2233c406e8d1903722e9c974893510ee1ab40f1946d185260cc06781928373164c6888cf1030231c404f92eb18524ddc67f41b789ca014a06ec1b7078e037467f41b7831e20a40db86a3037e2a140dc81c731a61d3c56441c7af161d043a541bf81c62e9c27092491a1106e6614818118e234440b7974b076633920dbc0e3174e06046388ccf01aa096ca2c8d0909c20e84a5941af9142014a0a8cd09105e05420c0c18100a5067e001819d81f60f820c0c18111423464a45818facca33fa0c0c0e31a32137c9f78d0882eb24dc49a886f10ee06fc116820e81bb05d44d486a11052038c5d38a8509c234240cf86cb263632b406e859701c231c424e840507f619ec667830519e105d641480e3174e530427081511a1105ae68e8cff2e3a31c20b3c331174d04fe205825b0d0e06043f6940c8083010409f415d905656bc3d687e282b3030402a41518d9608f4924414f90b64ba2058c6730cee02c202bc05100ae0f820a3d5b51e99046e1248b2a820319043e740f1838e073c0694043808655bc7a880371f65035e18a95b4816f1e34c6140af8b7608346cc87c9214e5ba48a940a783e613fc042873e813b47f4c3a84da80d30d0411a4065816a450a031c4b5094e082202cc09d02de013a029c0530902453402c800331324282029c0630006014c1c8838522da01a489840638006016416284751891))) (q (ReplayFast.packedGroup 6 0xc6718441126e114205bc563184d01362ac83c31a2900260628d1b102e00240268c6f04aa02dc67e83c9001e0bbc49b83b300061104671404d816e33f402683590389031605b92eb19f902e60b69297154102de212807e8163614c7bd40afb1ca48a4ab49058815714c42fb813701b9028e19a800a80bb000c02e4095839e09d202ec01d0016028c19a8301020202dc02d982d0126194c240802100ba015c04a834f2c9e03f4942946b062a16642be82ed1cbd025619e84af0129015e23d805703ae287cc1b8270812b0cf407c80951659017600580a332c9016e00586a5000600740058335067a024c366982d0c820174417838716b20e44071801d0602040402d8729062a18a425a80ab1cbe360410f8265002102ae07a8279023101760708003219100be06d80aa8023053c3c0400b805e02c4329800301c618a424380af0126028c0378a51090200440f696332816397c00580210ca6038cb19940b08f612043cc80030ad2017451f882f07ae02ec0d88dda80bb194c071963328165a240b4401188f612043248641014619445288003012602bc2438799005e02c400e8011097600844ea85690b322bcc07784a309421c9c126838500b902be049865300060f1c2438799005e02c40718629014619042af856300de058444f83b701720af40c182eb03a62c441e096db0f26349a017c6410ca602c401786290b2e000c051806f0ac6075c1db82bd0902121c0058083010e25cc057402f81461944001806f0902194c02984870f32522c2cb80e307ae5e4c0628391044a397c265802f0282022c0a38120818b028c328865329161e641eb9793000601bc23d84810c92014c2cb80e3003a18a472f8067018a04042c781bb027222c478b87290042112404140c586e2020c416874504e102be0578d58816f028c21640b180a6000c07180a308f601bc21689f12cca04e2037c65301c60c5460a920100de5a2474086cd305a2d6421680b1070e0fac05b82b3069e28bcb2780d304d258ca05bd201182a0c54037801d02d60402058d201182a0c540378e8131925a2436680e314a21c042ce920902b21664298802080df480460a83150ca6038c2e485c101621b1c33c98ab00de02dc346870109fe20bc19b849703560314b19815905820afc1cb89a7017644b489c9099245a23b40a298972d0a45044169146818b046460a406f862a3054363920131560e1c2e4865301c61c04417806f2c660564a6f81d12b7e046c18480bb0cca0862037c0e3003a30543638701105e0e1c037858f3096089402985d10b8212044b9847b0376031208dc6c70e0220bc90080b7182a0c54ac483eb31560e1c05886790b8205ac071801d0ca61c140378599318e01dcbf1836d01fa0f5a05bc315182a1b1c90098ab0182038c05b821529be058c04140b78d8e62ac18a89a72f8e480460a816b01822944922823b291202c400e865302360f5c0c38083141202da0b5c5d12d123a0492282431189058e9008c15062a0e1c0b185d10e2e5a2474081fd2489058e3c781628017024c1c380110ca61b6c2fb878f02a220b40d18e5f02d6426c819912f2302454c7b88e1321ba32dc48b8a6f001e204c3e188890cb6002c131416bab6a429c219809b8cba026a049c1511a1900460a88d0d02a217dc3c78391000620b460a80531cbe121c04995b5214e428c8068faf0bd614540084093982a426c8198fd50126454c7b8925d2b2657ca0b1c53131850546259800189f60002008d91311ee216410598d700220a9a043c563010d04ce79a85191eb103de16298e301ed03fe71580ba81bb1e346ff92b0814303fc61980dd1ab60984099875b02a2359405096131aad02860a88d65026603746ad80ff186609840b58d4b0b2a161c4d680a11abe24dc499879d03ca1414437891f11862624493970d261a058c0f2879d103a1d6c1308419143264c4a9f84450a3e131c1658347121105ae099881d01fe30cc13080dd1ab64a7c4718453131206b431497fe82a303746ad81330eb603fc61982610b2616344d68d571abe24dc48f8238826705ac6b140ff81fe02842b18d57013e2eec13280dd1ab604cc6b292e11266249c49b891f0ace358c3ad81730b1e357a07fc563013e2eec13280dd02663594970815103e62ab455480ff1abe126c36098c71a7904ce2cb80a101fe16346af40ff8ac6355c04f815103e62eec270826501fe079406e8d5b09d663e43ad929314d624dc499845b123e4b0c49395250a9215cc0998d250462266c113415182e203746ad85631aae0544050809f17760f546b1875b2e7e24dc499891f124e163c6af81730b2e35920b9c4eb0ac905460a88d6528da05c64d48d4a82a3158c6ab80dd1ab651bc49b898902a2358c3ad977a82a351bc49f88e92b160f546a540dd81ba157c61940dd81ba59940b940dd830205c40f9846500fa2eec0da855d1ac609840a88aad199a022c00f85971ece35942ac8d572c261ccc18f87eb0eae1d6464c863101b906060b88bbb0aba358c13096d11272485c0c08ccd011653a4a9641818aba358c5168173878a352a0b8c14302a305440b5d6650792352a0a8cd63014205440b798f9126e24fc43788e9253e352c0568163876634ca0a8c5591aad03fe2b38d6280c3161c03084e51745018636d80ff081a11a42ca84e516fe164c5d4806102a2) (q (ReplayFast.packedGroup 6 0x9c5bc416b804e273a0b4c0271395059e0138b9482cb009c5cb4163804e2e620b0c02716fd05660138b9c829f009c5b3414b804e2f620a4c0271735051e0138b6c8287009c5c14141804e2eaa09ec027178104e60138bcc826f009c5e24117804e2df208ac0271741044e0138bfe8223009c5f140ff804e2fa207ac02716c903ce0138b6881db009c5e540e5804e2daa071c02716f5037e0138ba881b7009c5e840d3804e2e2205fc02716c502ee0138bd4816b009c5e440ab804e2dba04fc02717c9025e0138bea80ff009c5f64069804e2e8a02bc02716ed01065f380278286009c1ac827f0081009e1bd84b506f6000c1ac804101b6531cbcd80e501da034c013813d0506015c1c3816480af0d64020802701a61e4404f80f48083027c020807f00060f5c034837b06b2531c02b80ab010a037c1d391fd027a2cd407984ab31ea10d404b40ab86f603cc03f80e331c6027c020837b0902015c1ac94c7003a000c1eb81512d12480472f80ab01fe0dbc1b680bf012e009452340ab80ae0d64a63804106f610d405d8097017e07e202bc359298e007404f804100fe000c1eb80b5074e0adc02b93173192045c05580012c9e06342cc40ab813e010403f83d7016a0e9c02b89a7003a0ae41ac94c7118a1774c64931702a2000c22c859880af027c020807f07ae02d415b800300d20dec088805701be03cca73809680af0e9c1ac979b003a038c000816700ae02aa088c09f008201fc1eb80b5075a000c034837b02a20d640718831066202ec09c8ddd2402120472f40df86b2377205ac11306b2531cbcd809f008201fc1eb837b1a8203ccb6240ab81c6638ca058e8114c901fe1bd80f306f601a43c883b9000605441ac807f06b612d40bf407f808201a406f80bb0772000c0a8805306b20444042986d1346229c03f87c901561b9426f80b51aa904461ac94c7118a00743ca87890f6e190c0e183f481bf000c1ac87991bb901061e4837b01e6000c1ac8273256e037ca638111096a12bc0a8804101c6638cb44847b0d51037e1bd8359256e09cc03483591696021425a82d080d30dec07980df06f612d402980e300120dec079806920ea045400189c8822b137c09b406986f603cc00180e502a2045403484af0296480206fc27301c6002402984df02a20d64bcd94c70082037c662413d86b2122204bc05301c6025a09cce810ce62fca09bc941080a33d2099c0210ad104ae11281e8816f02dc1a54127a2a61f248aa4123a14a41dc853909b0dca6432018c00f00ce4cfc018831f1a010486240811a800f1464003411f890e046e0a886fe821b1e7c12741098002021203fd52500fd04060808109058e032c7b8410982020b1c15180cb279a08fa080c0cb02020a8c96c90a9019604041518519257d04060998f5081b7036c17340f58a4e2bda078c13d029103bebfd8e2f08ad03862f6829481bb02f40f640db86b2034e00080268157038c0508cb9080a36fa02dc131052900ce23d807c805f0f84005401792e20f5a008c00307c100062fb878d003a00bc23d8481090e0044a3a805b0e861d140558391079600045838032800300bc1e283cb072202ac2fb801d0ca611ec008805b0e861c6c38b85d12a4a1914243848100021e3400b80d300fa5e9c10e40d3967601c41618334802f1d143a19475003a005c01940ab85c200ba02dc1bb09f9004602d802f0ca600443c687290c52014c60483cb00f6019c78b405b878a00ba023c047201d00be2fb878d00b620b400e802e80b702ac00e878d0c82016c0958469093e1be434a80e080b7036c2e880d30a623434005800307c203ec02d8599137e575206dc5f702ae14c4c66870081a7034c29880dd00060252069c01d0f1a00be095802f0c2e2944958402f803a02ac320802e8147000c19a409582a2028a019c82d0ad23b94126401181c602ac1ac8391038a000c0848481003a0e1c23d809f0f1a17dc3948629058a63dc16d83c5282e5e6ca6380e52fe600cc0b2882d262e5fc44e480112639015e32685f500ae17ec2e0861b0b2e0cf419a99092baa0d3c2c9858d01e61a34b398083012a05f410080f0812b049c08f82c10766025202bc3310bf217ec2fa981d050217042e184fd28165e2c01292332b5e0f442cb80530b260e9c1c989c700ae25ca05cc55d318d02ce02980d301b60f4c00480b917f60f5462c808b04ae0e4c1de8d8b0c0a01cc03f80b281b70f1c62c8dd101722fec1e2839300120ecc302808b1b16088403940d3acca36ca05cc0d3013e31646d9825f0172374c4128597195e4d3477d893e817336cc06d8123013e316418a80ef1b9e206412f842f11ce21e44708965017203d465740b98f3a206412f81e50812043492196150172084207ac01d088503be2c7858d3245036e0508db302864dd465740d384e613ec1ac80410662355a062cddd139102de1749618813b181403fc2bb00ea0272026c01d020100062408000801301fc0628009174a02dc613825d009a343c1e4800f07665b6c67140cdaf860f2400740c580fe0f240078d1b0b2e31bc0268d0f016e309c0b789b3032a033205bc04d1a1e00245d28265078e33f405b8d1b0ace003c4d68733126e262410983b719c502dea36807e809b02dc0628cfd0ac2003c004804d174903162b0800f0b26346c40b8009174a09941e38c270766) (ReplayFast.packedGroup 6 0x9c0388151004e060484e4183830612d47d7418380a6054401381830dca12d47ef418388ea02c40a884b51fbe3f5c60a846a81630544013805301623d3403884b51e4901c60a880cf064e01c20c0cdf9094e427a021d5b7008505860968052826300242728160804304c40294017802e008202cc01700b105f600b88448167005c0594009802e002207bc01701ed028600b80a082ab005c0aa4175802e0a6203dc01700f5013e00b804e82e7005c0c9416d802e063a0afc0170319055e00b81ca8267005c0c34131802e0602097c017085104ae00b934a8253005c0b64121802e35c207fc01701fd046e00b8ca48233005c6c240dd802e36f206bc0171b7502ee00b80ba816b005c05a40d1802e323a052c0171899026e00b8db880eb005c6df406b84d64272021c4a722c100f637280268077005c6d184e5033100e60018533007600e411280dc80730c5401d81510902000401c80271e9a426c08f803d0136498a01dc151004e014c23d8481000201d40218f4d2152426c7d792e311ee21644be9087067a005c029909b00fa199c730818680730c5439080270bda0c5401c81d5003e0b14147888b106e11f402995b5229238042439150806b054401d803500ea12d401c4035814a0a1c24180cb068600d40a8802701a20c9c05380a5050e120c0658151004e014c03580d0814b0a1c24180cb068600d40a8803b004e01444e48053014e1f243728cb680770e4401d8343065a45d487584832116455201dc15107222d7c03a8f7f00a200ec14a889111ea12d40944075814a01d4052802701ae0e443908f7f090245d4125805281af0e447f140a5850e305203ac075094e00e203ac05300721204143802700e21b943744071802e0cf4050404b864a44e201cc02700723dc403a8fd524ba224442b804b2296014c4be910d002e3f547b8805304964544143847b00e20e1419540758076009c2f48225095e03748a583150cba0a54446895d314244e201cc039044a035c06e404bab6e014a01cc287182a56d2013c027214e004c7be803903aa007c16284830235009e1c680388027000c013808130da004c8ad84750095004e03a90a7004e45cc009833a80eb009c040986d096a012e08d90a6804f00e4025838d214e12048a9803d004e144422588f7112648a4028c22500a20e3418a81732401012e2409153007a009c288844b11ee224c0258fe0804f000c2409153007a00048bb85ef089a23dc44990a7004e3f8428d9144804f429c01c989f004d012e0018001228a429c28d91768073012c8b98003214e00e4000917722a640fcb748c1502423df401c804b22e600048bb9153207e000c85389ff058e43a434696e9062a029489a8a2f00ea04640d0404b8072454c00190a7024261a4707403980060484853848130da012c8b9903f1efa00e449888891122222c0298835108e20dc6f2847522b504860ee8483003e0b7c85382c50237383c8a94017802e046a08fd0a721321f2485440bd8c22066a053c2c505be15ea005c0d309c21394650800b194900661e680030032115405e40198e8e047c1dc815100060c0c00c8ae300a6048425a908f094e3054053412182fe12242338182812b0254020410d8806043208fc151077502f60a89286804f009c0c280bc821705440e440fb8006593a073c25502e9024e16384e280db01b400d811a80db01b40c28083010e158c1e583b70006006c02984b512e605fc0c6406d8b2e06142b183cf00060544134938f067a3054050889f036e039a00dc3cf0036005e0a8801680370f2c00185970002061410181b51062072c049801b03ba157c2b1848100a64bcc07d806d12e503ee0c681891c25024e1e581cb076e00040c2855f0ac612040298605030e024c4b9401b87960edc134801b021604bc121880081df1394ca989dc812b13ac04f40938b1e141a037c81b0dd901b6285863d01050176934822f09850136272811080632314a668e42805f56349194025ada224dc4c488c3103a06541d18029019227d2010d525030500762cb8cda8017046c005811b00020074324804d08f606ea00ec6cb004a047c090801d00062cec0fa821a803b007408d401780022b2400b81cd0902008423d86490c82121c00e86530ca201740058003076e020c1f0833501f62cec15e808702be13140368598802f0004240802108f6192432084870f320074329862900a61b6c00b80030536011c099854f1592020cbb4984b0cb21b1c0be80d900ba002c04a806f105e0694ae5964f0b1e00bc709844d2b6a10cc47690bf21866164841402f953600c200bc0030c920074000802f0106005c3638157012a0dd436695d4805f000c01740178f32194c00b84810002008423d8270803b000424080210126192432081d701de089402884af003903be1c6802e808f062c0988046804f009c0954031804e00c202cc02700b1007600e80ee81bb009c06e4061804e0182053c027014d06ee00e81ba837f009c0e841b9804e07a20d8c01d157501de00e807680ab009c02a4067804e019a073c02701cd01b600e806c80f7009c03d404f804e013a0d7c027165106b60138896834f009ca6f41a1804e58ca0ccc0271b01064e01382ce831f009c520418d804e28820c3c0270725060e013840c8303009c0f9417d803a1ed20b9c0270e0905c60138b7282db)))) (q (q (ReplayFast.packedGroup 6 0xdc09b85670d72019c2d289332586249c2ae809f012a4d742b893cb133608bc1a5403780821e7426c95252556122c22d809f012a29c42b8822b00c9004e009803d00d5004e0098055006e01d403f807901de041c9fc8dac806f00dc01ec01b00ae0154045805309ca016201bc25b00262b9449a88772836052c00d80530ac201ec24d80b88027015c00d8151000e033c01b801300e2080c03780ff00a6158403d84df007a042c24d924f0902458203cc12f00ea01fca4b8d7480e301ac037c16100af015c03780710b1e04bcb2f93f9194101c603780570b1e046c6458105138501be02b806b8b1e034a02bc06b00fe2b9449b886f01fe096c00d85870aba014c026809f00ae0f3c018406b84b6006c02984e50b0e01d4059855d25c2026c49b886f00ae01661e780a48037014c00d80590236037440e80ff04ca01ec02a806b014a022ca4d80b30ab20c6c04d406b80aa63e449b8989076e0464222809d02f1016600d8007033e028200dc05509ca025c319807b0036019c0188059009a591c3ad8559013d016618f807f0b1a0104b2389ad0fd61d6c3ae89330b2e027c06d892701a61194a9d84e929ad006e02a84e5012e18cc410807b076e036c04e875d00b2034c00d808480b35914c7c4057832e05bc0de4055801206dc0ac405189ca35cc61b8125004a3354027c3b51ad100fe40e816f135a24dc49c886f1312259c056804f007e058c319836501ce1e0c19487ef00dd013e00482f3017500fe41080d509ca0172018c0312cca02aa018c007029e00fc018805702e2013c08b812900e206b4028814728ce0ecc07980e508361ae41e4805901c5014602781170062015c3ce8071017e06b4201981900f1013e03880bf0252006407198f9126e0f144c480f500aa0ecc072403f8b26045c03881ad0252001c0a7803f28ce03cc35c841b0062015c1e480e307660164072403f80e202fc12d81470b26045c0038071017e100c0a781510062015c09480a305d20234bf580c31c16539426f8710806301ac0a880890b1a045c03880bf009e126c08e81f1007e100c0a381ff2c32275cc64943700620a2422a80f9097500fe04481290b0e05c403880bf0b1a045c12d803f01e6106c04c80e325c21cccc0c8937126646543f5805081330f242c6811700e202fcb8e80aa811300fc2c68117011204a403880bf035a02340a387b903fe0fd4174946f12664b0c4eb80e5078a04a407986b901ea0a941a4408da8de24d44b288771266232c3cf840307ce040c06492f8811301c405f8253015500fe01f858d022d00fe01f93f9009d00fe03880bf04a602ac03880bf28de24d44b288771266232c0d6833f28ce051c06383fd1b4a040c1f382f91156022401f814d10d1022603880bf021a01e61e480e280e3001c0cf814e80d7001c0a74065b05e24aa02cc75d0a3d00a6b87875d08324ba449a8965126e2624461886f126620841d199312e9600a4b18870f029a02243179679113a226c9788957117605dc39d836b00f255aa02ac75d055d01464c486e50dbe0bfa025c007007a028201ac1dd003e014c00382df05b2032c0a8847d0906121c013806b014e1b94700895512a2224c4ae804b0b5a068c1c88035023d012e85d80070522048a021c48109060122019c5930b2e0164099400782a200cc021801f058a009c04c83150006480407481bf00a21a1c0038055000211b4032812d08fa068c02980bd02462a2c025405581d2000c90080c10361014607480032402030402183150066007c0df80990362000c0198043003e0b140138051064a120c4e4405181d2000c0198043003e0b140138051095611e4242909f00a64274046806480a300cc0018043003e0b1400381a3000211b409f40338162001e029831501d2000c9008113000e06fc021807102e600cc024400781d20c540898003240206fc06080550342014429981ab0a220574013811f0f923dbc89c80c528920bac0038a2f2259044e2ca805181d2014425a811280a301440744113804e010c038814501661a1c089415d804e000c8a383252151044e08981b70165051600181ab004e199419293aa827f048c029412d890602c2021c003025a0774021412d890204b4001800100a6054490083150066157c2b181331ca6020a096c18502a2000c18a8c15034e480201cc487007103a60018c1480fb268c0744071800601c418a85970b2606e4029815100fa04cc02c81aa80fb01c4257831502a21364096920114e601f2096c071096a164c0a8812d00a6009c05986e50b2e05b418a920100ca06fc060800104320574202804c825b01c425a83150b2e164c0dc81af0b1a0544515920112e606fc058c001009101c600181511829012600180438162014c0a880270086426c85286e500924b8c477883700e207ac54585ab0c1a182c0968729023d04b64098e5902a2009c3bf898512861f0c84c407180e202c40298151004e010c84d8f4d214a1b9409f907700924b8c4768145058a05fc9658397051a625c851854d02f61d2425e8911025a12bc7d740b1808605440138035008e02c40c08325018906060a8802700a61b9485d82951122222c47a883725c639d46fe85b3120d02c60218035008e0544013915125c623dc4498a27228501c6244804382a2009c02984750162060c03886e500864292038c12d02a2) (q (ReplayFast.packedGroup 5 0xa1c013915505523662007d1492c1e4372005c0850013002c1d9800b0792007c0078009003a067c01840098056007c00580070012139401483c9004a32fa014c3b300150096012800e8023519c008401d803a00a406f800909ca002c00f83c9001e00941d98ce68053007c130800b001200a40158039011a0524a33801108361ae47aa9655007a00dc1d98163004a1584007403d80121a0c33f946f126605ac0b488150f86250c1d9860d02c600943b094d48073007c014802b0012002c0308115076603340b140378012007c014802b001604540b78261102a4d3449a887702060524a3380110d7224cc9618399307a08bc05b80688057001c0b34029836e0022005c01f003a002c12f8009306a239c49d802b15f6037a00ec5970052007c2c983c90766003c01883c902aa0ecc1308009003a13940af979f02c500761e4800f0766000c0128ce102c6007401f80cf07c232fa018c131004a319200fc009036e00c200ec16f00b90046008801d0796007c00883cd0039007e01c8037003e01440904039935200dc272801f2cca048201bc0ed006e04e42cb814304b602d440d8011003a001c0a08297076a04f4c7c893708820f2c0184037806e00e40038140807300dc00f81372e3a050c0a880112a2a007201bc039006e06dc0684037803e00dcb8e8120806f007c01b88a30022007414b84e5007a01042b1805080834ba46b9893b09ca099440b87bd00220074ba480f10efa1f0c36e9399009d00f60a889e308a6018a01bc0070142228c690401f80220f1400e4011858a00a41e38029006e054400e83c90146007c4158011008203acaea947d2fde03dc06c401f803a007c01e801f006e00740408151000600440228001010a12d46974045800e047c25a95b5024e397a020c02902a2007441584ed2b5e1ebc0c88108807b04e40458c3c803f00a41e3803702a2007c00c8f3900063d340138007008a03848478891048a3dc201cc19f006f001c05081b7028100a6b32800a803b059400484e5003a26a4005401d803a01cc2b0800f02ca002427283b319a600a401b401d803a00de1e38c1e803b00dc0b2801d18c6002441084e502de09942d3893710de02b200ec59500e600741e38c1f0792003c46980378766334a00dc0930011006601c8013806a0122005c01b0032014c097803704ce004c2d28933124e006c005803d09ca01fc020981f0aba02542b0804c807b00dc005812f04ce004c2d28933124e006c03a80d7303e15742b0812a806f004c00d8055000e014c03d803704ca13942b38075014a1144045893710de1574a03809a806f12f409780ff00fe01042ca879d0222) (ReplayFast.packedGroup 4 0x3416d838508f60cfc1438035008e001c14d828f1112225444888f5003e003a006c01d001206d4003800b006a0a1c00c8047015e22444238151076e0f1c1c381db00da006cc8480a3303a00344cf834f2b3a4b2c07e815b021e080402f808f0ac602447a0817480370e1c00c8024801b00740048387006a0edc0a88007003202bc444889500160cfc143981d2b3a006c1c38019001900760058035050e0b9c0a88387056a181c00e83751c8600b4184815328f500760058287006a0e1c1c281510562001cace8973003900560a88035050e56d401480151c1a014c01587c9006605ca00bc01700a5006e80d87132cf23d02005c031006a0e140a88287070e0a6c003805b112223d4023800b005e11ec029801f1c263dc48a4801b21b9002e0188151004e00d41c28287070e0a6c003805b111e236400685110cca25cc14e800b145256741ec8037084a0f1c20780090f92268a01bc725010e002c00483d7026a021430f8ed080170edc1d3800a801b001c01a82871c662bfc03e8e752066454400681b5001100c60a88387070a0ed401882c5007200dc003897314521c94285977f0c8a19346188077004100e62888037800e0072018c035050e2a32015c0351f2e0b1c87f4029806a3242012c009000e158c043813a803f4b8c013401da892))) (q (q (ReplayFast.packedGroup 3 0x4001829b062a11ec051802500120f5c07d9721002a4acc13681330b2600ec72f4025810606d40438017003a43b400f400b8016047a011c33f005d008600590a4803f002c84d401d8016403200dc00b2151005e00590a2802b002c080900a801f002c84c400d878a0f1c004400b8032002c00980010105002e021800b02a2001c143800f08f65494006981d0041003600a800f001a0b143cc8157006a0e140038387050e054414d805b112223d4ace838112e6008ca5a8a2f1c250056007800d001611eca928387070a001c1db83a70029003e01a800d000e0a1c0d9400d80160034007847b002d003e1c381510016) (ReplayFast.packedGroup 2 0x54234829b1c26113c478895d11e6255c18a8027003606a400740098002020c00183c5004605f40089672800b004c243801900060674004801308d2028c326864505c2000424083b5010630c400e801f0036002c00280168013004c000848108d2000c0048777003a007c00d800b19d90026009848108d2)) (q (ReplayFast.packedGroup 1 0x14c02580210902000400f81a300364b8c28c88f311e202a400740058026002400283c70961002600283c9002612040018019008e001400680010012) (ReplayFast.packedGroup 0 0x28151004e000c0038019003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40059 : (runProg 6 (evenMask 217) (s40059,get4 s40059 0) p40059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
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
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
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
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h88 h90 h92 h94 h100 h102 h104 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s40059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3255 127),Z6999,(R u1 Z3 1)⟩,⟨Z669,Z4056,Z669,Z669⟩,⟨Z1509,Z4892,Z1509,Z1509⟩,⟨(R u113 Z2574 113),Z5994,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z141,Z3463,(R Z7181 u104 104),Z141⟩,⟨(R u113 (R u65 Z853 65) 113),Z4244,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5082,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2757,(R Z6268 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z302 15),Z3651,Z7361,(R u15 Z302 15)⟩,⟨Z1053,Z4488,Z1053,Z1053⟩,⟨Z2122,Z5267,Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u104 104),Z6600,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z495 90),Z3849,Z7591,(R u90 Z495 90)⟩,⟨Z1287,Z4752,Z1287,Z1287⟩,⟨(R u110 Z2330 110),Z5596,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6807 u94 94),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u63 (R u48 Z3272 48) 63),Z7072,(R u65 Z24 65)⟩,⟨(R u110 Z710 110),Z4100,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4926,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3512,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u100 Z186 100)⟩,⟨Z913,Z4290,Z913,Z913⟩,⟨(R u102 Z1905 102),Z5140,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z349,Z3721,(R (R Z7437 u94 94) u104 104),Z349⟩,⟨Z1086,Z4542,Z1086,Z1086⟩,⟨(R (R Z2162 u44 44) u46 46),Z5316,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u113 Z2955 113),Z6714,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3879,(R Z7695 u94 94),(R u15 Z531 15)⟩,⟨(R Z1363 u28 28),Z4777,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 (R (R (R Z2475 u44 44) u46 46) u47 47) 48),Z5700,(R u48 (R (R (R Z2475 u44 44) u46 46) u47 47) 48),(R u48 (R (R (R Z2475 u44 44) u46 46) u47 47) 48)⟩,⟨(R u63 Z3136 63),Z6881,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R (R Z7094 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z747 79),Z4144,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4988,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),(R (R Z6116 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,Z7269,(R u65 Z226 65)⟩,⟨Z967,Z4322,Z967,Z967⟩,⟨Z1980,Z5196,Z1980,Z1980⟩,⟨(R u63 Z2824 63),(R (R Z6394 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3765,(R (R (R Z7516 u24 24) u88 88) u94 94),(R (R Z403 u88 88) u104 104)⟩,⟨Z1141,Z4656,Z1141,Z1141⟩,⟨Z2203,Z5362,Z2203,Z2203⟩,⟨Z2997,Z6742,Z2997,Z2997⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3970,Z7735,(R (R Z589 u28 28) u44 44)⟩,⟨(R u92 Z1429 92),Z4800,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2526 113),Z5752,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3184,Z6922,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R Z7145 u104 104),(R u1 Z89 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4190,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1788 u36 36),Z5057,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2712 49),(R Z6192 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3615,(R (R Z7312 u24 24) u88 88),(R Z273 u38 38)⟩,⟨(R u92 Z1011 92),Z4424,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R u48 Z2039 48),Z5240,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2865,Z6534,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R (R Z7543 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1235,Z4732,Z1235,Z1235⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5411,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3031 63),(R Z6768 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4004,Z7768,(R u15 Z620 15)⟩,⟨Z1456,Z4851,Z1456,Z1456⟩,⟨(R u49 Z2542 49),(R Z5910 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u110 Z3220 110),(R (R Z6957 u24 24) u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3259 127),Z7026,(R u1 Z7 1)⟩,⟨Z683,Z4064,Z683,Z683⟩,⟨Z1516,Z4901,Z1516,Z1516⟩,⟨Z2594,(R Z6002 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z152,Z3488,(R Z7191 u94 94),Z152⟩,⟨Z876,Z4248,Z876,Z876⟩,⟨(R (R u100 Z1867 100) u104 104),Z5087,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2774 u38 38),Z6292,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3668,(R (R Z7398 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1064,Z4504,Z1064,Z1064⟩,⟨Z2131,Z5290,Z2131,Z2131⟩,⟨(R u49 Z2914 49),Z6628,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3860,Z7603,(R u90 Z502 90)⟩,⟨(R u90 Z1322 90),Z4757,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u110 Z2380 110),Z5629,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u92 Z3106 92),(R Z6829 u94 94),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3292 127),Z7076,(R u65 Z28 65)⟩,⟨(R u15 Z726 15),Z4118,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1628 u24 24) u28 28),Z4935,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2647,Z6068,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z195 1),Z3522,(R (R Z7214 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z926,Z4301,Z926,Z926⟩,⟨(R u102 Z1956 102),Z5147,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2797,(R (R Z6364 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z360,Z3735,Z7452,Z360⟩,⟨Z1096,Z4550,Z1096,Z1096⟩,⟨(R u108 Z2166 108),Z5340,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2965,(R Z6720 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z3883,(R Z7702 u94 94),(R u79 Z550 79)⟩,⟨(R u92 Z1370 92),Z4783,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z5729,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u63 Z3140 63),Z6891,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R Z7100 u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z751 79),Z4160,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5001,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2685 100),Z6136,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3579,Z7290,(R u65 Z238 65)⟩,⟨Z974,Z4342,Z974,Z974⟩,⟨Z1996,Z5202,Z1996,Z1996⟩,⟨(R u127 Z2837 127),Z6416,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3773,(R (R Z7522 u24 24) u88 88),(R u1 Z408 1)⟩,⟨(R Z1151 u24 24),Z4676,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5368,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u90 Z3006 90),Z6748,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u108 Z595 108),Z3980,Z7742,(R u108 Z595 108)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4810,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2530 113),Z5821,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3195,Z6936,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3418,(R Z7152 u104 104),(R u1 Z103 1)⟩,⟨(R u79 Z785 79),Z4202,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1798 100),Z5062,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2727 113),(R Z6208 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3619,(R (R Z7318 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1023,Z4444,Z1023,Z1023⟩,⟨Z2083,Z5247,Z2083,Z2083⟩,⟨Z2876,(R Z6541 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z460,Z3826,(R (R (R Z7549 u24 24) u88 88) u104 104),Z460⟩,⟨(R Z1259 u26 26),Z4736,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u108 Z2291 108) u112 112),Z5432,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3049 127),Z6783,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4020,Z7786,(R u15 Z631 15)⟩,⟨Z1471,Z4856,Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z5960,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3234 63),Z6963,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3264,Z7047,(R u1 Z12 1)⟩,⟨(R Z694 u46 46),Z4078,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1525 u26 26),Z4905,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2598 49),Z6024,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3495,Z7199,(R Z165 u36 36)⟩,⟨Z887,Z4262,Z887,Z887⟩,⟨Z1887,Z5120,Z1887,Z1887⟩,⟨(R Z2779 u38 38),Z6312,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3691,(R (R Z7405 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1074,Z4512,Z1074,Z1074⟩,⟨Z2136,Z5296,Z2136,Z2136⟩,⟨(R u49 Z2926 49),(R Z6652 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z512,Z3864,(R Z7612 u104 104),Z512⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4765,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u110 Z2384 110),Z5655,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z6837 u94 94),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3316 u112 112),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u65 Z32 65)⟩,⟨(R u15 Z735 15),Z4125,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u92 Z1651 92),Z4945,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2662,Z6080,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z206 1),Z3540,(R (R Z7241 u94 94) u104 104),(R u1 Z206 1)⟩,⟨Z948,Z4306,Z948,Z948⟩,⟨(R u102 Z1960 102),Z5176,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,(R (R Z6372 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z377 u24 24),Z3756,(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z377 u24 24)⟩,⟨Z1121,Z4628,Z1121,Z1121⟩,⟨(R u110 (R u108 Z2174 108) 110),Z5346,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨Z2976,(R Z6724 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),Z3902,(R Z7709 u94 94),(R u79 Z557 79)⟩,⟨Z1393,Z4788,Z1393,Z1393⟩,⟨(R u49 Z2512 49),Z5733,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3162 127),(R Z6906 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,(R Z7127 u94 94),(R u65 Z66 65)⟩,⟨(R u79 Z757 79),Z4172,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1737 u38 38),Z5029,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2691,Z6164,Z2691,Z2691⟩⟩,⟨⟨Z255,Z3595,(R Z7296 u94 94),Z255⟩,⟨(R (R Z992 u24 24) u28 28),Z4352,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2016,Z5207,Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z6448,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3795,(R (R Z7528 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1168,Z4700,Z1168,Z1168⟩,⟨(R u108 Z2219 108),Z5390,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z3011 90),Z6754,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u108 Z604 108),Z3984,(R Z7751 u104 104),(R u108 Z604 108)⟩,⟨(R u92 Z1437 92),Z4827,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u113 Z2534 113),Z5850,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3201 u46 46),(R (R Z6946 u24 24) u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,Z7162,(R u65 Z117 65)⟩,⟨(R u79 Z790 79),Z4210,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1809,Z5071,Z1809,Z1809⟩,⟨(R u113 Z2738 113),Z6236,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3635,(R Z7343 u94 94),(R u102 Z288 102)⟩,⟨Z1031,Z4460,Z1031,Z1031⟩,⟨Z2095,Z5256,Z2095,Z2095⟩,⟨(R Z2883 u24 24),Z6557,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z480 u26 26),Z3830,(R (R Z7556 u24 24) u88 88),(R Z480 u26 26)⟩,⟨(R u90 Z1265 90),Z4743,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5461,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u127 Z3062 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4038,(R Z7802 u104 104),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),Z4877,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2550 49),Z5970,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6983 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3268 63),Z7060,(R u65 Z20 65)⟩,⟨Z702,Z4094,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4918,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z6040,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3501,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u100 Z177 100)⟩,⟨(R u90 Z904 90),Z4270,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1896 u38 38),Z5131,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2788,Z6344,Z2788,Z2788⟩⟩,⟨⟨(R u79 Z341 79),Z3710,Z7413,(R u79 Z341 79)⟩,⟨Z1082,Z4527,Z1082,Z1082⟩,⟨Z2156,Z5310,Z2156,Z2156⟩,⟨(R u113 Z2946 113),Z6672,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3874,(R Z7688 u94 94),(R u15 Z524 15)⟩,⟨Z1355,Z4771,Z1355,Z1355⟩,⟨(R (R u110 Z2397 110) u112 112),Z5662,(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6847,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),Z4132,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4959,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),Z6104,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3557,Z7254,(R u1 Z213 1)⟩,⟨Z961,Z4311,Z961,Z961⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5191,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u63 Z2815 63),(R (R Z6378 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z390,Z3761,(R (R (R Z7512 u24 24) u88 88) u94 94),Z390⟩,⟨(R (R Z1126 u88 88) u94 94),Z4640,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 Z2178 108),Z5355,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2989 u26 26),(R (R Z6734 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z576,Z3946,(R Z7722 u94 94),Z576⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4794,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2519 49),Z5740,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3166 127),Z6914,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,Z7134,(R u65 Z70 65)⟩,⟨(R u15 Z761 15),Z4184,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1755 102),Z5039,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2700,(R (R Z6177 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z269 u38 38),Z3602,(R (R Z7307 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R u92 Z1004 92),Z4364,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R Z2027 u104 104),Z5220,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,(R (R Z6508 u94 94) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R (R Z7536 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R Z1177 u88 88),Z4724,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5402,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3023 63),Z6763,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u92 Z608 92),Z3992,Z7757,(R u92 Z608 92)⟩,⟨Z1447,Z4838,Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z5872,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u110 Z3211 110),(R (R Z6951 u24 24) u88 88),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R Z7177 u94 94),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4232,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1848 100),Z5076,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),(R Z6252 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3642,(R Z7351 u94 94),(R u102 Z292 102)⟩,⟨Z1046,Z4470,Z1046,Z1046⟩,⟨Z2107,Z5262,Z2107,Z2107⟩,⟨Z2896,Z6580,Z2896,Z2896⟩⟩,⟨⟨(R Z485 u26 26),Z3843,(R Z7578 u94 94),(R Z485 u26 26)⟩,⟨Z1273,Z4748,Z1273,Z1273⟩,⟨(R u110 Z2326 110),Z5491,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3073,(R (R Z6800 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z657 79),Z4046,(R Z7822 u104 104),(R u79 Z657 79)⟩,⟨Z1502,Z4882,Z1502,Z1502⟩,⟨(R u113 Z2570 113),Z5980,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3251 127),(R Z6990 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3256 127),Z7000,(R u1 Z4 1)⟩,⟨Z671,Z4058,Z671,Z671⟩,⟨Z1510,Z4893,Z1510,Z1510⟩,⟨(R u113 Z2576 113),Z5996,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z146,Z3464,Z7186,Z146⟩,⟨(R u113 (R u65 Z856 65) 113),Z4245,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5083,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2764,Z6272,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z305 15),Z3661,Z7375,(R u15 Z305 15)⟩,⟨Z1057,Z4492,Z1057,Z1057⟩,⟨Z2125,Z5285,Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6604 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z496,Z3854,Z7594,Z496⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4753,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2338,Z5601,Z2338,Z2338⟩,⟨(R (R Z3096 u28 28) u44 44),Z6810,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3273 63),Z7073,(R u65 Z25 65)⟩,⟨(R u110 Z712 110),Z4104,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4929,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6062,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3515,(R (R Z7209 u24 24) u88 88),(R u100 Z187 100)⟩,⟨Z917,Z4292,Z917,Z917⟩,⟨(R u102 Z1906 102),Z5141,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2794,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2794,Z2794⟩⟩,⟨⟨Z353,Z3722,(R Z7442 u94 94),Z353⟩,⟨Z1093,Z4544,Z1093,Z1093⟩,⟨(R u110 (R u108 Z2163 108) 110),Z5320,(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u113 Z2956 113),Z6715,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3880,(R Z7696 u94 94),(R u79 Z539 79)⟩,⟨(R Z1364 u28 28),Z4779,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 (R (R (R Z2476 u44 44) u46 46) u47 47) 48),Z5706,(R u48 (R (R (R Z2476 u44 44) u46 46) u47 47) 48),(R u48 (R (R (R Z2476 u44 44) u46 46) u47 47) 48)⟩,⟨(R u63 Z3137 63),Z6883,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,Z7097,(R u1 Z42 1)⟩,⟨(R u79 Z748 79),Z4146,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4991,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6120,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,Z7270,(R u65 Z227 65)⟩,⟨Z969,Z4326,Z969,Z969⟩,⟨Z1983,Z5197,Z1983,Z1983⟩,⟨(R u63 Z2826 63),(R (R Z6396 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3767,(R (R (R Z7519 u24 24) u88 88) u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨Z1142,Z4664,Z1142,Z1142⟩,⟨Z2204,Z5365,Z2204,Z2204⟩,⟨(R u90 Z2998 90),Z6745,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3974,Z7739,(R (R Z590 u28 28) u44 44)⟩,⟨(R u92 Z1430 92),Z4801,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u113 Z2527 113),Z5817,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3186,Z6929,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,Z7146,(R u1 Z91 1)⟩,⟨(R u15 Z766 15),Z4191,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),Z5058,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2717 49),Z6196,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z275,Z3616,(R (R (R Z7313 u24 24) u88 88) u104 104),Z275⟩,⟨Z1012,Z4426,Z1012,Z1012⟩,⟨Z2040,Z5244,Z2040,Z2040⟩,⟨Z2870,Z6536,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z452 65),Z3817,(R (R Z7544 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1247,Z4733,Z1247,Z1247⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5415,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3036 63),Z6769,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4006,Z7770,(R u15 Z621 15)⟩,⟨Z1464,Z4852,Z1464,Z1464⟩,⟨(R u49 Z2543 49),Z5918,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3225 u94 94),(R (R Z6958 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3260 127),Z7037,(R u1 Z8 1)⟩,⟨Z688,Z4072,Z688,Z688⟩,⟨Z1520,Z4902,Z1520,Z1520⟩,⟨(R u49 Z2595 49),(R Z6004 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z158,Z3489,Z7192,Z158⟩,⟨Z877,Z4250,Z877,Z877⟩,⟨Z1871,Z5091,Z1871,Z1871⟩,⟨(R Z2776 u38 38),(R (R Z6294 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3680,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u15 Z318 15)⟩,⟨Z1070,Z4506,Z1070,Z1070⟩,⟨Z2133,Z5291,Z2133,Z2133⟩,⟨(R u49 Z2917 49),(R Z6632 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3861,(R Z7605 u104 104),(R u90 Z504 90)⟩,⟨(R u90 Z1323 90),Z4760,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u110 Z2381 110),Z5635,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z6830 u94 94),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3294 127),Z7079,(R u65 Z29 65)⟩,⟨(R u15 Z727 15),Z4120,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1629 u28 28),Z4940,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2652,Z6070,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z199 1),Z3524,(R Z7238 u94 94),(R u1 Z199 1)⟩,⟨Z937,Z4302,Z937,Z937⟩,⟨(R u102 Z1957 102),Z5169,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2798 102),(R (R Z6366 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z364,Z3737,Z7478,Z364⟩,⟨Z1108,Z4552,Z1108,Z1108⟩,⟨(R u110 Z2168 110),Z5341,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z2966,Z6721,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),Z3885,(R Z7703 u94 94),(R u79 Z551 79)⟩,⟨(R u92 Z1375 92),Z4784,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2509 49),Z5730,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3151 127),Z6901,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3363,Z7101,(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z4164,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5005,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2687 100),Z6140,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,Z7291,(R u65 Z239 65)⟩,⟨Z980,Z4344,Z980,Z980⟩,⟨(R Z2001 u47 47),Z5203,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2840 127),(R Z6424 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3774,(R (R Z7523 u24 24) u88 88),(R u1 Z411 1)⟩,⟨(R Z1153 u24 24),Z4684,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5370,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3008,Z6749,Z3008,Z3008⟩⟩,⟨⟨(R u92 Z599 92),Z3981,Z7745,(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4811,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2531 113),Z5835,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3198 u46 46),Z6940,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R Z7156 u104 104),(R u1 Z104 1)⟩,⟨(R u79 Z786 79),Z4204,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1799 100),Z5065,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2731 113),Z6212,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3620,(R (R Z7319 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1025,Z4448,Z1025,Z1025⟩,⟨Z2084,Z5250,Z2084,Z2084⟩,⟨Z2880,(R Z6542 u104 104),Z2880,Z2880⟩⟩,⟨⟨Z463,Z3827,(R (R (R Z7550 u24 24) u88 88) u104 104),Z463⟩,⟨(R Z1260 u26 26),Z4738,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,Z5436,Z2295,Z2295⟩,⟨(R u127 Z3056 127),Z6790,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4024,Z7794,(R u15 Z632 15)⟩,⟨Z1490,Z4857,Z1490,Z1490⟩,⟨(R u49 Z2547 49),Z5962,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3237 63),(R Z6964 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z3265 63),Z7052,(R u1 Z14 1)⟩,⟨(R Z695 u46 46),Z4080,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1526 u26 26),Z4909,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2610 49),Z6028,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3496,Z7200,(R Z166 u36 36)⟩,⟨(R Z888 u26 26),Z4264,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1891,Z5125,Z1891,Z1891⟩,⟨Z2781,Z6320,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z334 79),Z3697,(R (R Z7408 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1075,Z4522,Z1075,Z1075⟩,⟨Z2144,Z5297,Z2144,Z2144⟩,⟨(R u49 Z2932 49),Z6668,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3866,Z7621,(R u15 Z513 15)⟩,⟨(R u90 Z1334 90),Z4766,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5656,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u108 Z3114 108),Z6842,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R (R Z7085 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z738 15),Z4126,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z4949,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2665,Z6094,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z207 1),Z3542,(R Z7245 u94 94),(R u1 Z207 1)⟩,⟨Z949,Z4308,Z949,Z949⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5177,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u63 Z2808 63),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3758,(R (R Z7498 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4632,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z5349,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨Z2977,Z6728,Z2977,Z2977⟩⟩,⟨⟨Z562,Z3914,(R Z7710 u94 94),Z562⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4791,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2514 49),Z5735,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3163 127),Z6907,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,Z7128,(R u65 Z67 65)⟩,⟨Z758,Z4178,Z758,Z758⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5033,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u100 Z2692 100),Z6168,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z259,Z3596,Z7297,Z259⟩,⟨(R u92 Z998 92),Z4358,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2022,Z5209,Z2022,Z2022⟩,⟨(R u127 Z2849 127),(R Z6496 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R (R Z7529 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1171,Z4704,Z1171,Z1171⟩,⟨(R u108 Z2223 108),Z5394,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3012,Z6756,Z3012,Z3012⟩⟩,⟨⟨(R u92 Z605 92),Z3986,(R Z7752 u104 104),(R u92 Z605 92)⟩,⟨(R u92 Z1438 92),Z4831,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2535 113),Z5851,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3203 u46 46),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3439,Z7171,(R u65 Z118 65)⟩,⟨(R u79 Z792 79),Z4212,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z5072,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3637,(R Z7345 u94 94),(R u102 Z289 102)⟩,⟨Z1032,Z4464,Z1032,Z1032⟩,⟨Z2096,Z5257,Z2096,Z2096⟩,⟨(R Z2884 u24 24),Z6564,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z482 u26 26),Z3831,(R (R Z7564 u24 24) u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1267 90),Z4744,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2317 u46 46) u47 47),Z5462,(R (R Z2317 u46 46) u47 47),(R (R Z2317 u46 46) u47 47)⟩,⟨(R u127 Z3063 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4039,Z7807,(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),Z4878,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2551 49),Z5972,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3248 127),(R Z6984 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3269 63),Z7062,(R u65 Z21 65)⟩,⟨(R u110 Z704 110),Z4095,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4920,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z6042,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3503,(R (R Z7205 u24 24) u88 88),(R u100 Z180 100)⟩,⟨(R u90 Z905 90),Z4272,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1899 102),Z5135,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2789 102),Z6348,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3716,Z7417,(R u79 Z343 79)⟩,⟨Z1083,Z4528,Z1083,Z1083⟩,⟨(R (R Z2157 u44 44) u46 46),Z5311,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u113 Z2947 113),Z6702,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3875,(R Z7689 u94 94),(R u15 Z525 15)⟩,⟨Z1356,Z4772,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5680,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3124,(R Z6863 u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R (R Z7089 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z744 79),Z4138,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4963,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),Z6108,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z218,Z3559,Z7255,Z218⟩,⟨Z964,Z4312,Z964,Z964⟩,⟨(R (R u102 Z1973 102) u104 104),Z5192,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2820 63),(R (R Z6380 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3762,(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z400 u88 88)⟩,⟨(R Z1127 u94 94),Z4644,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u110 Z2180 110),Z5356,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R Z2990 u26 26),Z6735,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z586 u28 28),Z3950,(R Z7730 u94 94),(R Z586 u28 28)⟩,⟨(R u92 Z1425 92),Z4796,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2520 49),Z5744,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3175,Z6916,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,Z7135,(R u65 Z71 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4186,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1765,Z5040,Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3604,(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z270 u38 38)⟩,⟨(R u92 Z1005 92),Z4366,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R Z2028 u104 104),Z5221,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,(R Z6512 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z3811,(R (R Z7537 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R Z1179 u88 88),Z4726,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2271 108),Z5405,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3024 63),Z6764,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z3998,Z7758,(R u108 (R u92 Z610 92) 108)⟩,⟨Z1452,Z4843,Z1452,Z1452⟩,⟨(R u113 Z2539 113),Z5886,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3214,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z7178,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4234,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5077,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2750,Z6256,Z2750,Z2750⟩⟩,⟨⟨(R u102 Z293 102),Z3644,Z7354,(R u102 Z293 102)⟩,⟨Z1048,Z4472,Z1048,Z1048⟩,⟨Z2108,Z5263,Z2108,Z2108⟩,⟨(R Z2906 u104 104),Z6594,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z486,Z3845,(R (R Z7581 u94 94) u104 104),Z486⟩,⟨Z1274,Z4749,Z1274,Z1274⟩,⟨(R u110 Z2327 110),Z5492,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3082,(R (R Z6803 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z658 79),Z4048,(R Z7830 u104 104),(R u79 Z658 79)⟩,⟨Z1503,Z4886,Z1503,Z1503⟩,⟨(R u113 Z2571 113),(R Z5988 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3252 127),(R Z6994 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3257 127),Z7010,(R u1 Z5 1)⟩,⟨Z676,Z4060,Z676,Z676⟩,⟨Z1514,Z4895,Z1514,Z1514⟩,⟨(R u113 Z2577 113),Z5998,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z147,Z3465,Z7187,Z147⟩,⟨(R u113 (R u65 Z857 65) 113),Z4246,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1860 100),Z5085,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2766,Z6284,Z2766,Z2766⟩⟩,⟨⟨(R u15 Z308 15),Z3663,(R Z7380 u104 104),(R u15 Z308 15)⟩,⟨Z1058,Z4496,Z1058,Z1058⟩,⟨Z2128,Z5286,Z2128,Z2128⟩,⟨(R (R Z2911 u88 88) u104 104),Z6608,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z497 90),Z3858,Z7595,(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4755,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2347,Z5605,Z2347,Z2347⟩,⟨(R (R Z3097 u28 28) u44 44),Z6815,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 (R u48 Z3274 48) 63),Z7074,(R u65 Z26 65)⟩,⟨(R u110 Z715 110),Z4112,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1606,Z4930,Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6064,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z188,Z3517,(R (R Z7212 u24 24) u88 88),Z188⟩,⟨Z922,Z4294,Z922,Z922⟩,⟨Z1923,Z5145,Z1923,Z1923⟩,⟨(R u102 Z2795 102),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z354,Z3724,Z7445,Z354⟩,⟨Z1094,Z4546,Z1094,Z1094⟩,⟨(R u108 Z2164 108),Z5324,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2958 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3881,(R Z7697 u94 94),(R u79 Z543 79)⟩,⟨(R Z1366 u28 28),Z4781,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),Z5707,(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48)⟩,⟨(R u63 Z3138 63),Z6884,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3353,Z7098,(R u1 Z43 1)⟩,⟨(R u79 Z749 79),Z4148,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4995,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2683 100),(R Z6128 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3577,(R Z7275 u104 104),(R u65 Z232 65)⟩,⟨Z970,Z4328,Z970,Z970⟩,⟨Z1989,Z5200,Z1989,Z1989⟩,⟨Z2829,(R (R Z6398 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3769,(R (R (R Z7520 u24 24) u88 88) u94 94),(R (R Z405 u88 88) u104 104)⟩,⟨Z1145,Z4668,Z1145,Z1145⟩,⟨(R (R Z2210 u44 44) u47 47),Z5366,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u90 Z3001 90),Z6746,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3976,Z7740,(R (R Z591 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4802,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2528 113),Z5818,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3188,(R (R Z6932 u24 24) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3415,Z7149,(R u1 Z92 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4192,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1796 100),Z5060,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),Z6200,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3617,(R (R Z7314 u24 24) u88 88),(R u102 Z277 102)⟩,⟨(R u92 Z1016 92),Z4428,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R u48 Z2050 48),Z5245,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2871,Z6538,Z2871,Z2871⟩⟩,⟨⟨Z455,Z3820,(R (R Z7545 u24 24) u88 88),Z455⟩,⟨Z1248,Z4734,Z1248,Z1248⟩,⟨(R u108 Z2284 108),Z5416,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3037 63),(R Z6772 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4008,(R Z7776 u104 104),(R u15 Z622 15)⟩,⟨Z1465,Z4853,Z1465,Z1465⟩,⟨(R u49 Z2544 49),Z5954,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3232 63),Z6961,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3261 127),(R (R Z7039 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z692,Z4074,Z692,Z692⟩,⟨(R Z1521 u26 26),Z4903,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2596 49),Z6008,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3491,(R Z7195 u104 104),(R Z163 u36 36)⟩,⟨(R Z885 u26 26),Z4254,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1885,Z5095,Z1885,Z1885⟩,⟨(R Z2777 u38 38),(R (R Z6296 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3684,(R (R Z7401 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1071,Z4508,Z1071,Z1071⟩,⟨Z2134,Z5292,Z2134,Z2134⟩,⟨(R u49 Z2920 49),(R Z6646 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3862,Z7609,(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z4761,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5640,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u108 Z3111 108),(R (R Z6832 u94 94) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3295 127),Z7081,(R u65 Z30 65)⟩,⟨(R u15 Z731 15),Z4122,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),Z4941,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,(R Z6074 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z200 1),Z3525,(R Z7239 u94 94),(R u1 Z200 1)⟩,⟨Z940,Z4303,Z940,Z940⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5171,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u102 Z2799 102),(R (R Z6368 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z366,Z3739,(R (R (R Z7490 u24 24) u88 88) u94 94),Z366⟩,⟨Z1109,Z4621,Z1109,Z1109⟩,⟨(R u110 Z2169 110),Z5344,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z2968,Z6722,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z555 79),Z3886,(R Z7704 u94 94),(R u79 Z555 79)⟩,⟨(R u92 Z1376 92),Z4786,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2510 49),Z5731,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3152 127),Z6902,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3366,Z7104,(R u65 Z63 65)⟩,⟨(R u79 Z754 79),Z4168,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5009,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2689 100),(R Z6144 u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z244,Z3591,Z7292,Z244⟩,⟨Z986,Z4348,Z986,Z986⟩,⟨(R Z2002 u47 47),Z5205,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2841 127),Z6428,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3793,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u1 Z414 1)⟩,⟨(R Z1154 u24 24),Z4688,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2217 108),Z5371,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z3009 90),(R (R Z6750 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z3982,Z7747,(R u108 (R u92 Z601 92) 108)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4812,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2532 113),Z5836,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3199,Z6944,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R Z7157 u104 104),(R u65 Z115 65)⟩,⟨(R u79 Z787 79),Z4206,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1800 100),Z5066,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2732 113),Z6228,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3632,Z7322,(R u102 Z286 102)⟩,⟨Z1026,Z4450,Z1026,Z1026⟩,⟨Z2087,Z5251,Z2087,Z2087⟩,⟨(R Z2881 u24 24),(R Z6544 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z470,Z3828,(R (R (R Z7551 u24 24) u88 88) u104 104),Z470⟩,⟨(R u90 Z1262 90),Z4739,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2312,Z5447,Z2312,Z2312⟩,⟨(R u127 Z3057 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4028,(R Z7797 u104 104),(R u15 Z634 15)⟩,⟨Z1491,Z4858,Z1491,Z1491⟩,⟨(R u49 Z2548 49),Z5964,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3238 63),Z6969,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3266 63),(R (R Z7054 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z696 u46 46),Z4092,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4910,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6032,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3498,Z7201,(R Z167 u36 36)⟩,⟨(R Z889 u26 26),Z4266,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1893 u38 38),Z5127,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2782 102),Z6328,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3706,(R (R Z7409 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1076,Z4524,Z1076,Z1076⟩,⟨Z2145,Z5300,Z2145,Z2145⟩,⟨(R u113 Z2940 113),Z6669,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3868,Z7622,(R u15 Z518 15)⟩,⟨(R (R u90 Z1339 90) u94 94),Z4768,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5660,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u92 Z3115 92),Z6845,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R (R Z7086 u24 24) u88 88),Z35⟩,⟨(R (R u15 Z741 15) u47 47),Z4127,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1659,Z4951,Z1659,Z1659⟩,⟨(R Z2668 u36 36),Z6096,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3543,(R Z7246 u94 94),(R u1 Z211 1)⟩,⟨Z950,Z4309,Z950,Z950⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5180,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u63 Z2811 63),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z379 u24 24),Z3759,(R (R Z7499 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4637,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u108 Z2176 108),Z5351,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2979,Z6731,Z2979,Z2979⟩⟩,⟨⟨Z565,Z3915,(R (R Z7715 u94 94) u104 104),Z565⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4792,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2515 49),Z5736,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3164 127),(R Z6910 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3376,Z7129,(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4180,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5036,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2693 100),Z6172,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z261,Z3598,Z7304,Z261⟩,⟨Z999,Z4360,Z999,Z999⟩,⟨(R Z2024 u104 104),Z5211,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6500 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R (R Z7530 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1174,Z4706,Z1174,Z1174⟩,⟨(R u108 Z2224 108),Z5396,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3018,(R Z6757 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z606 108),Z3988,(R Z7753 u104 104),(R u108 Z606 108)⟩,⟨(R u92 Z1439 92),Z4835,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2536 113),Z5852,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3208,(R (R Z6949 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,Z7173,(R u65 Z126 65)⟩,⟨(R Z810 u112 112),Z4224,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5073,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2743 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z290,Z3639,(R (R Z7346 u94 94) u104 104),Z290⟩,⟨Z1038,Z4466,Z1038,Z1038⟩,⟨Z2099,Z5260,Z2099,Z2099⟩,⟨(R Z2885 u24 24),Z6566,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z483 u26 26),Z3832,(R (R Z7565 u24 24) u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1268 90),Z4745,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5463,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3068,(R (R Z6798 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),Z4040,Z7815,(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),Z4880,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2568 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),(R (R Z6985 u94 94) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 (R u48 Z3270 48) 63),Z7067,(R u65 Z22 65)⟩,⟨(R u110 Z706 110),Z4096,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4921,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z6044,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3505,(R (R Z7206 u24 24) u88 88),(R u100 Z183 100)⟩,⟨(R u90 Z907 90),Z4284,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1900 102),Z5136,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,(R (R Z6350 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z344 79),Z3718,Z7422,(R u79 Z344 79)⟩,⟨Z1084,Z4532,Z1084,Z1084⟩,⟨(R (R Z2158 u44 44) u46 46),Z5312,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u113 Z2952 113),Z6712,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z529 15),Z3877,(R (R Z7690 u94 94) u104 104),(R u15 Z529 15)⟩,⟨Z1357,Z4773,Z1357,Z1357⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5684,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3127 63),(R Z6866 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,(R (R Z7092 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z745 79),Z4140,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4965,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6112,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3560,Z7256,(R u65 Z221 65)⟩,⟨Z965,Z4318,Z965,Z965⟩,⟨Z1977,Z5193,Z1977,Z1977⟩,⟨(R u63 Z2821 63),(R (R Z6390 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3763,(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z401 u104 104)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4648,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u110 Z2181 110),Z5360,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R Z2991 u26 26),Z6738,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z587 u44 44),Z3954,Z7733,(R Z587 u44 44)⟩,⟨(R u92 Z1427 92),Z4797,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2524 49),Z5750,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3177,Z6917,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z87,Z3397,Z7139,Z87⟩,⟨(R u15 Z763 15),Z4188,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1782,Z5041,Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R (R Z6180 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3613,(R (R Z7310 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1006,Z4368,Z1006,Z1006⟩,⟨Z2029,Z5236,Z2029,Z2029⟩,⟨Z2860,(R Z6528 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R (R Z7538 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R Z1180 u88 88),Z4728,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5407,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3025 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4000,Z7766,(R u108 (R u92 Z611 92) 108)⟩,⟨Z1453,Z4847,Z1453,Z1453⟩,⟨(R u113 Z2540 113),Z5890,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u110 Z3215 110),(R (R Z6953 u24 24) u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z7179,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4236,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5080,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2753,Z6260,Z2753,Z2753⟩⟩,⟨⟨Z294,Z3645,Z7356,Z294⟩,⟨Z1051,Z4482,Z1051,Z1051⟩,⟨Z2119,Z5265,Z2119,Z2119⟩,⟨(R Z2907 u88 88),Z6596,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u90 Z488 90),Z3847,(R Z7586 u94 94),(R u90 Z488 90)⟩,⟨Z1277,Z4750,Z1277,Z1277⟩,⟨(R u110 Z2328 110),Z5493,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3092 u44 44),(R (R Z6804 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4050,Z7841,(R u79 Z659 79)⟩,⟨Z1504,Z4887,Z1504,Z1504⟩,⟨(R u113 Z2572 113),Z5990,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),Z6995,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3258 127),(R Z7020 u104 104),(R u1 Z6 1)⟩,⟨Z677,Z4062,Z677,Z677⟩,⟨Z1515,Z4897,Z1515,Z1515⟩,⟨Z2593,Z6000,Z2593,Z2593⟩⟩,⟨⟨Z149,Z3467,(R (R Z7188 u24 24) u88 88),Z149⟩,⟨Z864,Z4247,Z864,Z864⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5086,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2768,Z6288,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z309 15),Z3665,Z7387,(R u15 Z309 15)⟩,⟨Z1063,Z4502,Z1063,Z1063⟩,⟨Z2130,Z5289,Z2130,Z2130⟩,⟨Z2912,Z6622,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z499 90),Z3859,Z7596,(R u90 Z499 90)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4756,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5625,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u108 Z3105 108),Z6816,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3291 127),(R Z7075 u104 104),(R u65 Z27 65)⟩,⟨(R Z718 u94 94),Z4116,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1627 u24 24) u28 28),Z4934,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2645,Z6066,Z2645,Z2645⟩⟩,⟨⟨Z194,Z3521,(R (R Z7213 u24 24) u88 88),Z194⟩,⟨Z925,Z4296,Z925,Z925⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5146,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u102 Z2796 102),(R (R Z6362 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z357,Z3733,(R Z7446 u104 104),Z357⟩,⟨Z1095,Z4548,Z1095,Z1095⟩,⟨(R u108 Z2165 108),Z5326,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2961,Z6718,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z545 79),Z3882,(R (R Z7698 u94 94) u104 104),(R u79 Z545 79)⟩,⟨(R u92 Z1369 92),Z4782,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u48 (R (R Z2478 u46 46) u47 47) 48),Z5725,(R u48 (R (R Z2478 u46 46) u47 47) 48),(R u48 (R (R Z2478 u46 46) u47 47) 48)⟩,⟨(R u63 Z3139 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,Z7099,(R u1 Z44 1)⟩,⟨(R u79 Z750 79),Z4158,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z4999,Z1712,Z1712⟩,⟨Z2684,Z6132,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z237 65),Z3578,Z7282,(R u65 Z237 65)⟩,⟨Z973,Z4340,Z973,Z973⟩,⟨Z1990,Z5201,Z1990,Z1990⟩,⟨(R u127 Z2834 127),(R (R Z6400 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3771,(R (R (R Z7521 u24 24) u88 88) u94 94),Z406⟩,⟨Z1148,Z4672,Z1148,Z1148⟩,⟨(R (R Z2211 u44 44) u47 47),Z5367,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u90 Z3004 90),Z6747,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u92 Z594 92),Z3978,(R Z7741 u104 104),(R u92 Z594 92)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4806,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2529 113),Z5820,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3190,(R Z6935 u94 94),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,Z7151,(R u1 Z101 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4194,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u100 Z1797 100),Z5061,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2724,Z6204,Z2724,Z2724⟩⟩,⟨⟨Z281,Z3618,(R (R Z7317 u24 24) u88 88),Z281⟩,⟨(R Z1019 u88 88),Z4440,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5246,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2873,Z6540,Z2873,Z2873⟩⟩,⟨⟨Z459,Z3823,(R (R (R Z7546 u24 24) u88 88) u104 104),Z459⟩,⟨(R Z1256 u26 26),Z4735,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5417,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3045 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4018,(R Z7781 u104 104),(R u15 Z630 15)⟩,⟨Z1470,Z4854,Z1470,Z1470⟩,⟨(R u49 Z2545 49),Z5956,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3233 63),Z6962,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3263 127),Z7043,(R u1 Z10 1)⟩,⟨(R Z693 u46 46),Z4076,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1522 u26 26),Z4904,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2597 49),Z6022,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3493,Z7196,(R Z164 u36 36)⟩,⟨(R Z886 u26 26),Z4256,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1886,Z5099,Z1886,Z1886⟩,⟨(R Z2778 u38 38),Z6300,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3690,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u79 Z328 79)⟩,⟨Z1072,Z4510,Z1072,Z1072⟩,⟨Z2135,Z5295,Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R Z6648 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z507,Z3863,Z7610,Z507⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4762,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5652,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u92 Z3112 92),(R Z6836 u94 94),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3299 127),(R (R Z7082 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z732 15),Z4124,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1631 u24 24) u28 28),Z4944,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2658,(R Z6076 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3536,(R Z7240 u94 94),(R u1 Z201 1)⟩,⟨Z941,Z4304,Z941,Z941⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5175,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2801,(R (R Z6370 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z371,Z3741,(R (R Z7491 u24 24) u88 88),Z371⟩,⟨Z1112,Z4624,Z1112,Z1112⟩,⟨(R u110 (R u108 Z2173 108) 110),Z5345,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨Z2971,Z6723,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z556 79),Z3898,(R (R Z7705 u94 94) u104 104),(R u79 Z556 79)⟩,⟨(R u92 Z1377 92),Z4787,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u49 Z2511 49),Z5732,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3154 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,Z7106,(R u65 Z64 65)⟩,⟨(R u79 Z755 79),Z4170,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1736 u36 36),Z5011,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2690 100),Z6148,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z247,Z3593,(R (R Z7293 u24 24) u88 88),Z247⟩,⟨(R (R Z991 u24 24) u28 28),Z4350,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z2015,Z5206,Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6444,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3794,(R (R Z7525 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1167,Z4692,Z1167,Z1167⟩,⟨(R u108 Z2218 108),Z5372,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3010 90),(R Z6753 u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u92 Z603 92),Z3983,(R Z7748 u104 104),(R u92 Z603 92)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4826,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2533 113),Z5844,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3200 u46 46),Z6945,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,Z7160,(R u65 Z116 65)⟩,⟨(R u79 Z789 79),Z4208,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1808,Z5070,Z1808,Z1808⟩,⟨(R u113 Z2733 113),Z6232,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z287,Z3633,Z7330,Z287⟩,⟨Z1027,Z4452,Z1027,Z1027⟩,⟨Z2089,Z5255,Z2089,Z2089⟩,⟨(R Z2882 u24 24),Z6548,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z472,Z3829,(R (R Z7554 u24 24) u88 88),Z472⟩,⟨(R u90 Z1264 90),Z4740,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2313,Z5457,Z2313,Z2313⟩,⟨(R u127 Z3061 127),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4032,(R Z7800 u104 104),(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),Z4876,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2549 49),Z5968,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3241 63),(R Z6982 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 (R u48 Z3267 48) 63),Z7058,(R u65 Z19 65)⟩,⟨(R Z697 u46 46),Z4093,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4914,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6036,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3500,(R (R Z7202 u24 24) u88 88),(R u100 Z174 100)⟩,⟨(R u90 Z901 90),Z4268,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1894 u38 38),Z5130,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2787 102),Z6342,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3708,(R (R Z7410 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1081,Z4525,Z1081,Z1081⟩,⟨Z2146,Z5305,Z2146,Z2146⟩,⟨(R u113 Z2943 113),Z6670,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3873,Z7630,(R u15 Z519 15)⟩,⟨Z1341,Z4769,Z1341,Z1341⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5661,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6846,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,(R (R Z7087 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z742 79),Z4130,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4955,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),Z6100,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z212 1),Z3553,Z7251,(R u1 Z212 1)⟩,⟨Z960,Z4310,Z960,Z960⟩,⟨(R u102 Z1969 102),Z5190,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3760,(R (R Z7500 u24 24) u88 88),Z380⟩,⟨(R Z1125 u88 88),Z4638,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2177 108),Z5352,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2987 u26 26),Z6733,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z567,Z3930,(R (R Z7716 u94 94) u104 104),Z567⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4793,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2518 49),Z5737,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3165 127),Z6911,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,(R Z7130 u104 104),(R u65 Z69 65)⟩,⟨(R u15 Z760 15),Z4182,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5037,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2695,Z6176,Z2695,Z2695⟩⟩,⟨⟨Z268,Z3601,Z7305,Z268⟩,⟨Z1000,Z4362,Z1000,Z1000⟩,⟨(R Z2025 u104 104),Z5215,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6504 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3805,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R Z1176 u88 88),Z4708,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,Z5400,Z2241,Z2241⟩,⟨(R u63 Z3019 63),Z6762,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z3990,Z7756,(R u108 (R u92 Z607 92) 108)⟩,⟨(R u92 Z1445 92),Z4837,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2537 113),Z5860,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u110 Z3209 110),(R (R Z6950 u24 24) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,(R (R Z7174 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4226,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1847 100),Z5075,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),Z6244,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3641,(R Z7350 u94 94),(R u102 Z291 102)⟩,⟨Z1039,Z4468,Z1039,Z1039⟩,⟨Z2102,Z5261,Z2102,Z2102⟩,⟨Z2886,Z6568,Z2886,Z2886⟩⟩,⟨⟨(R Z484 u26 26),Z3842,(R (R Z7566 u24 24) u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1271 90),Z4746,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5481,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3071,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),Z4044,(R Z7821 u104 104),(R u79 Z656 79)⟩,⟨Z1499,Z4881,Z1499,Z1499⟩,⟨(R u113 Z2569 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),(R Z6989 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3271 63),(R (R Z7068 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z708,Z4098,Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4922,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3510,(R (R Z7207 u24 24) u88 88),(R u100 Z185 100)⟩,⟨(R u90 Z908 90),Z4288,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1901 102),Z5137,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),(R (R Z6352 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3719,(R Z7434 u94 94),(R u79 Z346 79)⟩,⟨Z1085,Z4536,Z1085,Z1085⟩,⟨(R (R Z2159 u44 44) u46 46),Z5315,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u113 Z2953 113),Z6713,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3878,(R Z7694 u94 94),(R u15 Z530 15)⟩,⟨(R Z1362 u28 28),Z4776,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5692,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3128 63),Z6873,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,(R (R Z7093 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z746 79),Z4142,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4984,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R (R Z6114 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z225 65),Z3561,Z7263,(R u65 Z225 65)⟩,⟨Z966,Z4320,Z966,Z966⟩,⟨Z1978,Z5195,Z1978,Z1978⟩,⟨(R u63 Z2823 63),(R (R Z6392 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3764,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1129,Z4652,Z1129,Z1129⟩,⟨Z2189,Z5361,Z2189,Z2189⟩,⟨(R u90 Z2995 90),Z6740,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3966,(R Z7734 u104 104),(R (R Z588 u28 28) u44 44)⟩,⟨(R u92 Z1428 92),Z4798,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u113 Z2525 113),Z5751,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3182,(R (R Z6918 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z88,Z3399,Z7144,Z88⟩,⟨(R u15 Z764 15),Z4189,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1783,Z5044,Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z6184,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3614,(R (R Z7311 u24 24) u88 88),(R Z272 u38 38)⟩,⟨(R u92 Z1010 92),Z4422,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨(R u48 Z2038 48),Z5239,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2862,(R Z6532 u94 94),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z449 65),Z3814,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z449 65)⟩,⟨Z1181,Z4730,Z1181,Z1181⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5409,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3030 63),Z6766,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z618,Z4002,Z7767,Z618⟩,⟨Z1454,Z4848,Z1454,Z1454⟩,⟨Z2541,(R (R Z5898 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u110 Z3217 110),(R (R Z6956 u24 24) u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨Z139,Z3462,Z7180,Z139⟩,⟨(R u113 (R u65 Z847 65) 113),Z4242,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1854 100),Z5081,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2755,Z6264,Z2755,Z2755⟩⟩,⟨⟨Z300,Z3649,Z7360,Z300⟩,⟨Z1052,Z4484,Z1052,Z1052⟩,⟨Z2121,Z5266,Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u104 104),Z6597,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z491 90),Z3848,(R Z7590 u104 104),(R u90 Z491 90)⟩,⟨Z1280,Z4751,Z1280,Z1280⟩,⟨(R u110 Z2329 110),Z5595,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6805 u24 24) u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4052,Z7852,(R u79 Z660 79)⟩,⟨Z1508,Z4888,Z1508,Z1508⟩,⟨(R u113 Z2573 113),Z5992,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),Z6998,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40059 ok40059)
