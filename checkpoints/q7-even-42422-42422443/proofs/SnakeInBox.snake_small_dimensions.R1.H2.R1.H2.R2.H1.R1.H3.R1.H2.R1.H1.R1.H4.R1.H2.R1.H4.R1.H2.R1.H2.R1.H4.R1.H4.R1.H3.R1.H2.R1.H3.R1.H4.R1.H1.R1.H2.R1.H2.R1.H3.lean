import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s13729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 97865662087176) (lf 57349) (lf 57349)) (lf 93696104730989123407855638) (lf 14020102025499227619436) (lf 8322138128)) (node (node (lf 9887652997285959254020) (lf 14093533196) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 12953567420) (lf 3162411) (lf 7516553244)) (node (node (lf 10330428900450345582600) (lf 9002902910864219226148) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1925315) (lf 3277173) (lf 1116998268757737516)) (node (node (lf 1400875) (lf 134148204101688) (lf 1400875) (lf 1400875)) (lf 1657395039200723052) (lf 136352529055816) (lf 864791192335286326))) (node (node (node (lf 1089541) (lf 134149546344456) (lf 1089541) (lf 1089541)) (lf 66524816023605) (lf 2023663) (lf 83571205439512)) (node (node (lf 1224996691971768328) (lf 801722102096216084) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 98531217821732469624815622) (lf 3408193) (lf 864791188308672540)) (node (node (lf 270363) (lf 801734195918815274) (lf 270363) (lf 270363)) (lf 16443580645) (lf 3383707) (lf 136347764326444)) (node (node (lf 33538124849165) (lf 13288161350) (lf 33538124849165) (lf 33538124849165)) (lf 68727597867123) (lf 83566373568528) (lf 1116998268758130752))) (node (node (node (lf 2617319431) (lf 1044925280483049484) (lf 2617319431) (lf 2617319431)) (lf 35738222026805) (lf 3178761) (lf 83570400329752)) (node (node (lf 1220629) (lf 134150351650836) (lf 1220629) (lf 1220629)) (lf 63227757748243) (lf 3162443) (lf 8322187292)) (node (node (lf 4362346525) (lf 1044928579286925354) (lf 4362346525) (lf 4362346525)) (lf 15503777959) (lf 10939760668) (lf 100060390408244)) (node (lf 1581231) (lf 8121147479) (lf 3490021392) (lf 8322236500))) (node (node (node (lf 9740205138888510980100) (lf 4563861516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1548474) (lf 3391773) (lf 1116976278525296664)) (node (node (lf 5838921751) (lf 846766893926121508) (lf 5838921751) (lf 5838921751)) (lf 12765696389844703002650) (lf 3195235) (lf 5637570604)) (node (node (lf 88255274414894044026257412) (lf 134152364916786) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68727060930667) (lf 95668451098670) (lf 8322089012)) (node (lf 33538661834789) (lf 13872528070710125199416) (lf 6040223760) (lf 6272631650169745866760)))) (node (node (node (node (lf 1138821) (lf 9127264264) (lf 1138821) (lf 1138821)) (lf 135801968320663) (lf 14020088513050675347516) (lf 8322187280)) (node (node (lf 5301723147) (lf 127550597431308) (lf 5301723147) (lf 5301723147)) (lf 614467) (lf 3359023) (lf 95663149137948)) (node (node (lf 10268885140) (lf 134151425392676) (lf 10268885140) (lf 10268885140)) (lf 8929278100447367282850) (lf 3424633) (lf 136347495497772)) (node (node (lf 90068884532267569981440010) (lf 127555966140476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 7852679251) (lf 13086965844) (lf 1116992771199762486))) (node (node (node (lf 4630585349) (lf 81367618715660) (lf 4630585349) (lf 4630585349)) (lf 1531963) (lf 8658067521) (lf 864774695634173976)) (node (node (lf 3422724115) (lf 801722104780570644) (lf 3422724115) (lf 3422724115)) (lf 1035945575395639430) (lf 3522881) (lf 105557948629020)) (node (node (lf 221207) (lf 1044928579018096682) (lf 221207) (lf 221207)) (lf 7449944167) (lf 107215269134352) (lf 819750797209681966)) (node (node (lf 11068532865973856059404) (lf 134153707094086) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 66528305913909) (lf 83568521052176) (lf 6040485960))) (node (node (node (lf 10134560903) (lf 91263223513100) (lf 10134560903) (lf 10134560903)) (lf 33539064438813) (lf 3293453) (lf 819738703387082776)) (node (node (lf 46732801155093) (lf 6936741473815424745508) (lf 46732801155093) (lf 46732801155093)) (lf 64327135158341) (lf 3490127) (lf 95661001654316)) (node (node (lf 303139) (lf 1044932977064607794) (lf 303139) (lf 303139)) (lf 66528037642313) (lf 107215269134380) (lf 100063880069172)) (node (lf 92487031301390908245950482) (lf 16712130803) (lf 95661001654288) (lf 136347764326512))) (node (node (node (lf 83572078723204) (lf 127550328602636) (lf 83572078723204) (lf 83572078723204)) (lf 516151) (lf 3440927) (lf 1116976278525575192)) (node (node (lf 14429659287) (lf 1098968476816965668) (lf 14429659287) (lf 14429659287)) (lf 876645) (lf 3309929) (lf 8321925164)) (node (node (lf 10847144912192639614982) (lf 108856349327416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 13429788193594314408036) (lf 13086818356) (lf 136347495546932)) (node (lf 64324987412501) (lf 16712122600) (lf 864791188308672528) (lf 8560027915313891016712)))) (node (node (node (node (lf 1138823) (lf 9127362568) (lf 1138823) (lf 1138823)) (lf 1107989974220062870) (lf 1056863) (lf 136347764326416)) (node (node (lf 11745222791) (lf 90169885884436) (lf 11745222791) (lf 11745222791)) (lf 11953940565910847266882) (lf 3424565) (lf 105557411659804)) (node (node (lf 3959660571) (lf 765703199876530214) (lf 3959660571) (lf 3959660571)) (lf 7047258181) (lf 3187075) (lf 6040485932)) (node (node (lf 1053937981793255562) (lf 13288128580) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16443662547) (lf 13087244372) (lf 105558351347776))) (node (node (node (lf 2483200005) (lf 747687700647411724) (lf 2483200005) (lf 2483200005)) (lf 138001394393267) (lf 3162371) (lf 1116976278525018136)) (node (node (lf 10403094675) (lf 81371108671508) (lf 10403094675) (lf 10403094675)) (lf 57729259970569) (lf 3227973) (lf 5235081244)) (node (node (lf 86441664369572614215221262) (lf 891806189405896746) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 16040927463) (lf 10939760656) (lf 95665028497454)) (node (node (lf 11142328850567594852366) (lf 15570141288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 136355885498596) (lf 83571205406736) (lf 136347495825480))) (node (node (node (lf 13355835527) (lf 93463052107788) (lf 13355835527) (lf 13355835527)) (lf 35738221912093) (lf 3457297) (lf 864774697379168280)) (node (node (lf 83572884127876) (lf 8560054952304818077732) (lf 83572884127876) (lf 83572884127876)) (lf 1761367) (lf 3424599) (lf 95665028186156)) (node (node (lf 1351843) (lf 9002857882564526833714) (lf 1351843) (lf 1351843)) (lf 16712016101) (lf 10939433004) (lf 963875879145439284)) (node (lf 1089973376620322978) (lf 16577880279) (lf 1116988373152940048) (lf 765686706262343688))) (node (node (node (lf 2885804043) (lf 103361341259788) (lf 2885804043) (lf 2885804043)) (lf 1564855) (lf 3178789) (lf 3490021404)) (node (node (lf 14429905047) (lf 891802890871013412) (lf 14429905047) (lf 14429905047)) (lf 1925349) (lf 3211631) (lf 100063074762796)) (node (node (lf 1368229) (lf 13288128568) (lf 1368229) (lf 1368229)) (lf 7584211023) (lf 107215269249088) (lf 117656066375732)) (node (lf 64325255864357) (lf 8389615723) (lf 1116998268757737488) (lf 765686707202113544)))) (node (node (node (node (lf 1597579) (lf 9127411720) (lf 1597579) (lf 1597579)) (lf 35737953558553) (lf 974959) (lf 819738698689249304)) (node (node (lf 10035172900632860393480) (lf 6567806583544469602324) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 1630279) (lf 3440955) (lf 117653515960348)) (node (node (lf 10478020867438799962132) (lf 103365233573926) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 7315693605) (lf 3416479) (lf 117655261069356)) (node (node (lf 59926403964965) (lf 884804) (lf 59926403964965) (lf 59926403964965)) (lf 16846315731) (lf 10939760730) (lf 1116998268757852224))) (node (node (node (lf 11074084997) (lf 846766893925957644) (lf 11074084997) (lf 11074084997)) (lf 9224227824150620029082) (lf 3285391) (lf 864774695634239512)) (node (node (lf 14161207443) (lf 108861583835156) (lf 14161207443) (lf 14161207443)) (lf 12322920488879339945998) (lf 3162439) (lf 8322088988)) (node (node (lf 1237135) (lf 8560181056392919564330) (lf 1237135) (lf 1237135)) (lf 16040911047) (lf 95668450738204) (lf 1116988373153480750)) (node (lf 16040452267) (lf 16443654372) (lf 4832067600) (lf 8322236494))) (node (node (node (lf 1122313) (lf 93465736462348) (lf 1122313) (lf 1122313)) (lf 68723570810925) (lf 3326229) (lf 83568924098584)) (node (node (lf 10201768068) (lf 6936777502612443775012) (lf 10201768068) (lf 10201768068)) (lf 118211594469526) (lf 3490139) (lf 102258474123308)) (node (node (lf 1351717) (lf 108863597101106) (lf 1351717) (lf 1351717)) (lf 7315742763) (lf 95668450787374) (lf 5235081268)) (node (lf 33538930286643) (lf 66528306077753) (lf 4832264208) (lf 9126903816))) (node (node (node (lf 24740152582155) (lf 7248314380) (lf 24740152582155) (lf 24740152582155)) (lf 11806492703664705601592) (lf 3162407) (lf 5234851868)) (node (node (lf 10330320810210796666888) (lf 1098968476817063972) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1925351) (lf 3457393) (lf 102262903357484)) (node (node (lf 1351817) (lf 15570108472) (lf 1351817) (lf 1351817)) (lf 131407344877742) (lf 13086916680) (lf 864791188845625398)) (node (lf 93091568025198314593337364) (lf 16846250171) (lf 7516782608) (lf 8560054936911655288840))))) (node (node (node (node (node (lf 286725) (lf 8560090965708674318344) (lf 286725) (lf 286725)) (lf 93696104730989123407757334) (lf 114852675792889672658419772) (lf 6040485904)) (node (node (lf 1171471) (lf 15570108428) (lf 1171471) (lf 1171471)) (lf 1597507) (lf 3244331) (lf 136347495268380)) (node (node (lf 84122774184073) (lf 115459727441956) (lf 84122774184073) (lf 84122774184073)) (lf 1925283) (lf 3309941) (lf 105561438289964)) (node (node (lf 25841543503883) (lf 12617023548) (lf 25841543503883) (lf 25841543503883)) (lf 1657395039200723048) (lf 13086916686) (lf 1116992771199664182))) (node (node (node (lf 872488965) (lf 1044909887589253128) (lf 872488965) (lf 872488965)) (lf 66524279119897) (lf 137455464202430) (lf 783709901133545496)) (node (node (lf 1204243) (lf 7305712375291212873748) (lf 1204243) (lf 1204243)) (lf 126458200121538) (lf 3440961) (lf 100063880069148)) (node (node (lf 270359) (lf 846770192461004842) (lf 270359) (lf 270359)) (lf 15638241445) (lf 3408255) (lf 1116988373152989230)) (node (node (lf 59927477723173) (lf 115462009143366) (lf 59927477723173) (lf 59927477723173)) (lf 68727329415221) (lf 819738698689216528) (lf 1116998269026631744))) (node (node (node (lf 4764803079) (lf 90167201529868) (lf 4764803079) (lf 4764803079)) (lf 68723839311931) (lf 3211529) (lf 83571205636120)) (node (node (lf 46730922074131) (lf 6272640672762163413028) (lf 46730922074131) (lf 46730922074131)) (lf 133055269986498) (lf 3359055) (lf 136347495825436)) (node (node (lf 2214797329) (lf 1098971775352274986) (lf 2214797329) (lf 2214797329)) (lf 1908841) (lf 95668450738220) (lf 100060793061428)) (node (lf 1573038) (lf 8121147447) (lf 5637505040) (lf 136347495825492))) (node (node (node (lf 9740205143286557491204) (lf 108856349229068) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1573053) (lf 3473693) (lf 83570400591896)) (node (node (lf 10268893331) (lf 11006312484) (lf 10268893331) (lf 10268893331)) (lf 778331) (lf 3309923) (lf 117653515960364)) (node (node (lf 125355399856260) (lf 12616958008) (lf 125355399856260) (lf 125355399856260)) (lf 62129722712109) (lf 95668451377198) (lf 5637783604)) (node (lf 64325524299827) (lf 136905775554793) (lf 7516618768) (lf 738665110243147784)))) (node (node (node (node (lf 1204357) (lf 1044909887320424456) (lf 1204357) (lf 1204357)) (lf 855784546461073558) (lf 14020102025498824900668) (lf 117656066375696)) (node (node (lf 5301723143) (lf 134148204101644) (lf 5301723143) (lf 5301723143)) (lf 680003) (lf 3440943) (lf 1116988373152940060)) (node (node (lf 10268885128) (lf 1044925280752042020) (lf 10268885128) (lf 10268885128)) (lf 1876069) (lf 3449251) (lf 8322089004)) (node (node (lf 102816082649227) (lf 12617351228) (lf 102816082649227) (lf 102816082649227)) (lf 7852679219) (lf 13087146068) (lf 1116992771199991862))) (node (node (node (lf 1409392645) (lf 81368424022028) (lf 1409392645) (lf 1409392645)) (lf 94905178124558541550600218) (lf 8658034801) (lf 83567715909656)) (node (node (lf 5570207763) (lf 9002812830075578630164) (lf 5570207763) (lf 5570207763)) (lf 57729259987013) (lf 3547567) (lf 105558753935388)) (node (node (lf 221199) (lf 93465736577066) (lf 221199) (lf 221199)) (lf 7047274567) (lf 13086818320) (lf 963865983540854830)) (node (node (lf 1433647) (lf 1044943972449714246) (lf 1433647) (lf 1433647)) (lf 68727329169461) (lf 83568923705360) (lf 136347495596104))) (node (node (node (lf 11208302727) (lf 91266713174028) (lf 11208302727) (lf 11208302727)) (lf 35738221977645) (lf 3375377) (lf 864774696171208728)) (node (node (lf 46732801187861) (lf 765702101170208804) (lf 46732801187861) (lf 46732801187861)) (lf 46734814781461) (lf 3539279) (lf 819750793317302316)) (node (node (lf 319523) (lf 97863783088178) (lf 319523) (lf 319523)) (lf 13282160193960349040712) (lf 10939334700) (lf 105557948629044)) (node (lf 92487031319405306755432466) (lf 16712130791) (lf 95662343831568) (lf 516152))) (node (node (node (lf 1138699) (lf 7248216076) (lf 1138699) (lf 1138699)) (lf 516143) (lf 3473695) (lf 83571206127640)) (node (node (lf 12282159251) (lf 103365099356196) (lf 12282159251) (lf 12282159251)) (lf 942115) (lf 3178861) (lf 864791188308672556)) (node (node (lf 12282355879) (lf 557112) (lf 12282355879) (lf 12282355879)) (lf 13429734148749317144620) (lf 10939760692) (lf 8322138164)) (node (lf 33538930286629) (lf 16712106216) (lf 1116992771199516688) (lf 738665112927502344)))) (node (node (node (node (lf 1204359) (lf 74774039003144) (lf 1204359) (lf 1204359)) (lf 35737953558581) (lf 1007735) (lf 83565836730392)) (node (node (lf 95667109314694) (lf 738671709997269012) (lf 95667109314694) (lf 95667109314694)) (lf 11953940559313576148996) (lf 3424567) (lf 4832264220)) (node (node (lf 6107144219) (lf 765703203366191142) (lf 6107144219) (lf 6107144219)) (lf 7047258149) (lf 3219847) (lf 7516880940)) (node (node (lf 1053944578863022218) (lf 108858899480644) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 16443662515) (lf 1117010368419266646) (lf 105560633049152))) (node (node (node (lf 4630683653) (lf 765702099425329164) (lf 4630683653) (lf 4630683653)) (lf 103916399583387) (lf 3187075) (lf 83571205570584)) (node (node (lf 12013707411) (lf 1098959680723943444) (lf 12013707411) (lf 12013707411)) (lf 1477237857281687560) (lf 3260741) (lf 5637734428)) (node (node (lf 1269911) (lf 11409063978) (lf 1269911) (lf 1269911)) (lf 16577798375) (lf 783715955561054232) (lf 95665833803822)) (node (node (lf 11142328850567594819598) (lf 134155988795496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 136355885498596) (lf 2953019408) (lf 8322416712))) (node (node (node (lf 11208417415) (lf 891806189405683724) (lf 11208417415) (lf 11208417415)) (lf 68723839311917) (lf 3490065) (lf 864774698855563288)) (node (node (lf 10201768082) (lf 765702103854563364) (lf 10201768082) (lf 10201768082)) (lf 12618104422856248672278) (lf 3473751) (lf 1116988373152940076)) (node (node (lf 1368227) (lf 891810587452407858) (lf 1368227) (lf 1368227)) (lf 136355080093924) (lf 10939482156) (lf 105560632983604)) (node (lf 1089971177395601554) (lf 16577781975) (lf 95665833492496) (lf 74770548883464))) (node (node (node (lf 11476787339) (lf 108856349327372) (lf 11476787339) (lf 11476787339)) (lf 1564847) (lf 3195173) (lf 100059182366748)) (node (node (lf 7896026202252887867526) (lf 11006410788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1990885) (lf 3375473) (lf 1116992771199516716)) (node (node (lf 1368201) (lf 1044943972181000248) (lf 1368201) (lf 1368201)) (lf 7584210991) (lf 107215269527616) (lf 136347495825460)) (node (lf 33538661720085) (lf 8389615707) (lf 105561438289936) (lf 765686708007419912)))) (node (node (node (node (lf 1335443) (lf 115457848393736) (lf 1335443) (lf 1335443)) (lf 66524816023607) (lf 115457138689183988937637950) (lf 864774695634042904)) (node (node (lf 1224988445433233416) (lf 765693304271880212) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 47834058006599) (lf 3506491) (lf 7516618780)) (node (node (lf 10478020867438799962124) (lf 846767996659007526) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 7852564549) (lf 3506557) (lf 7516930092)) (node (node (lf 33538124898317) (lf 16375513156) (lf 33538124898317) (lf 33538124898317)) (lf 16846315699) (lf 10939760752) (lf 105560633147456))) (node (node (node (lf 11074183301) (lf 90164517175308) (lf 11074183301) (lf 11074183301)) (lf 9224227824150619963546) (lf 3293443) (lf 83567715975192)) (node (node (lf 12013756563) (lf 115458653700116) (lf 12013756563) (lf 12013756563)) (lf 12322920488879339913230) (lf 3211591) (lf 6040436764)) (node (node (lf 104463940632718) (lf 891806191956049962) (lf 104463940632718) (lf 104463940632718)) (lf 16040911015) (lf 107215269134364) (lf 95665834033198)) (node (lf 16040452263) (lf 16645005540) (lf 5637373968) (lf 136347495825486))) (node (node (node (lf 13745036271623) (lf 1098971775351734284) (lf 13745036271623) (lf 13745036271623)) (lf 68723570810909) (lf 3424537) (lf 1116976278525247512)) (node (node (lf 1237015) (lf 97867541135396) (lf 1237015) (lf 1237015)) (lf 135254360342678) (lf 3318163) (lf 105557411659820)) (node (node (lf 55528894341157) (lf 8560181060790966075442) (lf 55528894341157) (lf 55528894341157)) (lf 16040943787) (lf 819750800632234030) (lf 5637734452)) (node (lf 31339638579237) (lf 13872528070710259515496) (lf 5234917392) (lf 1044909887320064008))) (node (node (node (lf 15944059559941) (lf 13288128524) (lf 15944059559941) (lf 15944059559941)) (lf 96718788228421268288241696) (lf 3227943) (lf 5637505052)) (node (node (lf 10330428900450345598996) (lf 108862657576996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1990887) (lf 3482023) (lf 105557948629036)) (node (node (lf 1908901) (lf 884792) (lf 1908901) (lf 1908901)) (lf 62129856946281) (lf 117660831105096) (lf 864791189248278582)) (node (lf 1499191) (lf 68727732084845) (lf 136347495497744) (lf 765686710691774472))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 74771354550280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 100617327796375) (lf 14020102025499227619388) (lf 7516880912)) (node (node (lf 3154255887) (lf 884748) (lf 3154255887) (lf 3154255887)) (lf 565315) (lf 3391789) (lf 8321859612)) (node (node (lf 84122707067016) (lf 127554355527716) (lf 84122707067016) (lf 84122707067016)) (lf 1990851) (lf 3252619) (lf 5637734444)) (node (node (lf 58827026571307) (lf 103361341325372) (lf 58827026571307) (lf 58827026571307)) (lf 1657395039200706664) (lf 136352529055822) (lf 1116992771199713334))) (node (node (node (lf 1409359877) (lf 738671705165299724) (lf 1409359877) (lf 1409359877)) (lf 66524816023577) (lf 8658067577) (lf 83566373732376)) (node (node (lf 1543675923) (lf 97866467393556) (lf 1543675923) (lf 1543675923)) (lf 117661100425350) (lf 3473729) (lf 864793387331960860)) (node (node (lf 270351) (lf 93463052222506) (lf 270351) (lf 270351)) (lf 16443547813) (lf 3506559) (lf 95665833541678)) (node (node (lf 59926403915789) (lf 127556637229126) (lf 59926403915789) (lf 59926403915789)) (lf 68727597867093) (lf 864774695634010128) (lf 7516831816))) (node (node (node (lf 4765048839) (lf 1098968476816801804) (lf 4765048839) (lf 4765048839)) (lf 33539064504349) (lf 3293449) (lf 819738700300075032)) (node (node (lf 29139004497941) (lf 747687705345048612) (lf 29139004497941) (lf 29139004497941)) (lf 1089988771729391762) (lf 3440975) (lf 8322416668)) (node (node (lf 4362346521) (lf 846774590507515954) (lf 4362346521) (lf 4362346521)) (lf 66528037642343) (lf 10939170860) (lf 100061195714612)) (node (lf 1466419) (lf 7986896983) (lf 7516553232) (lf 8322416724))) (node (node (node (lf 10268778631) (lf 115454224302092) (lf 10268778631) (lf 10268778631)) (lf 532543) (lf 3490077) (lf 83571205898264)) (node (node (lf 10268893319) (lf 1044925280483213348) (lf 10268893319) (lf 10268893319)) (lf 778327) (lf 3178857) (lf 7516618796)) (node (node (lf 1368103) (lf 103361341259832) (lf 1368103) (lf 1368103)) (lf 68727060930661) (lf 4832264227) (lf 117653516173364)) (node (lf 29140480991253) (lf 136905708437736) (lf 136347495333904) (lf 7305649318299359805448)))) (node (node (node (node (lf 1335429) (lf 74774038904840) (lf 1335429) (lf 1335429)) (lf 1107989974220161190) (lf 1056891) (lf 136347495825424)) (node (node (lf 5301985295) (lf 6272631656766815633428) (lf 5301985295) (lf 5301985295)) (lf 1630403) (lf 3522863) (lf 100059182432284)) (node (node (lf 10268868744) (lf 9003056033251550101540) (lf 10268868744) (lf 10268868744)) (lf 7315726437) (lf 3506553) (lf 7516831788)) (node (node (lf 837765199679471754) (lf 134153036005436) (lf 837765199679471754) (lf 837765199679471754)) (lf 16577896691) (lf 136352529055828) (lf 1116992771468492854))) (node (node (node (lf 2483134469) (lf 9932275724) (lf 2483134469) (lf 2483134469)) (lf 103916399648939) (lf 8658034753) (lf 83568521216024)) (node (node (lf 3422773267) (lf 9932570644) (lf 3422773267) (lf 3422773267)) (lf 40136939708425) (lf 3178821) (lf 1116998268757737500)) (node (node (lf 778267) (lf 1098971775351849002) (lf 778267) (lf 778267)) (lf 7047274535) (lf 10939482128) (lf 95665833705518)) (node (node (lf 25841409253391) (lf 14093746258) (lf 25841409253391) (lf 25841409253391)) (lf 112434528969722038816768052) (lf 83570400100368) (lf 8322187336))) (node (node (node (lf 13355786375) (lf 93462246801420) (lf 13355786375) (lf 13355786375)) (lf 35738221977629) (lf 3408145) (lf 864774696573861912)) (node (node (lf 83418980840614172431630340) (lf 7305676355290286866468) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 64327135158293) (lf 3359063) (lf 95662343831596)) (node (node (lf 352291) (lf 1098976173398360114) (lf 352291) (lf 352291)) (lf 13282196222757368004680) (lf 13086818348) (lf 105558351282228)) (node (lf 102816619585683) (lf 16712130775) (lf 95663149137936) (lf 1564728))) (node (node (node (lf 2885787659) (lf 134148203675660) (lf 2885787659) (lf 2885787659)) (lf 1581247) (lf 3490079) (lf 1116976278794076184)) (node (node (lf 14429642899) (lf 846766897147379748) (lf 14429642899) (lf 14429642899)) (lf 106994141370981130044981282) (lf 3244397) (lf 100060390408236)) (node (node (lf 15503646887) (lf 127550328700984) (lf 15503646887) (lf 15503646887)) (lf 13429788191944845590572) (lf 107214598111286) (lf 7516880948)) (node (lf 64325524332597) (lf 2056315) (lf 100063880069136) (lf 9002749773083725561864)))) (node (node (node (node (lf 1597575) (lf 108860778528776) (lf 1597575) (lf 1597575)) (lf 31339772813337) (lf 1007727) (lf 783709901133414424)) (node (node (lf 9346855575561) (lf 9002749779680795328532) (lf 9346855575561) (lf 9346855575561)) (lf 97926681115941660810297348) (lf 3211577) (lf 5234917404)) (node (node (lf 6107127827) (lf 11140530214) (lf 6107127827) (lf 6107127827)) (lf 7852630117) (lf 3375485) (lf 136347495596076)) (node (node (lf 33538124898341) (lf 14093533252) (lf 33538124898341) (lf 33538124898341)) (lf 16577880275) (lf 10939662426) (lf 1116998268757803072))) (node (node (node (lf 4630814725) (lf 801730896981164044) (lf 4630814725) (lf 4630814725)) (lf 138001394393259) (lf 3219847) (lf 783709901536215064)) (node (node (lf 14161191059) (lf 103364025614356) (lf 14161191059) (lf 14161191059)) (lf 12175328513094792527882) (lf 3293509) (lf 7516782620)) (node (node (lf 1269903) (lf 1044928579018194986) (lf 1269903) (lf 1269903)) (lf 15638257863) (lf 107212584845336) (lf 963865985285799982)) (node (node (lf 11745452199) (lf 16375513196) (lf 11745452199) (lf 11745452199)) (lf 16645005554) (lf 3489890320) (lf 136347764326472))) (node (node (node (lf 13355901063) (lf 11408850956) (lf 13355901063) (lf 13355901063)) (lf 68723839311901) (lf 3522833) (lf 9150449835259330035736)) (node (node (lf 83572884127876) (lf 9002776810074652622884) (lf 83572884127876) (lf 83572884127876)) (lf 12618104422856248573974) (lf 3359067) (lf 95665833492524)) (node (node (lf 1400995) (lf 11945934898) (lf 1400995) (lf 1400995)) (lf 7449976939) (lf 10939662380) (lf 1116998268757737524)) (node (lf 1089973376418857106) (lf 16577650871) (lf 100059182432272) (lf 74771354189832))) (node (node (node (lf 11476885643) (lf 557068) (lf 11476885643) (lf 11476885643)) (lf 1581121) (lf 3227941) (lf 105557411594268)) (node (node (lf 1253401) (lf 1044925280483311652) (lf 1253401) (lf 1253401)) (lf 1876163) (lf 3408241) (lf 864793387331960876)) (node (node (lf 1908903) (lf 606264) (lf 1908903) (lf 1908903)) (lf 7449731119) (lf 107215269625920) (lf 8322416692)) (node (lf 64325524299813) (lf 8389615675) (lf 5235081232) (lf 7305676339897124077576)))) (node (node (node (node (lf 1597587) (lf 127552476479496) (lf 1597587) (lf 1597587)) (lf 66524279136281) (lf 2056439) (lf 83567715778584)) (node (node (lf 1224996691971784716) (lf 765693307761541140) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 56630151028807) (lf 3350935) (lf 136347495333916)) (node (node (lf 10478020865789331144716) (lf 11140628518) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 7852564517) (lf 3539325) (lf 136347495825452)) (node (node (lf 59927477723179) (lf 127550597431364) (lf 59927477723179) (lf 59927477723179)) (lf 16309182643) (lf 83564762955792) (lf 1116998268757901376))) (node (node (node (lf 1105927) (lf 891802890870751244) (lf 1105927) (lf 1105927)) (lf 9224227823600260169882) (lf 3318163) (lf 83568118628376)) (node (node (lf 14161240211) (lf 127553281785876) (lf 14161240211) (lf 14161240211)) (lf 50033618231379) (lf 3293511) (lf 7516880924)) (node (node (lf 2214830105) (lf 127554758180906) (lf 2214830105) (lf 2214830105)) (lf 16577781959) (lf 10939482140) (lf 1116988373421981742)) (node (lf 96218744414351) (lf 2023543) (lf 8321728528) (lf 136347764326478))) (node (node (node (lf 13745036271621) (lf 97860293378060) (lf 13745036271621) (lf 13745036271621)) (lf 68723570745373) (lf 3490073) (lf 83571205799960)) (node (node (lf 3691192343) (lf 801730900873592868) (lf 3691192343) (lf 3691192343)) (lf 135254360244374) (lf 3514795) (lf 4832264236)) (node (node (lf 10773348923200854310916) (lf 115460666966066) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16846250155) (lf 95668451049518) (lf 7516782644)) (node (lf 31339638579221) (lf 13872528070710259515448) (lf 5637570576) (lf 74774038544392))) (node (node (node (lf 24740957921293) (lf 1044943972181000204) (lf 24740957921293) (lf 24740957921293)) (lf 11806492703664705601568) (lf 3309863) (lf 117653515894812)) (node (node (lf 10330428896601853558792) (lf 8560181053094384680996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1892515) (lf 3506545) (lf 105558753935404)) (node (node (lf 1908873) (lf 16375513144) (lf 1908873) (lf 1908873)) (lf 70926084186217) (lf 13086965832) (lf 864791189650931766)) (node (lf 31339772796967) (lf 70926889558125) (lf 8322088976) (lf 801715505026449416))))) (node (node (node (node (node (lf 1106053) (lf 891787497708126216) (lf 1106053) (lf 1106053)) (lf 135801968418983) (lf 14020102025499227553852) (lf 136347495596048)) (node (node (lf 5301739535) (lf 16375513100) (lf 5301739535) (lf 5301739535)) (lf 581699) (lf 3506477) (lf 95661001654300)) (node (node (lf 84122707067016) (lf 11006738468) (lf 84122707067016) (lf 84122707067016)) (lf 1990819) (lf 3375481) (lf 7516782636)) (node (node (lf 90068884532266470469812234) (lf 108864268189756) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1990771) (lf 117660831105108) (lf 100063075008566))) (node (node (node (lf 2483101701) (lf 765693303332175884) (lf 2483101701) (lf 2483101701)) (lf 11511308769138242387992) (lf 8658067569) (lf 819738698689380376)) (node (node (lf 1812111379) (lf 8560090972305744085012) (lf 1812111379) (lf 1812111379)) (lf 126457193447558) (lf 3506497) (lf 102262903357468)) (node (node (lf 778273) (lf 11408965674) (lf 778273) (lf 778273)) (lf 134155989721252) (lf 10939105296) (lf 819750794525327406)) (node (node (lf 59927477723149) (lf 13288439878) (lf 59927477723149) (lf 59927477723149)) (lf 68727597867061) (lf 83568118398992) (lf 136347495546952))) (node (node (node (lf 9597689991) (lf 765703198936973324) (lf 9597689991) (lf 9597689991)) (lf 68723570860085) (lf 3326217) (lf 819738702581776408)) (node (node (lf 46731190542357) (lf 765702100364902436) (lf 46731190542357) (lf 46731190542357)) (lf 133055068520594) (lf 3457359) (lf 136347764326428)) (node (node (lf 4362346513) (lf 11945836594) (lf 4362346513) (lf 4362346513)) (lf 66528037642341) (lf 105564055535660) (lf 100063074762804)) (node (lf 32439284441139) (lf 7986667575) (lf 8321859600) (lf 136347764326490))) (node (node (node (lf 10268778629) (lf 458764) (lf 10268778629) (lf 10268778629)) (lf 516155) (lf 3522845) (lf 83570400641048)) (node (node (lf 12282175639) (lf 90167201693732) (lf 12282175639) (lf 12282175639)) (lf 778319) (lf 3211625) (lf 136347495333932)) (node (node (lf 10847144907794593103878) (lf 1098981670956531768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 68727060930605) (lf 4832387124) (lf 6040436788)) (node (lf 64324987412517) (lf 16712122612) (lf 8321925136) (lf 90169080578056)))) (node (node (node (node (lf 1597573) (lf 103363220307976) (lf 1597573) (lf 1597573)) (lf 1107989974220161174) (lf 1056879) (lf 8322416656)) (node (node (lf 11745222795) (lf 738671707312914452) (lf 11745222795) (lf 11745222795)) (lf 1728707) (lf 3162419) (lf 102258474123292)) (node (node (lf 1946378259) (lf 1098968476817391652) (lf 1946378259) (lf 1946378259)) (lf 7852597349) (lf 3539321) (lf 117653516222508)) (node (node (lf 1053944579064422562) (lf 1098981670956924988) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 16846332147) (lf 10939760724) (lf 864793391358541882))) (node (node (node (lf 4630618117) (lf 81371108376588) (lf 4630618117) (lf 4630618117)) (lf 103916399648923) (lf 8657969217) (lf 83570400264216)) (node (node (lf 10134659219) (lf 1044916484390191124) (lf 10134659219) (lf 10134659219)) (lf 57729259986953) (lf 3195205) (lf 105561438289948)) (node (node (lf 188431) (lf 846770195682263082) (lf 188431) (lf 188431)) (lf 6912794663) (lf 10939662352) (lf 95663149400110)) (node (node (lf 61026049777679) (lf 134154512400466) (lf 61026049777679) (lf 61026049777679)) (lf 112434676543674628493180980) (lf 1116976278524854288) (lf 7516930120))) (node (node (node (lf 11208351879) (lf 846770192460890124) (lf 11208351879) (lf 11208351879)) (lf 68723839311925) (lf 3440913) (lf 864774696976515096)) (node (node (lf 83418980840616371454885892) (lf 93469494558756) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 64327135043605) (lf 3408215) (lf 95663149137964)) (node (node (lf 417827) (lf 103366038880306) (lf 417827) (lf 417827)) (lf 16712016103) (lf 10939383852) (lf 105558753935412)) (node (lf 837769598262853778) (lf 16712130743) (lf 95665028186128) (lf 738665108095467528))) (node (node (node (lf 5033271307) (lf 12616957964) (lf 5033271307) (lf 5033271307)) (lf 1564859) (lf 3522847) (lf 95660598984732)) (node (node (lf 12282159239) (lf 9002857874867945439268) (lf 12282159239) (lf 12282159239)) (lf 1892581) (lf 3309933) (lf 100061195714604)) (node (node (lf 8486322024707295297670) (lf 7248314424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1957999) (lf 107214598209590) (lf 8322187316)) (node (lf 31339638464533) (lf 8389615731) (lf 105557948629008) (lf 91268592222216)))) (node (node (node (node (lf 1204363) (lf 891787500258377736) (lf 1204363) (lf 1204363)) (lf 66524279136309) (lf 1007711) (lf 83566373601304)) (node (node (lf 18143082815497) (lf 9002758786880050085908) (lf 18143082815497) (lf 18143082815497)) (lf 11953940565910645915652) (lf 3391803) (lf 5637570588)) (node (node (lf 85835946946058649289785356) (lf 91266713321510) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7315693637) (lf 3391869) (lf 8322187308)) (node (node (lf 24741897609229) (lf 15570108484) (lf 24741897609229) (lf 24741897609229)) (lf 16577880243) (lf 136352529055834) (lf 105561438355520))) (node (node (node (lf 10000343173) (lf 90163711868940) (lf 10000343173) (lf 10000343173)) (lf 102816351084699) (lf 3252619) (lf 783709903683698712)) (node (node (lf 12013723795) (lf 9932668948) (lf 12013723795) (lf 12013723795)) (lf 12175328519691862294538) (lf 3342661) (lf 136347495497756)) (node (node (lf 1564827) (lf 93465736675370) (lf 1564827) (lf 1564827)) (lf 15638257831) (lf 10939105308) (lf 1116988373153300526)) (node (lf 11745452175) (lf 136355885498596) (lf 105557411463184) (lf 6040485966))) (node (node (node (lf 13356032135) (lf 1044928579017981964) (lf 13356032135) (lf 13356032135)) (lf 33538661785629) (lf 3293461) (lf 864774699660869656)) (node (node (lf 10000416900) (lf 801730897383931940) (lf 10000416900) (lf 10000416900)) (lf 135804116066455) (lf 3391835) (lf 100059182432300)) (node (node (lf 1466531) (lf 1044932977064706098) (lf 1466531) (lf 1466531)) (lf 7315742795) (lf 10939760684) (lf 105561438289972)) (node (lf 8929061901273685835922) (lf 2039929) (lf 105557411659792) (lf 891787497707765768))) (node (node (node (lf 15944059559947) (lf 127550328700940) (lf 15944059559947) (lf 15944059559947)) (lf 11806208975238779568160) (lf 3309861) (lf 4832198684)) (node (node (lf 31337759285257) (lf 90167201792036) (lf 31337759285257) (lf 31337759285257)) (lf 1876131) (lf 3441009) (lf 102259413696556)) (node (node (lf 15637733513) (lf 14093533240) (lf 15637733513) (lf 15637733513)) (lf 110620845065368920025317422) (lf 13086867528) (lf 136347764326452)) (node (lf 64324987297813) (lf 16846315707) (lf 5637734416) (lf 93467615510536)))) (node (node (node (node (lf 7158066364012550996100) (lf 9127690248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 35737953542169) (lf 2056431) (lf 83568521084952)) (node (node (lf 1224996691971784712) (lf 9002776801278559600660) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 98531217785703672605851654) (lf 3375425) (lf 8321925148)) (node (node (lf 10478020867438799912972) (lf 108862791794726) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 6778560549) (lf 3359103) (lf 8322416684)) (node (node (lf 59926403964941) (lf 134148204101700) (lf 59926403964941) (lf 59926403964941)) (lf 2007157) (lf 83565836697616) (lf 105561438453824))) (node (node (node (lf 1006706695) (lf 11006148620) (lf 1006706695) (lf 1006706695)) (lf 1548349) (lf 3350935) (lf 83568521281560)) (node (node (lf 14161436819) (lf 9932996628) (lf 14161436819) (lf 14161436819)) (lf 50033483997203) (lf 3424585) (lf 136347495596060)) (node (node (lf 2214830097) (lf 11409391658) (lf 2214830097) (lf 2214830097)) (lf 16577781927) (lf 10939662364) (lf 864791188308672564)) (node (lf 8781505959233624260750) (lf 8121147507) (lf 95660598984720) (lf 7516930132))) (node (node (node (lf 40133852274697) (lf 103358120001548) (lf 40133852274697) (lf 40133852274697)) (lf 12886450362) (lf 3522841) (lf 83568924147736)) (node (node (lf 5838675991) (lf 9002812838871671652388) (lf 5838675991) (lf 5838675991)) (lf 1108003719927611542) (lf 3162467) (lf 5234917420)) (node (node (lf 10773348927598900822020) (lf 127555295051826) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 137454927306922) (lf 107214061338670) (lf 136347495497780)) (node (lf 64325255864371) (lf 13872528070710259417144) (lf 117653515960336) (lf 1098953083653816328))) (node (node (node (lf 9887652990688889487364) (lf 108858899480588) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 11806492703664705568800) (lf 3326247) (lf 6040158236)) (node (node (lf 10330428900450345598984) (lf 891802893421166628) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1990891) (lf 3539313) (lf 105560632983596)) (node (node (lf 127554490237064) (lf 127550597431352) (lf 127554490237064) (lf 127554490237064)) (lf 1657386792662171752) (lf 13087146056) (lf 864791191529979958)) (node (lf 30239992635415) (lf 68727329366077) (lf 136347495546896) (lf 7305712368694143107080))))))
set_option maxRecDepth 524288 in
private def p13729 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11bc098443188d204c2002c43b0009099e21880048457099c11542e185c60b82169c2e505a50b5617282d485770b9c15d42b785120ada424c28f13b506fe13981be831b05540c6419182aa06420c7c155031d0eee0ab83ba841b09c4106421184e20842161c28f058508f6137823c82df054c0b7419382aa064a416c07311ad073e0ab81ce83a7055c0e9420b84e2082a107c271041d075e0ab81d683a3055c0e841d582ae0752154c28d05510a9e14682a685470a3415142a5851a0a92163c28f058d05860ab8160874709c41d1445b8a16116a3e6c849122e067c488450980660a52282c2fb0765124e28584928a070eb414a84810a05115e05482c48123115c281408f8122023c00f4295850a0a52280c501059a0b2445b450191760b3c4ca40bf851e02fa233c4ab08cd0e7613880e704150cfe2858508858b0a1401980cd08b20a5205fc39d017e0b1211cc26f04710cee19f833b084507260a781c889db0a3c05a82c489d70a3c16244e98656010c1a6806309d2111626d844489cf0a3419a82a6847709bc11d416382a20c940b144c186220d3225cc4b9132e0abc4c844b985620ab44d244b590ce03dc41644b185620c4414a448f883a0fa2244c4270809120626d84b488f304cc0854461864a0eca22bc4db08ad116625b849d08b1110e0658118850309b4140443786e609ac04281b0886b145c28c84f488670dcc1b3838087ff10a413d436d8a22123a18ec36d063a0c644cf436d91ee0c5447c420184d20802035c06b095d0da60148292864f148424443238a321182185c0e902150a764df84c2852304ac04e422981ce042a0b0c39d017e074a067c1e9059e02a4067406b8a26110a01ec03d12f225ac191832112f60584433403d807a08a41a18326807b00f4404896b056201ac4ba8289061625ec14984b1086e13b41ab829d05220da214ec30b045225f401e880900d625d44bd896b05620a2414984ad0866137c257843509ce13040a5832d09720e841a64291853a25ec01e880912d60ac4035897505120c2c14984ad0866137c23c822912fa0bdc1798171052224541a2804102d212e40fd838b0902074c4a3429d82961302148c30b007a20240358975051225ac1588293095e10d427389d1069901ae014896a807b00f4114897d00d60e244bb801705ea0bcc163406b92f600f4185896b00d60a742568433052225d214ec28513ae0a4a148c357007a25ac1428017002208a44be830b09be13ac4b8832b05560bb4148829d12c60ffc1b681a710cd13ae17a82ef054d0a760a6814f124e0a744a34291850a005c18582f505e613b421b84b1139a0a4201ec03d12d512e6144835705d912061c4838b12ee02fc4a3443d86ae0daa01ec17911c600d41428149045225f4185803d006e22b40fb89c9096a10f423b815e807b05e44718035029200f4114897d06160bdc17a801f090212d421e847702be07dc0f388ad0166251a240c28513920a5c45682c9016a25da01ec03d13ae25aa025c23302750126149836d0962011e28284ec807b00f44e5804b122a052c0248047002608a44be830b05ee0bcc3e6815f03ea079c4b1894703aa08bc09d403d809a25c401e801312d611dc21e84b508e210cc25c832b050e08a44be830b05ea0bcc15582a1052a0b4416482c512ed08a6185832511c625ac14280350452120423b843d096a0a4a240c32511c625ac01a830b02ba0c9421cc8e3139e25ea114c22912d50ebe25a843d08ee0572114c2f505de0aac1588971101201341534187887214041d7416191c60694016897d02920c2c17b82f3050a0c9c4ee89d3138e05844a388ad03ea02cc0ea8963045208b4493806d06b2061c2408433095a13ac14b83ab06d92776142830b05ea0bcc23b843d096a0a5c4e482c9115a25dc4edc0b5058d274e0a7830b06460c84471897d034a079c0b049d1865a13060b8891487470f54078820e853b0bdc179822d03a901ae4ba89d7050a0c2c177806b003200444e984ad096212d42198437087a130426f84ed08ee27444bc83230642238c4bd897d0292273c1ab836d02c20ad41d182ed054e0a744b849d185de27424ebc02f10cd274e17780190022275c4be832113a52766260843308e205724ebc28506160a5c1798019002e273616489cc93ab006400882a693a3006400889d093a725e44e8c2ab054e25c24e7c1a510cd27361638976939705e44714103820604ea4e4c31b00660b3c14b49c7863a07dc0b049c587c6108a06cc45d09ba1432069c0d90016034a4e1c35706d902be05880af02750006196800113770d3423fc9bb08f1078e0ab81e2887f10fc23f44bd88fa136c25e49c188360e0c28f89bf8a4213ca4dec5110981000e21984b88003000c000832d02cd26ee28884e49373005c06b49b781d204ea4b3c43509cd12ee21a84ba92a3109c1c1494d8166035a477c42b07b923a628884788907141424148e182a2058a46fc32d0699114627d845081df03bc075801e91b30394071801e84fb099413e43bb8166074a04cc07d01310ed61dd82f30769235e0a981bd0319078e059839303a5078615582b1102905760a4815c83b307640f188d711de076c4a841d983c207b40ec81eb11bd235e0ef81f111b1078e47081e183c2078c0fa88d683c323a40f0894c91c323844a281e712cd014e02780530275) (q (ReplayFast.packedGroup 6 0x2402537c7e711e60ab447d4a6d842e08843754a6b85360b524c9c2af0562264a534c3d91369299e3708717074e1c52532c16b1391298e064867a86d300a41b444e7809a139a1b4c06100d701ac1b44a61867e13da37cc48114851bd637a824f04821be237ac6f5048e1c0a52fc01100d129761d583a90e41296e02682a683970e2c05481ca86970d2c1494a59887e0a4a0e4c0a90391141e28383dc80930c5c0244a09884e2822513c02d144d270e18b89c293cf0c7c4f34a33806a28ca207c141081d12ae14284aa94870c445214a578076035a52ac0af01ad27de1ea89f686630cc4199842284030f0c1004a5380aa0a92528c339054d293e028813a949b0e5c0ea40fb828a03ea525c141028e05142ce4a499492292c3a780c50c9d292e06580c70c71292630d869101921aaa4ebc371010e129c25284530992138c4eb809e948f0d9c21383809443021c1b882ba83930e2c0e442c5895a0a4a101c033052a12b41b680a90392080c162447f81ea03520b3c041069a11fc0b349e7806a0a4a4e9c14d061a2882373c0b313a61b9a260c9e7098129161d487c494870ac41b44a418d7e01f4303415d805a057251fc0b303a912ce192803911c10a7e022832f053d061e0c384b281170e4c0ea40898112022c133425f845a097a0d8c08d036113ee055838909f528f613f8995932a129251dc04d05490e1602b83848697279c1a54a39808a059a3fdc1970ff528de17f819280ff01bc03f4a35865a01040b342b580de0d5c15a4a01865a280216fc3d505bd28ce01680270fa91d560a0875494630c7c01a815c945f0c7c01a83af052d28b619a82a28487090c36d4a2b8952143a514c42d07ba143c254827e87670bc41d9443f887e12da50ac00b1429289e0d2815c944b0e442754a1d831e28740c640bd81be02f406cc0d901f5115e16784569447010c03143b385fe0eca4f5c9eb069928861ac846c943f168c10d85a4943b0be4008816e8e471c8c08c408180de11dc2248080875b013415440cd8f4208743bf4091819a02441d64a1b8076058a347c6910d1e090c34f4a19855e0cac02182a084e709cc13681c2942f0cd41544a15802601a2509c42f13a3051c4e8439787360e5a508c3c107b5041e0748106941f267c13f4a0d81be0f041694a0b86e20e02101c21d01ba0f0c1014a0986ce102a16fc0f105bd02f61e083dc817302f405c813a89130fcc2444a07825203e2502c16b037d27a64f482929407084c2f543b787260eda221c11308850a4609f845308ca0a42234c46901392806020816881ff017c07f49ff86ba064a4fec0c5027a0462203c3f3080d27ee01b806893f30214291843293ef03c416e49f581d20b724edc01301a113e6213813f06ce01f427c44c593b613124f9c0e1078e137a4f8c10500b2027a290c521013d27be233811a93db010419684fa93d7259c17649e9869a279e4b384ae93cb0cf415449e381ce04224f0c51108651dce19083b68eab09f408d872388ca129a276c39109d911a6228846889970a040e1443786e6021426584c308aa123427984370e4602721e8c3d108450e5e1cb842283630dd40d84723833e0e02373c03b11c108ee1fc823a8d3b02141b984f8881f095420745e5810a0272292c69d0bca1c8c29282810ea914963b9813f085e14944d282510dcd277e0c0843693bb10a413e840709c212824edc4d105a91d7e02f809e8a4b129427184a70992114c3af8524939f10bc4e7477788b6113a391c69d0eee1b9c13181c10bca1c8c3b9813f00fa02141b984270ed30d9c27c475f8ebe1da41b889d7810e0aec157838293a70bcc0e949d184fa267c04e49cf937e273648b838088cf119c28e485590aa069449f49cb8236145c04e49c981ce0842148c2910235271e4cf827c881f10a413e42b986e20ae21c2c34105510dfe1c2840f06fd26fe0a089a5885e09f24cfc453094d26562718382924f0dc414d82ba922f12a427f491184ce12b246bc45d094d22ee08983f3057a0b82292c09f010e1da2291c4f1013d1486261844a8a3f027c27883828a33046c050851788a2118a289c3f305c1144621a84068a1704e408545038526120423544fb800a11aa26fc13109bd13e604e838109e3115427f44e98636140a26ec087013d136e00384d98026035a024c285009112c615784e88867109c2194099827e0262255c02909610ffe13283fe86d30a141b440cf8066033a13fc26504fd06c613581b0831305340c442a1850e0a82101c269040505a60a5816882cf052c0b341b384d606ca15ac2890569057e0a4815e8397053c0e5427b84ca09ea13cc26504f109de132827685270a141494297850a0a5a14fc287053d0ae617382b8887712ac21d44a9895612a2246c4ab0919117e255845e88ab12ac22a413189ba04c2232c4dd08c9132626e84c8893b137426c445389ba114a22ec4dd08b9111e24e8446800b136c002444989b61122271c4fb09f1131e27d84c68923142c24844d18a16134225fc50b097d138628c851689af146426b44978a32125a242c519090911be290846e89ab148426a44cd8a421332261c52109850dde2898376892b144c24a446d8a2211b2133c51104cd106e291841a89bf149420d446f8a3e106a1bbc4f106ed0bb627082ec88db137c176446b89c60bb2098c46d026111a623581308877) (ReplayFast.packedGroup 6 0x23dc18688f493ff24141ec8908928b29a44d8492d8c82084c32946478e8e191c10f877e91032204164888686970c44196834a8c9f187c32748fd81d2232e1e682da8d4f037439f44c18562130452146a5930224b443642c180860a2c001826705822862347c341074605ba332c2fb05e60d4a178c14704a201f4465424585e20bfc1dc41c78d1e1a9c12286a48157071c4a24091871202ac04841d7845e075a092c0cd0cd1028601b88fc8137026c09280a0887709a406e843a8c6f10a408987548c5b051c290c0870a42288230fc6630c5a070431b85a90c3e01f409f85e508a613f4219866493df0bbc17d83b8925b067c49649df831a01cc54849c9879e0fa242cc34f06a20c22079c0f302750656421819510b126b64b58977059622b249bc2f905e20d4a0fcc3a703f121e61e789c8906720cc49b88f7032e21e245fc03714a90dd645f8999059626b2046c375011924d60a6806d04cd11a60428468926327bc20243dd84360f7228ec51d095209f2193c32713bd1ede17382e30f6d23f605a801e84030d5c15b406180460182053c3d7074a0ed44d940a5814e029405482008fd3015c3f4405380a605ba3f9c931126a0abc3f948f190ea21ec15588828fcb1f9447888fc8fd30d0415347e58fd21f8c15587e48f6b08d44ff47ab8f6a0e643ad83a70f550e661d28a78872b0e641ca8422871f0e3c1c68422955704fc12e807d02350c9619283b8954b051c129827c87bf10641ef44a18646128413b4a8187960f24184427f84fe04bc251845b01fd283e0a38a0e94c325dc4be82c912d5289e0a38087085e0dc428f4a0f941e027a07fc14301fd235e46b8aa885bb0f3416e4a1385462a6c508c33d084526a64cd89a91041276602882a4939b0dcc4ce49c7828e09f2444c34906e6222450849a5828e10bc4eb827c933b10ac55542d586e210ac1a4838309ee13f426882d49283283c04e477386420d4c17d877285ab132416a493f950213f248bc9170e96094c3b04917849609643cb490b86e21f6a465c9c70141231e0438a128a97152c2a6801e911329841c146d986e21312121c6d904861ba2090c13f04ba01f40904279885e273413c47fb863e1fea2dbc1430b6d21c618c8a268a1b0f54286486386322762428c86910c60aac430484f834a231a41cc7e110e120ce41981a5033e232a419c851033220ea3f0c8330fc11fae48587eb111120ce0d3819d034620ca3f0c7e11072066442747e1834a1f8242ac855127d233e48b8aa89193239c435819712551f860cf81a711911f3e3f087ce90ab2154467819f107d1f860cf81a50fc124fe49f8885032e241a3edc91713491f5e3eb82ab0fb5245e48b8aa48ff70c5c188890a8fa30c4c18c831f13391f3e3e881990f9d191610d86448fd7065c4a047dd8fba1fec3f5485583322152556c8d9021526fe4cc89b5059226b2274c033059e13a24cac317063924be2178995137d1dee10e877a81b3087406c487190e224bc0cb88ec95570d241c14aa9885e09fa091c31f024521f6156887c954b10bc1c04a7787e6044c17042478cda08643c64169808a05a2122c245048e1aba2dbc145027a16da50fc757042e1e02501caa50c9517ae2f58a770be117ae2f58221043617522f5ca030a4917a62f58a1f044a08742f445eb8be216bc10c85ea954f0e9c1d4860893530ab44d44aa584461d2a551c97112f20aac4b549ab816e26aa13dc42d04f52a861c981d29173191c10d8652819b22e40664a9f8086010448f4a9d9312260c158880e94eb29d43a94a9b86720a8a1bcc2ef06f12a6631c861b04b6195a353c241049a093c3534a97844a088431d478384421e0a1bcc2f106f12a5618b836888c30e4c23044b9817608bc0e742d587820a6c25c82d495270d6c0c84a9180ea04ea1ffc42113ea0ce41ff4a8f85621f62546c35b031d29ce12684428dd708543754a2b8a9a152c18444d98992129a1ffca7309b10f760a0825507fe28ac1ee4a8b85f60bfc1bc40d981ba0f0c06c4a89843e1492100c20108612a1e0a981570419145628a840489af0b9445d83f309ae106a542c68104aa1c7a1eec425074a0f72541c25b0ce92a06264892694ff07a446d48fd91fa0ab447a44c5810e131207ec0c9075203f253ec8bd0c4a18b4065861289b3296c15182a709b2041a53dc3a508091ed63da87ad07521d82343c0c9018e1a1a046c08d098b0384262463f874a0e9c31f4467880a119c08c4a7987561492262c29b078e1312209c413044a088431244138c52088c36d44018826100206cc0d907b9004e00b801301250b4e07082d294c729e4531869a94f30314063876c94c7032435e48bd917a298c33848bd818a031c37044c5898a0aea45cc22504321e2a45bc8b711720aac45e4a73800e0a9a25cc12f0575078625c81e091e30ac415788f081e702bc0794a39878608741ef49ab817604ea411c21f04321b5a286c0f104211176411899d055a26aa091c03502450f861978a38875f02ec5394123875e279a090c11313de101a08fc81f13320ab44d3411d8196040608e8121023d03f61f0850d08ba040409180fc8403124c1004a778bd2085c2eb4a758ca6088c3d04a4592fe2034158896e903b0e9c52241e1903a07844084a73845e075226fc3c301ba137a536ca6d0de6084c3804a5f8012297a538c7ed055a))) (q (ReplayFast.packedGroup 6 0x155615887f688bb11744c988130556205a169c7f30aaa0b4c3fa455585560ab43fc455391062a3c43a421d8f02087432b40f781ee22d22a8c55104a6094436045518f3e0974355454f82260fcc498454d8a9a153c2d080cb0b39153e06380c90b6915362d485dd018a16ea1cbc08b03a203ac147412584361492066c0cd11720492199c79904321e12147c28f04220ccc1a941d3872e074a2a3c5470a9a21fc0cb893a8a9b06640d288528347068c2a5c1a1110907de44881f703ca25822a4c1e503de251a2a3c83d11fe067c466454587ce0f240e942d785ae27922a1c80f055a261a138c27101ce04ea0bbc3cf01ce05da2a0c4230a56294229fc3a5081514260748108811f023c0df430f861e237a22cc31b0a1107260f481c8819f0b3c0678459052912862128a7a85ef050412684a105ed14f626683e68a7714ac15344578636115a1c4c38913a514e63a8829b0e99048e0d281228a6f001c4ed45358b46084c2d24531806e035a22bc1e908ad14be04383710ed114b644581971285079e41b886d03ce2172293c3cd07cd145e0cf890e8887044c4fe4407827e01f44e5400d8a2e110c2a08427048208fc006853706ce10cc27a84e1080e14f2221c5270aae149c298813f001a090411f807d0bca113419185990ad6110c2c745278a2e149c296800d0a2e0dcc04284f90a8914b628b8427001a0dcc120823f0a4e021409f84f90aa6044c1f984670aa1149e2138241047e0034296852707e60d9c4f045178b3614bc29f813f001a16542aa811300fa2aac28b85e48a670c841dc452b80aa293a291c07d13a1146e0a1805f0a46267225ec3391421028625e83e0801f003c05044df801e2162266c00f150112560078aac81df003c077440d801e236200fc00f003d0c260078308881306640d28846860f20c40cf88c28607244c0cb884a8603015c34741d78176075a047c00f0356003404742fd84d2137a07ec22301f90bde0a08a728483003414081ab038502ae120821301550b7607482dc83bb224c0ee88dc83fb10a45524155810e283a0a8c147085e1252006c00d038205440aa8855060e0bdc18182fd0a4e153c2aa85470a6e155c5158157885e051c4eb840e82a7051c554401b828e242a006c1c30502156429c85610226006c006823f0ac6150c1f981530a6603444fe80c508ca146c2b18559060e055c0a882f702aa15741dc83ab060222540cc840882a7158c2ac8539060e006c17b800d0aba0ee406b80cb0756055c4558153112e0e742ad81fd1165102e205840d0811106614d84c3099a0aec20c8a6a8a530cb4189834c809300a40244513885e28f224ac9d7155111ce02f8a0e81f7051446b80fa852b0c6c14a4305855e25a217ac8070556202a15ec2ad056225ca00cc3c70579003e007830505ea00640be83b907d50fc63e787dc8763125423942d3856224e2147c3cf04210a364128827033220ba035c02900d5003e169800e804f0fc41f782ec801f160c2c8858907e6003c21280270b120b8c146800f0b160a3c2bc402784ca09ac01342d3860a0bd41d885750ae10a3e1b8834913810a36007828d051e144a15ec2bd05a5144e1e083c30add003e2cb85810b0a003c2c6828d051e14ec2c9847f85360af44d1440588562222180c88d1132079c44f4115822a144a16fc2550c6d0b2e099810882ef21e4085817707d10a5e39189c685070fcc214840484f301f43aa4169834a23aa0adc88110e901161e7820c804f14a42af4015930e0aac4c4400f8032003c00a8068803b251c0f3897c80330c1400e828d003207840ba802703f601144b8891f03fa074c4ac4045804e07ec146801903c205d4182801d008a0ab44b5891d03fa074c4aa4045851a00640f0802703f605d4182801d10121fbc0fe81d31001009e1468019023e056c146801903c205ec5378175051e05a4408881b10321fbc2b98045004e1f620b4c2ad123a05a4474847110e221d20adc28d003207840bd8a6f02ea0a3c40a89a11322268c0148a9f134e21ec013c31f02920a0c0d2806f10e2218c100847108ee099c24082bf052d006600e80150032003c14685690ada09e44c8881111e6009c2a5815b12d60c0410f82210962265c0ba853512d509e62b6828d04f223ec16f85730ad20b2c180821f0a6a08840ba854912090c0600e80150032003c29483010a950b2e2b688e284f315b42b982df059615a42a6857f08fe14a40b58577049614ac29a88c706e2069413c447f8ada1534180c0190602064442a42cb860a0074007828d03a615ec4ac82cb0afa11fc511457d888e12dc4f342cb851e257445282cb0af115ee182801d03a615a417a81e50aea0ee44484575803a003c06b42df8fce2024147881b0ad20c1400e828d03b620040e982df0af615f415e85788ae700a401a87e68adb0bd400788e08a6b087c10982210a6a15b443c858080d701ac031432f883a0f9a0b4c32f02d115c614785018a02266c46082cb135d152618884b08a7703a4146828f05b114a60e0852888cf032c1d584668a5314a42b8857306e2021c29d857509f215222b7c56f05be161a28ac3f3117610941d284d50a2924b619e83d507592246460889103ce229247bc1f103d62632323c647125a086410a875291eb23cc48182cb112103b607688ca87230e4416347fb88420fa23e8c7d10ff6) (q (ReplayFast.packedGroup 6 0x9b4225867f098a139c516867d044e11fa262c5b313920bd433984c50cf916562c9827f0c2616cc33b8679144e18b41a4829905361654341459380b209fc3098593061619f22c9c68100b219dc2cb85930d05165e33b868104fe184c2d981770ce60c2c33e86d90cf1164e16a867884ff09fc2d94591828a0f041128a2884ff1644337827f0cfa19dc02f80850286037c04f844f08b622f407c451b810a0dcc28d4591838219d42c9827f0cfa19dc2d981c10cea037c07f845b0946054c340427f8cee09fc2d9451f83ea27da13fc27f0d06050c02f86810cf2021c1b88685084e0bd41a1851e84ff19dc2cb85b304fe19d434083730b21165e2d9827f0cea165c04285908b2f146c340427f8286017c216822504fe283a225c68108961a0c33b836f0842267427e84c90b66165c309867905aa288433e829913e9165e2d9844b0d060dbc33b899d09fa114c02f814309ba19e2225c67706de1a042cb85b30cf2021c34284270ff60d0c2738383127e19f220cc08709ba106422545978ff60d0c30986770b66017c0a185b30d020dbc33c84dd08a613f41c184270d09165616e867c8b27087c3384591838219ba106ca87041a0e4c184453b8f6a14ea233c03108cd163e4b58a2f11c509ae50b826a8aef019423c45718bf601f435b41cb83d2072a1f8c6b50b721ac400d86a887a71c4c1a48714863f2a1437f42c9859223ca18ec39914ba1ba2181c31f06390bfe17f8a3e846f00244dc407580ea08dc51b830283a70bac0e94385842608843c54125824a1d1a0e9c1d30aed0bce1f88833055a151a0dfc385153606fa0c3c31b030d023636e86df0dc61b5c04686c885cb0bec179835305c909ae1c2817e83371fac1e9819b0fd506660cc885a84a3050c13541d384a215c20e7c1cf03a5163603e86c68b17292c30d457d8c8a193219dc33b02dd06f60de8072866715f4199452f884e14ba1cbc393072d162609f89ca859b09a4166458784da29522c0c3a50d0915f6112877a8a7714ec21144b982d6070a1ecc3d9061d0b960b7817e84df0b9425c8560802b00544c141cf84de073a19cc339075915ae4008955055a25622b1c2ab0ffd155626d8a550ac6035a234c395109110fe21f8a00883b1e4c3d982550d690b2648182c912110f4607482db083a10841e8426b84d611a22a1c543042a088c37943058aaa0c1411082130f11157650f87a28aab0c143be82170f3914d603e856a860b14943a7821b0e890b5e16b85250e82086c3a542f5879a0fa215ec5350ab90a7e18282bd05e9090e404829f12d5063e0c7824287630ec454b85810a49150e3138631042e189214fc2ad12e10286050829e8347068c2be43b194061e52182c96d060a2012161c93d0aaa24ca113c395058508462a1898282bf089c1d8815e83eb1fa410841ed83da07d22c2c00901ad160e19a852a842314341518a53067a08422bcca3504171be423e4055841a01541054517908a145c46a455186220c5c4bf435d9162226c0cf882886b70d9c33642d386b60d744e2419d85a606744354209846a2874546882d08460824025429d94160a74510412186ce109c090445d894a138c22e453b83722a4a299c38f0a6511761b3837e83db23dc47581ed121107d6471896303ea25f2181c9ab03a9068e0d1879704b61aa20f2c88308ba26c20d1c24f049a1ae20b4c53b0346069c0b441958fc206520e8c5510e2e1bf412a867a817722bc47281e5129102de5508393017602dc18181d08aeb0ee42adca8b071d0e461c888ca8a470894544425184ba09443ab4031806a00c2282c41513b9119e0178504806300b4018882a87cb10741f2439b84a2148a175c55b0ae9033e01980ce85cb0e6c2bc42cd85ca27ca14bc13f052d0b0612d846681230b34048427985d60b02052c2690149083e128827881df083c54380ee8b03087c32d42d785ae084c3c1457f844a086c324457d8d261d2c12a87608af71bec38482210db9139e16e80e909ce042a209c4130c622a2438043d187a2108a2bbc6e90aee1b6a121c6f5048515d62ba8a830e0515e611881d08aef09543384575849e0934342433b84e60cea25ec4bd0a5515c62ad869104a61a7a2b7c0bf0a0114160198824860709bc09d41a1860623120cdc199034a215a0cac839032a066c0d088d2834720fc0d1886e833b21340ce885e881b0bbc282401f881a007c05781088a9725bc430819f124914ee4c5854b120d11760d2890487a721040cf88d085a70b4c0d3819b12550b4e4b2819f124509261e982d3033e1172119c7f1033e20320e3c8c9038e067c42741c7906e0664426418d846a063413784bd031a08cc29d418f838e094412e82490f1d06360c7818d05f227522adc24b04ae096435743f78d0e18540658634863f0c6c18f8995121d08f611e83f70ab515b6280861e8ad71ab434882170d41137e21083e687f30fdc1fc84de8097012c4ef423586ba08d40c7456980fa1a6a295c52b0551158e00b80928ac30cec02943dd87860f721e9c3d30fae0ac443e455991ce1564458455f903e266415889b087a721cc43b82af0fa90f461e883d3061107de44881f714fe24222aec5d70b4208642ea421d843a1e8a2adc3f9061112d625a87d88ab307944a54557920a23cc15588fa85af1de410b879481ef03dc407405580aa0b5a039c0730125) (ReplayFast.packedGroup 6 0x162a581d5038e0a14017814f02f60254406892b12fe29140a6806d00c20d74373803b030a05c40fd847d0f9a1114020808100c6028c0024061812a24ac036814d038e05ec0ea8a4512fe20340178285055212b425b84af11d2111c4b381710f9a15e40208a01061e06b41338061012e029204ac1c7029e05ec0ea819f0fe224a452184ad11d206144568a43095e259c25688e905620c6c0178285038e05c43e6814b06d20104500830f012e01e404a836a830b071c37381fb02e228043e6414f863600bc14281d5038e06140cf87f11242053c1c5817b1252290c25681710f9a0cb41a5836308d906160ea81c7129605ec1c5892b029a203418d802f050a071c4bf8a4502e21f342bc832d030a140a0eac179038d072e474832d140209fc0fd816110c9052653e8376821f10a428e828281ab2304061c31d14cd0196032801e807300e401d810c816f0e4c1dc408f810e13441534081887e12aa03fc9e3009b062c05b4049802e023c0ea404794fa034c456403d876a0e64460403580fe01244718047101205f44bd896b006a28c423b848105262a8c0268a5b14760be417d803d142a27ec16381ca807b00f4006850910920f4203fc4390093011c0bc8808808f0a24471886712f625ac0918867009225e40ba891500fe025414488e312f621c423a804708e226f418c804101860524011896b0b1e0a14156897506ae01bc04082b5087a270c15b8267021e0dc44a882bf05c213ca03fc28911c6219c4bd887108ee1124061802300fe25d2061c2890871028e07a80a3018603544564289809205ec4bc40498512012448a817111c625ec433812312d50a260248915055e1fa44b8404992ea25ec1ab804905120c34020814b12d600a41588a43152a01ac1a584ad02860df44748a35086e0b44433436b814a099a168c9bd00de0ad41688a2085130a24186832d02960daa024c289061a0cb40a5804906d70e1c2354049861a01241bd836b09de0e1e2408a4312d501263e5896b065a0ac426083a100910b461c38043050e000c13382791432028c4bb82d109d50e861df83ef074210941078506871f298c06988b4851b13c4101419788d20a34449819711390d0633487b100be1832118c34104620e3a204c4090341020618c81a501010dde06988c086130c241bb861c882f084c313441181be050c02f841887f30fe4247439b948e096421a8a08817f02fc286816086ef031c065863a8613031c064869285fb1b743b083670eb90b9e21684bc85b307bc16c42e385fa1b72093c1b915190096093802484a3049c12840a5824e0292153c1270861083e093846e82570e6c095820e854b0a9c15242c186420ddc184412d843211ca093c7b7024e0b9c17186ba824f105c17382e3025a049c20887b905821d9a149c31705250b8626184d50576105417040f980be080c3bb80f8898b29c447c44bf82a6136451044bd828e250200ac17d0029126e4d688f503b6152445244998952271a22ec45d03f9125e2e6872f010e1cc41b886cf0e6613e434444938eda20743e1447f83b607c44b04469851a067c0d2888c87130e2422cc5d90e961d74463875884e71d343a587530e7e1b643a8403384e600ca104c2730411115e139853a84df09cc137407584e601d2225c27308d10f4613983d0887709cc2aa422784e6089a211c2730a65106e139858285a709cc16943fd84e6156a1fdc2730979007e139801e87a709cc29543bd84e615821cbc2730a8103ce13980f2872b09cc45f438f84e629321bbc273071d0db61398a1280a709cc029435584e626da081c273020502e613980b8815f09cc057434184e6108a09dc27302750cce2fb870500fa1aca198c27315160e52155c1db03de229c45082ab11450ca60ed81ef114d0c5629286dd0dca1b7c16a86e285fb1c24111862a85b307c4460429587a61c12115c70700fa1ad2101c1430ebd073601b894c839726b42c741c984e60434033801e81df002c0e680ee835f09cc2ba410580ca04120c3c64304aa185a098c131030e1cfc12a8748830f096c126878082631a84346824f0d4504464c1898b024623aa06ec9ff11c5033e196834081130ccc2be866080e30b642db858a807f0c444f4403386620fa2012c315071600940c382a909d20ff41fd84ad095e033c22b813d06da072c08881c9071602a40a782cf00660a14044822b06b211b401f829506520bf201fc03f00e2099a044c3c304d20374054814f00660a1424c849b092e124c19f81310836080c51c808906520dec1aa81af06ed0d2e158834a852b10ec2878a38830f061c14a436980820ac41b4433d948e0d9c2138510837b05e4086404b826a012a027c04f03790b6e190839685b304f409f81410b490a9e16d82d9067a0a9a1c4c5d900fa1a4a0dfc9d9037d0d064dd8a00860314943a4821b0ead0ace0be810c826f078c2a2404b826604dc02540d1816203420c5c1390211023e00b80090316023a154c2cf08b1015e1a0805706020aa20aec82113360ac44d94081805a02040ae428b8a4a189437286dd0d92146c2e0427f85160e22136c6810b2a19d433b82b304da1a0c215834904fd0ace1b8867884ff09fc309867b0b2a19d433b85930b660e0c27b84fd099209b43418679010e249c33e8581097e0cfc15983db05320ef44fa426d8cf219ec13f86130cee)))) (q (q (ReplayFast.packedGroup 6 0xa0401b80d7016a03b40588a1b03a627bc1e98015019d027e46d81df1211026604c86910c2e086434640998132186c10986188133087c10a86a081170dcc050403980721dca023c1db114900e6045817d00720c8402381c1035d011e13181d301a6011a045c08b047e05ec01c8321073e0d0c069802b016e108c1b7809f00e2026405480ab0cd624bc31040ab8852043c13e86670b56275c32f40a98ca6195c3288951086a122204fc3d704ea0704019800b06ea126c47a89ad0632057a04cc65d0cb2043c325408b848a02640458241050200d41a7817507c600e4190839f06860834160836f013e02a432b895109ea138454c828109121942054c42f04260e0c32484ff049e126204fc6430c7211743124099806a0a041a7817507c600e41908099041a0af204cc035050205d401c82bd05a60c841478045026608ec16d408b806a0a041a7817500720f8c1908647051e0114106813301d60b4c11d808a807305ec1908039066a0d4c0be810d013223f426d826a813305f4086830b09d900e6159817d08f205d43b98879013200e4211409982ea1dcc43c81e3069e0f8c2858479001a0c8414080af04c208f42c284568073107c0f182630472049c0c7819504221b7437d86f701561bb2019c09f0d6603dc13a80330c9e00e404c854d00be050c0e0849713f222f204fc0f704ea00cc3278039013215340a180c5013d026636080c50edd00e601982750c9e0a0411f80390d82182409e81c1092e1c5c042807d01321eb201cc03304ea193c07b80390b76070424b826d010a1acc1468432807303dc01982750c9e04f401c85dd013f1b8403e852f0ec500e613a80330c9e070424b80390b8603dc13a80330c9e10cc27e84650152180a01cc1c1092e03dc0428373027a00e4382805f013e113419180a90e2100e627c80f6806700e4136828103821b0401984968207136c052403980720a04081823f0e2e1f043048113010a101a081c28101ee109c0bb81c1092e0dcc01986ef0b8604fc04287110016044c1f988fd059a1c3a019c0f706ce08fc1b98433067a13d41f683f309c200cc205839f0a4e0fac070817d023e1ea207bc6bd0c0a006403e813f0eda095c14884a701ee1e6c081827681ef006435e876d04ae181403e80f702261efa04cc05f0132113c226845b0646281c08b41038206087c109866302ee1e1a081c6bd00321f1412e87c3084a181403e813f0926153c3df40f78c0a04fc08d846308a2179401c40f186121eac46040e1875a11e41e940dd8186052206dc0db0ac6200a06dc2ad0562256a060c0c10219025e19384f2811f145c0d28198808f03dc4b140198e0e006431780470e321714208870c803309b438f80970e0e006438e80db04b61b9200cc5c5027e1c4c023871902ee1bc438d870d04d20064089808e81b71c4c0238719012e17141e0870d14d6021c14d84cf09a6138426384a1082a0aea04bc7130b8a011c38c812f01b604a407086f102ee1c7404b86ff050208fc28a871a812f109409f8255081e0a5c25380c108a627c2023c713008e18bc074809711fa042406ac3ff0895025e023862f0dca025c38e83a900420c2c28483b502fa073401b896101ba035c0ed80b514c1025e023862f0dfe025c38e81770de21b94136821305ee1c6a04bc6ff0b8a09b409f871f063e0e94087871a808f011c18f80f504c60e3a023c26d0dca031438f825b01ea0a0413080470dca0f54078850d0746025c0b281c5046208bc1b781bb02761b44041817503660bd4245871d0922088c0fc40478de2085402340b98cd20d6c31840398382125a010c021007202e42c381790a1502e60de802181a6008204ac4cd07d100860e0810302f607041f58095050205e40e08021096a05ec1f5800b0a02290405c819f066607840c682c2804315b4005c00b00410256136828b01aa18ac31886330c7e025206ac0c501a90416130828082070ff4192403f87ee125a000c32d000200fa077c0530aee05ba072c3010aba084c110878c819f044443740b9928a00d2056c24d049609b200ec47f003902a612d8442814b03940824033879600ca051c1b50411025e00b80ee80eb04d403a403183ce11fc0188844812b05e40ae40818a0a1f6a03cc3bf041d01a60e0816e80c729d42918641044219a2030c0610efe1d4c10b87a080c30e14092403b8282051c2da403183be20d2011c57314661f8c011883a805f01a408180b101ad00ae2338031107600ac4474029865600fa012c147021d008619882c68017004c05c4005800a218400281c7001605e43e9400b804200144358317050a21341ac814d038e00a4158800b06ba286c35281710f9a0cb40208369007601840c28a3510ba060c1c581ff08da27b422080ad04a2018a005c021056200a4002886b062e0a14426814d038e0094352816302e2002c3e68041005e21740548061146a060c13382c480c30ac4014831714b100ee1058a00805f118455083d703f6033a012c00500420ac4426886b033a08fc0e382cf055212b4012885d039605c43e6402583d20092010c005038e05ec4344005838e001435284b302c6286c0bd81710a96002c01088ad0f9a1544119802f1252067c4bf402f850a010415882c511d228040fd8aa1005e067c49a80a9129500be158804102960a14495892106d20a4c05480791221) (q (ReplayFast.packedGroup 6 0xd9c03e869c8007000c00b842f002a007c02f800f134a1a5417886de801f007c07a800f0006005400b827504aa1a540a884110132147c014401f8046149413a802702ee0344012823f00d6046c09a801f009a08e2012c023001e000c00b842f002a051c4d289c701021a543b384a706ca0b7c089802508ca127403d8119012229da013c003002e00cc00a400f8ed6005400b80230a4a000c007864300be10bc0a38275010e26942088521025a1dc414c89f70261000e3ac8761002e0054001845d0db9000e013863b0aca159c3b08023002e005400181fd0db9000e0438371085e051c13284a7093e129422984c909c6137415d8a0b00b60cac1b2836113d60d341f784e5041e000c1e282a0804f1d840118015002e051c13a80f50d26068c2078081094e0d9422984c9052201ec3ac8371010e137415d84b1125d008e00a8017028e09d4011802b0aca1d641b88087004e03d434981a3081e24bc00d8459094e01ec03b8453093a132426e82b90576288c0218440804f00540158759010e005c1b885650ace008c1eb842f028e099413a83b10c76054c0aa8513097e233c17384a3094e127c02e805b068e0d141b084d109920ae403780df143212ec013807905d900ce31e8187134900ae0118017005609d400a803302a2269410d813080671d0c34a83dd0ec500ae00b8023002a0d2422e83d70a3e0c52014c0150eca055c34c402387ae005400b827501f61dac0a882d501ca147c3b840178eea10a400a869b02561b9200ac0230bc6005c2ed8371002a002c07c81450bce1f6c1b385c0802b005c2d080290bbe00540be82f48053005c2d081770baa0f1c2ee85b5001603e413285e30bce109c2f084d706e2176a00fc2dd079a0e5a00bc525002e008c2f185e7038217241b985c106ce291c00f84f48047005c11f8280803f138429f85dc802f178c2f380f90b820d9c129803b0101004606983d7007a0044063854d027e037403e852f0c79004606983d7007a153430b81c1007e146c078400b8042002a006c49b144a07da005c00d018a0a040e080af07ae09d400580330046005c01c8351065e137c1f3850106060b24530811707920eec008847f02be0d7c07a8073009603ca00bc0ff0546002c1eb83e9091e05fc1f5838d06760ef426d804b03ae00a424d808c801b05f43fd80c5038202bc13a82270066007c0158017142a004c006402b8fa20fac1eb8531154200d40158375093623d417e815f116e23c407a80b7117900a601182f30a8e066c014883281ab036c3f24063843a15fc123404580c6011432340a58d8601f4306406b8502063a033c1c703de065a028c5b106ce16b2016c06b01f5007e151836d145a27bc1f2401581d20354083400f82ee03ec07f800f061603840f0810d022a04a42f387710eea1d2436c876a801f040c07d8067005a029400f800f00a210ec0e08014805b05e407f83d701ea03ec00b810101c204f413a817d0fa22a8c2ab88f1005a057c0f78237116d04f607f80170202038407d801583a6098c00a410181d204f207dc0cb0f2e17f4088842f01f61ae2065c5fd03821cb4140823f0d721c2c03e87610bfa021435c813f013a113419180cb020103ee095870a81bf089406f8591141a13ec07d413d8722149a045c371011504e6390858d0c2104de1fa8188825f1f7c4da81a50fd9048e4b688e512fe048c43440d581aa232a06dc1db01b504a6121856b007211fc0ef817b098903fe1a783cb07d1013608a804d0add03e63ab874b0bae1a4409f87530e9a0dc404380f912a213f422984c904061374510863900b20c2c29c40f98e961d342eb808701fe18e4524813701f2147c35340ff8ea61d2c1a48525068605dc17a8128819f0d2421580cf09fe143c1ef899c819f115422f8203025e03fa008c0070022033c29b413781ea1d4452480df01f104d6099813502120e5423c40a583160292028c13900a104a613985d681f3050c07c4115816604da052c0a5022900be01b802e80a3014415240d183a20342093c3710be903463ad80f70bba1d8c4d2874e813f00d400e809e80a705bc0688052824b12e40bf411f8ae21c22032c5ed023e0194308860f0786143c4778aa70bcd047e2f680650c2208fc254811f0be609ec0a085bc823f17b403281c10ba6171c2468021038e06040d8860080cb184410b85e6801b00340324095801a025208dc00d07f1045e006853c822b00340e4401f801a007a007c00d001d033e0068494815f045429340a98ab202a4057406b86ce0442020c80f06862a7407a830d00d6010448c817106862a74067408f8a2e023c29640db81b6255c4a982af0ff9032e06587ac822b00e417a41118f5e1ad408987a50bf2021c088822b0b11044611f82810839043e01c817e80cb019c03240f1876a03c2041c4eb016901d60d1857b05ae0ec40b58a6508420e2403a8a0501060444110810f0f4d04462f787930d521e441b884f90f2d01d616b83b1073a01d40db8270821f08842fd87b10ae2231a060c0c1020103b60a381fd133e1372075c2fb02da0eea06bc5e30ad20062068c00701a103164e483cf00720f9a05bc1a501a60dd205ac9bf02b6069416440b183421024183404386ae0cac143830d08da010c14389bd04ce09e408a8200815f077447340ab82b206942ac80a983de076c45440a1876a) (ReplayFast.packedGroup 6 0xac0ba80bf0072007c0ac8033005a02d418281c6805b00b4001403b845a0bfc0c94037800600340ac8665006a0ebc0f8841b011e26a417140338056007c009800d0cca28fc11681c3005e142c5328421140900b653680348057007c1da801302b200340bf80eb0046007c015894d000e00b40348229002100b60158159001a05fc011801f005a058416b8a610e0900b60ac800d024900ae001800d02ba07c401a401f802602cc00f803909be03140e7401f80260fac4e481e28027098c0068159006600e41c983af021e070413789c9040a081c1db813b00260de4118401185c600d2006c00d02b2007c05080370021007e131801f001a00dc4a6802a801b000c014803302fa000c0ac803f03160b2c03f8355015200340028067015608d41fd802d05562142006c003006600fc03f815903160b2c1aa810901c6003401e817d052a00ea01fc159007a05f40018a5f02e600cc01781c1007e019c01a8a1500060b8c0f78543116e143449683390462015201fc3b3032100be00d802e807b000c01e8029805222b40f98962807b002c131402983d600a201dc159065202ea019c00305b200d200cc09710a9003e01981c30006002c007803b00321b3436a862306920e9c24b83b512fa029c10b817d04521b2a01dc1c3020a000c005803b050200841da808f045a027a01dc03300060ea424b40338386002c01e400f8006125c0648497006600ec00083a5001e1cec07d80cf0ba500ee0e1800b0daa0e943694033892e070c005803f0066006436686d3085600ea019c1430046000401980d9001e02f4021872b0a1a1c9a021c00f0046033c394850d0e6900fe0e1800b0b9e17442e985cb0b7e0d241b385cf0386002c2e8842b0ba600fc27b84f5067e138420083da807f0dfc2e7403d80021b4a01dc5bf0692017c07e8002806710ac212873a806307b4001402f882600d2013c0d5053d006e00281c2802f076c4af40158dd618a2007c2230005001601a81c1002a05ec0bc8017001e097c002400f83820054007817b02f200041eb8023000608840f0855300aa14d42f54015802e070400083d7001e008c00a885503ca0d2401a825f008a0e74030401590aa005c00083d70cca24dc00a8039013e000a00bc027002e006c007401782f605a200ac1b900460052002c005001e09240df81c100020f5c1858016801f070400083d700ea00d2000c00104c6002c007402b803a000a000c16902f605e4000801b8aa62a740d3855e802325340084015845a01240c9401183b2000a007c00f002200ac085400f802200ac08680e901c6039c0998015001e000400d824303c20c1452b83b50cca020a00dc41b04c62a7200ac00f003500460078001002a0044017805f0be2094c308402f8caa094c3364011800200541a0800f0021006e00d8002802b003c015802f101e00d400a866d0a461e8a017c02f001e08fc0158001103e00c4019860d0f4203b43e4403386ce1e8c4d2861080631eec1b387bc805f003c11f80010682004601885f1002217fc0a28371005e1f6a018c05f0caa2694330402f86ce02e402f86108057009c0078262802f0a640fa80cd00c617a400b8088804f05e40b4401b815a095c356400f8382003c39c80a50d86183409f8281047e179422683230006047407b400f80060004007802700361a2c1b9839b07561afa013c5d106e60e6c1d5860680370d9c213813f00fa048434e8736801f0a0411f873d0d8e04e4308813f010a02742268323001e016402f80c10cd9003e308800f02261f1a000c001001617ec07d81110d6e047c09f852f0f4d000600d802702fa070c0d5802d034605e401188ed1312246c18980011309006e013817d02f2070c0d580fb005a044411f801b015e28ec01584270046066c0e380b10a8e0cb41f0808b08f623a41c0848309ca13d429483d9069a138442188d308060ba403681368057009c0c0823f00b203ec016802b005e01f41f8402f822217bc2fa8371139e16e2015c1110352121c242845309ea026c0938a46803700b400d8110804f098c013803902f600b448b88ed12ca263c0f88002804f245c011802d04c6203c4c4891b004e0c444c2401b8bf61e5400d87a6805307bc45a4027838606ac1968166804700ac1cf8171005206d401381c300460a0411a804b077a034c0278270805705c4015802f02e206d401381c30016000c1da8030805705c4015802f811e065400f8262805706d40e1800b076a06d4001817302ea009c02b8171025e00ac0d2802d121a0abc480402b921e11fc4c0402982e22152013c1b5099608b4051402585de0be419b80950819008e0fb8002803f002c1da4017884e0d9c14e401584b2000a008c59d0b5a167c2d8805104ba169c1b88015001616bc52384f509c2004200ac5ad0b4e0dc42ce859f0b62097402885a500e21f6a008c53f0b51000e008800301ed003e09f8281047e1462001c00301f2002c2928017084a004400a81c10d2e1b8424b813f001d005e3b78011800603e40058017003e0ed42928011000603e40e0800b07320ed40818025046e024c017830b0045009600180f900160e641da8509004726d400f800301f2002c1b38314802f007c07d80170d3d007e06b800301f2002c3ba8399076a221a00bc015027e000c07c800b0a4a0704374872500fa273427885e4801f))) (q (ReplayFast.packedGroup 3 0xbac0068988801f00bc00180350036031400a8823082d0016002800e800f001c4224011800e2422006c9830082262a004c8eb000f000c004801d0382001c0068159002600e4087801f002e048a004c159001a0d0c0bf8023003a0704001801f0012004c012802704522724008402781de014a00ec00304c6007200fc007001a056402b8026803b001c01a81eb03b6253a009c007003900260038549008e00d2003c009000e004c0f181590061004e004800d0452034a004c0070052000a003c013001a056400f802b007205d44a68007001200ec01681c100660b941dd4033801a14341148036805b004c4a680090076) (q (ReplayFast.packedGroup 2 0x3ec286860b154e1012003c0090016000c00083d70042003400786c500fa20741da8006801f00240058001001a032c010800500322732006c0090042002c00083d700060e9c1da801080170024010800b076a030c008400980060bac131800d02f60022006c263001a000c175826302f20022006c003001e) (ReplayFast.packedGroup 0 0x1c000800d0c1d0006004800b00020f5c00280070046000c140800d00ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13729 : (runProg 6 (evenMask 217) (s13729,get4 s13729 0) p13729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h44 h84 h86 h88 h90 h92 h102 h104 h106 h110 h112
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have u108 := (R u112 (R u110 (R u104 Z2491 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2494 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2495 104) 110) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s13729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6813 u44 44) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1364,(R Z3198 u46 46),(R (R (R Z4882 u72 72) u103 103) u126 126)⟩,⟨⟨(R Z272 u38 38),(R (R (R Z7022 u44 44) u70 70) u108 108),(R Z272 u38 38),(R Z272 u38 38)⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),Z3517,(R (R (R Z5085 u78 78) u86 86) u120 120)⟩,⟨⟨(R Z591 u44 44),Z7264,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u113 Z2535 113),Z3847,(R Z5371 u86 86)⟩,⟨⟨Z1023,(R (R Z7687 u92 92) u118 118),Z1023,Z1023⟩,(R (R Z2883 u24 24) u40 40),(R Z4584 u100 100),(R Z5607 u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z6877 u44 44) u108 108),Z35,Z35⟩,Z1407,(R u127 Z3257 127),(R (R Z4920 u78 78) u126 126)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z7097 u98 98),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z1789,Z3615,(R Z5116 u78 78)⟩,⟨⟨(R u15 Z726 15),(R Z7411 u92 92),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u113 Z2569 113),Z3881,(R (R Z5417 u86 86) u126 126)⟩,⟨⟨Z1093,(R (R (R Z7771 u44 44) u101 101) u108 108),Z1093,Z1093⟩,Z2966,(R (R Z4737 u72 72) u90 90),(R Z5750 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6914 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1501,Z3351,(R (R Z4976 u90 90) u120 120)⟩,⟨⟨Z459,(R (R Z7166 u44 44) u108 108),Z459,Z459⟩,Z2099,Z3661,(R (R (R Z5177 u78 78) u106 106) u126 126)⟩,⟨⟨(R u15 Z761 15),(R Z7486 u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u113 Z2636 113),(R (R Z4186 u78 78) u126 126),(R (R Z5511 u90 90) u100 100)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u63 Z3024 63),(R (R (R Z4785 u72 72) u86 86) u90 90),(R (R (R Z5846 u106 106) u109 109) u126 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z6972 u70 70) u92 92) u98 98),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),Z3452,(R Z5034 u103 103)⟩,⟨⟨(R u15 Z531 15),(R Z7227 u92 92),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z2318 u46 46),Z3767,(R (R (R Z5333 u86 86) u90 90) u106 106)⟩,⟨⟨Z889,(R (R Z7626 u44 44) u108 108),Z889,Z889⟩,Z2755,(R Z4350 u109 109),(R (R (R Z5550 u90 90) u100 100) u126 126)⟩,⟨Z1293,(R Z3097 u44 44),(R (R (R Z4821 u72 72) u90 90) u109 109),Z6749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6824 u44 44) u92 92) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1387,(R Z3202 u46 46),(R (R (R Z4888 u72 72) u106 106) u126 126)⟩,⟨⟨(R u15 Z315 15),(R (R Z7034 u70 70) u118 118),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u49 (R u1 Z1678 1) 49),Z3536,(R (R Z5095 u78 78) u106 106)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z7286 u44 44) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,(R u113 Z2540 113),Z3860,(R (R Z5380 u86 86) u100 100)⟩,⟨⟨Z1049,(R (R Z7724 u44 44) u108 108),Z1049,Z1049⟩,(R u49 Z2920 49),(R (R Z4656 u106 106) u109 109),(R Z5636 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6889 u70 70) u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1447,(R u63 Z3268 63),(R Z4941 u86 86)⟩,⟨⟨(R u1 Z414 1),(R Z7105 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1817 u103 103),Z3619,(R (R Z5138 u78 78) u100 100)⟩,⟨⟨(R u15 Z731 15),(R Z7431 u92 92),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u49 Z2595 49),(R Z4008 u72 72),(R Z5440 u120 120)⟩,⟨⟨(R Z1100 u24 24),(R (R Z7790 u44 44) u108 108),(R Z1100 u24 24),(R Z1100 u24 24)⟩,Z2981,(R (R Z4744 u72 72) u106 106),(R (R (R Z5769 u100 100) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6920 u70 70) u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1508,Z3378,(R Z4990 u126 126)⟩,⟨⟨Z475,Z7191,Z475,Z475⟩,Z2144,Z3686,(R (R Z5313 u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7575 u92 92),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2664,(R Z4272 u86 86),(R (R Z5520 u90 90) u126 126)⟩,⟨Z1259,(R u127 Z3045 127),(R (R Z4799 u72 72) u90 90),(R (R Z5872 u120 120) u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z6979 u70 70) u92 92),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,(R u63 (R u15 Z1572 15) 63),Z3463,(R Z5054 u120 120)⟩,⟨⟨(R u79 Z545 79),(R Z7237 u92 92),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u49 Z2510 49),Z3799,(R (R (R Z5339 u86 86) u90 90) u126 126)⟩,⟨⟨(R Z941 u20 20),(R (R Z7643 u92 92) u98 98),(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2774 u38 38),(R (R Z4384 u90 90) u100 100),(R (R Z5564 u90 90) u103 103)⟩,⟨Z1298,(R (R (R Z3122 u92 92) u108 108) u128 128),(R Z4827 u72 72),Z6761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z6843 u44 44) u98 98) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1392 u92 92),(R u63 Z3235 63),(R (R Z4903 u72 72) u126 126)⟩,⟨⟨(R u79 Z343 79),(R (R Z7048 u44 44) u108 108),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1733 u38 38),Z3566,(R (R Z5104 u78 78) u90 90)⟩,⟨⟨(R u15 Z621 15),(R Z7295 u92 92),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u49 Z2544 49),Z3866,(R (R (R Z5398 u86 86) u106 106) u109 109)⟩,⟨⟨(R Z1072 u86 86),(R (R (R Z7736 u44 44) u98 98) u108 108),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u113 Z2946 113),(R (R Z4672 u106 106) u126 126),(R (R Z5709 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6901 u70 70),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1480,Z3317,(R Z4950 u86 86)⟩,⟨⟨(R u65 Z437 65),(R (R Z7116 u92 92) u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1834,Z3635,(R (R (R Z5149 u78 78) u100 100) u103 103)⟩,⟨⟨(R u15 Z741 15),(R Z7444 u98 98),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u113 Z2621 113),(R (R Z4046 u72 72) u126 126),(R (R Z5491 u106 106) u120 120)⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z7846 u44 44) u108 108) u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R (R Z3012 u106 106) u126 126),(R (R Z4750 u72 72) u126 126),(R (R Z5786 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6936 u70 70) u98 98),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1514,Z3395,(R Z5007 u109 109)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z7199,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z2189,Z3719,(R (R Z5324 u86 86) u120 120)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7587,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u84 Z2688 84),(R (R Z4286 u86 86) u106 106),(R Z5536 u90 90)⟩,⟨(R Z1283 u90 90),(R u127 Z3056 127),(R Z4811 u72 72),(R Z6716 u70 70)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6990 u70 70) u118 118),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u127 (R u79 Z1598 79) 127),Z3488,(R (R (R Z5074 u78 78) u86 86) u90 90)⟩,⟨⟨(R u79 Z557 79),(R Z7248 u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u113 Z2526 113),Z3820,(R (R Z5349 u86 86) u120 120)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z7655 u44 44) u92 92) u108 108),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R u63 Z2814 63),(R Z4524 u103 103),(R (R Z5576 u90 90) u126 126)⟩,⟨Z1303,(R u63 Z3126 63),(R Z4857 u72 72),(R Z6781 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z6858 u44 44) u101 101) u108 108),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1400,(R u63 Z3241 63),(R Z4908 u78 78)⟩,⟨⟨(R Z374 u24 24),Z7069,(R Z374 u24 24),(R Z374 u24 24)⟩,Z1765,Z3593,(R (R Z5109 u78 78) u90 90)⟩,⟨⟨(R Z694 u46 46),(R (R Z7348 u44 44) u108 108),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u49 Z2548 49),Z3875,(R (R Z5405 u86 86) u120 120)⟩,⟨⟨Z1083,(R (R (R (R Z7761 u44 44) u98 98) u108 108) u118 118),Z1083,Z1083⟩,(R u113 Z2955 113),(R (R Z4706 u109 109) u126 126),(R Z5730 u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6906 u70 70),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1496,Z3324,(R Z4968 u90 90)⟩,⟨⟨(R u65 Z447 65),(R (R Z7140 u44 44) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z2001 u40 40),Z3642,(R (R (R Z5156 u78 78) u100 100) u126 126)⟩,⟨⟨(R u79 Z751 79),Z7458,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u113 Z2632 113),(R Z4130 u78 78),(R Z5506 u120 120)⟩,⟨(R u88 Z1159 88),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z4758 u72 72) u78 78) u100 100),(R (R (R Z5831 u103 103) u109 109) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z6944 u70 70) u118 118),Z141,Z141⟩,Z1518,Z3420,(R (R Z5016 u100 100) u109 109)⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z7216,(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,(R (R Z2237 u108 108) u111 111),Z3739,(R (R Z5328 u86 86) u90 90)⟩,⟨⟨Z864,(R (R Z7600 u44 44) u108 108),Z864,Z864⟩,(R u49 Z2707 49),(R Z4314 u90 90),(R (R (R Z5543 u90 90) u100 100) u103 103)⟩,⟨Z1289,Z3086,(R (R (R Z4816 u72 72) u90 90) u100 100),(R (R (R Z6726 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨Z250,(R (R (R Z6999 u70 70) u98 98) u118 118),Z250,Z250⟩,(R Z1628 u24 24),Z3498,(R (R (R Z5080 u78 78) u86 86) u103 103)⟩,⟨⟨(R Z587 u44 44),(R Z7256 u98 98),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u113 Z2530 113),Z3829,(R (R Z5362 u86 86) u126 126)⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R (R (R Z7679 u44 44) u92 92) u108 108),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R (R Z2855 u103 103) u120 120),(R (R Z4564 u100 100) u106 106),(R Z5598 u100 100)⟩,⟨Z1311,(R u127 Z3165 127),(R (R (R Z4865 u72 72) u100 100) u120 120),Z6790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6815,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1366,Z3199,(R (R (R Z4884 u72 72) u106 106) u109 109)⟩,⟨⟨Z300,(R (R (R Z7028 u44 44) u70 70) u108 108),Z300,Z300⟩,Z1659,Z3521,(R (R Z5086 u78 78) u86 86)⟩,⟨⟨Z593,(R (R Z7278 u44 44) u108 108),Z593,Z593⟩,(R u113 Z2536 113),Z3848,(R (R Z5372 u86 86) u126 126)⟩,⟨⟨Z1026,(R (R (R Z7692 u44 44) u98 98) u108 108),Z1026,Z1026⟩,(R (R Z2884 u24 24) u40 40),(R (R Z4624 u103 103) u106 106),(R Z5615 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6881 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1410,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z4937 u86 86)⟩,⟨⟨Z406,Z7098,Z406,Z406⟩,(R (R Z1812 u100 100) u103 103),Z3616,(R (R Z5126 u78 78) u126 126)⟩,⟨⟨(R u15 Z727 15),(R Z7423 u92 92),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u113 Z2571 113),Z3882,(R Z5429 u90 90)⟩,⟨⟨Z1094,(R (R Z7782 u44 44) u108 108),Z1094,Z1094⟩,Z2972,(R Z4738 u72 72),(R Z5752 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6915 u70 70) u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1504,Z3352,(R (R Z4978 u90 90) u126 126)⟩,⟨⟨Z463,Z7173,Z463,Z463⟩,(R (R Z2130 u106 106) u109 109),Z3680,(R (R Z5190 u78 78) u120 120)⟩,⟨⟨(R u15 Z763 15),(R Z7488 u118 118),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2647,(R Z4254 u86 86),(R (R Z5513 u90 90) u103 103)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R u63 Z3025 63),(R (R (R Z4792 u72 72) u86 86) u106 106),(R (R Z5850 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z6973 u70 70) u92 92),(R Z165 u20 20),(R Z165 u20 20)⟩,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),Z3455,(R (R Z5039 u106 106) u120 120)⟩,⟨⟨(R u79 Z539 79),(R (R (R Z7233 u44 44) u92 92) u108 108),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3773,(R (R Z5334 u86 86) u90 90)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z7638 u44 44) u92 92) u108 108),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,Z2757,(R Z4366 u126 126),(R (R (R Z5559 u90 90) u103 103) u106 106)⟩,⟨Z1295,Z3099,(R (R (R Z4823 u72 72) u90 90) u120 120),(R Z6754 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6826 u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1388 u92 92),(R Z3203 u46 46),(R (R Z4893 u72 72) u126 126)⟩,⟨⟨(R u15 Z318 15),(R (R Z7036 u70 70) u118 118),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u49 (R u1 Z1679 1) 49),Z3539,(R Z5100 u78 78)⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z7290 u118 118),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,Z2541,Z3861,(R (R (R Z5381 u86 86) u100 100) u126 126)⟩,⟨⟨Z1063,(R (R (R Z7725 u44 44) u108 108) u118 118),Z1063,Z1063⟩,(R u49 Z2921 49),(R (R Z4664 u106 106) u120 120),(R Z5650 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6891 u70 70) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1471,(R u63 Z3269 63),(R (R Z4942 u86 86) u100 100)⟩,⟨⟨(R u1 Z415 1),Z7106,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1821,Z3620,(R (R Z5141 u78 78) u106 106)⟩,⟨⟨(R u15 Z732 15),(R (R Z7432 u92 92) u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u49 Z2597 49),(R (R Z4012 u72 72) u100 100),(R Z5467 u100 100)⟩,⟨⟨Z1129,(R Z7794 u118 118),Z1129,Z1129⟩,Z2984,(R (R Z4746 u72 72) u109 109),(R (R Z5772 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6930 u70 70) u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1511,Z3392,(R Z5002 u100 100)⟩,⟨⟨Z478,(R Z7192 u98 98),Z478,Z478⟩,Z2145,Z3688,(R Z5314 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7576 u92 92) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2670 u20 20),(R (R Z4274 u86 86) u100 100),(R (R Z5532 u90 90) u100 100)⟩,⟨Z1260,(R u127 Z3049 127),(R (R Z4803 u72 72) u100 100),(R (R (R Z6473 u44 44) u92 92) u108 108)⟩⟩,⟨⟨⟨Z194,(R (R (R Z6980 u70 70) u92 92) u118 118),Z194,Z194⟩,(R u63 (R u15 Z1573 15) 63),Z3464,(R (R Z5055 u120 120) u126 126)⟩,⟨⟨(R u79 Z550 79),(R (R Z7243 u44 44) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u49 Z2522 49),Z3810,(R Z5341 u86 86)⟩,⟨⟨(R u84 Z948 84),(R (R (R (R Z7647 u44 44) u92 92) u98 98) u108 108),(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z2776 u38 38),(R (R Z4418 u90 90) u126 126),(R (R (R Z5565 u90 90) u103 103) u126 126)⟩,⟨Z1299,(R (R (R Z3123 u92 92) u108 108) u128 128),(R Z4836 u72 72),(R Z6762 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6846 u98 98) u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1395,(R u63 Z3237 63),(R (R Z4905 u78 78) u86 86)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z7051 u118 118),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R Z1735 u38 38),Z3575,(R (R (R Z5105 u78 78) u90 90) u100 100)⟩,⟨⟨(R u15 Z622 15),(R Z7305 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u49 Z2545 49),Z3868,(R (R (R Z5400 u86 86) u106 106) u120 120)⟩,⟨⟨(R Z1074 u86 86),(R (R Z7739 u98 98) u118 118),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u113 Z2947 113),Z4688,(R (R Z5714 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6902 u70 70),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1481,Z3318,(R (R Z4951 u86 86) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z7117 u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1843 u40 40) u44 44),Z3637,(R (R (R Z5150 u78 78) u100 100) u106 106)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z7448 u44 44) u98 98) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u113 Z2622 113),Z4062,(R (R Z5493 u106 106) u126 126)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7847 u44 44) u108 108),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R (R Z3013 u90 90) u126 126),(R (R (R Z4752 u72 72) u78 78) u86 86),(R (R (R Z5787 u100 100) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6937 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1515,Z3397,(R Z5009 u120 120)⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R Z7200 u118 118),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,(R Z2212 u44 44),Z3721,(R Z5325 u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7588 u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R Z2694 u100 100) u120 120),(R (R Z4294 u86 86) u109 109),(R (R Z5539 u90 90) u120 120)⟩,⟨(R Z1285 u90 90),(R u127 Z3061 127),(R (R Z4812 u72 72) u126 126),(R (R Z6719 u70 70) u92 92)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6992 u70 70) u98 98),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u127 (R u79 Z1599 79) 127),Z3489,(R (R Z5075 u78 78) u86 86)⟩,⟨⟨Z562,(R (R (R Z7252 u44 44) u98 98) u108 108),Z562,Z562⟩,(R u113 Z2527 113),Z3826,(R Z5350 u86 86)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z7657 u92 92),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u63 Z2815 63),(R Z4544 u120 120),(R (R Z5584 u90 90) u120 120)⟩,⟨Z1305,(R u63 Z3127 63),(R (R Z4858 u72 72) u126 126),(R Z6783 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6869 u44 44) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1401,(R u63 Z3247 63),(R Z4910 u78 78)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z7070 u92 92),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1770,Z3595,(R (R (R Z5112 u78 78) u90 90) u120 120)⟩,⟨⟨(R Z695 u46 46),(R Z7351 u118 118),(R Z695 u46 46),(R Z695 u46 46)⟩,(R u49 Z2549 49),Z3878,(R (R (R Z5409 u86 86) u109 109) u120 120)⟩,⟨⟨Z1084,(R (R (R Z7762 u44 44) u98 98) u108 108),Z1084,Z1084⟩,(R u113 Z2956 113),(R (R Z4726 u120 120) u126 126),(R (R Z5735 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6907 u70 70) u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1497,Z3325,(R (R Z4969 u90 90) u100 100)⟩,⟨⟨(R u65 Z449 65),(R (R Z7158 u44 44) u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z2002 u40 40),Z3644,(R (R (R Z5167 u78 78) u103 103) u109 109)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z7459 u118 118),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,(R u113 Z2633 113),(R Z4148 u78 78),(R (R Z5507 u120 120) u126 126)⟩,⟨(R u88 Z1162 88),(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z4761 u72 72) u78 78) u106 106),(R (R Z5835 u103 103) u120 120)⟩⟩,⟨⟨⟨Z146,(R Z6945 u70 70),Z146,Z146⟩,Z1519,Z3434,(R Z5019 u100 100)⟩,⟨⟨Z512,(R (R Z7222 u44 44) u108 108),Z512,Z512⟩,(R (R Z2238 u108 108) u111 111),Z3756,(R (R Z5329 u86 86) u90 90)⟩,⟨⟨Z882,Z7602,Z882,Z882⟩,(R u113 Z2739 113),Z4318,(R (R (R Z5544 u90 90) u100 100) u106 106)⟩,⟨Z1290,(R Z3092 u44 44),(R (R (R Z4818 u72 72) u90 90) u103 103),(R Z6728 u70 70)⟩⟩,⟨⟨⟨Z258,(R (R (R Z7004 u44 44) u70 70) u108 108),Z258,Z258⟩,Z1629,Z3501,(R (R (R Z5081 u78 78) u86 86) u106 106)⟩,⟨⟨(R Z588 u44 44),(R (R Z7260 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u113 Z2531 113),Z3830,(R (R Z5363 u86 86) u100 100)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R (R (R (R Z7680 u44 44) u92 92) u108 108) u118 118),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,Z2860,(R Z4568 u100 100),(R Z5600 u103 103)⟩,⟨Z1341,Z3182,(R (R Z4866 u72 72) u100 100),(R Z6791 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6819 u92 92) u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1381,(R Z3200 u46 46),(R (R (R Z4886 u72 72) u106 106) u120 120)⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z7029 u44 44) u70 70) u108 108) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u49 (R u1 Z1669 1) 49),Z3528,(R (R (R Z5087 u78 78) u86 86) u126 126)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z7284 u44 44) u108 108),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u113 Z2537 113),Z3854,(R (R (R Z5375 u86 86) u100 100) u106 106)⟩,⟨⟨Z1027,(R (R Z7695 u98 98) u118 118),Z1027,Z1027⟩,(R (R Z2885 u24 24) u40 40),(R Z4644 u103 103),(R Z5630 u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6884 u70 70),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1413,(R u63 Z3265 63),(R (R Z4938 u86 86) u90 90)⟩,⟨⟨(R u1 Z408 1),(R (R Z7102 u44 44) u108 108),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1813 u100 100) u103 103),Z3617,(R Z5127 u78 78)⟩,⟨⟨(R u15 Z728 15),(R (R Z7424 u92 92) u98 98),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u113 Z2576 113),Z3885,(R (R Z5430 u90 90) u126 126)⟩,⟨⟨Z1095,(R (R Z7788 u44 44) u108 108),Z1095,Z1095⟩,Z2977,(R Z4740 u72 72),(R (R (R Z5765 u100 100) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6916 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1506,Z3357,(R Z4983 u103 103)⟩,⟨⟨Z471,(R Z7186 u118 118),Z471,Z471⟩,(R Z2133 u106 106),Z3683,(R (R (R Z5191 u78 78) u120 120) u126 126)⟩,⟨⟨(R u15 Z764 15),(R Z7567 u92 92),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2652,(R (R Z4258 u86 86) u90 90),(R (R Z5514 u90 90) u106 106)⟩,⟨Z1235,(R u63 Z3030 63),(R (R (R Z4796 u72 72) u86 86) u120 120),(R (R (R Z5851 u106 106) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z6976 u70 70) u92 92),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u63 (R u15 Z1563 15) 63),Z3456,(R (R Z5041 u106 106) u126 126)⟩,⟨⟨(R u79 Z543 79),(R Z7235 u92 92),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3793,(R (R (R Z5337 u86 86) u90 90) u120 120)⟩,⟨⟨Z917,(R (R Z7641 u92 92) u118 118),Z917,Z917⟩,Z2764,(R (R Z4381 u90 90) u100 100),(R (R Z5560 u90 90) u103 103)⟩,⟨Z1296,(R (R Z3118 u108 108) u128 128),(R (R Z4824 u72 72) u90 90),Z6755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6827 u92 92) u118 118),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1389 u92 92),(R u63 Z3232 63),(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R u15 Z320 15),Z7038,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u113 (R u65 Z1701 65) 113),Z3543,(R (R Z5102 u78 78) u90 90)⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z7291,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,(R u49 Z2542 49),Z3863,(R (R (R Z5394 u86 86) u103 103) u120 120)⟩,⟨⟨(R Z1070 u86 86),(R (R Z7726 u44 44) u108 108),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u113 Z2940 113),(R Z4668 u106 106),(R Z5652 u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6896 u44 44) u70 70) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1478,(R u63 Z3271 63),(R (R Z4945 u86 86) u106 106)⟩,⟨⟨(R u1 Z423 1),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1822,Z3632,(R Z5146 u78 78)⟩,⟨⟨(R u15 Z734 15),(R Z7433 u92 92),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u49 Z2598 49),(R (R Z4030 u72 72) u109 109),(R (R Z5472 u100 100) u126 126)⟩,⟨⟨Z1141,(R (R (R Z7835 u44 44) u108 108) u118 118),Z1141,Z1141⟩,Z2989,(R (R Z4748 u72 72) u120 120),(R (R (R Z5773 u100 100) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6934 u70 70) u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1512,Z3393,(R Z5004 u103 103)⟩,⟨⟨Z483,Z7193,Z483,Z483⟩,Z2146,Z3716,(R (R Z5317 u86 86) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7577 u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2671 u20 20),(R (R Z4276 u86 86) u100 100),(R (R Z5534 u90 90) u103 103)⟩,⟨Z1273,(R u127 Z3050 127),(R (R Z4806 u72 72) u106 106),(R (R (R Z6474 u44 44) u92 92) u108 108)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6981 u70 70) u92 92),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u127 (R u79 Z1589 79) 127),Z3465,(R Z5056 u126 126)⟩,⟨⟨(R u79 Z551 79),(R Z7246 u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u49 Z2524 49),Z3813,(R (R Z5342 u86 86) u100 100)⟩,⟨⟨(R u84 Z952 84),(R (R Z7649 u92 92) u98 98),(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2778 u38 38),(R Z4432 u100 100),(R (R (R Z5569 u90 90) u106 106) u120 120)⟩,⟨Z1301,Z3124,(R (R Z4837 u72 72) u126 126),Z6763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6851 u44 44) u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1397,(R u63 Z3238 63),(R Z4906 u78 78)⟩,⟨⟨Z354,Z7052,Z354,Z354⟩,Z1736,Z3582,(R (R (R Z5107 u78 78) u90 90) u103 103)⟩,⟨⟨(R u15 Z631 15),(R (R (R Z7338 u44 44) u92 92) u108 108),(R u15 Z631 15),(R u15 Z631 15)⟩,(R u49 Z2546 49),Z3873,(R (R Z5401 u86 86) u106 106)⟩,⟨⟨Z1081,(R (R (R Z7754 u44 44) u98 98) u108 108),Z1081,Z1081⟩,(R u113 Z2952 113),(R (R Z4698 u109 109) u120 120),(R Z5715 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6904 u70 70),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1482,Z3320,(R Z4952 u90 90)⟩,⟨⟨(R u65 Z441 65),(R (R Z7123 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1894 u38 38),Z3639,(R (R (R Z5154 u78 78) u100 100) u120 120)⟩,⟨⟨(R u79 Z748 79),(R Z7450 u98 98),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u113 Z2623 113),(R Z4084 u100 100),(R Z5496 u120 120)⟩,⟨⟨(R u88 Z1156 88),(R (R (R Z7848 u44 44) u108 108) u118 118),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z4754 u72 72) u78 78) u90 90),(R (R Z5788 u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6941 u44 44) u70 70) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1516,Z3399,Z5010⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z7201,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,(R Z2214 u44 44),Z3733,(R (R Z5326 u86 86) u126 126)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z7592 u44 44) u98 98) u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u49 Z2701 49),(R (R Z4302 u86 86) u120 120),(R Z5540 u90 90)⟩,⟨(R Z1286 u90 90),(R u127 Z3063 127),(R (R Z4813 u72 72) u90 90),(R (R Z6721 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R (R Z6996 u44 44) u70 70) u98 98) u108 108),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1606,Z3491,(R (R Z5077 u78 78) u86 86)⟩,⟨⟨Z565,(R Z7254 u98 98),Z565,Z565⟩,(R u113 Z2528 113),Z3827,(R Z5352 u86 86)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R (R (R Z7662 u44 44) u92 92) u101 101) u108 108),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u63 Z2826 63),(R Z4552 u126 126),(R (R (R Z5585 u90 90) u120 120) u126 126)⟩,⟨Z1306,(R u63 Z3128 63),(R (R (R Z4860 u72 72) u100 100) u103 103),Z6784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6875 u44 44) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1404,(R u127 Z3253 127),(R (R Z4911 u78 78) u100 100)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z7080 u118 118),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z1771,Z3613,(R (R Z5113 u78 78) u90 90)⟩,⟨⟨(R Z696 u46 46),(R (R (R Z7357 u44 44) u98 98) u108 108),(R Z696 u46 46),(R Z696 u46 46)⟩,(R u49 Z2550 49),Z3879,(R (R Z5415 u86 86) u120 120)⟩,⟨⟨Z1085,(R (R Z7766 u98 98) u118 118),Z1085,Z1085⟩,(R u113 Z2958 113),(R (R Z4733 u72 72) u78 78),(R Z5736 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z6908 u70 70),Z88,Z88⟩,Z1499,Z3326,(R (R Z4971 u90 90) u103 103)⟩,⟨⟨(R u65 Z450 65),(R (R Z7164 u44 44) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,Z2084,Z3649,(R (R (R Z5175 u78 78) u106 106) u120 120)⟩,⟨⟨(R u15 Z759 15),(R (R Z7480 u44 44) u108 108),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u113 Z2634 113),(R (R Z4170 u78 78) u109 109),(R Z5508 u126 126)⟩,⟨Z1167,Z3018,(R (R (R Z4767 u72 72) u78 78) u126 126),(R (R Z5837 u103 103) u126 126)⟩⟩,⟨⟨⟨Z152,(R (R Z6959 u70 70) u92 92),Z152,Z152⟩,Z1520,Z3437,(R (R Z5020 u100 100) u126 126)⟩,⟨⟨(R u15 Z518 15),(R Z7225 u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z2240 u108 108) u111 111),Z3763,(R (R (R Z5330 u86 86) u90 90) u100 100)⟩,⟨⟨(R Z887 u20 20),(R (R Z7618 u44 44) u108 108),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u113 Z2744 113),(R Z4342 u106 106),(R (R (R Z5548 u90 90) u100 100) u120 120)⟩,⟨Z1291,(R Z3094 u44 44),(R (R (R Z4819 u72 72) u90 90) u106 106),(R (R Z6729 u70 70) u118 118)⟩⟩,⟨⟨⟨Z261,(R Z7006 u70 70),Z261,Z261⟩,(R Z1630 u24 24),Z3505,(R (R Z5082 u78 78) u86 86)⟩,⟨⟨(R Z589 u44 44),Z7262,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u113 Z2533 113),Z3831,(R (R Z5366 u86 86) u106 106)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z7681 u44 44) u92 92) u108 108),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,Z2870,(R (R Z4572 u100 100) u109 109),(R Z5601 u106 106)⟩,⟨Z1343,Z3188,(R (R (R Z4867 u72 72) u100 100) u126 126),(R Z6808 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6820 u92 92),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1382,(R Z3201 u46 46),(R (R Z4887 u72 72) u106 106)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z7030 u44 44) u70 70) u108 108),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u49 (R u1 Z1675 1) 49),Z3533,(R (R Z5088 u78 78) u90 90)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z7285 u44 44) u108 108) u118 118),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u113 Z2538 113),Z3858,(R (R (R Z5379 u86 86) u100 100) u120 120)⟩,⟨⟨Z1048,(R (R Z7700 u44 44) u108 108),Z1048,Z1048⟩,Z2912,(R Z4652 u106 106),(R (R Z5635 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6886 u70 70),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1420 u20 20),(R u63 Z3266 63),(R Z4939 u86 86)⟩,⟨⟨(R u1 Z411 1),Z7104,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1814 u100 100) u103 103),Z3618,(R (R Z5137 u78 78) u126 126)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z7429 u44 44) u92 92) u108 108),(R u15 Z730 15),(R u15 Z730 15)⟩,(R (R Z2593 u98 98) u118 118),(R (R Z3986 u72 72) u86 86),(R Z5433 u100 100)⟩,⟨⟨Z1096,(R (R (R Z7789 u44 44) u108 108) u118 118),Z1096,Z1096⟩,Z2978,(R (R Z4743 u72 72) u103 103),(R (R Z5766 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6917 u70 70),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1507,Z3359,(R Z4988 u120 120)⟩,⟨⟨Z472,(R Z7190 u92 92),Z472,Z472⟩,(R (R Z2134 u106 106) u109 109),Z3684,(R (R Z5192 u78 78) u126 126)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z7573 u44 44) u92 92) u108 108),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2658,(R Z4270 u86 86),(R (R Z5518 u90 90) u120 120)⟩,⟨Z1236,(R u63 Z3037 63),(R (R (R Z4798 u72 72) u86 86) u126 126),(R (R Z5868 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R (R Z6977 u44 44) u70 70) u92 92) u108 108),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u63 (R u15 Z1569 15) 63),Z3458,(R (R Z5048 u109 109) u120 120)⟩,⟨⟨(R u79 Z544 79),(R (R Z7236 u92 92) u118 118),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3794,(R (R Z5338 u86 86) u90 90)⟩,⟨⟨(R Z940 u20 20),(R Z7642 u92 92),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2768,(R (R Z4383 u90 90) u100 100),(R (R (R Z5561 u90 90) u103 103) u109 109)⟩,⟨Z1297,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z4825 u72 72) u90 90) u126 126),(R (R Z6759 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6834 u44 44) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1390 u92 92),(R u63 Z3234 63),(R (R (R Z4902 u72 72) u120 120) u126 126)⟩,⟨⟨(R u79 Z340 79),(R Z7043 u98 98),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u113 (R u65 Z1705 65) 113),Z3553,(R (R Z5103 u78 78) u90 90)⟩,⟨⟨(R u15 Z619 15),(R Z7292 u118 118),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u49 Z2543 49),Z3864,(R (R Z5397 u86 86) u106 106)⟩,⟨⟨(R Z1071 u86 86),(R Z7732 u118 118),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u113 Z2943 113),(R (R Z4670 u106 106) u126 126),(R Z5662 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6899 u70 70) u118 118),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1479,(R u63 Z3273 63),(R (R Z4949 u86 86) u120 120)⟩,⟨⟨(R u65 Z434 65),(R Z7115 u92 92),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1828,Z3633,(R (R Z5147 u78 78) u126 126)⟩,⟨⟨(R u15 Z735 15),(R Z7442 u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u49 Z2610 49),(R (R Z4038 u72 72) u120 120),(R (R Z5481 u103 103) u106 106)⟩,⟨⟨Z1148,(R (R Z7836 u44 44) u108 108),Z1148,Z1148⟩,Z2990,(R Z4749 u72 72),(R (R (R Z5780 u100 100) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6935 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1513,Z3394,(R Z5005 u106 106)⟩,⟨⟨Z484,(R (R Z7197 u44 44) u108 108),Z484,Z484⟩,Z2156,Z3718,(R (R Z5320 u86 86) u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7583 u44 44) u108 108),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u84 Z2682 84),(R (R Z4282 u86 86) u103 103),(R (R Z5535 u90 90) u106 106)⟩,⟨(R Z1282 u90 90),(R u127 Z3051 127),(R (R Z4810 u72 72) u120 120),(R Z6714 u70 70)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z6987 u44 44) u70 70) u108 108),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u127 (R u79 Z1595 79) 127),Z3467,(R (R Z5073 u78 78) u86 86)⟩,⟨⟨(R u79 Z555 79),Z7247,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u113 Z2525 113),Z3816,(R (R Z5345 u86 86) u106 106)⟩,⟨⟨Z969,(R (R (R Z7650 u92 92) u98 98) u118 118),Z969,Z969⟩,Z2806,(R Z4444 u106 106),(R (R (R Z5571 u90 90) u106 106) u126 126)⟩,⟨Z1302,(R u63 Z3125 63),(R (R Z4849 u72 72) u100 100),(R (R Z6774 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6854 u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1398,(R u63 Z3239 63),(R (R Z4907 u78 78) u90 90)⟩,⟨⟨Z364,Z7067,Z364,Z364⟩,(R Z1737 u38 38),Z3591,(R (R (R Z5108 u78 78) u90 90) u106 106)⟩,⟨⟨Z692,(R (R Z7341 u92 92) u118 118),Z692,Z692⟩,(R u49 Z2547 49),Z3874,(R (R (R Z5402 u86 86) u106 106) u126 126)⟩,⟨⟨Z1082,(R (R (R Z7760 u44 44) u98 98) u108 108),Z1082,Z1082⟩,(R u113 Z2953 113),(R Z4704 u109 109),(R (R Z5716 u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6905 u70 70) u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1490,Z3322,(R Z4959 u106 106)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7132 u44 44) u98 98) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1896 u38 38),Z3641,(R (R Z5155 u78 78) u100 100)⟩,⟨⟨(R u79 Z749 79),(R (R Z7451 u98 98) u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u113 Z2624 113),(R (R Z4126 u78 78) u86 86),(R Z5501 u109 109)⟩,⟨(R u88 Z1158 88),(R (R Z3015 u90 90) u106 106),(R (R Z4757 u72 72) u78 78),(R (R (R Z5818 u103 103) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6943 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1517,Z3418,(R Z5011 u126 126)⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z7215 u92 92),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,Z2235,Z3735,(R (R Z5327 u86 86) u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7594 u98 98),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u49 Z2706 49),(R (R Z4310 u86 86) u126 126),(R (R Z5541 u90 90) u126 126)⟩,⟨Z1287,Z3071,(R (R Z4815 u72 72) u90 90),(R Z6722 u70 70)⟩⟩,⟨⟨⟨Z249,(R (R Z6998 u70 70) u98 98),Z249,Z249⟩,(R Z1627 u24 24),Z3495,(R (R (R Z5078 u78 78) u86 86) u100 100)⟩,⟨⟨Z579,(R (R Z7255 u98 98) u118 118),Z579,Z579⟩,(R u113 Z2529 113),Z3828,(R (R Z5353 u86 86) u100 100)⟩,⟨⟨(R u84 Z1006 84),(R (R (R Z7673 u44 44) u92 92) u108 108),(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2829,(R (R Z4560 u100 100) u103 103),(R (R Z5586 u90 90) u126 126)⟩,⟨Z1308,(R u127 Z3163 127),(R (R (R Z4861 u72 72) u100 100) u106 106),(R (R Z6788 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1406,(R u127 Z3254 127),(R (R Z4914 u78 78) u106 106)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z7081,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z1788,Z3614,(R (R (R Z5114 u78 78) u90 90) u126 126)⟩,⟨⟨(R Z697 u46 46),(R (R Z7365 u44 44) u108 108),(R Z697 u46 46),(R Z697 u46 46)⟩,(R u49 Z2551 49),Z3880,(R (R (R Z5416 u86 86) u120 120) u126 126)⟩,⟨⟨Z1086,(R (R Z7768 u98 98) u118 118),Z1086,Z1086⟩,Z2965,(R (R Z4735 u72 72) u86 86),(R (R Z5737 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6912 u44 44) u70 70) u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1500,Z3328,(R (R Z4972 u90 90) u106 106)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2090,Z3654,(R (R Z5176 u78 78) u106 106)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u113 Z2635 113),(R (R Z4178 u78 78) u120 120),(R Z5510 u90 90)⟩,⟨Z1181,(R u63 Z3019 63),(R (R Z4784 u72 72) u86 86),(R (R (R Z5844 u106 106) u109 109) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z6971 u70 70) u92 92),Z159,Z159⟩,(R (R (R Z1547 u78 78) u86 86) u90 90),Z3439,(R (R Z5031 u103 103) u109 109)⟩,⟨⟨(R u15 Z519 15),Z7226,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z2241 u111 111),Z3765,(R (R (R Z5332 u86 86) u90 90) u103 103)⟩,⟨⟨(R Z888 u20 20),(R (R Z7624 u44 44) u108 108),(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R Z2750 u101 101) u118 118),(R Z4344 u106 106),(R (R Z5549 u90 90) u100 100)⟩,⟨Z1292,(R Z3096 u44 44),(R (R Z4820 u72 72) u90 90),(R Z6730 u70 70)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z7007 u70 70) u118 118),(R Z270 u38 38),(R Z270 u38 38)⟩,(R Z1631 u24 24),Z3506,(R (R (R Z5083 u78 78) u86 86) u109 109)⟩,⟨⟨(R Z590 u44 44),(R Z7263 u118 118),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u113 Z2534 113),Z3832,(R (R Z5370 u86 86) u120 120)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R (R Z7685 u92 92) u118 118),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R (R Z2882 u24 24) u40 40),(R (R Z4580 u100 100) u120 120),(R Z5605 u120 120)⟩,⟨Z1355,Z3195,(R (R Z4881 u72 72) u103 103),Z6809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13729 ok13729)
