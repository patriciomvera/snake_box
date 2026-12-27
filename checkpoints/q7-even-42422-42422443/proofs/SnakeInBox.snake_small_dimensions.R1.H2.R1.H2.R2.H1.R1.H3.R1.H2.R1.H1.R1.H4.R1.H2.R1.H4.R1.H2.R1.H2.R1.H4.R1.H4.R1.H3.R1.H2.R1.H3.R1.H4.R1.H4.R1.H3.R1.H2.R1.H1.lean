import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s33530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 107764085456946) (lf 57349)) (node (lf 1319067) (lf 1116976278524854288) (lf 1319067) (lf 1319067)) (node (lf 127007486189767) (lf 138546787123252) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314408036) (lf 13288333382) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9739988966106397196292) (lf 3375481) (lf 8707908153360427843666) (lf 9739988966106397196292)) (node (lf 1908901) (lf 7600761203478323494936) (lf 1908901) (lf 1908901)) (node (lf 13893198023) (lf 1135020364117164096) (lf 13893198023) (lf 13893198023)) (node (lf 9150697582724241866934) (lf 108860778528776) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 927831143905607708) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 819740897712652316) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 9127583752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 8560027921910960783380) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 136347495333934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1004410480183771174) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 8560118002699601379364) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3539279) (lf 107764488110136) (lf 1335431)) (node (lf 2214830097) (lf 119852807602192) (lf 2214830097) (lf 2214830097)) (node (lf 15638012103) (lf 1135024762163740724) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 1062972121699680338) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3473791) (lf 2885902347) (lf 2885902347)) (node (lf 1548459) (lf 819738698689445912) (lf 1548459) (lf 1548459)) (node (lf 7718232147) (lf 8265105225299742343240) (lf 7718232147) (lf 7718232147)) (node (lf 2056315) (lf 7231862344203410636812) (lf 2056315) (lf 2056315))) (node (node (lf 3556974613) (lf 109964249595950) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407757334) (lf 1008892084880834588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 1004418175020449804) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 8117396136133673811988) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 123158389325888) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696718364) (lf 113254932676654) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7986798631) (lf 1004403883919212594) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 8560181053094384680996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 108864268189756) (lf 4630683653)) (node (lf 352291) (lf 100059853537296) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 1116992771199598646) (lf 15772278987) (lf 15772278987)) (node (lf 1990867) (lf 7231754255613330292744) (lf 1990867) (lf 1990867))) (node (node (lf 1206980094371930122) (lf 100066497314832) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 61026049810471) (lf 9150404799263056248856) (lf 61026049810471) (lf 61026049810471)) (node (lf 5570600981) (lf 9298140911126400680014) (lf 5570600981) (lf 5570600981)) (node (lf 16846250171) (lf 8707628891700623392780) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659603) (lf 4295393315) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136281) (lf 1008892084880932892) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088922204) (lf 1004410478975811604) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3195139) (lf 120956211920916) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663780156267462668) (lf 1135017065582231587) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 1008926169741606958) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129454227529) (lf 882806688410271800) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162419) (lf 7231970444888118886438) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 127556503011396) (lf 9597689991)) (node (lf 56628540203047) (lf 1135017065582231568) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613965) (lf 9298059835337991585850) (lf 1613965) (lf 1613965)) (node (lf 8121147507) (lf 6936741458422261956616) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706443) (lf 900827138058944536) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 9150485864056349065240) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 107764958093380) (lf 1794139) (lf 1794139)) (node (lf 17249050845) (lf 8560199054298754662412) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330320810210796666888) (lf 10939662388) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064422427) (lf 9150566931048665137180) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925349) (lf 1004403882979688484) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 93469494558756) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 1117015865977405536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490495621) (lf 1135007169977434164) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 1004411581708681284) (lf 7315742795) (lf 7315742795)) (node (lf 3244349) (lf 8707709972986590625834) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 111062620389426) (lf 548869)) (node (lf 1826977) (lf 837755296490422288) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 1008916274136809524) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441600868452) (lf 1044943978019749958) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10268778631) (lf 3539321) (lf 10268778631) (lf 10268778631)) (node (lf 1908873) (lf 702645112269930520) (lf 1908873) (lf 1908873)) (node (lf 13893165199) (lf 1117012562409111616) (lf 13893165199) (lf 13893165199)) (node (lf 1693423836756623464) (lf 115457848393736) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 12013707411) (lf 3490037795) (lf 12013707411) (lf 12013707411)) (node (lf 11363464594523139899412) (lf 927827290380156956) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53332555816989) (lf 1044909887320743944) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 91269397528596) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 109964249595968) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 1008906378532012078) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241477) (lf 14966636582) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 8117414159328276348964) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3342675) (lf 108863999754296) (lf 1335443)) (node (lf 4362346521) (lf 138546786975760) (lf 4362346521) (lf 4362346521)) (node (lf 128106595131529) (lf 1135026961187029044) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 15570108511) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403029131) (lf 89620667195420) (lf 10403029131) (lf 10403029131)) (node (lf 11476967565) (lf 927825091356950552) (lf 11476967565) (lf 11476967565)) (node (lf 7718199315) (lf 981894677446475848) (lf 7718199315) (lf 7718199315)) (node (lf 8389615675) (lf 8560027917512914272268) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657349) (lf 119857706909742) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 6863008536317934354460) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 1004423672578670604) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 7305793440084505690132) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 136350381572160) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 7516717102) (lf 16980091037) (lf 16980091037)) (node (lf 15638257863) (lf 1004410480989077554) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 8117513238520078680100) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 8117513251714218213436) (lf 13221568645)) (node (lf 1400995) (lf 102258876825616) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 8265069186607118663734) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 7231790284410349322248) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246859) (lf 109964249595920) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594819598) (lf 9297996766251510611992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 186922480205844) (lf 8265123247394833252438) (lf 186922480205844) (lf 186922480205844)) (node (lf 68727732019293) (lf 7231952416195958210572) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282175639) (lf 109955995041827) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023577) (lf 7600959364060951412764) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 1004413777510744084) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 8707908119275567382548) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230805) (lf 113260637323342) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 136347495825454) (lf 581699) (lf 581699)) (node (lf 13282196226605860044872) (lf 14966784056) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375413) (lf 107763280150566) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 111063962566726) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 1008926169741606928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906611397) (lf 9298140900131284402234) (lf 15906611397) (lf 15906611397)) (node (lf 7986896983) (lf 7231925392399170682888) (lf 7986896983) (lf 7986896983))) (node (node (lf 18143082815497) (lf 1116976278525206552) (lf 18143082815497) (lf 18143082815497)) (node (lf 1089971177395601554) (lf 927825093638864920) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626072694811) (lf 1004396184519131144) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980353213) (lf 129751768203276) (lf 16980353213) (lf 16980353213))) (node (node (lf 10330428900450345582600) (lf 138546787024931) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 67623924883483) (lf 9298167905236374257692) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925351) (lf 882795693293994020) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 7231925407792333471780) (lf 3375377) (lf 3375377))) (node (node (lf 270359) (lf 702645106632753168) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 981886979388424244) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 13153894463) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 127554758180906) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 127555295051826) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 1008892084880637968) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 963883575726948404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 13556768842) (lf 16980484325) (lf 16980484325))) (node (node (lf 110511187370117) (lf 3391869) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994520702000933650442) (lf 83567179055128) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092016033906830) (lf 1135030259721961536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259417144) (lf 8707908112678497615880) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161436819) (lf 102265520603182) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 1134992876326207516) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 1004393985764278284) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 93468420816916) (lf 2056383) (lf 2056383))) (node (node (lf 85232590957988797898440714) (lf 113262784528448) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 102258876825646) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876165) (lf 1004410480452206634) (lf 1876165) (lf 1876165)) (node (lf 3490079) (lf 7453367401470543560740) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3359063) (lf 8117513249515194957880) (lf 872488965)) (node (lf 6510092321) (lf 109955995041808) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 136347495825460) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723048) (lf 15839518828) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476885643) (lf 113260637044803) (lf 11476885643) (lf 11476885643)) (node (lf 1351821) (lf 83570400329752) (lf 1351821) (lf 1351821)) (node (lf 133605361344659) (lf 9298167929425630068808) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255135803) (lf 7231871351402665394188) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 123158389325870) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 7379535384781250838556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 1004392886789505044) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 8707745989688981749780) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 138546787147840) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 1008916274136809518) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 12819251250) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 129753378816036) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 8560280145480326545468) (lf 13221666949)) (node (lf 1315106070263537698) (lf 117653516058640) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1941707) (lf 9298276005921082507318) (lf 1941707) (lf 1941707)) (node (lf 16980582629) (lf 8559955857719852957704) (lf 16980582629) (lf 16980582629))) (node (node (lf 1171471) (lf 123156241842192) (lf 1171471) (lf 1171471)) (node (lf 32439150206995) (lf 981868287690801176) (lf 32439150206995) (lf 32439150206995)) (node (lf 12618104422856248672278) (lf 1135026961187209306) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227553852) (lf 8117414146134136815628) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12282159239) (lf 113262784528436) (lf 12282159239) (lf 12282159239)) (node (lf 12416639129) (lf 9150485866255372320796) (lf 12416639129) (lf 12416639129)) (node (lf 843877) (lf 14966489108) (lf 843877) (lf 843877)) (node (lf 3416479) (lf 7453232293481722200100) (lf 3416479) (lf 3416479))) (node (node (lf 121506840682645) (lf 1008926169741606979) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 100059853537332) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 909830485197799484) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 127554489745446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 127556637229126) (lf 13356032135)) (node (lf 1368229) (lf 1117015860944044048) (lf 1368229) (lf 1368229)) (node (lf 1062970471896088716) (lf 981894675969933376) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16712130791) (lf 7231952413996934955016) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784712) (lf 85766403686428) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339638579237) (lf 981868289167409176) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 1004406080123928584) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 6789140490831622602772) (lf 1056863) (lf 1056863))) (node (node (lf 101715631349909) (lf 100066497396790) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399648939) (lf 102258474123310) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 12819136548) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 8707664933691781955620) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 837753097467133968) (lf 221199) (lf 221199)) (node (lf 47833655336967) (lf 1135009369000722484) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943787) (lf 990899682979577924) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 8707691962986127622194) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 103366441533496) (lf 1335429)) (node (lf 1826959) (lf 102258474074128) (lf 1826959) (lf 1826959)) (node (lf 57729259986953) (lf 1117005965339246644) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1062972121162809418) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 15772115115) (lf 1008889885857529880) (lf 15772115115) (lf 15772115115)) (node (lf 1843401) (lf 8043708267617806041160) (lf 1843401) (lf 1843401)) (node (lf 17249018089) (lf 8559955859918876213260) (lf 17249018089) (lf 17249018089))) (node (node (lf 29139004465171) (lf 13086752814) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 900805692213329948) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305051) (lf 1004403881369075724) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 97866467393556) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 119859854393408) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 102262098051118) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986815079) (lf 14966669354) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 8560172045895129923620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 129754720993336) (lf 1409392645)) (node (lf 123156108116120) (lf 123151745187856) (lf 123156108116120) (lf 123156108116120)) (node (lf 12175328513094792527882) (lf 900819985864589366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332403) (lf 1062977062656868447) (lf 8255332403) (lf 8255332403))) (node (node (lf 1155085) (lf 89620666875920) (lf 1155085) (lf 1155085)) (node (lf 1941645) (lf 7379517368183718068248) (lf 1941645) (lf 1941645)) (node (lf 1089990970752647314) (lf 8043744299713359953998) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 6789167508031340363788) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 138546786975779) (lf 1677910023) (lf 1677910023)) (node (lf 31339772813337) (lf 9297996768450533867548) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 1004403881905946644) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 8560199058696801173524) (lf 17249018081) (lf 17249018081))) (node (node (lf 85835946946058649289785356) (lf 981894683016511560) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 113257214492718) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 1062954527366152242) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 6936777503711955402790) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 111063828348996) (lf 1543577607)) (node (lf 1351813) (lf 136347495432208) (lf 1351813) (lf 1351813)) (node (lf 13624713357) (lf 1116994970222854202) (lf 13624713357) (lf 13624713357)) (node (lf 16644980964) (lf 7305649318299359805448) (lf 16644980964) (lf 16644980964))) (node (node (lf 5301739535) (lf 89620398587928) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 1134990677303099416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 9298276029010826690656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025498287898684) (lf 107761535320076) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 13745439023113) (lf 123151745187875) (lf 13745439023113) (lf 13745439023113)) (node (lf 136351858475160) (lf 9150512887853136592924) (lf 136351858475160) (lf 136351858475160)) (node (lf 942187) (lf 1062954525352886292) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 6936741473815424745508) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730837) (lf 1135026965952036954) (lf 121508719730837) (lf 121508719730837)) (node (lf 6778593349) (lf 981884780365135924) (lf 6778593349) (lf 6778593349)) (node (lf 16712016073) (lf 990895278490615868) (lf 16712016073) (lf 16712016073)) (node (lf 3359035) (lf 7231952432688632627242) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133315338247) (lf 3482023) (lf 127556905664586) (lf 40133315338247)) (node (lf 1908903) (lf 6715317487938654404632) (lf 1908903) (lf 1908903)) (node (lf 12322920488879339946054) (lf 1135017065582231616) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880247) (lf 103363220307976) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 89620667170844) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 9298167903037351002136) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 891817738707189768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 7453223277486374420500) (lf 974959) (lf 974959))) (node (node (lf 828750302635278484) (lf 102265520652346) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138001260109995) (lf 117653515960366) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 1004423674189283364) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 7453313358275015016484) (lf 3424537) (lf 3424537))) (node (node (lf 778263) (lf 963853888912556048) (lf 778263) (lf 778263)) (node (lf 98531217785703672605851654) (lf 119852807749684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 1062957277017636932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195205) (lf 8117414167024857743410) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8560172053591711318066) (lf 90117)) (node (lf 1319063) (lf 1134990677302771728) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 927851479636181044) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639371844329750628) (lf 14966898758) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9740205138888510980100) (lf 3424633) (lf 127558113624156) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 7895909108658213191704) (lf 12416491657) (lf 12416491657)) (node (lf 16040714443) (lf 1008923970718318656) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 8117459179931387346952) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 981874339434151964) (lf 5570453523) (lf 5570453523)) (node (lf 93089501971846011145191444) (lf 837755296490569756) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810525) (lf 14966390792) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 8707601874500905631764) (lf 2105591) (lf 2105591))) (node (node (lf 1946378259) (lf 102265521045562) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 138546787024942) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 1004411579695415334) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 8707691955289546227748) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3195219) (lf 8117450199120411656248) (lf 1597575)) (node (lf 4362346525) (lf 123151745138704) (lf 4362346525) (lf 4362346525)) (node (lf 13490512009) (lf 1008926169741606964) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 14765514844) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 3506559) (lf 5033385995) (lf 5033385995)) (node (lf 1400973) (lf 837753097467363352) (lf 1400973) (lf 1400973)) (node (lf 5839151123) (lf 963880278936961096) (lf 5839151123) (lf 5839151123)) (node (lf 8389615731) (lf 7305649320498383061004) (lf 8389615731) (lf 8389615731))) (node (node (lf 3557007381) (lf 113260637044782) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957911) (lf 85769423585308) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 12818939916) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 8707691946493453205524) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 10939662400) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 117653516058670) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 846774592856358962) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 111061680865316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 8117459208518689669180) (lf 4630814725)) (node (lf 417827) (lf 900819985864507408) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 1135007169977516086) (lf 13893197963) (lf 13893197963)) (node (lf 1990835) (lf 76974940848136) (lf 1990835) (lf 1990835))) (node (node (lf 1206980094170578948) (lf 102265520603152) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142112669538808283150) (lf 9297978751853001097240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6241689621) (lf 1008919573745631310) (lf 6241689621) (lf 6241689621)) (node (lf 16846119099) (lf 7231925394598193938444) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 10939269172) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542169) (lf 85769423683612) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348640) (lf 891794096455729172) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 127553281785876) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736230924) (lf 1135017065582231619) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 123152819290158) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642313) (lf 1004410481391730744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 7453331373773036159014) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 129755526299716) (lf 10134560903)) (node (lf 56628003266567) (lf 1008919572671741968) (lf 56628003266567) (lf 56628003266567)) (node (lf 1941725) (lf 7896134307331279798330) (lf 1941725) (lf 1941725)) (node (lf 8121147495) (lf 7231889363602151653384) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706439) (lf 1008895936929988632) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 9298059816646293913624) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 860264503768612872) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050813) (lf 8707773006888699510796) (lf 17249050813) (lf 17249050813))) (node (node (lf 10330428900450345598996) (lf 13087146036) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67624059232299) (lf 9298140883638609985564) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990885) (lf 846766896274964516) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 8560054952304818077732) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 136350381572208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369543813) (lf 102258876825652) (lf 15369543813) (lf 15369543813)) (node (lf 7315742763) (lf 909834889686761540) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 107763548586026) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 8560199075189475590194) (lf 90119)) (node (lf 1269911) (lf 85766202163216) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 109958679560244) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484331) (lf 1062972120894373958) (lf 16980484331) (lf 16980484331))) (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936279761125512) (lf 9150287705672744402968) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16040714383) (lf 1135026961187029056) (lf 16040714383) (lf 16040714383)) (node (lf 13872528070710259417144) (lf 120955406614536) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161191059) (lf 10939170862) (lf 14161191059) (lf 14161191059)) (node (lf 11363464596172608667668) (lf 1008892084880785436) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8389369947) (lf 1062924286098661384) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 6936741465019331723284) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 113254932676643) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026781) (lf 100063074762798) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241445) (lf 1004423674323501094) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 8560136017098110894116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3375445) (lf 8560181064089500958776) (lf 1597587)) (node (lf 6509830169) (lf 100059182432272) (lf 6509830169) (lf 6509830169)) (node (lf 15638012041) (lf 123152819290164) (lf 15638012041) (lf 15638012041)) (node (lf 70926084186217) (lf 15571083368) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476770955) (lf 10939293742) (lf 11476770955) (lf 11476770955)) (node (lf 15906349227) (lf 963853888912785432) (lf 15906349227) (lf 15906349227)) (node (lf 63227757748243) (lf 9298140907827865796680) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332443) (lf 8707601870102859120652) (lf 8255332443) (lf 8255332443))) (node (node (lf 702645114753925252) (lf 123151745138723) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7010591510958326464662) (lf 819740898383806492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 1044940126306500620) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 7453367392674450538516) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025421) (lf 136347495456832) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198940) (lf 136347495432238) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638257831) (lf 891817741525762098) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 8560235096289913225252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 120958896275516) (lf 10000375941)) (node (lf 1466531) (lf 981886979388424208) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 8265123229802647207990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 7305577260705321746440) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 113260637044752) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 900803493190172696) (lf 1466419) (lf 1466419)) (node (lf 186923151294484) (lf 1008926170815397978) (lf 186923151294484) (lf 186923151294484)) (node (lf 68727732019261) (lf 101164465455116) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429659287) (lf 109955995164724) (lf 14429659287) (lf 14429659287)) (node (lf 11511056563710617616408) (lf 8043681221830785957916) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 17248821469) (lf 1004418175557320724) (lf 17248821469) (lf 17248821469)) (node (lf 3318163) (lf 6936723459416915230756) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730843) (lf 1008923975214694486) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 138546787516462) (lf 614467) (lf 614467)) (node (lf 13282196226605860028488) (lf 1062972119954849848) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424565) (lf 108862791794726) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 115462009143366) (lf 13355835527)) (node (lf 12282290311) (lf 119854284357648) (lf 12282290311) (lf 12282290311)) (node (lf 14832672909) (lf 9298167921729048674362) (lf 14832672909) (lf 14832672909)) (node (lf 7986896951) (lf 7305712368694143107080) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035172900632860393480) (lf 89620667023388) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089973376418857106) (lf 9150512885654113337368) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 860285394489851912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 6125057704176870785044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84122774184073) (lf 138549404860468) (lf 84122774184073) (lf 84122774184073)) (node (lf 94902964506261946789871642) (lf 1134992876326748188) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990887) (lf 1004410480049553444) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 7305712384087305895972) (lf 3408145) (lf 3408145))) (node (node (lf 270351) (lf 83565970915344) (lf 270351) (lf 270351)) (node (lf 56630151028807) (lf 1008908577555300404) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040960235) (lf 13154902084) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 6936804531906789441586) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 129754318340146) (lf 1106053)) (node (lf 1237135) (lf 85769423388688) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 981897974504865844) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 14966931530) (lf 16980484325) (lf 16980484325))) (node (node (lf 13490004101) (lf 3416479) (lf 13490004101) (lf 13490004101)) (node (lf 10994736874783047434250) (lf 900803493190025240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695945) (lf 136347495825472) (lf 1695945) (lf 1695945)) (node (lf 1693423836756508728) (lf 6051198665889813790732) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 7748434236364146507923) (lf 4295344163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 819740897712701468) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321693) (lf 1004396184787566604) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 8560054943508725055508) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 117658683621440) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 900822184887795758) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876133) (lf 1004418177033715754) (lf 1876133) (lf 1876133)) (node (lf 3522847) (lf 7748515306650433257508) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 8707809059874974351416) (lf 1409359877)) (node (lf 10805813401) (lf 113254932578320) (lf 10805813401) (lf 10805813401)) (node (lf 50033081278475) (lf 138546787516468) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 1044956072647655516) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 83565232717840) (lf 13624369291) (lf 13624369291)) (node (lf 1941669) (lf 1116976278525083672) (lf 1941669) (lf 1941669)) (node (lf 1089990970954113218) (lf 1117002666804641864) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 7453232280287582666764) (lf 16980599027) (lf 16980599027))) (node (node (lf 85772108734596) (lf 10939662382) (lf 85772108734596) (lf 85772108734596)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 1004393986301149204) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 108861583835156) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 138551552344128) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 1117002666804314158) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 11946156082) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 8560280132286187012132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 8707854098070271393852) (lf 13221798021)) (node (lf 1315106069256880132) (lf 119852807749648) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663117) (lf 900822184887844922) (lf 1663117) (lf 1663117)) (node (lf 138555110080740) (lf 8707529810309797806088) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1140973579) (lf 123158389325840) (lf 1140973579) (lf 1140973579)) (node (lf 63225878454323) (lf 1008889885857677336) (lf 63225878454323) (lf 63225878454323)) (node (lf 12618104422856248573974) (lf 9298276025712291807322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227422780) (lf 8560136003903971360780) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429642887) (lf 117660831105076) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 9298059818845317169180) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 990873288258060308) (lf 876645) (lf 876645)) (node (lf 3383707) (lf 91270471270436) (lf 3383707) (lf 3383707))) (node (node (lf 121508719763613) (lf 1008926176385433690) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663171) (lf 900819985864507444) (lf 1663171) (lf 1663171)) (node (lf 136904835899593) (lf 12819333180) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522871) (lf 6936777505910978658346) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 129755660517446) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 1135030259721961488) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 1008916274136809536) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 7305739390291907379208) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971768328) (lf 107212853116956) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 9298140881439586730008) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439131) (lf 882810539452432392) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 6936714443421567451156) (lf 1007735) (lf 1007735))) (node (node (lf 101715094446217) (lf 900827140072210486) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399648923) (lf 4295393326) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 11006631972) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 6936804524210208047140) (lf 3522833) (lf 3522833))) (node (node (lf 516123) (lf 83567178874896) (lf 516123) (lf 516123)) (node (lf 56630687948871) (lf 109955995140148) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250187) (lf 1004423676336767044) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 7231970451485188653106) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 8117414170323392626744) (lf 1597573)) (node (lf 8191210140627507527822) (lf 4295344144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 1135020364117164084) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 14094426194) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 15771984011) (lf 83570400280600) (lf 15771984011) (lf 15771984011)) (node (lf 15034073288) (lf 8265069196502723313736) (lf 15034073288) (lf 15034073288)) (node (lf 17249018041) (lf 6125057699778824273932) (lf 17249018041) (lf 17249018041))) (node (node (lf 29139004497941) (lf 109955994992675) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258007) (lf 927827290380206108) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103322218715) (lf 1004406080392364044) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 8560090972305744085012) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 123151745286179) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1116994970222805038) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 1004423674591936554) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 8707745998485074772004) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 8707854095871248138296) (lf 2483134469)) (node (lf 1335331) (lf 7516618768) (lf 1335331) (lf 1335331)) (node (lf 12175328519691862294538) (lf 927841584031465526) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 5460866824533992112136) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 10939121680) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906152589) (lf 7600878297068635340824) (lf 15906152589) (lf 15906152589)) (node (lf 8929206034056095482002) (lf 8265105228598277226574) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 7231889365801174908940) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 102265520603188) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136309) (lf 900805692213428252) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 846758100181942292) (lf 1827031) (lf 1827031)) (node (lf 141304157634784) (lf 115458653700116) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 85837127537679366701088780) (lf 1008916278633300040) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 1117005965339246638) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 1062972119552196658) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 7231925408891845099558) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 115461874925636) (lf 2617319431)) (node (lf 1876133) (lf 138546787123216) (lf 1876133) (lf 1876133)) (node (lf 14832722061) (lf 1135009369000771642) (lf 14832722061) (lf 14832722061)) (node (lf 16913416420) (lf 90169080578056) (lf 16913416420) (lf 16913416420))) (node (node (lf 3154239499) (lf 83567178965016) (lf 3154239499) (lf 3154239499)) (node (lf 92487031319405306755432466) (lf 8043681219631762702360) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 1135043453861691504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599021) (lf 8560172032700990390284) (lf 16980599021) (lf 16980599021))) (node (node (lf 31337759301641) (lf 123156241842228) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 9298086840443081441308) (lf 1531963) (lf 1531963)) (node (lf 942115) (lf 1062930883168428052) (lf 942115) (lf 942115)) (node (lf 3260681) (lf 7231889378995314442276) (lf 3260681) (lf 3260681))) (node (node (lf 6936696433977169445004) (lf 123156241973344) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4899512325) (lf 1008906378532012084) (lf 4899512325) (lf 4899512325)) (node (lf 1117020816129425608) (lf 1062952873400983612) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391803) (lf 101166478721066) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 127557442535506) (lf 13745036271621)) (node (lf 15637733513) (lf 6862891440528599253016) (lf 15637733513) (lf 15637733513)) (node (lf 12322848423038629232654) (lf 1008919572671742016) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577781975) (lf 8117414143935113560072) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 85766403784732) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286629) (lf 1116976278525575192) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191345281055680184474) (lf 909832137216704520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 7748371182666264117268) (lf 974943) (lf 974943))) (node (node (lf 828746454143238280) (lf 900827140340645946) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001260109979) (lf 119852807651374) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 1044940127917113380) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 7748461263454904713252) (lf 3490073) (lf 3490073))) (node (node (lf 516111) (lf 981868287690473488) (lf 516111) (lf 516111)) (node (lf 98531217821732469624815622) (lf 123151745286196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 1062957271447494724) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 8560136024794692288562) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 108863597101106) (lf 155653)) (node (lf 1319055) (lf 85764994203664) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 963880277192015924) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639378441600868458) (lf 990900782491205702) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9740205143286557491204) (lf 3449251) (lf 129757136912476) (lf 9740205143286557491204)) (node (lf 1515657) (lf 8043483061248158040088) (lf 1515657) (lf 1515657)) (node (lf 13893197967) (lf 1008926169741606976) (lf 13893197967) (lf 13893197967)) (node (lf 66528440295481) (lf 8707754990291166740488) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172608782356) (lf 85766202310684) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510321755) (lf 990896930509520904) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 6936723450620822208532) (lf 2105583) (lf 2105583))) (node (node (lf 1946378251) (lf 109955995140131) (lf 1946378251) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 100059853537326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 12819152934) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 7231970443788607258660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3227987) (lf 8560172056890246201400) (lf 1204363)) (node (lf 6509830173) (lf 7516569616) (lf 6509830173) (lf 6509830173)) (node (lf 15638012101) (lf 119854284357684) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 14764728412) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 1941675) (lf 83567179104280) (lf 1941675) (lf 1941675)) (node (lf 7718264915) (lf 9298122893429356281928) (lf 7718264915) (lf 7718264915)) (node (lf 8389615723) (lf 7453223273088327909388) (lf 8389615723) (lf 8389615723))) (node (node (lf 83417800140907063963435012) (lf 113262784528430) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 1116978477548339228) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980386013) (lf 9396019212) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 103364025614356) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 13087146048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 119852807749678) (lf 16980091067) (lf 16980091067)) (node (lf 16040927463) (lf 1004406082942500914) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 8560199067492894195748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 111063291478076) (lf 9463472261)) (node (lf 1351843) (lf 981884780365135888) (lf 1351843) (lf 1351843)) (node (lf 15772377291) (lf 9150485880549023481910) (lf 15772377291) (lf 15772377291)) (node (lf 16577880275) (lf 6051198663690790535176) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094371930116) (lf 10939269136) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11142328850567594852390) (lf 837753097870065688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 186923151409220) (lf 9150593980134220103758) (lf 186923151409220) (lf 186923151409220)) (node (lf 9298289549712696230074) (lf 97865930522636) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893331) (lf 4496818228) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023605) (lf 1116978477548437532) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695200) (lf 1004411578487455764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 129752305074196) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 981897979403911246) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1117015860944044078) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040712) (lf 12348547128) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227955) (lf 103365233573926) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 8560280149878373056580) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 113257214492688) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1810573) (lf 8265069188806141919290) (lf 1810573) (lf 1810573)) (node (lf 8121147479) (lf 93467615510536) (lf 8121147479) (lf 8121147479))) (node (node (lf 113259295359110) (lf 89620399128600) (lf 113259295359110) (lf 113259295359110)) (node (lf 837769598262853778) (lf 8043708241229526974488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626206978123) (lf 1004384089891045384) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980484317) (lf 120955675049996) (lf 16980484317) (lf 16980484317))) (node (node (lf 10330428896601853558792) (lf 136347495333923) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 32439015923739) (lf 1008892085954936860) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 1004406082002976804) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 6789203550022498926628) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 136352529055856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026930679425286276) (lf 900822184887795764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960491) (lf 909834883244310596) (lf 7449960491) (lf 7449960491)) (node (lf 3326269) (lf 8560172049193664806954) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 115460666966066) (lf 155655)) (node (lf 1269903) (lf 900805692213133328) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 1117002666804314164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484331) (lf 945866978798223434) (lf 16980484331) (lf 16980484331))) (node (node (lf 13490004103) (lf 3219847) (lf 13490004103) (lf 13490004103)) (node (lf 1400875) (lf 9297861658262689251352) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 123152819290176) (lf 131405532717255) (lf 131405532717255)) (node (lf 1693423836756623416) (lf 127552476479496) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12013723795) (lf 4496719918) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 85769423536156) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1062972116733624328) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 7231889370199221420052) (lf 2056431) (lf 2056431))) (node (node (lf 6107127827) (lf 113260637044800) (lf 6107127827) (lf 6107127827)) (node (lf 68723839311931) (lf 1116992771199516718) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941733) (lf 1062972118746890278) (lf 1941733) (lf 1941733)) (node (lf 3440927) (lf 8707709969688055742500) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 111063023042616) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 102258474123280) (lf 4362346513) (lf 4362346513)) (node (lf 1044945627757707400) (lf 1117015860944044084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13577380161132323242088) (lf 15839256684) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476787339) (lf 13086752803) (lf 11476787339) (lf 11476787339)) (node (lf 15906201741) (lf 981868287690702872) (lf 15906201741) (lf 15906201741)) (node (lf 102158438020456222074355730) (lf 1008916275210747976) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332411) (lf 6272640659568023879692) (lf 8255332411) (lf 8255332411))) (node (node (lf 85772108734610) (lf 123156241842222) (lf 85772108734610) (lf 85772108734610)) (node (lf 9076653869361651925158) (lf 9297978754052024352796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 1062972117002059788) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034753) (lf 107762072190996) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069837) (lf 138546787123235) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 138546787123246) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 891810589130145842) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 120957285662756) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 127555966140476) (lf 13221601413)) (node (lf 1351717) (lf 109955995140112) (lf 1351717) (lf 1351717)) (node (lf 1663173) (lf 9150593966940080570422) (lf 1663173) (lf 1663173)) (node (lf 16309182643) (lf 7453151213295266594824) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155205) (lf 119857706909712) (lf 1155205) (lf 1155205)) (node (lf 32439284441139) (lf 927825091357048856) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 8560117989505461846028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 109964249595956) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289750364184) (lf 8265042150715703230492) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101304993) (lf 12819005460) (lf 15101304993) (lf 15101304993)) (node (lf 3326211) (lf 7231871364596804927524) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 117658683834454) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 1135043453861691438) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 882808887433527356) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506485) (lf 115459861659686) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 8117513257211776352326) (lf 11208417415)) (node (lf 15503646887) (lf 1117012562409111568) (lf 15503646887) (lf 15503646887)) (node (lf 15906414733) (lf 9298276008120105762874) (lf 15906414733) (lf 15906414733)) (node (lf 7986667575) (lf 97865662087176) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224988445433233416) (lf 85765396914204) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 963853890657894424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 1004400582565707784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 6272631656766815633428) (lf 1056891) (lf 1056891))) (node (node (lf 101715094462613) (lf 138546787147828) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 9298275991627431346204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 1004418176631062564) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 97867541135396) (lf 3440913) (lf 3440913))) (node (node (lf 778273) (lf 83566373568528) (lf 778273) (lf 778273)) (node (lf 43435608825863) (lf 102262098051124) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846266603) (lf 13154115652) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 7231952437086679138354) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 8560280139982768406578) (lf 1138821)) (node (lf 1564823) (lf 1134992876326060048) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 1008919572671742004) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941733) (lf 990902975072010314) (lf 1941733) (lf 1941733))) (node (node (lf 13490135177) (lf 3506557) (lf 13490135177) (lf 13490135177)) (node (lf 10994736881380117200906) (lf 927825091356901400) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843407) (lf 138546787516480) (lf 1843407) (lf 1843407)) (node (lf 16712130793) (lf 7231790286609372577804) (lf 16712130793) (lf 16712130793))) (node (node (lf 1220629) (lf 10939269166) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 837755296490618908) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057693) (lf 860285394758287372) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 6936777493816350752788) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 117660831105088) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 927843783054671918) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369543845) (lf 12819185706) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 107763145932836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 120958627840056) (lf 2483101701)) (node (lf 15100813469) (lf 117653515960336) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 1135043453861691444) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986896979) (lf 1062970465587028060) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624500363) (lf 89620398407696) (lf 13624500363) (lf 13624500363)) (node (lf 1548429) (lf 1134990677303001112) (lf 1548429) (lf 1548429)) (node (lf 981902380672499858) (lf 1135017065582559304) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 8560036924712169029644) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 136347495284771) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 837755300114546716) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 1004396185324437524) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 8560181044298291658772) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 963880284506996808) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 1135017065582231598) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 14966734898) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 8707908128071660404772) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 108864805060676) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 123151745286160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832722117) (lf 1008908577555349562) (lf 14832722117) (lf 14832722117)) (node (lf 138555110080740) (lf 6789140484234552836104) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1140973575) (lf 10939662352) (lf 1140973575) (lf 1140973575)) (node (lf 32439284424723) (lf 83570400428056) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 1117015860944175200) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 8707709956493916209164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 119857706909748) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297241) (lf 7896134290838605381660) (lf 136901614297241) (lf 136901614297241)) (node (lf 942181) (lf 1004423673115541524) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 119857707090010) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 927841584031383604) (lf 1728707) (lf 1728707)) (node (lf 16712016101) (lf 12617244732) (lf 16712016101) (lf 16712016101)) (node (lf 3178809) (lf 8560090984400371990570) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1122313) (lf 3441009) (lf 8707908146763358076998) (lf 1122313)) (node (lf 1515687) (lf 702645107840745496) (lf 1515687) (lf 1515687)) (node (lf 61028197556295) (lf 109958679560256) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130743) (lf 101164197019656) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 837759151358033948) (lf 1204243) (lf 1204243)) (node (lf 33538661834789) (lf 1008889886931681304) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855819) (lf 882780300131205128) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 7231862348601457147924) (lf 1007727) (lf 1007727))) (node (node (lf 6789122479188201341064) (lf 1008906383028650038) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393267) (lf 109955995041838) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 14966620196) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 7231952429390097743908) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 900803493189845008) (lf 778267) (lf 778267)) (node (lf 98531217821735768226848834) (lf 113254932676660) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250155) (lf 1044942878508122180) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 7748479285549995622450) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 7305793459875714990136) (lf 1138823)) (node (lf 1318945) (lf 109955994992656) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 1008923970718318644) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 14093639762) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578863022218) (lf 1116976278525034520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 927851481917931592) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 6789140486433576091660) (lf 16712016057) (lf 16712016057))) (node (node (lf 1946361877) (lf 109962102112302) (lf 1946361877) (lf 1946361877)) (node (lf 65424633159703) (lf 963856087936040988) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709890977949) (lf 882810539720867852) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 6936804515414115024916) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 123156241842240) (lf 14698111123) (lf 14698111123)) (node (lf 11658900736126696767516) (lf 1135009369000722478) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7047274535) (lf 1044940128319766570) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 108862657576996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 107764756545596) (lf 4630618117)) (node (lf 303139) (lf 136347495333904) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 1008906378532094006) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023667) (lf 6051162634893771505672) (lf 2023667) (lf 2023667))) (node (node (lf 15944059559941) (lf 10939170832) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877562298508) (lf 8264961083723387158552) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6241804357) (lf 9298122896727891165262) (lf 6241804357) (lf 6241804357)) (node (lf 16846315707) (lf 7305676342096147333132) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 102259078152244) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558553) (lf 927827290380304412) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 1004406080929234964) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8117513229723985657876) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 109964249923656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 1135020364117164078) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454243913) (lf 846777891391242296) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506479) (lf 97867675353126) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 8560235113882099269700) (lf 4764803079)) (node (lf 1368103) (lf 109958679560208) (lf 1368103) (lf 1368103)) (node (lf 1810629) (lf 8265042167208377647162) (lf 1810629) (lf 1810629)) (node (lf 16913465572) (lf 8560027915313891016712) (lf 16913465572) (lf 16913465572))) (node (node (lf 3154239495) (lf 89620398735384) (lf 3154239495) (lf 3154239495)) (node (lf 102816619585683) (lf 8265042148516679974936) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 105013293342740) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599005) (lf 8707745985290935238668) (lf 16980599005) (lf 16980599005))) (node (node (lf 31337759285257) (lf 123151745310772) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 8265123215508996046876) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 1062972117538930708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 7305676355290286866468) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 123158389456992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940559313576148996) (lf 100063074762804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 891820491177246788) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 8117414162626811232298) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133315338245) (lf 3539313) (lf 129756465823826) (lf 40133315338245)) (node (lf 1515685) (lf 702645109048705048) (lf 1515685) (lf 1515685)) (node (lf 12322920488879339945998) (lf 113257214492736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781943) (lf 107761266884616) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422740499) (lf 107212853215260) (lf 3422740499) (lf 3422740499)) (node (lf 33538930286613) (lf 1134990677303492632) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 1004418174752014344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 90169885884436) (lf 909407) (lf 909407))) (node (node (lf 828750302635278472) (lf 927843788759089210) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7010609527555859234970) (lf 123151745187886) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 1062972118612672548) (lf 7047258181) (lf 7047258181)) (node (lf 3244315) (lf 101166076067876) (lf 3244315) (lf 3244315))) (node (node (lf 778255) (lf 1008889885857349648) (lf 778255) (lf 778255)) (node (lf 98531217821735768159698950) (lf 7516717108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930667) (lf 1062972120760156228) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293509) (lf 8707709977384637136946) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 8560181060790966075442) (lf 286725)) (node (lf 1564833) (lf 85765396856848) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 981894675969933364) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517284) (lf 1004423676470984774) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9740205143287027277828) (lf 3506553) (lf 129757942218856) (lf 9740205143287027277828)) (node (lf 1908921) (lf 8264843990133075312664) (lf 1908921) (lf 1908921)) (node (lf 16040714439) (lf 119854284357696) (lf 16040714439) (lf 16040714439)) (node (lf 70926621024313) (lf 111059801817096) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10403094675) (lf 89620667564060) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 900805692213280796) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 68725987057755) (lf 1044940126038065160) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 7231871355800711905300) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 109955995164736) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 963870381587218478) (lf 1548349) (lf 1548349)) (node (lf 1908965) (lf 11140849702) (lf 1908965) (lf 1908965)) (node (lf 3522845) (lf 103365099356196) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3277139) (lf 8707746009480191049784) (lf 1597579)) (node (lf 2214797329) (lf 136347495284752) (lf 2214797329) (lf 2214797329)) (node (lf 13490495625) (lf 1117012562409111604) (lf 13490495625) (lf 13490495625)) (node (lf 131407344877774) (lf 14967079004) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9597722763) (lf 10939293712) (lf 9597722763) (lf 9597722763)) (node (lf 12684976293) (lf 900803493190074392) (lf 12684976293) (lf 12684976293)) (node (lf 6107586579) (lf 8265123239698251857992) (lf 6107586579) (lf 6107586579)) (node (lf 8389615707) (lf 90169349013516) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657363) (lf 117658683621422) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 1134992876326256668) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 14966423564) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 8560136008302017871892) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 136347495432227) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 123151745286190) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 882810542271004722) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 115459727441956) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 115461338054716) (lf 10000343173)) (node (lf 1368227) (lf 1116992771199516688) (lf 1368227) (lf 1368227)) (node (lf 14698504331) (lf 9298059833138968330294) (lf 14698504331) (lf 14698504331)) (node (lf 16577880243) (lf 6936642379230459625480) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 13086752784) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 9150422813661565763608) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 186923151409172) (lf 9298167932724164952142) (lf 186923151409172) (lf 186923151409172)) (node (lf 2072701) (lf 8560090967907697573900) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 13086752820) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119897) (lf 1134992876326354972) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 909808494965243924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 8560280123490093989908) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186389) (lf 1008919577168183374) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 1135030259721961518) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 12819300408) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277107) (lf 8707709970787567370278) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 981902372551442448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1941645) (lf 981886980865081402) (lf 1941645) (lf 1941645)) (node (lf 8121147447) (lf 6936777487219280986120) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 1116976278524944408) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620322978) (lf 8265069170114444247064) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398212635) (lf 765686709819359240) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980484285) (lf 127552744914956) (lf 16980484285) (lf 16980484285))) (node (node (lf 10330428900450345598984) (lf 136347495456820) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67623924949035) (lf 9150593952646429409308) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 882810541331480612) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 6936777502612443775012) (lf 3326221) (lf 3326221))) (node (node (lf 270363) (lf 138549404860528) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 963872580610506804) (lf 1630279) (lf 1630279)) (node (lf 8255266859) (lf 1004418178778546244) (lf 8255266859) (lf 8255266859)) (node (lf 3350935) (lf 111062083518506) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 120958225186866) (lf 155659)) (node (lf 1564827) (lf 981870486713761808) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 1135017065582231604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941739) (lf 13557555274) (lf 1941739) (lf 1941739))) (node (node (lf 10268778629) (lf 3375485) (lf 10268778629) (lf 10268778629)) (node (lf 58827831894059) (lf 83566373748760) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 1117015860944044096) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693419988264484920) (lf 129751499767816) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12013756563) (lf 100066497314862) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 1116978477548290076) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 1004384090159480844) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 7453250299084138692628) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 113254932701248) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1135007169977434158) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676933) (lf 882810541734133802) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 7305793448880598712356) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3424597) (lf 115461069619256) (lf 1089541)) (node (lf 6509830161) (lf 4295393296) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1135030259721961524) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 15838576735) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624270987) (lf 10939293760) (lf 13624270987) (lf 13624270987)) (node (lf 1548453) (lf 1008889885857579032) (lf 1548453) (lf 1548453)) (node (lf 133605092909203) (lf 9150593976835685220424) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255266875) (lf 6936723446222775697420) (lf 8255266875) (lf 8255266875))) (node (node (lf 83572884127876) (lf 123151745310766) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651925142) (lf 837755296893321244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 738671709124853780) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 8560172037099036901396) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537319477269) (lf 138549404860480) (lf 33537319477269) (lf 33537319477269)) (node (lf 532543) (lf 927851479636181038) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 909832140035276850) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 127554355527716) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 129754989428796) (lf 11074183301)) (node (lf 1315079680977813508) (lf 113254932676624) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1810635) (lf 1116992771199991862) (lf 1810635) (lf 1810635)) (node (lf 16980582643) (lf 81372987424776) (lf 16980582643) (lf 16980582643))) (node (node (lf 1286285) (lf 119859854393360) (lf 1286285) (lf 1286285)) (node (lf 30240126951443) (lf 963853888912883736) (lf 30240126951443) (lf 30240126951443)) (node (lf 65426781003847) (lf 9298167939321234718810) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227553884) (lf 103363488743436) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642899) (lf 113260637044788) (lf 14429642899) (lf 14429642899)) (node (lf 11511308769138242404376) (lf 900805694897848348) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1153045214564941984) (lf 9932890132) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3350935) (lf 7305658340891777351716) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 1008926174237950042) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 837769590141796404) (lf 1614019) (lf 1614019)) (node (lf 16712016103) (lf 1004410481660166204) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 120957419880486) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 120959567364166) (lf 13355901063)) (node (lf 1035927981061849222) (lf 1135026961187029008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906611341) (lf 927851479636181056) (lf 15906611341) (lf 15906611341)) (node (lf 16712130803) (lf 8560090965708674318344) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784716) (lf 89620667072540) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538930286643) (lf 8265123213309972791320) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439179) (lf 1004403881100640264) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 6567779561946705330196) (lf 1056887) (lf 1056887))) (node (node (lf 88520954912905) (lf 138551552344116) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 100059182432302) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 11006369828) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 8560090981101837107236) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 819738698689216528) (lf 221207) (lf 221207)) (node (lf 56630687899719) (lf 1116994970222805044) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943819) (lf 14966882372) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 101167015591986) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 7231970454783723536440) (lf 1204357)) (node (lf 1826967) (lf 3490037776) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 113257214492724) (lf 40136939708425) (lf 40136939708425)) (node (lf 2072813) (lf 1044946177043005514) (lf 2072813) (lf 2072813))) (node (node (lf 900803497552822404) (lf 3539325) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550758539) (lf 981868287690653720) (lf 12550758539) (lf 12550758539)) (node (lf 15101190345) (lf 1135043453861691456) (lf 15101190345) (lf 15101190345)) (node (lf 16712130745) (lf 81373255860236) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677893651) (lf 4496818222) (lf 1677893651) (lf 1677893651)) (node (lf 30239992635415) (lf 85766202359836) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 1004400582834143244) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 7231925398996240449556) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 119857706909760) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 1008908577555300398) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 11409285162) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8117450188125295378468) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 127555697705016) (lf 4630585349)) (node (lf 15100813465) (lf 119852807651344) (lf 15100813465) (lf 15100813465)) (node (lf 12175256455500754599946) (lf 837769590544482358) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896947) (lf 1062977068226936936) (lf 7986896947) (lf 7986896947))) (node (node (lf 7453250302387237781643) (lf 83567380201488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1941693) (lf 819738699360550936) (lf 1941693) (lf 1941693)) (node (lf 1089988771729391762) (lf 9298276015816687157320) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 8707610877302113878028) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 136347495456814) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558581) (lf 9150422815860589019164) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 1004400583371014164) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 111060607123476) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 981894680869027912) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 1008919572671741998) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 990896933328093234) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 6936741474914936373286) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 8707755023276515573828) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 7516717072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906463941) (lf 102262098100282) (lf 15906463941) (lf 15906463941)) (node (lf 16913465586) (lf 7231862342004387381256) (lf 16913465586) (lf 16913465586))) (node (node (lf 3154255887) (lf 138549404860432) (lf 3154255887) (lf 3154255887)) (node (lf 63225878437907) (lf 1116976278525181976) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951430) (lf 1135030259722092640) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020088513050138345532) (lf 7453367388276404027404) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1253401) (lf 119859854393396) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8265069172313467502620) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 1044916484390510612) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 8707610890496253411364) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 1135026963804553306) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 963870381587218484) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 14966816828) (lf 15638241481) (lf 15638241481)) (node (lf 3277113) (lf 6936804527508742930474) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 120959835799626) (lf 13745036271623)) (node (lf 1368201) (lf 702645108243398680) (lf 1368201) (lf 1368201)) (node (lf 43435743043599) (lf 1117002666804314176) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880279) (lf 8560117987306438590472) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675923) (lf 85766202220572) (lf 1543675923) (lf 1543675923)) (node (lf 33538661834773) (lf 9150593950447406153752) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410684874907) (lf 1004410478170505224) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007711) (lf 7305649324896429572116) (lf 1007711) (lf 1007711))) (node (node (lf 720660063086346376) (lf 100066497790006) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 102816351084699) (lf 113254932578350) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 990882084351082532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 7305739405685070168100) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 927825091356721168) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 117653516058676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772246187) (lf 1044942872669577284) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 103366038880306) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 7748515317645549535288) (lf 1204359)) (node (lf 2214830105) (lf 113254932529168) (lf 2214830105) (lf 2214830105)) (node (lf 110514274869385) (lf 117655261069364) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210991) (lf 14966997074) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 1400997) (lf 1134990677302951960) (lf 1400997) (lf 1400997)) (node (lf 6107619411) (lf 8043744296414825070664) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315186360) (lf 6936714439023520940044) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677893637) (lf 109955995164718) (lf 1677893637) (lf 1677893637)) (node (lf 93696104730989123407855638) (lf 981870486713958428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 891817738975625228) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 101165002326036) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 123151745310784) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227950108) (lf 109955995140142) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7986798663) (lf 1044928579018416170) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 8117459195324550135844) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 8117450201319434911804) (lf 2483200005)) (node (lf 319523) (lf 138546787024912) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 100063074844726) (lf 14698537163) (lf 14698537163)) (node (lf 2056435) (lf 6936606350433440595976) (lf 2056435) (lf 2056435))) (node (node (lf 1206973497100812292) (lf 13086654480) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 25841409253391) (lf 819738702581776408) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241804309) (lf 8265123242996786741326) (lf 6241804309) (lf 6241804309)) (node (lf 16846250203) (lf 8560054939110678544396) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 107214866432052) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023607) (lf 981870486714056732) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 882810540257738772) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 8560235087493820203028) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 1117002671837872200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1008923970718318638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 1004406083345154104) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 101166210285606) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 120959433146436) (lf 4765048839)) (node (lf 30239724199943) (lf 1117002666804314128) (lf 30239724199943) (lf 30239724199943)) (node (lf 1941701) (lf 900822187572265018) (lf 1941701) (lf 1941701)) (node (lf 2023543) (lf 91268592222216) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 83567380529176) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 900803495874592792) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 105015709261880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598973) (lf 108861046964236) (lf 16980598973) (lf 16980598973))) (node (node (lf 84626873552489231146975240) (lf 123158389325876) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624059232307) (lf 981870488190664732) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892581) (lf 1004400584444756004) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 7453250307880231714852) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939732) (lf 1117015863829921888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15369576645) (lf 1116992771199516724) (lf 15369576645) (lf 15369576645)) (node (lf 8255283307) (lf 891820484734795844) (lf 8255283307) (lf 8255283307)) (node (lf 3522875) (lf 8560136020396645777450) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 8560280157574954451026) (lf 40133852274697)) (node (lf 1351817) (lf 7379400274593406222360) (lf 1351817) (lf 1351817)) (node (lf 12322920488879339913230) (lf 1117005965339246656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577650871) (lf 8707745983091911983112) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 900809546141335580) (lf 3422773267) (lf 3422773267)) (node (lf 31339638464533) (lf 85765397004316) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 12818907144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 8117306064141126238228) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828750302635262088) (lf 981886984287633466) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227824150620029098) (lf 7516618798) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258149) (lf 882796792805621798) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 8117396144929766834212) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 83570400100368) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 136347495432244) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930661) (lf 909835989198389318) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342661) (lf 7305793456577180106802) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p33530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5439f880b0b263df42c8902100860f1c2c390370af215942af90a3205a0f742618413082a106c81a90291cea019c20684730872027c2328ecaa147164481084c3089e40d27adc57921313b1e1388fbe9d7b19fc0aa832e804f009c763902c804f009c6e38dc9007a010401b8ecb1e3e39d404cc0a91d79009e1e385790abe0264013801d0b1a161c2c99039206e3df42f084152052103423984391dc7202c39f879521313b8611e82569d8f3b1c81484151db7161c81b4ec78abe009c00e848108193b061448e749d7f202c44587949d7b007400a80a7012e3ace0b7816b04353aae33f815509b5247611281ff0a8a1e2444d884490bf2244449876a90271e6c3bac86f0ee9201e06188039016222c3b047a18d2a1a6438e47538d2218263bd884f110d04ce35b84fc825b04cc00b812c8c0b18242a9860483fb178430341fb8aee189c31f871c800f041c082821a8003036406b8001000e118400382b1006e00d47ad41cd8b8e002675587a0800f00dc01a8031219200c40e68009000e000c22f844d1dc60a7c76085e921b5073601b8031219500060fd80d700fa01ec06c81fd05620004230857b006e00d400480031d7d00062308035006e0ac47cc8753006e00d40198ef500ea00bc0008f8f07a21084143891d160e2a4c0e680c70f5742b40be47a38496428a3a9c2791e991d3e3a787aa8003002400380010b46099c1fc87518f521d0e421880683fb01f406c8037006a00c40178009000600040fe90d71d420f3c2c88ebc83fb035c03e80d90ea607f42fd80310e8609c442f88028e8700c401790b90f461ea43a1874b0f5e201c759875083fb00c4004800303fa178c75987b30e96204c21c8ee08f5b3b1c3d64eb1913621c2756c88b1015200639f880090070a7c75647519d621d423a9c03700621d4c75987af0e861e8c76d88032173001c000859d04cd3aae445885c83f707ec2308eaa8bcf222c3d641fb9d5607ec01b80350bce3d6e15c8f9a8bcf00d40fd80371d56179c06c8009000615ec75fc45308ca42e47cb85e10872202c39f88651d7e1b343034ebf806e00d48664eb7804a04c2755c1fb006e00d40188ea11d5600d401881fb006e3a841e785e700fa036401780090006000475b8ebd87ca113420e8ea51d46178421c859b07f23aee2c5880c9d6f07ec01a8031006e164475041fb856207ea75ac5e321b93ace00380030bc60a4a413c14b04351d1e3a388269d63002400088238b360fe20fdc1fb053e00c44118ead84e23ab2411c1fb01ae208c15980d9006209c442fc009000e000c75b85e305261ecc226874b1d66204c21c48258e86217a411c0370062200e1388eb08bcf07ec2f3880308c2435a401c1fb0bce00dc01a8f4d04f23e622f3c2b10062179a3e3c7470f8d179e13882811d69162e3a1880283f7035c03e80d9006e00d40048007000207ec2c5859d04ce1ea43a5880707f2208c2f38037006a00c40178ea11d460f3c20e859107c9208e2c582b10b3a0024000800704ce1ea43a5880707f200dc018802f0ea61d462ca83cf053e1d4475e4753853e3aea3a8c41d07c9162e01b80350b16435c2f3c46105463d6a2f2c80f10fe20922c5c2b103fb00dc01a8031005e162c0fe829f21aa3aea148c3cf07c907f614f8ebe83f7035c03e81fd03f600dc019800700060004148859d04ce1e843d1873f0e8621743d788230526154c2ac85e30bca179c2f485c50b8e1ca4317887110e61d4c3a8883b113220b437f866521750a4606b807d0522435c8678461006e00d400380030002433415c8f9b0bc60a4c3d787430f46099c2d18f8f08422e7c1ca8b74a1bb219430350cf806e00d486750db852610e486cd0c50f65435e01b8035006200bc2c58ea11d5243561e7842507c9434e30390d190163b1e445886485230ac40d382911d8d432e1598edc9d8f0a040188033005e3b1c8638e989da71c8c3184ecd911a1e8a148c0d701b200dc01a80070006000476682670f461d0c3d7880d05220d7476990cb08c24332769c35d056200c47694ecd806e00d400380030002155c14987af0f661d0c3a587a3102609941878ecd2196433c23082871ee9433e2308f98a19b0ad47c24ecd80620ac47664ed385020abc76950bba1761322865c037006a00c400480031d4243242f1844d08723a92864cea11d57117c75550c7821204c2862c74b1025430e3d1888d0f5d3b36140827d1d99162e2c58ea10b123aa2860c88b0f413b86140844d1dc11f563d0888b0fa93b6e1408edaa17f1f1485ec87f0f6142ee0fe81f100120014256850d09d942e62308f90a16f042c098458b8b16165476d50b5909642ce43c876ea163053c0a9802ca15f05440a6802ca15b051c0a2802ca1571adc0cc84fca153035c07843c1875e0f02620c0ad0539197608482e88caf19742b1865695832b04620834706762ada620cac118820ce456b4ac1868a0cdc1a18ac0a14f408425e902ea14b103c2498410a147042432182e8a143080c10581e0a13f08cc0a4817ca13b081410681e0a137105420d8e80a13308f41295097848e15ac16f826ea12b1c2438082970705424e3848701032e0e02848c06900da086a847c7070e02068c27e508d86a205240bd508b809604c271dd08b1c7600c401a8e929c77422c722803b1c75422e0198039007e38f2844c231077d) (ReplayFast.packedGroup 6 0x1f8a3ebc86f0fad064643f8190901f21fc40747e190fe1f823b1c87f0ec51e4e44587928e7b222c39e46ff91421bfa44cc8a50dfd216e44e86fe90b3228c37f4857913e1bfa42ac8990dfd157642b855c90a721542ae479390a615723c8c85b0ab91e3e42c855c83ff1e440ff478d8f1e07fa3c4c79303fd1df63c681fe8e9b1e240ff41918efa0642008c74d00211d263a480108e8b1d1400847418e82004239ec73d0021151e112852f0a8e211c44988910d521b4a8c1c48108950dae1d8836a86db0ec41b6436f87620dba275c53109d5134629984d089a714cc269447b8a6a11ea23cc53508f111fe29a847e886f0f2c21b443b879610ea21ac3cb0869460629785448a8314bc2a045438a5e150a8b5c23122d53e5e1db8f9687cb0f3c1f241338a7204ca8a0c5372281445e29d9116a2670edc899513d87aa44f28bfc22f2201437639990dca21f17a488750fb8c9a43ea12bc58304ad436e1d890daa19b0f2486650ab8a4642aa248c53d092113e629c84f888970f4c225465d84961972196c3b906590cc61dc833086670ee419944b387aa12ca1c2c3b707090dfe1db837e86fb0edc1be426f848e09ba620c24918810b9612582e485d3092c17444bb87aa12ea25ac3d50969103e1e8840e89bf14ec26f44dd8a76137226dc53b09b50cae1dc832a865f0ee419742ed84960bb2173c24b05cd0bae12582ea853b092414e441187a21042206c3d1081910261e8840888170f4420544b987aa12e226bc53b09ad136629d84d88a9f14dc2a745018a72140227ec53909f913ee29c84fa89ff14e427f516f87a245ba8b6c35522d916ce1ea85b29d5714ec75550cf8496433a75ec3b91d7945f60ec812ca2f7058c8bcc8490ef322143bc478b8f1607fa8bbc56b0ca920de42788368fa322143e85175832e076a8b9c23702f945c60328071085945be03885b5082145b61dc867502920cba8b5c52f0e66151284ac19f212945a61c59166896f0f5425b51678a2645628b2c2230716458e0c381bca2c31cac8afc51322bb453c8adc22510a206f43c3c7f50f0d45661189146a2af063c358849f09d53e5e35c837e9df73bec7c98ef5097e3e5a2a4c52f0a910f9602483e4a2ab41847a184c32105454e1dc8149065545464248883910a220a8a7c52f044a144c2a244b78c9a12da8a6c195018e076a8a5c53b0cf6100c26e44b7822212da8a4c42d090210428a3c52f0e66151486f83c0a28b14dc11b87370a9d0e061db8380a28708041058174a28308dc2a747b58fce1ed289fd1370466082c0ef513d821612e289dcfa7097a3e522d9c5390a7612ca2d7c5b30b5e1c7216cc24305b144e62608e7ca26f08cc0ba513587aa042c25b51338d720e027d4ce8b097e3a2277dcfa91df612f477f4fa9898613047d4513187aa12da430c59b00ba171c04288610ebb210c3ae4eb18c621ede75887b68e9f035c16445a18b4218dc18c855d04d21d3c42d4383876e0e0a897c3b70d720e0a896c19703c144ae39086d2a25315f42e351278482027414a5125885a121c2085121a242418420c9054a247429421651218836105c838511f9d96057474b4bdf8906112a559c5e70ec12a865608aa115662f441a48bde95670cf41a08bfe95432b045598aa1067e2a9288ec04f0255446e38587010d3d446639186d2a22f052c26d5115876e18fc3218384a22708041058176a2230edc31f864306fd443e12080a505291ff642187fca21b0804105817c8eef210c3bb510b8dd2195a884c5690ad61b123d8c12303791dbe117872f0a5e187c1da80d706b62114425889b10f21e243db88990ede21dc88382c901de03c43178631051a167402d809d0062178c2bd82950f661ec4421887f0e92215c3d280110aba09a409f866b03fe1bfc0c086a10705441e30f83b501ae0b1a882c62f10e722444498872a2071c9c1df51018a5e1cbc2a350ffa1d21cd438e50fd87a214f429d84108f830294149417f91161f020bdc17b040605fa87dc11109750c7e1d9831ea1f31d5c3fc50dd875e437287bc03707b90b8601690af05c20cba87ac7e921e7226c3db50f18a5e151c0dd90ef908e1e064498780a1db052c0be50eb8c623ac440b50e98d6a1acc2bb50e78bde189a872c1f101dd438e35b85230dd513b60c484eca1c3187c31850df8fe22136427884ca1bb08c41e150db8d62063c1b650d78a720edc361871ca19f193408882e883cb18f42bb86710cb1078e0f1820103c942e62ae90b90c0d09562bf8254a19b168c02f83faa197426476dc083111b1e5c3abc88d0ead009e0138edaa193012c0ea8130a177094c3cc50b990ca222c4294251847a094212bc23d0076095a7adc5e10c0521a62f186028e9708cc0bc473f87ba181c3fd825390fe21a2013c5790b2616447be9021078e010c01382530f3a1d2c3fe83dc84a7164c7be85912042010c7ad4027804e164c7be85912042010c11e858d207215e42b2855f0826105420d90291cea019c2068481205a178439f8252804f164c7be85912042010c1e3857921720f742098026a173164c7be85912042010c2bc90a38ffa1d2c405c79d21311cfe3ce874b0ffa164c7be85912042010c1e385790e7e3c7c1ee85912042161c81b85670aca157c6e38dc90826105420d90291cea019c2068047091200b4003816f012d1cfe3ce874b0ffa)) (q (ReplayFast.packedGroup 6 0x49ce1ea83d309f549c622381a109fd46f600f812a903746f440d526f8f122082936c1430cda2472935c07501e149a68c480f0a4cf1e143ee477d8ef21df2932c05b0b3a2f7a2a3c5150a8d498e165832ea4c306242755223904a214a906c47f08fa166c911843aa11f068c906908ea4bf062c1b6525d852a016c8f2c7490f65046608c91e4a4b7171c92cc8250ff1495e38886eaa4ab011c09752538d820a641c1522b876e48aa928c047211200b2927d103230149363bc87ed0785470e35b91c2a49705240bc5249833214740f052478ac215c432c518f852e463a922c5870cb1490e08e81baa48320f4423523f878206fc91ec7850fe148ee06c80eea40720c44228548a31f0b740164c35832606540164c318276059a616c6412269303619382e897ff42cc3c64a3d84ba0cc240cc83d10311b3e43786ce92cb28f4901896518612c968fa80f092cb259424a8b25231e033c6168c35181a2ffa616c527046a033c0f0819503321cdc30b86eb0d661ad42258c2ca473065c89752358a9245e40b44c2d88e22e062c8865892cb25946168c31147a2c945c08bff0e5e08bc0d392350a9148de381870b0dd548d630f8845109643cc8598877220e309c421862f0c6202742f180310af6030c919c60717df1d9c4364967853a0af24b2cc2d186228f45c08bff0a2208bc8c7896712ca45fc8a3876f17dd48c639b86b90dd548be33b871ca45b188423e522b8d7a0e04323c6470e3948a631082c6a44f171c912c8250f2d488e862878ea44300f4061521fa1e6441a90ec6c1070530363988b25046a28f48c78c0d0a4e0f048968bef871a2fba90dc6b70a361baa90cc73d0f2a3b828e6c3992399485e8c480ee984f035c0774b25984e2c9290ac515241f1c948c04c27947a309c5ff8c310442463c3988c0d235a0e2c1cc8bef186a185c35c87370a4a1baa613ca3d185a2ffc110918f12ce25946189213186a483c1c58c2717dd484e1cc91e8984f2e0406b876f22fe06dc28480ef184e1da40d190f3242344bc1469106a41f28f461682210a26451a906d0cf0701482e2c88290904f14ec41352098e4e1b561e086d5240f21bc3f552058252049c01651bd906a134a8c7d18f18620e1c5ff8a3d0e6208b48de5203845a2ffa900c07f01e146f68d68c0d8fde21dc3f8881f0ee230328c7d1bd0752463a8ffc6b723fb06648e15195a32a18ba8decc35185a0e1c51e822f237a2ffa8fdc54922f2059a8c7cc31231e28f28fcc61f23a9463e1c38b2517fe46bc3f788770fe2207c3b8873123f230b41108c0d981a463a8fccc31164a1cbc112838717fe46bc8fbc7f1109a15228eac73123a947d63bc876ca3e71e7c3ff51f1a16a15228f7d0f30ed147b68578330a3d7037c23f51e9844614548a351e78d8614028f2c1830379478e42391e190de1b4a8efc149065d467e2178c198c3a467a606c499092a303460c861d23bb036423f84190c61476e06b91d9878246a407751d78d7a066c1718384a3ab46bc8e9d1970c5d1e2e3c0878a8f0f1e1c44b5185a30a03ba8e8c1490661473e21f84faa1cb43940df51cd8e4e0f028e5c19909fd472630e847ca38f16d420751c58fce22528e1c43f09fd470612b91bfa176181a8d1c225234546f62889146a377110c05b51b9a1e60b1a8dbc87b0c6146d60d186c309fd46ce08e81bca3631c4c26e51af844646b639883c0a35718f432c51a98ee21fc28d3c733078146962178470a34745fc87781bea34321343de519f81b211f28ced0b301e1466e43b8630a33318741f4847ea32f1fcc43e5195a31615223bdc77b0fe1464e0c486a72323127c275518f81e2036424a8c18a31b46048c5c84d10f5229645280f0a313205c3b451878c420b228c2d0b30f05455e35384eaa293084c0be510390de211a87bd17f21e342d407847b58f6a1e42865c13d02c542963a68844a1130184031821a97bf1d243c7491d83fe2162452c77310f9228e1ff84dc91430364078489f82221934175489d8026007c098476f876e1dba44dc3d32291224e1e98bde85c30ee417048918a5e247239fc3c70e7d168611f85a090c31064430488b844a43c2442c03521951516395854490ff14c48ab474f876a1d3a43cc3af2205213e1e390f68f8317a43e044ed8a6213b2411c3c91045095611e8254849f08f412743c3875e0f0a163c3b5058d0a56120829485270904149443d879610f2421c22d21510fd61e483f487f70f241fd432187660c82134c23f04d1099e11f826684cb08fc13242c9876a0b22161c3b5058510e61e58438858b0ed416242db84860b6a41fc3af21110efe1d783be877b0ebc1de43bb875e0eea3fac3d121490f761e383dc87ef0f241fb43f987920fe21fec3c907f912b61e684ac88fb14d423e47898fea1e223f9c7f50fe51f7e3fa87de8fa71fd43e947bf8fea1efa3b9c7f50ee507fe42781fe8f0b213c3c2481f909e207a3f3c84f107d1dc642787708ef7213c3bd40118fce00423f2c7e70fc91e7e3f3879e8ecf1f9c3b3475f8fce1d7a3a4c8430e911d96421876490ef21e443b481d90f220723ddc8790f7520be442882e8f9722143e54835910a20d2437c893112120f6449883c905b224c41647db91261f6a42ac89b10a91d3644d874c9077226c41d4831913620c240bc89b102d1f6644d87d88f9f226c3e747e390de) (ReplayFast.packedGroup 6 0x1e64756876504a6338a68ed3491b0933ae6c2934919d53416271843a99d7028c6758d8499f7106c1ee4cf9a176180a07fc41926a1028e051846101fd33ce3018637a67a21b207fc0ff014633cc9ad8d070afe3614995844d08ba426431b87950f3a1e6468f8dff1c0a3ab43b2883984a620e2671c43b0186143c0fe46379b0a09dc07f8cf326b6341c2bf90990c6e338c3cc82530f3a1d943ca8ead014611742268cf326b6341c2bf8d0519f620e60fe85e1256118de9ad8cf31a0e15fc84c879904a61e54400859b0792028c22e844d01fe0eb420c805d07f614cc31b8e231c1e36540fe82a10d9a374a07fce2d08be028e0518cf326b6341c2bf823d1b0a4cac1d68cf900ea42643ca879d0f2e20043ae87fd104a36746708ddd1a3a4d949b183c90b364d446bd83fb0106171c113813d0e7a039c07f81030f1220e49624cf999e64d6c683857f213233cc9ad8d070afe3614995879d0ffa33e49a18d84814733cc6c28d2b2686341c6c2932b1bba166c67080b926b615fc1d6841900ba42643ca879d10023ab43ae83fb07f24d440418227027a0364233845308ca37e46f18df117fe178427380a3087534ae679935b1a0e15fc84c935b1a0e15fc6c2932b0f3a1ff467cccf907b933ce6c2827726b600d401d804319e611846714d079b0a09dc99a8d071a56359c70b8df51b3a1ffc3cf8eb126b5385e2308d2a9acf4d6c12693351ace160c2368e369a574cd46958e371c2e4cd49ad824d08be359a70bd3351a5638dc9ad8d07006a426499a879d0ffa367422f8df49c13027c21c4d9da6b600d47044d2ba66a34ac9ad8d07006a160c9b58d9d1c2e027c9b687950f3a1e6475687650ffa094c21d80c30c0e143c719845d1bea382670483dca6db4d6c2c18eb1806a42626ced33526d64d6c69585831a0e00d499d8d9d213202743ca879d0f32179c3b28253052602fc30186070c3e1c8c758874ea6d7178c2f08d9d2676385a9b4c59b0b894d9e0618bef03f94d96679805d1bb93aee75d8438a6c733cc20c8ddca6c3004c148535fa6264d763d9876526294d6e6c282711ae1382699a8d852656106c20b8e08a6b3190489853578ae20a726bdc09d013e363c99d8de28f6b17a43da910e9acf35ec2bf857d1acd35ee6fa85851af54d5620d9128a6a704f495a86098c12058a9a8c05d01094d3e2b88654a613055c984534d8026007c097534b8dce196a675c27719d54cfe99f9098a6930edc1dc934785ce0b942b5801f04dd33e620a841b19f102ae055829ca68b027405f534384ee33ca67cc27719f14d0685183dca67f10643ce87fd109d4cf63cf9098a6770edc411c5f7016a0a7231bc59b00ba090c2f190990f2a1e743cb88010f261d74412882307f618ec31c8637010a17142e3861d258a1ca441b8858a6731e4c3ca8250a447488c2e353378bc61e4a99ac2791b094cce2f4843884ab15fc9138254911b223484c53318a6a037c0ff532f8b161d02996c7490f394cae1dc93298b6a01c413752b1813e4ac40615327a47a06f2992c09f26471e743b280c287eb166c1fa532180ce103a98fc0a50bd210ea98ec09f01854c6e2c8842707c9217e078885f22314c661db83b9262f044432682ec8c03094c300530fa61e02fa5f8c38b17e14c5604e80c2a6270d74988c5e3224d4c3e3b18798a61b075c845530b8dca195a593cb17162a0e3459353098d060d62983c4190b364c1602e83faa60716441f253018b52103a97fc10b025d4bf638487170d3d4bee5e98aa7067a2fca97cc3b707724bde32182e6a5eb069c1d54429885216241f252f38c8244f2978d0b5258d4bbe30f862ea5db0e5c43c52eb87621aa442a52e9a5d22fcc1c68be4a5d30e441cb8c52a5cf1cc48ecc22d23b14b9625784de8c8f192c32352e3807e093a970c70309b948b606f922ca5bf052c0bb52158a0e1a9c3928225242a0e6c8f15283845e03649418548a5bb058c3bc88490a914b6e0d186c309f949de3929276a46b08ac03f9234a5b31ce496551a9a3520f0a96bc18725ab1aa41b652d3874a44ba968c5250e6e185c1d286eaa59f19f419952cd8e4a141c8c052cb846a153a964c733258d48ee117923aa58f08bc2a452c5827a199426852c38f3e1e42960d1030db14afe30e862e8f0721dc3c152bd836a06dc74b52bb8cca4ad4443884d106e15240f484d0a573055426f52b78a0e2a3295ac6650d194ace0c981daa3f71cac11591fa98cf1aa43538c66a563143c21d52af8d4e142c88c52ad84520e5c3938343077d4aae1db819704354aa60cb8382a54f066422284fe986301fc61852a58a224562606d097181946ee0ca80e123754a8e028812e8fb70dbc3ed87eaa4b7496c1ee5239874e48e28d3c231234d47fe28f91fea543065c8994a47866e291a94fc64317014a763218658a53708b4883873121e61fa41e15299831214343d850e584421dc43c290e4a52f03641109215252b42d4077508f8e02423a5ffcbff01dd2c96110811b00fe2c940b450a58a5e04f48528548a5134a240ce82e4a527163432a529180b609a2947c07f02cd4a26867928905cd4a3608d821f03794a2e1129214a513192c27e5287808e025a942c14d06554a0e23e881d903a212a940c0cf074644b293fc2cd21b549f608482e4a4f7055426e52798296137293bd1e3230149d606c80d71775))) (q (q (ReplayFast.packedGroup 6 0x14dc29c853d089e113431b860719e21e543ce85e70ffa4c441ad849b08260f746f98d810a1e14544e893a70f26308c1698da899a333442848cd68c6f00ec2bf86369b1b00349c88d352722113c2268d7d9b36364425e936b1b2533c601d8cf09a1b11440064cfd8b1a1b9c9c24ce9821204aa41cc5370a72373a006c8391aa24ed4674800d1c5615ec6868e13013e17846be8cfd1ae935f629b85390f3a1e643b28dca99fb38ac0068d0d19e315ec84c4cef8836213a676c173025933a641c8d51276a00346be936b0e1e08449c9829f04fe09f41c18ce919de33f467893a71b1a33b26e7c7ff0ff61d9c6e5c2530186181c0d393889afb20e46a893b508ba00349b5870f0422384c6be8de72726373c14f827d070636446e193a71b523636081863b05de0d7495c4d7d9c5620e46a893b5001a178404f8d0d0af614dc29c841b109e1cfc3ff86c70ece4e6a686c03b006200f4686845d1ad5343622e93b6801b0034018803b1a1a09fc6be400d801a34347058e19013e0f2c7158d8d0fee1ffc3b3879f217635f4027939901ea042439e82431b7536360068d0d1c3238ac705809f07961c3c10b82110e2a38848608dfd1afa013c13e82711b960cc46c6823f1be21cf418780f51b7604c493e81d927770a7c1c14dfd9c16027c1e5823d0afe1cf484c80f50f3a1d949cc805119f637f2710c7951c42382c027827d04e2372c6c6823f277e03d408487491b761ea49dd53bf8ec24e669cc8130801b38ac006879504fe388685d8d7c801b43040bf800d1c414ef60b9812e9c4338ac10b8715050a09dc6e583311b1a1e8c2ce8269061e36ea006d36b1c42085c38a800d050a372c13f82771afa0cc46c687a31b760bc431d830f05b1382e29d853d00ba016c705916f1b194eee1878df0a77316742e253b784fe33da9dac46310714cf62bf933ca7434e8406153b384621ccc1e190df22d54e769ce83dc99cb14ec29e84130836102c0338ce4a7631ba432d4d338a7614f42ce859b1a6645bc6a2526fa4de11f28f8c0d9045e37868f880f09b0314ec29e859d0b3636048b78de0a75f139c272891ca75314dc29e849a9c0f14ec29e8d8922de380a6c5c53b0a7a16742cd8d8b22de381a41cce2b275220e471393ada31612f46f7518b8b66387a6ccd18b0c5d20e6715859100a20a44209845f084e107470985b30796027c7138e1f1c62340c701857b0bc200c402e859b1a0a20e440a880507f6128c008823d048235d414f8d989073203c3b18838a75316cc05c8209042235546a481dd1a96138c9d48d5d0af6178468288151d5a1e7c43281fd0d9a34f41578d31275700ec84c53a9a75206dc15b8d3ca75314dc29c8b5d0a22185c5b153a78c864e9608482eaa14715fc85143f980be168c1fc53a3a2a21a429d0c1a702594e7e8bd9180900f201c21d539d8ffe1d9c061539b8a5a4e660d380c2a72f1c3c3839395855e1baa9c9c1d90dd214dc29c852ca72314e429e85f7816a17dc225538f8d8e0eaa9c6c64305d54e2e374852ca7131b1c2965387a40e1b4295bc109025d2bce95b938715de145457953878a12143c57c523f8c86042491f53858c86196a914c0df24514e0e13b8330a70309c4198537f844a4df69ba9180a6f71cc430e822d26f3466c1e153778e5e45fc9bad18b0c614dce3b18744a6e31cc41de519ba3361fba9b7c41309354db690386d2810f2234043536b8a7614e49b15365821244722d9c6410b654d8e08584b4a6b71c9436c534f8e6e14a496553498d86068c1c146d58e4e1a9c36a51c780e2471a9a1c52f0a22151499fd1510d194ade54292b7150d4cd61a88330a65749642e252e380be099a682c09f1a094ae616d90bf26214ac62d4840c90171d94405523f87460baa869c6b709f142ee2bf90989c6f027c05f4e33879a040404d873c9c2f167402d826686e30dc41754e05813e37e26ffc59b083201741fc4df98bc210e26fac41920e537c62ce92909bc7166c20c85c69b4f369c84c4ddd9d9a1d026dcc67f257136de04f85e121a610e26d7c03b006a39026d5c297033e0df26acc10305ea0b6c6ac8ee08aab15547704da79d9a1e5a5e7c3b703b22f3a6cec64109de44f26c7c58500863b826acc17f0f2906be0d78d3f856a348a68fd1cd0e9a1fa2670c223247d337e2c2804321312f3e37483aa835f06bc6e9493d8dca0eb62c6865a835f348c6b892f9035e34fc97c8da701f200fc17a8ce1014608fc1db83ad07720a8c6c7835d127a2dc45f18bcf057e0c5c12f92e30f2a1cf451680a11a3d3376187834c835f36c40d782a31b2906be17a85850086028c1db83ad07720d747708b7117c62f3c3ca879d057e0c5c2f38777035e337415c8a2d1ab208b42f1829501422ffa0d7c35d076e0ee45e780a316e20c6418b830f057e097c5f183c7047e0eb407c873d014206bc66f8d1f145906be1db8be3035e2a8c08e80cf162906be0ab8357024a25940d78d8491131fcc4444c6998d231ac2848b389b0b1cb43468d7b91121fcc1e14d678e5a0f0a695c561269d347e1168bfe9a3b10842ed4d15a182099a683c56b0ac6176a675c25d00ea0a2a671c017003e025a051cce326b633ac01a80a31a0e15fc6c2932b1a3a36ac99f8da699c74d6c67580350146341c2bf845f08c2113422e8d1d1b7234546d78db70bc2027c84c87950f3a) (ReplayFast.packedGroup 6 0x10647c7462d8e5e18b42a44087806a021a3bec77d02c545ae1ca916a87fb168c1fe53ed8346066c25c53eb8972136a76dc0351a52106402e8eda9dbb010c01d8edca0eb05541984d159a2a1e52748ce9120ce105c83a53e98e1a1c149eec3a70dd518063008798a68b42d407552e38b464b8a784cf0905f23ef275fcf4305f24042405c10f27b907a6111839910f1079e01d880b2689030601d880b0181070e831841720e5070675f843a82d307040f381c282cb05a40f48164a7cf061c0919160a7cb07bc0de50ef8a2a4a2c87781c28a8f1c942a353e394820cec51753e195aa0d1c64953df8092025a062c72b0189426e0d183848ea7199c3a98c308b8b167470b800980121712746ce8d213639f20c8c1910e894f761b982eaa7b708ac333933f8e564cfc2a453d991061a329ebc12106154f56390868ca7a7199c09d891ca7a31cac9e7c22b0a914f363ae87b2a187430c13350cd8f521d0c86653cb9cb63e5420b8f9ca79300cc72b53a384524e8a96ec11b25b94f1e1f484d2a78b04840b150578832106c82b516ba2d6437c41f53a38e6647dc41f40c5a7461522060c0c5000603029e1c037010643e687c884ea783220c43a462d909621dc31653bf9a1e020a9dbc06708194cae99583dca76b220434641938326044a040c0350101356631d8d588f6b0f2c3da50a584564292449c5ef11250b862b982e08e7f160439f53818cee4e02446c22d111935b62828d6c9073027441c53438e424d0a606c06d181930c61138c30a3b708b48ed45478722151a710c10f1c41360e1178d829a6700fc69941fd8b0207f2998c3b52661309e1168c26a28f08bc8a351938a1a464a2a2c52f0a894e5e2c29396a1fb054487e533582924cd26d7c0431b5d4b9633b92e4a5af0e4c96b52d18d724b42953c521254d473611191cca49308d492451c38a3e470a9cdc23721d947f629091fc8f8309043e0483f8e6620fa9ccc115057542ae29c90aaa72f010c1ee4cef8afa33ba9cac09d0bc60a4a9c8c1d902614e062ba8573216200b420284dca6df001c098527b8cfe49ea9b5c5a50b4e1c7266ec2f119b94d86333831ea697460440e847ea683066427e533780de102a95cc20b0406077292cc5ef0895480e2d6840ca3bb1c6c389853b02a61374894c06b043543f61358330a1f7036423d50a3a1463c6417a8efca1470c0479ec2f71ed922361dd90f50e9d020644680809c4308441078e198c8e0baa709c22902c5382e111822d045227a26fec121151537ce2898f409b97372c6e7c123023a2a926e5ca7d02422c5a6cdcacf15a2366c53e4da99cb6368673682f51cf1366e24f850d1e79364e1c4838b164136461c4838b1639363616683049b17187406c87f10fde1dc440f887723ba03c26c4c6230aed360e06b929522fd35f606c861d08fd35e630e93769adb21fc92085429ad708940df4d5d8e564ad26aac72b0456480c9624d499a9216cc6aa8d271c3e11742dc800d097e389a6aac4611a93352413b8d889a93381c1f385b9085a4ea26a0c6430ca934d641888809a670bfc7704bdf8982387a121c24317bd34b62c89361081534a601a90ba9a43107424d4d1ba67a218a68cc59b0b3a381a68bc6010ff5344e01a805b1a2322340424d0fa1821d52672c58d26952f665ec82f105f636925eccdbf05ea36824e8c2bb001a38ac6878d3113a235742bf8bd908da3504634c04326812f66672846d1a8127460068d0f1c5627446728bd90b2235024e8cc691c560aec698857f13a216446a0804321460f72634c5e10bc635249c88d3497b3104c6728d4117af013414849d193a20aec698800d1a1e38ac5eb84611a812f5e11e857f1a660f3402183dd0fee1e4c31987f9104a44a4341865885770aec23282bb001a343c13e82170e2a346413883311a224dac690853b0a724e4c3d18d1b1a2e0bbc1878bd9093e2f5a31bc2410af64cda15dc70f0e0e0aec9ca82bb001a18dc1588d291a5a1b341578d1a8c6f18dc006870f042e14dc10482110e2a14e4158829f055e34a41c18d1303c2346c634835d1a2e49f413e93809a970d0c6a2c1630ef60efa668ccd116d518de00682b11a1d0aee00682bb1a4d003600684510c6d20e60db80c28c6f00347158e310c6e35149c88d350af611546a0803d19ca20e41ee4d458c6e00346aa8d450b6612f46a549d18b66352a31bc637001a27442278d791ada11346b54d6da6d612f46b649d19c62003422789d09073178c04e803d1071343692c912893a311349c88d7d048236342268e2b0af614dc29e936b1b0634346f383cd13a221749b785c69a1b38ac6c185e30af60f1c01e8d0d1b1618cc2c993970cb5360e71585390a7a165c2ce859b0b264e5c32d85710896007487e82711b05362e01e83c70bc609042ae90b90ec6145c98a4d0d8482013c71585390a7a362c2c993970cb618cc2b8855d08961d8c0128d0c9b1b1a0c9cb86569b0300c44304d0da62a33c60d381308c6f3434718800d0c6e33c42278d4b1aaa113425e8d4099e318dc6c6800d1c560f4c29d853921f634dc6788d45889a3502678cd33007615fc1e38cf107ba339667284151a8933c62f1823d0fee1ffc2f387930f3e4c44169825693a3178c2f38793262218ec1ad93a71b5118de6c6803b1c5615fc31b880b262918de0068d8d0bc600ec715857f047a)) (q (ReplayFast.packedGroup 6 0x4a9e35f92a6a5430e9c95054d58b063b8a9d7c531275d49be29a926ea24753548915125a9aa4492a76d4ed27e154262439202aa0f16b42bb51f3a3e6095a8bcc22b22f1541681e94ff1f0d4fbe03392028b4b1694313458f87fe49ea1f2c58f07c936663978d9927dd4636397918d0c5d465e8cb94dea2f7089408e917aaa0716b42438626aa0346b48cbd19729ad4cce0529332a77f016c9df4f4f80b601747a754ff9b1e47cc9cb4fb58b0215f47da54fd8afe160c2c29066a9f74ecc56554f980b60202670c38b19c14df6397937ca9ef15ec2c09060a9eb160c2bd8faea9e73bf40ae8f7c891b123487354f19e5a057481054ad8c9a52b2a77c03f1c9148ce2c18ee0817f178c04e9233017d53b63979374a3371cc48cd91ae99c3061c670460986821822a75c2290692537aa74d3f10b864dd2a73c5c30c61539638985ad02a651caa71c23104522b72471c2310452238aa70c57f03cd537e39883c298d3161463451f7a3ee4372a6ec72f232937ce08e8df2a487087c92154db84621ccc2a490df234d53668cb91aca9af1cc431754d587a20f3c2164c6d98da0e341cc8b3298db31ac1c58b68966f31b41c68399166d31b65b6838b18d9529638994a4a53316346a05267871e436c9339298a9a7082c10980b721591f4e1d8866706760b3444c87d30fbe4d869b094d183de0db2a67d4cf2559440e881912aa99f222434754cd94b60e6c51754cb80be09a2a64c07f02c952c61cb94b0a98f0ea438687050a5653128d9c5172365531630b86eaa8730d1ca1c54c38406153aa60c38f07222d1a504c39507122822a4ec72d293952fe06c80d7176d52f6114821f141552ee600833b188552e62838b3e9e3b3c747f582f91ee552de1188548a96b144c8b554b3832e0e8c1c054b18722315aa57c121098d4d169a29180a943528456554ad822212e2a54d4a9295752ac52c834713e552ae1a18345140152a64b28a2f069227b29f1c345067e2dba5c6c3371719291e52393e314b1291e5238345067e28aa523ca4712c90ff602f83fca94f529c1cb8399140d529e50a8395147d52962439278a9471b341cf54a1868e2fcaa4fc729289152763908c90a93740a481b8415204152661c78c58a02b0e3c6294fb39e8e3ecc17c9014a92f0a5c05b5495808600fc7965493968231541c98c90a9230e34598548f8c860ba2a46d45717fa315c1c78b42a9171cac3968c8ca91314246444dfd824637f2a43c05d1109521602e805b1f95520e63a8cb306922b7aa40c231044a08ac53e547fa0be3a2c20b906e8387070c7474ebf9d7e3ebaa3ecaa1004d51ee1cd8c96a8f3413481e841b1cf151de2f8829ca8eb161ca1853e1a7c22ff2a39c5ad081151c6396822926a551be53e839b15b151b65a38509191551ae87e82e08ddf509c3774b3987120e541cb8b38a8d316747e54d45827a3512a33c349068a2a9a622c3451889519639687311965449689285ad08594f0e2c093c2a8c7088c1ca9443247a06e2a30c395072e2db2a2fc39507122ca2a2ec39507122cdaa2dcaff07322e0aa2cc39507122c0aa2bcb3516460e2c5f64b35872a0e2459a4b6b872a0e5c588471b872a0e5c5b547198e361c3438c870528ad02a605480a704354486009801501c9134e33283e92242134a8eec7050e2649e42a785ad23b9515e2d7826ea1df08948775455950e048c55754538836390a88ad1150ca95146124824b132e426c4bc544f8692058a8bdc51322f551360c481fea89714240c48890a7834f043475449827a1994a15c34728554f6633393d8a7cb144c9f25447872a4a629cfc725273d511640f87f0a7ef042498651dda7ee4772a21c223072a0efa8b5c34522d55106111839910f250fe44493d4a87b15ac2b8862682c7047411483990a2e21e43f687f10ef21e140b146098276199c304543b86862592a1cc725023614549f247878a2e1e1a3d8c187071e1ec29cfc22b024214449cf543784564d0aa1ac24704960cb2a19d1510d1d4f9610f91811092211c3bc878102c74f940b1485b8a66464c353883d10b550c62d285da9b1318946c4542f8f960c12a16c513023a150c8bcd17902c135161148d44a857048430452dd827608ac19c92dc9a8b046c1ca8d44a8530d5c38287132849054e26d84d702a61032a13c3d507a2135aa12c5d90d3d015e02b8082a8471ac40c784ea9f433e8420b8f98a84303640a146efa1621372349c6410cb11a3e34986ef0d1d47769db8409081a4b7c00f91dd039204c2a0fc19903b950761128a0aa837147c27f54198246131a9fcc4dd27f2135aa0bc121023a2bfa40dc0df0287050c40d54158d4e06243c3c6d30f0e06f2a01c88310de500a9d1c3492745206e1f4866d1035504e24e8db8a82304740b451cb8a46472a9b9d37301851826304868ca81f046c877540d8e561522a05c849105e131aa04c025003e03928bdd17b0a854d6e0aa8332a1df0e6c877524fa49e4d6a960c72b2581501e0a184d0a5831454945839b2581501608e81211645456e8ad9180a8071b44379868ca803046c0b152e3a19a4b8a9ffc72527fb14448c0481b903611fa9fdc49f09a14fe60a784b88eaf3cb479984151e851d063ab8740a7ef004c20653f589fe13e40ce9130a7e71dec70953f18e5e15229f7c72f0a8144860fb847e9d1b44847464f8f8836) (q (ReplayFast.packedGroup 6 0x179c988939504c64e3c8e04263847e0b4c168879304c61cf2ac1c3b710ca560a989d31305ea179c3ca8256a6bf348c01e8cff1b2a0854103935f034e0abc6e981b11a9a04b413f827d02f94d7e9af959f855e374a67fccff007a010c69182a91ae133fe1508dd3076e208c707858119fe0a8c691959d053e35c2acec09f0bc20bd412b91c10f2a1e7475687650876030c270839325e6356470d4cff8542374c1db88231c1e0f5c6a680f905ee33fc05c82a9035d33fe2c083c7014608fc691809f0362030c3b087650e7a1e7402d8ee119fe09fc6b8522f8a7648ba1b5c18706d5555695083810d7a196a079c0472aa903b607681eb01e554a639487ed0fde220c43b95290d2120b68c084cb105a211a934c0d924d235f23edc38b235e061c3ed559b8de60db29fac44527e956662af856b0cb51f3e1c887ceab2f19d434f55958c3e4dd639793752a55564e0b2924d845249329c1c28527050b6608182d8828718740a145d58b9e17542bb55918492091415e558fa04240bc2608f1eab1b15a42b085daab170d141cb8304ab1319d419755878cea47426eec09502f5099e6ee8266ab0b4c442f387952a15560e1d586c72af5560601c81b1018533e62c18cf92a1555fe003804726de04bc0e48eb2a0fb3d1483184c120f955f6114822d13f94b1e39592c69037188440d557b8bc6181aa01c241013a1cf2029c0530b29435602890d4a49f1c9c1a288790fda500c3f550c38e4a493a68acd150aa6154486182929a2b426468a87950aae179c14952258afe34a49128de29a2b345484c47cf86760b3433386a90f9e22049ea5361846e05e23e7c7cf0fb24d8286fd52b21be537aabcc07f02c149862869260aaef19cc26b5575907a20caab9c5a9081155863209116a4e3147c93841a183425582ab8c14b2adf08cc0bb556daaca1b426e6cdd91b9a130c69d4449aabe15dc22484fea8830cfca20556b8c7e19049a05569875610fc8f3556783461b0c1c05565912e1fcc1e048a38ce6228aab1c591052200642bb5561833a00b23a9c3410ea50efe91e83bea3cf068c8f3555f8d761afc2bb555d80a20a42aadc5350a6202942f4843caab31e7ca8555578bc646fa21bc5350a6210da21ac5350a62178421a43f58a6a14cc1fa4437813e10daaaac10b0059554e4009306aaa301741fb554f8bce028414a818b0e790b6631d82d8aa9b178421d40838062020aaa5c61d0a264dfa832c0df20c9552632786511b11551e1dc86750e39424603895469f4342441374f8f9db23b7c20a8ee69cb339647c78fa0aa8f16d42064e599cba395c20a8e58aa8b19ec26e55438c8e0b9aaa0c6490c8a1c72a9fc6770e3a192426f5267859a499a31ec63f0c7a1c72a9ec69d221554ee116952eaa73164c32d51e38d720e128c3c7250a221aa48f185409b93037c8c34dc79b92371c10d51f78e6647da963c7f1109a4b1aa9bc7810fd60eea337c6710cde15daa9ac3c303ee1fb43bc928eaa67187c3a751a9845a46a2a98c35523a146a68d480f0859f0b3c18f552f8cca3612947c227251d1dee3bd94deaa5b1adc359870b0ca24fe420190e8aa571cbc9634d7b8e560d146bd8d5c8d131ca496388491096220c43b86892a531be4318552786924372a92c67309b9548e2588500809b01342c4c5890521054e2af856302a64fe425c801f081951ce20494732a4316c438e551fa6d6176aa68d2e929a1547688981dc8b2b1654148551b8e72153a3e9c2750fa5545e1169500a783170c9e093a2aa2b08d4293854f0e724d3c32b54e98c3e4e8aa73c22d0781534663c838918c1508611687311b160f023dbc61f0c5e1edc16453a38e52539a832c621245a541c16444d38c3a1ca42e1863110ea21ec41a84d2a0bb46a40774e21829205d2409c03f1dc2204c0924dbda0ca12fc82e44d3903e134a6d1c641096529b62b585da94d71874a804a6781b24b9a525c61d284129163f687e90fa21f64a68831e8a8b1adc2a28a52919f1ca4a7447d384ee05d22a2c6b7146e1adc5338a0f075254545368a6b0e621ae452586b30e1a1c04350870b07120d141de87f10fd221342a295170196031c3e98e21274a077c11a823314d24e8c4fd47d3944229ac30f83b1119e29141668da30fa5233e5108a6b0c3e23344678dbd215e54622a2c5450a5208c453455178d6e29ac398951514da0d1435c8a4b07120ef43f687cb0fd2299c50783a91442187c1d886b30d421c2c85081e3022a4e946c68a452a3236f22a2c5450a5229a2533c6b72a2a29b453587310d72292c350870b071646bc0c387e90fb20db41658a37068a0b34522951713f6351453381551d7a546613a8332aa2f0d448ef4dbd9b7a3af442a866514cd545635b8a6b0e622334467870b2a2e545432890e9146e0cdc1a18a4513f609b499a55178baa173c87455158d6e1ae45258a3707120ef43f687cb0d6e1ae4525838922360d5c1a989fb148a04846c655138e5a47de11891f68a8b140c2a25511a45248b4a83c81f0f794cb66a48e2aa3a71cc48e983bc849f08f402d932d049d4dfe397937ea9270f44a834c6d98da524aa87c72f0e4a325259fc5130a0a2cfaa86cccb19ae143c5b24c0d821a30327dac5851f695276395949ca97b089ca5e548b8e52522a8f5c62123d5542e2c193aaa3971adc8e550758cfe41d2972c14f25c9) (ReplayFast.packedGroup 6 0x142406788fc8a5313b405c89a5118e246428185291b062682276d5b9136613b44d085252b6a56e430b89b28a5356e44d995b71332246446380d70a0614a447e8221031203bc3b587810376048c4a344ed934a231c48c95bb0a06360cadc89b309da147c4cc44ed918e269411789190c3e140c8c68e1b22fe56e49bb857b1b6e2114879874f0b3a441c2f1883b136622b41e2852b217223f435584ecab772694adc89b32b5656d44cc85fb0a0a56ea70dc8c7045e269439789190c3e035cadc89b3115a0f14281918d22fe4ddc9a58845109615ec2cd90f3102e20ec8599107239203c404e85e9006242e4303852b0a3e219447e89991a9a386aae0c0d72b7f08bc07755bdaa720af294ac22f252a4602addc9190c3e4a3446355b98d8e56ce2b985650cb5490609a95b2a32714541128725232649048c055b78a3656aaadac3cf07a611c2946c22f23191e2e09d83b30f164a32ad9c3d107aa1362ad8c3d307aa25ec8f389b8ab5f56bc4f0872f13c956be394872b13b956b639492b4ab570f4c1ea90d2ab531874a6e4819a392206427655a78d421402ad2c1230f0d568e0a584d8a33308dca8d4995a3322652a13c673284d5686105820303bd41fe83f84c11e8d49ce0cc9272a3df48ec8f79228ab3f4e3444f810f0265567632484b29a6b19941a492c51a6a1a32ac1c3552495555e11992aa97e30e6410a4b39842a2ce45f8541f8466507aa98c3a322e953f619894c58b6219fc99054979d6607728adc19f292d3b5e112850922b53a9676b8ea5007a3e4276bc03b00863b5a2f6c5b10ce64c822f5c5eb0bda1c72a51c621269550e61cd9438a89b1634845540d8c2a183c2bb50c38a22430aa02d4051512048c558538f8cea4d7e39a869ea6bb0444755527d8a3e04ca55fcabf24fa0cf419c8bfca6b73e547d384c11df94cee0a78e22a647190425c53198e261c1434f4fb5a9fa3ed47cd857b1f314c4e32786510aed4be656c8391158949f6558833715a9316e1cd8c5a957f2f7455f8343187d470677e8fad021644ea7b7cf0105ee3dba257c3d10806053c26d84af0aed46562be859d2655434644f8ebc9c5b052c711c67309b5386e355926088af062422b4e0f81b246646e9c81d2a5536c611285092301367609d8bd09b2b08bca064d718cfe4d6a686c41b1a1a33ba6acd35d2621353602e83cd10021cf42559306894701742cd83cd006215ec120809d0bc6214c3c7858b0e92128c9834d3f8b6a09d475e826e9a47120499b4cff89024242597c48108192c9e2c8865a8b2b036411183af0a6a537c9bd87f1289a16523d6c6752a6116563f788770fe2207c3b88731045a4afc30e80d90af611f407785e10176181c868954c89df0e2c8d7446d867a465a234c6070f5a443a22bc2250a12440492084ea83ab15842b8865a836b02544f641af835e374c69f81d51ae206d401d84691b2a027499181d51ae2115ca858e2c88d306bc1508dd288af06bc67f41b5835e374c6ce81af1ba634fc0ea8d710b060edc0d78dd3034e0eac0da86c704c7181caac886c83ab06bcacf41b5876e178c2f08d951046383a0d7c1af1bd6081c107838703aa353422b8263036206d4691846b1c45115e0ef846b03b5098e2348457070e1c441db8709040e2bfc58b82630a9e1bac59085fb04621ccca46861f232911a60ea8d4d05ee4be46d8445783aa35341c381af1bd60edc103820f08ae11ac69181db0362085222bc1d51a9a0e1c1db8207041e388c0ef81b5042b2c9c59c94c1165d07560d78deb03aa35c40288387042a1c4438482070b2a098c22b812d012a05f41ab94c50cad115e103820f019e0782131c1af08ba37aa0eac3b7077249f46d881af1bd60754711846908d611547168d231c1e160c01d959c83ab06bc6f58591076e0ee493e8db105ea0e1c3888709040e083c281854f04c6196c0ea86410d9a386c27e8e2d08da115c69181e11c1e06dc2718b1e84c70e1c388870929890756281865b185e190428284fd185106be0ea8e2d0566075471682b71ae2098c6d880430b0a07547168dd3035e4c4c8e082f51dc21e540bf85e7013a0d7414a8d59221e156470d8e0f05b6190427780f5097106be0d78d7104c636c46e981d51c5a163402185851a460ab46ca835d1ab2386c845c6410cb506be6b882631b62374c17a80430b0a075471683d70d8e1b949898d23035e0ab47708d950f360d743f18d59073e386c0d3810b21154c4e7118d7104c636c417a80430b0a1c441078ee1097a130c3ce8e1b1a9a1d94979883909fe4cec6ca51c1854a36526cec2b71c5933fe15b8dd284c74c6470d83b7274e098a0eac3b703aa36c498c93a71c36098e2608d4c83ab098c67f81d50bce1e542c0804323823b820eac26303aa33fe1588d7083ab098c05c8cff1b2a16041eb824d008606bc8e08ee10f361f8c6ce81a703aa075c6e98e2306ba528a6ceccff1b2a160402191c11dc21e64129826301720f5c12681af2af61b1c9898dd306ba1b346ac910f1c46386c6ce8e0ea6270edc1d551c184c602e41eb824d035e33fc6ca80430b020edc17a8dd303aa0eac36382d1aaae4262131ccff1b2a178c2c083c70146348c01e809d26be35c416881a7262a1d843b285e70f3a4c449ca82631dc10b4667f8d951a464d7c6b893131ba6027401e85e30b020f1c05183b72b06))))) (q (q (q (ReplayFast.packedGroup 6 0x41541e9905907aa416c7ca87c7292a0fba250c3cf07a241540e185a30b361e9a1f7c5730aca0f141e783d50cb224f4a13907d12a60fbc25083da8f8f0f3c3e38f2d2b660c04374903c8f8f070c01583cf003604bc4988173207a0bec81047a7a0c209ec7e4456d847a00ec04f921887b708f42c185e125863b820bfc4ed079e23841ed8f9507aa0f3c82d83d120aa006c20980230386025c25f8f2d02e6429c2b6900105e205fc2bf906104f63f24490830f0f4e1f1c16c417f87aa0f3c82d84130046006c0e18097097e3cb42b6900102e605fc853456d838605cc2b2929d0f4609dcac3417f87aa0f3c82d83d120aa008c2b682f104a21e54860817f12420b647e4830d04dd248602f85a304d20c3418787a320010f6e00d84ed0826008c0e1809711c20f3c1e883d5227612f426183d907b641ac79d8921213210543ca907b218209ec7e6805f0b4609a4186830f0f464032479d069082a0a2483c48e189da0f3c1e8905f20de10544699082917f2fc459c45539e823cb425e8f3a89db15cc2b2865b09da0f3c1e986e70dd214a615a847089db154c1e784ed207a4e5c3fd825307a641141e7903d0ae6159432d86c703fa185c82744ed8aa62384276852905f60bd41808973272e1fec12995b30056006c1e986c702623cdc37281fd1e8914a62b9802b0aca0f3c00d83d5129a22fc294861712ae04c4a4a907d0cb2160ca138ee112a61e7424f87fd272e416a45fc8f307a60f544b78393127e479c24c852c89db23840e1807512f6253447988bf12de0e6427648bf879e0f4c294861712ae11c405c8499092622fc4af895112c6088428480d90e5e4d124bdc8e10aa60bec17a830118d225ce0e183cf003640848008f2d02e633a2490c1c307aa40bc0b98f3a91c3154c0e1802b079e006c1e9892111c241649cb87ff0f3e363c17d8301205a4ef479b4921838600ac1e7801b07aa416c9cb87ff0f3e363c17d8301205e4ef479d48e18aa615cc2b288e10a56196a470c3cf07a649cc47084e31372033c23884990c2e274c28889d891c30f3c634905e8aa724847b0897312f63e1c1ea8fa707a63e8c1e78f950056006c4c48ea7013e154cac080c319e23bf22a9c7610ece3ab43ff83dd0aa634144708fac931324841518f6092f70f3c7ca803d05463a9a4b9c92105423d82492c473093524861ea83d31f460f3c2b9802b12421ecc887835b05d63db41ae8f87227626247d6492187a63e8c2f480a507aa3e9c1e78f9500561ff4862843b09c63eb447083dd007a4d6c9868ea6923344ec7d648e18b02118c7d848d38512070a464c2771f9122b601a858319e5070e2b9802b079e0f444568e8d050e09e40e1830d119240a47e5830f05d24012464c1c3061a0f3c1e888ad1d1a09e414385730056232420b90211f920c3c174900091930f3c1e888ad1d1a070c1868279050e15cc0158e751cbe0c3c1748e6c838723241e883cf115a3a3413c83d307aa234c0e188e1082e416482d8fc908c6231c82f87a909c6431498f82a51fc523861e888ad079e234c0e1857307aa39f474484bd127a51fa469c8c9079e0f444568e8d05024f2c13c828700560f4c1ea858311a639f47448e871cea397c492805f118e23848608e430f2a34cc25e8e4f261a51fa469c583079e00d420b8fc91b4e231a464c3cf07a222b47468281279609e41e983d51d0241a482a906b006e5214469907311c23b7c23283d1079e41541ea88c920d5238611e83c5013e542ca6a954d0f2a129c39e48d387a20f5483583cf20aa118c464c4bd20dd22b646983cf07a20f544a68921115a39f47ca89191b7226d41e783d120aa13b446488e120c248944a3c3452a7523861e7828704f223848104919879e25342b9802b12e60ba480082f9059a3cb44a3897a915b234c490894d0ae600ac1e783d307aa31a47d18fa7115a25cc1748f6d059a56c44bd84e31f5a24647c38989a6b624c6015801b272124664a390a2915b234c49083d118d23e744988925129a2464276834311c20d1413c88ad1f5d24664908f7d07aa3e9c2608918928f15cc01585650036196c95081309263234c4a68573005615941e983d51d123a1c498897305d236a473682cd2b62138c9d88e8a9263396c4a38e7511a625344988e6d05f22462498c8d307a20f546dc89b51d1215cc01582eb06b624c24a3c3d51d12234c4a6857300560f441788e6d05d20bac6dc835b136a24c624f95b0924b00dc0218e5a924325341e7827d04e20abc15882b3137a13b446489210e62035c4708ecb2042249401891a891c30d0c19b834511c225cc3d689be924b0f4c81c902d203217841cb873e92330cd41e883d51b720d4c1a889b5137e13b4a3888e091fb43e404248d3893213b41e883cf085a234c4ee8733296e21443f990dd0bb227941a2896291a70f441e7842d11a61764ad748d387a20f3c21685b911fa234c48c84ed0bb22784498861f0c6221f43f994df068a257a48cc22d09d923f639788fd296e13b247ec72f07a20f3c21685b9109621dc318861d0c3e124c49248c78b46532a456c57d10c114a628f95aa89db56e44d98919076a231c06b89a509da02e429495ab133214c445689a1128e23f41108189092a12640778bff132226243b49241102e26524a3c0cf09d922b6adc89b30a5256ac4cc84ed0172269448c88c71b06) (ReplayFast.packedGroup 6 0x93c10e83b5048a092415e80b90d5e140c91b8333065a4cd409a833511c61d343f48881234e264c6ae89a88d5f1abc3bf88f9228e22e23bfc52f0496091c6b8821d076a08940df874d0f0204d43f5832b234e0d444c9813d11b91abe3bf87e91ad61aba4b7c61f2a011abe8d388f886df0ccc281923685ab345c16a899d120a087446889db220e43d427742d59a2e0874122824905aa231447c89a301ae088439791070f7a43cc3b8887101de25bc97742d5843a0914124823105aa22e448380d70c3e441c3de90f30ee221c4077896f29ad0b56127821d0496091c124838b030e3edc7e991a70fd243cc3ec836f0dea1ac435786ad058e035c06e80db114e233416a8fd7061e185c28f88c1246e0cb268bc24b0492093c7cb821d11ea26044bc82251186035c4c1861f220e1ef4678884d0ee2469c8bf81b701dd0b5612482451eb2092c7e982471f6e08ec14382851fbe39842ce857f006a1e3c42987491d9a0b549484d159a2e145468a4d179206141c4824d158a1e273a679c61f19e31fbc43b87f10ee20874122824929ae25bc6134ce18736569266ec6a10d4e1aa4a2845a18e4e539c8e688b886db0db42d0836e999f092c12383530789238e471899d04562372535c03d262925be2fd80b90579168614785a09267052ca9243199e060bcc7b8431786ce0c5c18c891c925b03648d44927918a230c1c588b89247248c4e7850d1209248e289850512052456116873112dd2446398822d1b164732487c22d29bd242e28e8701259523ae1168a6a91b30e34a7348bbaaea21fa455c24b04920e947cb421d843a093a132c8970fe64732127c5750ace196a10ec915126608745f888eb0446093c1d286e90dc62444485854f125a13bc3f887851261093e5f88933117623ac48a89230e62539c3f887710f0a092c1248f971222061c11186c71156091c30b9591017233840dc8503023a48dc46c9335121e4b9c07680d301aa0004493803304960914123824901a603541328fb71fa63d6417c80f9049d099612582450476178c14982650f6621943a4957b05aa160c7b34bf1875224a630b80cf2b210996125823b048e09242f390c10e7a0a4c7db8fd305aa0992493c245048e09247e38f8d1a2a3f82491c915049609241c38f971246244210ec933122a092c124820123c62444493892d043a248e1c4890a843b242c10e8915124623ac11988d911760d0c86f49238496092410091e31222245445d91470a1213bc49487f10d6e470ca0d881f233e248a493c24b049208048f18911122a24cc3988247046e08d446c88eb071613bc3f687cb023a242c1a18d8d121e35c46a28926967312641484995ab360c7a36cc1a313291b5e36c86ed0dad27961f48817106211fc37c93c693c318744b949dd8aae345a4ecccb1169a143c65349d3a98a47424dfc4c3098240c24dec59d0afe171a4dcc72726da0ef24dac2a1070926ce01b873e934b143428b8513199d26861c98c0093330894111822114a9265612582490d860e124c8c223044223124c4c00504260384071817d01e605e24bdce0b077525ce398937892df362ca6f496380fe46a24afc2290ef6384a4abc4192039254e73984151ced254620b841b20551e9e33687a6929b43c4964493f8a4a466249ec491093524c628987b091c3187c470492181b23782479c7392849238612e82c891a70ebc0c48d1e919319d4198483f806e23f2414c6a50d46214a408c61d27451f1e3338341286d1d063a080848f8708a4a6f47a7893e501a3a3c8450a811b3e3f88771108515ce1188d7a8adb0e5c1a2883e8acb08bc87845558ed203aa276c39322c512b60c6915689531b3c423417f8c7605fa250c23303b611be1058178887b0d5c6ee43f18e4e46a21f7c7310c610fae3d6817d04f61a7a1edc1891dad0f5699394e687a71a9c39386d287a3084438e43cf897e130c82d43c58cea0cb20e1c30f05b21f0c76688c6800b070c13f800485b70a7c7f1417f82060d7416d90bf221d008e0cb837c8037410420a904c800b13b420981c30046006c04b85730aca00141ab8658800b13b400283cf07a2234ca4d4005800a070c00d84ed0826008c04b4005800a0f4427688d307b6010c2c283c502fe070c13b90990f361f5c0ab83350ae615941e883d50ca61a0cac383d3082a41ac7e584c119ba3ccc3d1900487a741ec7e884c119ba3d0c3d19010878b070c1e883d311e505fe1e286c7000a13b40e183d102fe0fac0fe886d0f3e0fb414483da87db0bec6c743eb83860f4483984150512421a0bfc6e502fd0f6e7ce84151f5d0f16002817f09da070c1e886e920821054144904c869714cc29884ac80570ecc1d7834a800b05fc0e183c5079e0f441e983d520aa416482d8f950f8e0014253802b1db20f6c2b6805f11910f6e2b983cf0b0624f4831402b87aa0f3c82d8005094a05fc7ca87c7047a0f4c82c83c508de418c2c185e109424ce2002c3ef02fe0f3c7ca802b0aaa0f3c2768f950e8e418c1f7817f0f8e0f141e8905507a641641ea905b000a178401583ed013e0fc2002c5e10b06003c00284a91dc20f6c3ca83eb1d5a10f23a3c46302fd155601d83f1a61a3b621f6c23d07e20fb41f480110e7a20a43ca855487e308f421e87a7102a20441f8879f0e8e15562aa84ac8f4f004440a843c87df13b40bf83cf07a2)) (q (ReplayFast.packedGroup 6 0x23544838221043a1884040838711ca0d0c4bd888d0fe21dc440f9331108647ac09e813b00fe1722477c8ef12d602041c383ab12861b6439391cd12aa3c563f586a70a1e4782785c9e302ed174e2c3865a80df01bc89445cd8ba617342bb4f058e460d14368920726e13bce0d186c325b612dc1c0499583e207dc4ca45af8466450c0ed45ab84ba16bc2d5932c81c7038c0164ee183ee059a76bc0cb018e277a743c6e90c824fb48994e81845e43da73bc4d724f619dc1744e7396e62fcc5fa8bd110362fda2aac0d9027a01fc4f285549ccf04841a1813d27e60eea730c22700fe229645293a29cbf0ea40f145cb80a24bfa2e4d0cd118d15462e585510b9134d62d695209177127c69a47a791761e9a723c345287e4bb2002c0052625386e002940c81e7001407945d5800a17526f0c0052ac5112600284489b4f0014aaf41a1800a068261ac00518693626002952c8cdf00143374d7b800a47b26b5c0052a911eae00287aa9a8b0014a694d3f800a463a69dc0051b1134ce00292049a3f00149284d17800a43fa0f2c00503c933ce00290e883f700140fd4cf1800a42ba4f1c0052159277e00290b0805b00140164577800a15da4e6c39903d2481c36b49958fda1fa43e887d91329272e09983aa9353144436943d1841e0f424c9c22d0785236639388d89263089449843ef8c3e0fba4bfc0711a7d25f611890de859f04fc16747bb8e5a1eea3c5c2370f151dfe2ba877e85c315d417049778e6652da49dc6b7283524a6118957c924f0674a9149038e66543a47ac3b327a5238e10f942c9153143ca0a488186764f623ddc3491a891ed610f91b28f1752948ee477f8cf251aa3a2c21f281d1bfe1a393d689df09043da44598e564aea170c67905c10dbe1c494c086cf088ca23431b868e4f6a040c0811252093a160d0f30e9d07ae1a491f6837f187c4b94081810222e40df821d120e187c47c822d058106fe1258249049e3e5c04088f511de0e2447c40818102092c124824f1f2e230c46a88c509de1fa410e8731124e187c0df8187114e091445e8123051e07ac78a8ef3050a0bc478e428f8052006409841eb8fb208741da824b048a091c1248f0b1a763c547828ef31e4e391c1b3857f00b60db442a41bf837e087404088d50c3e16e48cd88c4837f02041258249049e3e5c4934081843a06fc0f5822101ae093c12582491f2e0ed412380811ae20a3c4c189cd030e14cc18d874d0fd20dba18dc24b048e35c418d89cc86df539c1dd872d066a0f144f1431b826a04f4195835111c90b0667891ac810306fc0f5824f049609247cb8029003202042fd82c1130625dc0988961059a048c78a42c1a3f20872040c1bf0102093c16a82c106362752160c2c1037d0a3e110828e86370c6c11082c112ee499c4b0431b849e092c1248f970582260a16ac73724350b0611081eb051f46b4679821c837f07ac110821d01ae093c0408737049609247cb86af13460a3c05c82b90a4a1bac91b86a10d6e265c29881bf12e20b044d4893f11ba250c286878a8583265c298821d0c3e0ed42ba80290e52199c936891d132604d49f541bf8496091c6b881bf199e0cb44c9888713520cd4ad6428f849e0914124836e83d7092c124824f1f2e0a3c0f58978851f0e2c1604081851e23e4040824b0492093c7cb897905830e3c4a1428f8102092c124824f1f2e0a3c47a838911dd0a3e1258249049e3e5c040838b03d70e5449d408183d61dfc04089710e66093c10e82450492185c15e80b923b62302040c77f11c60b541258249049e3e5c04088f5051e25e410e82c1057e1ccc1258249049e3e5c1228617057a02e48ec88c2858308748d382c10fe207c406b80dd01b61e143a2428f849609241278f97043a187c4c14081843a092c12380811f720b34147861f12c10a3e125824701023ee416682d506ce0d9410e828f0efe238c29783b508b20b2444087bd0f7607fc18d86fe88b3093c30b8247043a0b5406f82451e96093c3638249057a3f1c2c1860710ca21b4756879f2666363c7e184591f810b068d390f50591020616a821d051e1dfc471852f049e1b1c1da824b048a08ec16082bf04c2240c7b3897d0e66469c3f48081030e0da430b88a910aa3ff43358583217102068d387f10496087412f88e30a5e093c1da81ff02760c447f58617049609147b38ffd0b06092415e80b90e660a1473391d9010125f612582450492093c7cb88f90d5e23144d18617057a02e428991a29207087415f82c10a5e0ed41b28881062d238e118822511f12206399872f13451dfe3bf821d133a23444ed80d725cd1dfe1278245049202e41b7c617057907ae0f5899d120a092c1238d71139614cc1118249049e3e5c4c08187043a091430b82bd0172234406b81bf0fe2539c1dd872d066a0f144ef41bf849e08741da824b048e1e140ff81bf026a0dba0f5c24b0492093c7cb824503d606043578617057a02e48d387f10ee21dfc47a88b9031e48ec48191c312011dfe0c0824b0492093c7cb81870312230c4bf923b238625f2357c979030e23e20f5c21d0d5e035c462821d0d5e035c45c821d05aa1abc8d387f10f0a0afc06d80dd01ae07ac3a2c247048a3d2c1258fb9049e1b1c11d82490c2e0af47e380b90bc6160c0dc88a70c0e03e401f82530e891abe1278617199e14bc12582471ae2) (ReplayFast.packedGroup 6 0x1c1c17c88a68c17201c165827d0c15201e38386351c4e375c4038d392a7a2742453c2af1ac1223600991bc900f18d49c98e268e2b27bc19b89f28e0f1c1c140932d0e0e0aec17982fd04ba0cd438782af1b491c3e31a8e270e2a085c198870f0422190ca9c82e70dd24eea3eec047012a33a2383c3350e2a085c3ee83310e0e09e499647dd900e354417f8d748e0f0cd431a8e27111a1f74374870705fe0bc44e88d370b0e4e12383c335111a1f7431a8e270dd234c41798d5f0c861c1c38a86570ba61a7a446c3350e2a085c12e8331100d20660238130900f0cd431a8e270f464e4c5ec8d5f05de35923eec7dd100e34e417d8d3c900f0bfc1808dbe8fbb358469882fd1ac91ece19c8c3c8db3340c20b8dee8dab011c09546c9936a0eaa29ec53b0a7a55ca357ca15141e141c50844ef89de2d4a31ad18b097e4eb431a859121aa354231ad3ad231612fc00684611a4d184602c874084ab00fc12a460b9b6a0be46ba45e980b601747034555844e15522d0c52725b1167e28b86d28adf033c0f14567868e533a277d4911675139e336940689cb182c308866e829f39dc0a784d88867161c34e8d4080bf433c8f3402180be0084040838712861254a6d895a88634b0ca85428f8ec24c52127cd29006a1e543ce879721821d7411dc8251be20c3436a405f8ace15d432c8081056e00842b38019199e017c11d824f0dd20a4415a83a9115611c421f8923051e26744828981139e23444ba822d24cd0a3e0408387051e1cbc8ac86af11f2048c8ae428f81020e1ca6d89a28477124c010421d81ae3a0202fc495004302041c385a1004215bc6e994db0b42017c2b7898d004208bc10e861f183235f414794dd043a13bc21884330796035c11d84e522fe3a046c18d79108a00c402e857b0b3620ec30390b910ca1aacaa78d4d09d5139610e84ef045e142427284e70b3e48ec859884b27e1167e1e5822f043a035c397852f0c3e02041c383b52b2a4fc4490857b108a00c402e90f30fb221546ac836d059113be219822f01ae1cbc30f910723de1ef4879884d0ee221c46d880f125de18c4018857b26cd0a3e2b785a100be263460c8021043a1cbc30f84ef0f7a21ec88392ef0c6215ec147456f918a017c46b88cb004208742d0861f01020e1c8ac91a7046254043f887e90fde207c8798877245a48a41f7857b17e222e4284828fa63e3ab475a405f804202041c3805f254a231202fc5a10042087430f822f051e53744c6821d01ae017c28a8e810c3e4a2c42290f30592016c3ec822f0e5e21340d385ff0a5e02041c383b526960f2466e885911aa061c1b6405f843a187c06b872f131a15bc8db821d01ae187c117856f0f7a0b2488385fd0bfe1cbc297805f10421dcc07880ef00b622bc2cf405f843a035c30f856f0f7a0b2488385fd0bfe1cbc29783b5047630646be83cb014a017c2f484190b3e48ec6c187690a0e1b2442a920d0cd619a42e445e9845e1cbc490459f8fba02041c3821d076a08ec0188d59262a1aa43b088592a9e0db22b7c5fd045e21343b8881f259a03c407780311832027c40344ef909a54aa147c021010202fe1c394da8043093c0108081051e02fc1d48900851f02041d48904817f02fc2d0802101020e1c5f888f92842126447f40bf8042168404088b91196234405f83a911ad02fe4628723043a187c2b38019117a02fc3f887ef103e21dc91694d7085e17ec29380cf167211c205fc081070e092c12383bd255a0cd419b88b522a62302010c21d0b42187c27780211196230c05f88d70e460a3a18ec665068e4f52147c187043a037c29a8081070e092c1238991118a0f043f887e9266243cc97581350592197c18e8333118102fe0c388a7034e087430f8081070e092c122823b0d8e264446288bd051e466c39891f90782048c2bd87f10fd21e1440f90f3037248b48f592290bd2166c05f90b900760b4c7774021843a035c2d0861f01020e1c1258021048a091c2b7859f0d8e18d48cd87312a2e4b9ca7385b90af602f43f887e90ee243cc4219107059201d402d85e32af61674145886510d621b443385e721821d743cf8825224e09a4a85830d0daa104ca108419081a253c1668f6a8dab171c98480848c6b020415a82b70b3e088427781a7133a1abc4c685a10932149410e80d70c3e0ed42ba856700321964148893f199e11c446e8971085e04ec937459f89de069c1d5808089df069c2d08081070e13bc2cf88ab11de22344d7873129ce1fc43c283668b3f02041d288d689df13bc36381a711dd13be2d087230db20d6c10e861f01020e1c1da89910c6a232c46688c50a6a037c0c486a70a1e1b541e088190bfe1fc43f487e7103e43cc42a915723d648a42cf84ee8c6b1b640d38081070e18d468a850f132e2714a108499136d18d639186d906b602041c387b3132e33740c495a489df18d427747b3843a035c391861f01020e1c11d951725ce539c2fe80bb017a1fc43f487850ee2207c87981191086441c164805b224e1ecc3a483c91afa22c246ac9790db222ac4cb89af242a23ba446c6d91156275a2d0c5a1111a241c4d189db17e2279c0408387254922362d089db01020e1c8b389a28b43545444689e7120e02041c383ab13461b6439385a11e2a2752446c737139254544838081074a260c4b089a3030e22342929140911b))) (q (q (ReplayFast.packedGroup 6 0xcdc1a18ab885c70204171838298bb043c10d4b33966631745fd838f18a931766c9839517d52cce5a08d93166521e66588c7318ba538c35488789e97428c7928f8705f23fda43cc727270e21e279ac38f186d316ea4c896485c70a641718380934326845f1436f86de316a4efc9df09b53cce1c58c609e5302c414e4f1596322fcc1cc8c0e89531c9425491809de319cc9af4d199a320dc275ac397249d044e32081129d6719bc36d83709d230dd41734e858e5650cc8a74e778e1a1baa733c72d077916ae05185aa9ccb08a47334e53841602dc6784e518706066c491837e8eb71d6caa285769c9701047494e438cf616da258c4b1026538c61db821a9c57020400249d98096182a47fc9d911fe144c5a94b638a0a2d8a004c59d001237c2713c55f22ed387e4f1802d000e05e270cd09108124cdc9674e079ae2424493d407380e630d2701c227142137be5a5832e9bcf2d2c8ef4dd796960cca6e3c4d506e112be9c084af25c91a46394869090372dfc5ee8c171036307a6e1d41714ea048c5474dbf8c7a1962387c5870dbe1c3a603c3850d7a301a668cb45162e0cec5954b5f99a214542838b5e9b771af436085d49b6b4d7475e4db18d7a0e126bac70b1ae9369628a94b89aeb17e45a546c38d86426a6b2c63d252535868b78d5fa1a23aaa6a8c00d081d352601280e49a7b18f432c855f0d0134e633394409a6f15fc4094d358e160dd41974a159f0628547914d31881e3a32693ce8f20c6106c8434d1f8e6a18d20a7d0cf029d1ece5fd87b315a53466917867b0aed25864b08c8e9a2f199c19d933e9a2b28bc4f6833d1455343e11590c29a07142c6424cf79a1e0212674cc7300fe2b4a645c5050a22322a66ec22b13e5333e8eb8385180f1b042bb49a393463a3a602d11f1c852fc67a48f310836394a5efc8af08192f665ec8f2f1ca2105c79a4bd997b2106c20a8e4a97b3392420c8f28969719f433c85769673068427f45f38be60dc2536d179279d285617c8ff0941f1a5c34d8370914f08cc45349ef9f5e3e5420a8f9c93cf396c7d7841b1f29276e090816493af3e5477e84c31f59275661c833b18ed26764ce8e7893a302b407249c98466076a4e2d04b09863c924dbc41b1cc926d674890571cfe105474249af9dce514c76c49a382ba3d124cec15d1e49265e106820503bd209e119882685c70b8c2bb49918c7a15da4c6c57d2655260e35e8380930330d410d4979821200b24bac591211525c64b889ed024627a24b8c11d0242281a4b5cda712411d2e4f1874a92c30cec61e495b867e2592059c0b3043525560d084fc929f190c2ea92988b4f232419885a70bb5250e4ef84d8838317840e0437386e60ddc15e49238a7a0ba2490c5f3089511a62f18468920f369c27f49059d3a3dfc0d98ef092030be417f8fee91ff14542838b4a833f067c47cc19b005923be73c841720810ee61dc8149043523961aa86750bb24d7a46ec0e109350fae1ab8739046e19d40a483ea91af4d24a5648d582420d0c399839527c9234639b851b0a9d13ce26a84f109e60dc40069508919b1cdc292854e9197145c895406d80da01a410d44bb89c212ea462d075096d230e012812e838b182c0e2821a91831374a9291aa917b02c410d48b986ae05ea45ac6730d3d22c621184dc8ca753cc72d406f94da194a006c00d00dd22be0068d3491570034aa148a7801a525a2f5c00d0bd51e8600695568eeb0034abf475b801a54fa38ec00d1c311c3e006951e8153003405446d9801a550231ec00d0c791a1e00694728c8f00347d04635801a551a305c00d26dd17a60068eb28b6700349b5453d801a191a29dc00d255514e60068d1e8a6f00349154433801a4222215c00d1a2d0efe00687a08133003404c41fb801a07ea003c00d000d0dc6006871c8437003410d436784460e2c1df91648577088c1ca953706cd085e11992b902f108467b6830f1ea500360068413275100ae3218370801b085c0158211085616cc70f84c10c6a389c00684651a4d08462d982110a7614e470f8c05093e301a104c5a30f2500ae1048d03005635d401a82110c6a389c10b858508ca118c1ee8d2723e638c210bc635042e389a10cc797104a4da2104cd030c6a389c1048e2b0836085e22e8dee8413182c29e40338ba215da015c02b050238aa015c27d0b720aec21986351c4e0864104821704fa16e49cc8175057610cc34386d90c6a389c2d9802b08ba379a015cd490b720aec0ae85e9006602143aa90c11be20c3c3ad877504ba084431a8e270a6e14e407d81250056069c2bd852d0dca1c3c6dd46878826014c6f7402b81f60f340ae8d490bd200cc11f8d19042218d429b80850eaa1d6c3af90c10e7a1dd43eb88631be2385c06d81250056171c188833f030a1a1c4488ad28db316e415d84330c6a389c22e8cf68a7b104c29e86d8900f15ac32c46d98db2380a383cbf707d22fd2305c63508ba389a108c2111bde1c1c31a8e270dd2182c2c8865b0c8636d2108c211086716cc5ef42118e0e18d471386e92726084430589d1086634da383c8070c1618d47138707114e00344e88db527ee349a453c3011bad1c1e3838d74900f0a1c108470784fa084210cc45d1b85084638382110432085c1048dc68c171c1c30582f705ea201c6b082810575201e14382bb1ae9182e6eb88070c16) (ReplayFast.packedGroup 6 0x31d465a8399169d2b26a308f709343125c887436fa5f20e241cb8ac8842b268410a88bf06dd268645f89a104292cc630f885890f35274392872f19b5038e07080e28d3b17aca818370841f0e245984207a3ee30ac8f08b7c82ff54140bf94ff20b107ee2c68285056e020415285fb066a481c34e869b0d2e083c30b9599075a0754231911106a60d5c43c84950a9e081c0fd487983aa21e40d7863d2a063a3243cd08b23e621e4687851129f5083e903869b056e0acc15c84130c2e51342318357237a083c1038deb03c231a40968efaa40f185c32b4e43880e390a8f1c71709b5249e49382e483a307440e4821a9b8f3d7c75548c3802a230a278d13d09e2371c8f14bdb8c964aa2236cbfb17b62df4557846d18550dee10d837b21b1481635b959ca3e731e45da8cb5188e11b457151e38db244d2799cf3318f131ae7c494ff207d30a6282851118510e468f18391072e0e2463551ef8416388a8ebc23323ad47b65518ab5071a2a928f1d0ad17f519269a494ad06fe0df432493eca3c3187c8cb51dd833213ea681cd031921476e5b4850b16b924f6228893ca3b31974174814502ed3d7e7af94aca3af078c89693a49ebf4d2444f417f9f4e3d847d1817f1ed91d463a888c69a334c54061809f1ebd1c5e38587130e2e3462718ce3105d1235e46b9316a37b185c30a8493206146de4b28aa906922fd28d9cb7317560d1c5484bd397a616ba280cda70a0123f601b805b11f946c6a5d8c96a29f32bc1a28c7280e701cc0f0495392c225945fd833f17b514de29b90f712a544de11b8e20989b003410d80ad005925864b08337068a31325a5cb4b23a12f4e06580c713c644da4eac5132765255e4ea8956917b02b445e495792ca2f4c19f8bf292a714dc8a7471d82121c7238ac7151a2925464ab895112a501ce84e8072a35739d48d590209b27536c6c94e8f803e039462e4c398ce23a3a55cd2fb15722b2c19c8c38a1e301fc11790f1279d39c6393956c8beb0de42fa4ae19ce2519c5708964a357105c81451a3a94e53345054f15a01a3c52738d4a118ed255e81289571ce1394e1098e5295ef2bdc4eed1a313ba2b4a8d1c3470686323a57bc96517f60d2455749dd868a2bda4c6c3dd13ba26327f4c22113f93f8e2878ccc936f3fa44db8fe2a1ef0a642bb48ef91de40f280bc013081d180630090989faf40846348f7c9ee7405c6348f72966f2cdc7eb46c5a1ee0efa2fac5f50d89459684891648eb7052c68c875b0e265584a49519f80a2182a69ec6df1a7a0dc28c7c5a90921462e00a8130a30f092487a5149840a45228bcc5a91aa145de2d98576861f0c3c8005165a0ea102499b85b106613a3e339840e9beb421c6fa8e8ea2c7396c20c8f9ca29f48742bb512996960cb288fc5f10bea0efa579c6c315e5443e8b7842ca1ff35f406c9216a1eb1a6434a90f4a1f3143c53450f78c7e1b742e950f5885618f42e950e98c3e537286fc10f0705436662e82eaa1ab0ba4867933aa1a34b6c8679566a19b537c1e1948b19a9430e5b189a516812d8e4d2851116c542b65f5838d185d3f5e7eb8c590726325a806d0ad18f20e6c59d40f981f203ec80650bf9e5a3e5417c9000a01f403c7a082f91f59184e34d863d0c2527164e2903ca1630eac84d852ca15f12fc82d50ad872e0e545a9509b8d860a84ab3439198aa0e44648508ba5d253446074cab8a0a144465550899f623d1417c9012a0fb52fc8d4507b9f4e18ec7b646138d8a283a306c60d0c254166800905b20b205fc7f142559e5a3f2412a90609f173c6c7c54fd7966e2d120e9c20b1fad072e0e981cb043506860d08500999f19ccabb935f12e9066e0cd8cce9aeb1c4c6ba507985d650f438e4c5d821a3172003c007025d41ce39c87370cad41ae39c9596a0af15fc9139098a08b523c3218e31821e043471882e6a083001429650318cb617cea1e863c8bdf17bc2f94d1ba646388a490c92124b218d20b2c11b02c926f668d89bca0570d24a1d501d8bea17c4507475ba3621d6a805cb3d245a2c127f5c0431fd53ff637a92089d67081424846138c263aca7fdcee503623d021bbc52303c50bb61bb935705d93fc6289851116a5392e01e8e4a9fd700ec01f8e949fc3208cab385f698a70e646294eb38e6a3aca7efd08320be10548374f27a0be53fc7d64f1b9e4e0c0417a8f1a9e4f3fec17c8f269f0b3da477a82f71f093f567ea82f91e253e967d2900b05f23ce23e0c7c121b24c7a7ebc20303b52d7e29f8b5e9fa7145ca0c48bb8e5a22ea7e6c39b0b3d26a639289a89f9708ac9e24989840a2622469c22311a511b6114846c9f8f08a4a9749db868e276a7e1c5832af53a463258e909f831cac8a743e5884e0f92493c6bb124d3ee6049808d1f6f008401645ab84ba16aa7d0c53324d90f5611083d484cf08fc13348d38a62234a6a6c1972aa9156e2ad8d4c88db187c23642418482553a6a5c2291a953e361c891869ed708cca8e4d3f849634fa12ac59d04a90b8e0cd82e28227190c0894d7b9af63dac1cb8399164133c6197943519e137be6f7824706553dc6a3d8b4498e331c459d921518f13dae5fd839b168135ee5b48c91072a30ba326c64d27da227a622d4351af52b861a18ae093ab275419b8c449eb32fd49168b728f671ecc6c9cd93155e0cdc55e4d93867a0d0c5ed4ab9a5f6)) (q (ReplayFast.packedGroup 6 0x52a417d910f12ca48ac9f88243a342441a092d0ab261201cc30b906329ee0ea481e934f15ee069c09282432276141417d8bf9155a07ac4b24125a0b640f457b86c704863e5417d82511d9e25943ce879b0e561ddc3f1882d074200fc07d83490249090e81e830d0d8e096c121934d11860b8432c4243a0b63cb417e86590486190c800424385b21f143f0839f06ba0b6a039c617019e0ea483880510752033c295909d262e428438492370b220a44a6393090102113498d841d1e5201cc09780f504e60cbc9af8aa10cb240e481b9029205a39d43198fef1d9615ec2f083c90b36017404f8031048509ce13985b7066610ac1ac4073a1420204119817d04e601ca98bc64324824ada794c3a925424c5c1d482bd0e1248dc984935f203a3ca2992c9fd15a62a6494d8af4a6130a041d493090c2e14ac06790a11cbe48dc2ec828704f20cc43d192a1262f491c794531385020af266ac0ef2b7e3e820c9c127032529c666a8c8f14e24a6c5e253099a0e1cd430b83a90b0e02042e78cf3260314ac37552fd8c9e175297dcbfb17c636445fc8d6d17ed45de37086dd0c7a45da345c72d0d153ca60f182bd1e520a7411988c28c03160c30052f98d724f724c8c8070b262642976c2b105154ba6a8c8358a51345946dc521b80764c949d5519da62a2fbcabd4e31a642486a1e8c3d11c61464686792db2511455e0c491909f97205c60c4e61a3b6243a69ec28d04ba0b0a274c84b03ee46721b4c13b06723f2a0c8cd3d0cad059e06b861f1cc102861a487290cca187c06b8227076a04f429994eb25361fb43f887e90ef220d40ff885502ce4b1405084e902020da403b807b032127968b2927a90af089c03f872d069254d48d4483d81b222844f2876890671994353849f258a20cc41a883d10ae07cc8ab52c7a58e549a808d01105ea4132196d435065a190c2bb52e78bc60a52972c03d2739392e7f58e4aa14f53641f74e77a14e40d2382c7051ced4b36980921aa57b42d407644218b5210845974d1181124432492c0351a21235e4928e04918b231446b50718a56078a2d1c5a328d241c27fdc40709b93f468f5950724513b3e7e88aaf04522fea2d6c5ad257a3fea2d6cf251d9e06cc82540c58df20312246c5ad09193f46115823115491a063988d4a8beb14f42fa83708b47166c2d18fd08c8b167413444d589aa16c43228680a53334cc0bc42638b06098a92cd35f0cb545462e986dd077d313e457840e87170e2c107cc4f072a083a683cd0724891a468a88690a4af027caa6522f848e01c401650238b225572790d023137e3c828a1cc7529b632b2051c25d014638848a18646900f157c4035015969a536c59d4f8b8c864aea627d01516751c26384925697bb0cdc1a28c4e92b7256c5ee4f6f84f2169a78dcf1b1ede3e2a4e5d2db1395486e8e3828aa4332ff49d98c2aa3bf2df48328c14a3b7170ca9451bba76631e280fc21b18ba02c280dc20b07560e14124829713c53376a448b44925324a466e4fa192523e841138a549fd3087c7f44fc7a1ae0c94ab34fa1925233745694da59b4a51b20a7d27b029d33761178cdc9247486c491412b838e04aa705ce0b14f93e2660383aa9e0b12fc80f4cbb8a5e14cc29a8cba8c1b0adc3064e438b5609ba635cc2918d536ae19c8c4285c70094171829c9b234a645fd48f986fa36ac47c4cd9a45e2592669c46308a213ea614cf891ff20bc480d460d8c1a07ee22f81fa849f15fc127460d88be18325b6c26f24b1246616e8d908c1b481c01085d925fa4c6430682b3054a104c1d6944d0c861144231817f123231a490c42ed825a22748ef8718833730a4617850b184502c605882ec805300a40cd44b186923f1a064c0c9237506760ce84b08c4b189472148798a7e21e245ac739116925e6125897886db1bcc1b6431787620c5a257c563095d1c3e371870e929f092c4a741c580960712037c58700dd2d9e1cb8f0496c70ecc7d04b6196c6476a483c9070ac644d2559ccd316ce2db42838b608527027498a8ab3052530d661a81e099a7336428a850919a54b2611095a8a1bf0ba486f82e697b7042432e8bdb05c94b0e0668054a5770ba4173810f225d49069d2865d02921e82887d24112c9081e1038b73221e2fea955c091011600b238bc7030e2d4a661178a2ea52708bca0e5273865a0cac38194c2a4db0ba417182e6a4cf013c3055259884a0a2a6e3cdc71d7949461368330a49f09b41455241a3660d24547522f962e0d2453b522b97fa0d245584ac9959225928e9c6f523a542560ca80b69b2342540164be797ce36445fb47a797c62fe45e887a717ed241e9b18199120d489e288882c9287042c4a1401b803640f2219c1cf038e10ca81fd04320a2105481f521b876e0b9290ccf9520020bd481e52178b5a4c820edc77503b539ae20a8e6aa3c347840f1405f80be0b9a904cc69060d3f8e03580e49a931bd48c64cd99fc63362346c72b0d191b6644e860b1a9204c2278c6d909e147ce11a852725013ca60f0912d1e514786097810703c146f601b80411c89443e8748bfca0b3015469f4f71818e032c0164be58be619621c5cbe517e60e2c58c4f33a38e3aac9944907a26a4d8c2b589069baf34ac6eb83589bd7083410281da98a7122421643d186460c941bd83d1043513be2778f3318a60d6c1c984ee9a1f) (q (ReplayFast.packedGroup 6 0x3cba0cec025248e19640ce844a9d1f06bc83c80251d1d285650a890505a3160c1685327835e22f414e5201844e480295dd2bb1f2d3ade00a8eb6a61f09dc3d64007835e4d340728006a603126c2a785270259031646785c301894bd60d788bd1c3d26060d7823313014bc60d7817b011e387a962d403051d4a4e00b82dd19e140c60d79030a51f0d4c4f243778d8e0dda931d45b16e5497e0d787030e161c4c1c1871c8c2706bc3098656a3af431c8eb92b6a4b7105ca434c4385f60bbc17e8eee82eb02240ba4be1956a0e6453b4b2d965a310c5e8839917c1310e1cd839518852cb65958b13072e2cb23bdc2270ef64a3a926d03d18d23e1a598c3b5166107362ce81cca45f0224047819e9b6b36d49175221813e17849324e13a49a384a705d221297a382a524c6670d1913b61c78a48805b0224047802c83cf161401e90990f3a1e6412987650f2a179c0f384ed14d522362be925a849f167402d824e8f07223421044ed844221a49ca931114d655ec28b872309da1e0c87052438c862c9a234c58108d1461e05d80770021455e23884930bed3c3e2f08f0e84130f24104512f83de211c3c09242a23b060489750f5a23a4d9408295888593187c16450cd82360e541854ffb86160c2419a92629fd315dc67985eb0dd5148e29194ac9f4309fc0bd44af8ae212ba0e2c1af03891dfe040877e8383160c0e04f5b8be216925e7c5811eb51c46286915686f71c441bd46c5979e1b1204cc1af01311dde288925e83271c4c3bb4145828a064a088c335022119ee33d8ffa9c970f5c7254e519f4224a629f892893a308947f4410f80d22742058c10f0161375e118929286cb35046eb41db83b6078218bc365062d36fe86e90cc9a07161c87a4c4d8492313229bc0810a6d0ede1db8e508aeb16446df44af8aea12ba61ac0811869322e6458d0286f7192c1bd47518b0e461a362c6c522150fe63a883f8a5573a746348ec8a4cf13acaba92c4947b21148798851076a1e24164813514793bce28e83a31de5290e19b8a42a4bf08ac90751fb89d247ea915c081046630d285bc051216d00ce2eb8032a443087c110822313e547b625c902ea367425c2bb826d05d1463e17d94fea277136c26c85b10819443e887872b0e5a31ca887ccaf0e6631da87dd2f12b7d43e682d8e04a17b026c97245f9a2364c642fc41c1813e542c0e085e12436143c131505ba67a2052442c05d006a249484c8885244a086411387950e524d4caa949278a5a115402fd0cf00be479c4934f5f80ba4cbc9834f2986de47b2767c20d040a07725afcb5f2a19394e28a90f89c6750c48c785da9bd310b424d415182a20caa3fcc343140508ee3fb87ff0ff243043af823a9b8f48dc382842a8d5b0aa432b41cd839a37c216bc6ad05ae497a6bac96517c20cfc6004d31876e0804106819724cd31761368b4a97df013c9d38593256e431c036929c97b7053c25b4aad8af621824c6c2330042272495992ab2225248e144817a80db08cc036835702f21f961198021074654c48a680cb13c501b61ab8129024e065c1db823300da1af43f285e9014e0e8c84e47e59246427c1d187e4924708cc1db8197024e04a414b86bd804214e43d5406d832e076403686bd0f460e0235ec3b70e1a446c35e91508fcb065c5ed837c80db04a40938197076e08cc01087ad213e0ee403680e313a209ec3f1d11b25511f86071849a8a7b447c8c384870b4904ae083812a87a314f41e847c580764c3ca854327807626f2059c24718ba0c9c059802c8eff067c89747778e060c94491470981720a3415e44b3840a084c0bc43a19ca635d4198439f92fe471a1cec83703fe38cc26842198afe34a420c821886ef0d6c97a42e18afe106402e892485b7027485e876304a64c4406183932af50b6644f8d708553044430b807307520aa4067852b03c630b473b42a9a612009c1d480811de20aa49848ef1004e0ea4295923721421a4c26d42a98196031c923865903ca19044ef4273813e07f45f7922084a3230c8a6411182222a8439a86170752094435a930084a3044455093090752194404081e526bd049688791b3068a0d0c54e4111a6124e3c06781111d560944039930904e604bc95b928504da09dc9a6812484a301cc984801301960964128804704e714ac72f4251851609b4092d1231a622b82088c125269e2bdc30b807326120ea436381a70222005401780cb04b20af47da828d125252a41288047051609cc44f94ad096e0d6c8e590e324f610bc38f83e723fe33fc2a48413108a31a41ee90f3102e3e1c7d88faf0ffe43ec4c687e5236e441c1ce8345177509ce9508ebd053a15c489a425184b2032c03983a900aa0ddc0e98277295a0caa088c3a925fe0aa413982511e96227c0888f5f096e0a5c83a922f24f509ce039930904e64552128c96500e64bfc154812504a20b62154c25b05520b6c25984b5004a1dfa16dc5232ad61962154c3a91b8e3af4154837729590b664eb82738a4652b475e8da284a315f40398251292a1e7491587fd0b860f72092d34f15ee14bc30b807326120ea436381a720c2418c6f4903d29ee09cc09292ff1e5a0bf476789650e561a1432086590b263e5491582510c524fc43cd88450fc643cc42a839f221e52a41b1910684e701cc1d4903d0c2e4d3c57b80cb04b20af47ca828d1252) (ReplayFast.packedGroup 6 0x4e9c1d384830c8644d4979858f02aa452c165824b022a1bdc29a81f503da1bc42978c15088a298c2d2800518f6331c1cb8ce129ce0fe43f681290f962b9c1a183048b4b14bc29a8c150df607b46628c7b068a36122c7c7a30c864e9c241858f2269120e29885330a5e4b6c3268481092e2f6a102c20504ae0f5c22793a70c861e8c12583a70026011c59786751932196c35c87351a3e17bc24194930b4a11444da4c998b1a161c71c841b1a152cbe2098643253a4914403858d165e26d21d3d3a70c86431c8eb92b7074e01b432b4205889e4e9c3d185310a6614bc10292db0c9a12542408bdb9b723322326c5350a6214cc7558cb8840b095c2278d25274e0d6c3218109049600f4979864d087e111c5ed82050a7232640d3909d1ab200ac1d38ce70ba6106c6cf4c99821244840984bdb8f46190c89a81550c9a104c10d8c99025a05c48b28bda993319343d18643226a055410d8413046a126a5a4d317218d26ee2408db8901b190467242579a4a095c6f6844d08be104c0298d73101338447858e2e8cf70abc14544498bda1a7a12bc2571bd9101e28e8199046a07721a0c67b0891095e1a085350a6214cc297859104ae2024281844d101a2d246538c9b194226ecab58199089234ec0ee84071d652d2628192b9083a2d242498cba96931644460480d84ae4ae429a85310a6608d40ee8199101a107424b92cb25c232e2406c5350a62125464c480988ba3892401c43710064c7212bcd2508be113422e880907f206cc0d88e351c2a376421b88150f3e0abc6bb812304ad0fe629a852f07f212642498b569013202422e844d08be14d46a98d5b1a8e10dc406858b20ba350c20e83f900a6145c69785831b6d202698d8d0087f314d42978b49092a2d321a0cd25068237b41fac41d20450d0629a85310a5e0d046ef9023089a117424c8493197e32ec8da927b274e31946248dad059a30521a0cd0906820fe4404879f07ea37946fd43f987fa41747f343f59a120a0481d43419a1214d46fb859b07ea2024400875f0f3e21748478dfb0af640cc67a80311a5235a4138827d26a2171c6bf8dc106820fe2847cd091bee0fd46f2d08f08a23792847c805101e10da819cdf707ea20243cf857b04fe40ca684d023089a10942138d09100a203c21b8e109a130fd482e8d08a10f1b1c32b434b8c76040c1a5505d8a6a14ccaa8503baa1635a21fec5350a660ff2819d3ab1ad13f9e6bf827b19e93de620a83f49edf00f4791c58107b90fde29a853300ba105c1fb4f0b8a6a3814aac88149d73205c41d847f0dea13aa279d11724f208dc39c84f3233137d603f920123ea05824cbc9971345366e17f88129a5b09f415e48b191621024343819722113466159828a980b243ca228d7c942b08cc010914d1e152636116905c832b27240ca898c8c2707543094981ab1e4d6c17889011e310386010812902d62602030c2330042084c03080e12531268e010808f01122602482c3570cad22c6006840a90db052c45890ec89db282c2768a2e8c0307dc90045a38baa446a271c3a50d72423c37544298b320c82131c263050e168a131c5a30932164413185250e6e153c1018f6e84c7149439b854f046e4d3c70587370a4a168c230849920464b4430b85910042153c24a844d0402080c214893b25ee341c02982910026005c958932311821a542dc86c725fa173c2ee90791b8e10ac1c3861909c62afc13186012336429c53a46019b96366a131c9a30ca6098c60244e39c763c8c27189050c02098c75c919b180a285455244e39c7621b42c1865309c62a12436c60710d621b43b2879f2132346474e45a39ef216442d186170042149439b869f089a48dc33782a10bf1168e9688f79093216441488017002a004c029930317ae408c30b85250e6e153c24a844d0402080c49d93231c4634b434b86830d8e0d4c7bd83711c8651dc2d18e3b1fce421c7d88df520ad3f9e71d94f51fce21b4433879f104a426472d8f9d1bc63eba7f3c6072af617847f34f7f8b0646fc84c4f7b8d6a1b7c4b345b78816102400f938d259d06be91b85b7035d3c8e81d9033097e3c8a7bcc4950b221cdc5f244e39ef23dec2718f7ea65f28c45f98c0b14ce300a8cfc277233d4cb624a86d8a33f4cd404b4fe982363c920d7c1af1fd114f60d7853c8d7b06bc35e40b3835e02ca6e3c1af1b8d10ce0d78432917b06bc45e4991835e26420c8c1af032145de0d79176989f06bc62743d1835e0f425f2c1af17c945e60d7919e93b306bc4ec45f5835e17d28a8c1af22a1407e0d7901e83b706bc0ed44f1835e13c20e8c1af03a11b660d786d88d3b06bc34e471d835e1c72626c1af189915d60d785748eb706bc3ad4d03835e340a86cc1af21b1447e0d791788ea306bc3a85079835e447a0e5c1af039540760d7901c9f5306bc83c45ef835e17ba2f9c1af0be5387e0d78e1e8e1f06bc3874d51835e35426b2c1af1ac92f7e0d78bde941f06bc5074827835e209a279c1af09e500360d7800c915f06bc45748ab835e22aa453c1af114d17ae0d785ea8eeb06bc3ba40a9835e02a231ec1af0c791a1e0d786868c8f06bc323460b835e182a2f4c1af0bd116ce0d785b28a7306bc29c442b835e10aa1dfc1af077d0dc60d78370843706bc10d4b618aa6563c0ae8fa888b714b422d81a0934b26945b0532b85fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2e0e986e925710d064bc8cf084f74ae4119817703ba08344d1423b80b6167411d406380c64a1a132cff11962145c5a64257a276102a0e2c16d02e20712102ce7d1d16130c7274023a116008c78a41f58b0e18f42bb41ed84ae07b410281ed03ea0ae471741f583ea09942d4858703da09ec14482810a7a34046b98d97006e178c7bf84bd09861b3470e8d4f1baa042c864427b83ea0ab413241f583ea3802132c2571c5215f413d8d7300863b8c0f684531c22556c21a8264855b161c2d48d1c84f70ac40f641f583da095c0fa8e29082a3de415888011ae61fdc9cb42659c5e0ab46cb425784ae37b20fac2571bda07b4229826503ea20144078e2f086a38420fac5b907ee0ff40fa4265857207b212bc46103d908162328e2483eb34046c3827b1c5107b60f6844f03e907e619e896283db07b40fac20504ae38942618d4e83db07e428c8d2504ae00f41a081f90dee14d429881f503da1bc413286e9092a33046708c1284cb08146a78d25036237520fcc20504ae349429a85310a5e07e41328b5d074e329c1ec83ed0696118c9c5852d0d8e0fe40d88d471b6e356a1fcc5351bb636dc6e8434b87da14bc298826503f22d7412b820507ae0d2c23882b71b990fb613285310a5e07e45ae8d25089e0fb40d98e2487db0994298852f04ae0e9c653844f040a0f5c0fc8b5d0696373429a8cbf088212044e78d431aa610544d28d5725fa1c3a1d3c5310a5e1014132c2051a9e0e9c1f682650a3e14cc297811d0246195c60e8e2d155d0e9e1f68265089e349412b803d074e200c2608e0c87db0994320851f08c6113ca9c8d73101234921a5c2051a4a06c40db8d5284cb07e41028d250a6a14bc132843f08a22d5c661849b14c631ec209834b07da356c0d98e3487db14d42978cc703f22d5c1028d2504ae00f41eb86f71e461cfc3ff85e30f3e1f6c63292db074a19245db8dcd053e4a6c0d881b707da3bfa1a5c5350a5e07e45ab86f70de247341cc87eb10de167a132c1f904ae0f5c37b86f10a5e11c48da85fb0c2e31b41a583f919ae323413286d087f31bf48ea86fd0dee1bc42978c91220a1b421a5c6fd0a5e28445b29517168107e610281f908c60d2a0fcc1a703f2113c6928257007a0d021d3c2051a4a095c01e88031a8d07e60fc80210926081412b83d70a621bc429792b908e21214240843f07f211046538ccb14d21374a92927b0e2e333462585870b861d4c74689a315dd0d2e15b81e28683200c70841f98a5e14d42988cbf040a0d042278c7b283e2b9c0f1838703f21bc41a58d4b18290d2e29785350a6232fc102941f15ce048460a43418a6214bc29a8cbf0332095c1eb91cb0a4213e427d420586960e9c102811504ae0f5c37b81f503da1bc429784e30c8244d427a84f700420d042a584710a0610dc1c3858f0da6225444b87850fe606f41e08b408b1f07d4378852f16d229cc1ea8c90886f0d2c271820504ae0f5c1d38641226a13dc010834109ea54e429784372ace431c2e980471af6358ca3c8c68886f0d2c271820504ae0f5c2a5847109ee190489a83a700420d0427a852f086e31b46928257007a200c6e8454b89c613d4a2643418c8214840cc84710b1a2034850834089ef13d427183a7040a095c1eb85350a5e331c27b84f9a89a11c227bc52f074e14d41a586f703ea07b4378852116ae338460a44f58696081412b83d70a3e185c23844f3904e04a407144e3840a0d2c12b83d709c6434c27c84710c7e0eb2271c34b040a479c6928257007a10dc40182051c2110de1a5851f0a060e9c08a86f703ea07b4378852f086e06f43c087850fd622543698cd7235e324221bc34b0a42147c1d3852f18d9101629a8493197d0d2e1d3852f0a6214cc66492f3040a349475587a31c2238746d984370bca0d2a1d3c5350a6214cc2028237092a0e9c9798cb91c5a233432b43a78932101411b83a70c8244d424188d10cad135e45e82bc874f08142028495022a14648f3951521a613e41d3870b222d120e33984f2880b126424a84050a9a152c9804405a0e610121d3c6f70a6a07d40f686f10a662d5465e83a718c50816102844f20e6120c8a0812c8907113c10290732595111e83984030cae4664202d2cb0259100e9a79145025908162c784830a5e135c29a8205189214c465f844f08a2111422389c707f21bec37b81f503da1bc4202840309ea34cc60a8b5719c2331c271800518ca31ec5998953059a29146df44f58a6a135c2978cc309060fe42018205189214c465f8445138e045457384f5000a30546638c7b03f20e5c34044838a5e135c29a8205189214c465f844f088a111c4e383f9022a095c1eb858f0906190408584f70b4a2b9c27a86730b9a1bbc023842c8b4b49e438b8587085a05bc29c458f89ae126a27ac52f0a6a33140f686f10c1108161fc927b091a14d429784d70a6232fc1fc82051d5613d475e8c150df607b40fc86f1141e3314a15835115cd135e1fc85310a5e120426b843f25e636e462544d789ae10fc97944d78902113c1fc8115090714c40f686f10a5e135cabb84d92b461c2c10584fd199a182457743f98a6214cc2978cbb087e33221d3c3930f0d081622787a3274e08142988533074e004c1fc848325b619344dd8c9e89071e8c32185350a5e44d497984f5087e326c8398bdf24f50fe624c82050f46) (ReplayFast.packedGroup 6 0x40e42bd803719de1fec158829f055e3b2c7ed82db20310506061844b1fad03d61388f7c8187030c0418ec68187117c810841b1fad020e2dc807504ba0a2c0618083056640e2061c25d0b7201d40618d192071030e12e85b900ea030c9768eca8107178404140c3806240b409f80f502821fdc79180c2828340b409f859d01860f1c63486371efa0a7c7ed40f5806237142ac81412042465431480f482831134816413f8836030e226902081070f2c2bd859d00b608fc6e280c30aba1e3c4298763101e094c3fe8ecd0c0633bc3228629204211847658031013e020c702931d0e9238dcaa680d908fe08840c4813f07fa2082061c57b028218a4301886b10ce1ff44128cef2772408420c80c3205105066e280f52042030c230902901063b2a061c63300b608fc230841d1d9600c422e80c3206903d62ce841b1a1a08244d940838af608fc20c8dc50062027c0a086fb01be188404180f510ba21946f182090c0d03d6319805d07922004756873d0ab64c1caa680f5205e133425d42098cc21a8c39083ed2769020e04f80310af608fc2cd805d08320f24104855d24ca214c91190b90eaa1d844078ecd0e4203fc041931d2a9a191411381830d4e10da0a0c09f0df611d423b8031047e166c02e83c90af6171470b92e304ce18ac3d487a521823b340a0875d0eca4314129885d10a603fc041931d2a9a181c6f186690956089c0c186a7275e499a225c45d089a118422540c3813e0f2c8118f1f0366030c3b08ead0e7a10ec68280f509c247b2402cf21137e3c12401c44d08591f6e02191bc8083010401f93c88f1b08bc6198c0b16fe2ac49ff80d7216a48023c4ca2f17fa2dccaca8bfa8e5b1cb43938cda8f0f133461642578912095a3bec83707ed16ce2d988af08591d4e04a910c8e9b0ecc1d783b1186d1c5e06b80f1231248b237ec58324351bee75d8dfe8def00842af856918b91bc61ec8e268dcf1a542f781f48b5f00f401b80431c79167e2cf85af14fd1b3e36783c08dc30d1c63f46d1827a4fea35ecbf50d5f2b3419c8c3a8d031b74370837082a309ac0a8464d827a089c03f883c8c5b087c1a394008c1336ec88d45e5866a47da2e9c5ff0bfa488a237c20108dd173625b9075219d16be08e8123154d169672791391d11167e08e81211631163e30682bc8a5f013c2c995390a5e04c22bcc5810f3a1e643b2825314d6145cabd413389fa04ccacc8da68a97113424845398f6618b455f4535a57a36520e2d5770c824fe2053c0a7038a230a291c03529dd1426065805489731abc7298a6f0a1229ca1e7d4ad1d0d0a460568015003a009445e877f2719092e01282dd0539067632c867506a6067492c40ad8dce12e415a8643074a0b9c374824b0dce11c424980ac8497190c37486e30dce1b7c12583cf0ca2148c31a8d3b074a0bac0568017052214a21e7c3cf0a4514c61ac947c879f190c3748531253a12dc2c985910b0e15e429a83d906520c9437186df074a4e9c17580f5003e313c15a853902ae009c2a58561079e154a2b0d05f18d23eb22a5c9ef1f1e3f7c3ab81b31b3514e6671828a8a6b1b9c25c82b50a62190c40586e9096e04cc1d282eb004a224c23845319d560e9444f4523874a4bda056c6e90dc6190c175959f015912e63718643074a0b9c36f8591097218d432c44b98c860e94175801705ce16443718069049634ec74782910cb22394131823888973df481a90391d96070481643a7951629f41a28a76833b176492240ad804a112c4908561033901a61d48069274e14ac2b74069a472065c03480ad06a21e8c29a40ad815a01a414d853106b20c9416e85910b0e15842af864322620e9c8558359064a0a149a78e510972320c5698c8d191e527c5fd44b9a69e48e415182971ca21ae4a63852b08e20dc48ab91830e3e3a342a48c75173e29344c389850edd0e9e855829b050a0cd48fb83a7085a1ae491c82a322ae1b84a818370874f42ac9a7852b074e3a34207934d0add0e9e6538caf15ba22ec65040ad815a0a6c034835905ba190c25c91cb085e0e9c19290d70e3e1ae4291849d269e0cd491c828d05960a8c72f811523fa126c2098e510a7247dc2a48849108a1f2c41788171eb2482426445399ca24c94538854b2a2214e463d454b97862edc5d38a230c3a036423e94451b7d14e66df8e131b0a1fa40fb86f9237102b6034829b1d560d62034c197247214c42c985870552190c12582330a6a04249208129015a25e429c8069051514d615189c88a6742d4a95453185364a72297c6590537185c1d4829a8697004c00e801f0d7a4d3214dc735053614ac97c429b8a5e033c14d834b055237ac4d185ae8537033c297873521c60204327865105360a040278073055209c429887050dd648ac0d786b5003a460c23845318a5e0a6c1548233053e013c13f80cf01021eac8a4844f21290a6e067852f0102194415482bd0466049c09485310cde48dc14d81c90d7914c6297930926bd14be13e8357019e0af480e829d118641c227cd13f2b42265a0f6c1ed166113de0f68a3c89eb07b4419439d83da0e7218bc1ed062d138e0f6891c89bb07b43be443783da23d221ac1ed25d510560f68bfe881707b43c641ff83da07fa202c1ed0e990ff60f6878887f307b444c43f783da21621f6c1ed10a90f6637186df06e10e9e29193e9113d)) (q (ReplayFast.packedGroup 6 0x14f47da828b0f721ef412e882f03fe1edc04d86cd25ca132a2aec3871e52129c57c8397155d156606b822d0e62539c85387e90b72152e87988e105151326116873109922a3c54c8a9f072e126424a94e71526362c54a44c9868616845be4101818604a427281010b4227f2080c4e50686168451c40c389ca030c2d08a54818709640258051008e04a427284850222069c19a81150a96104c30684990bb23ed47288ba715a632444cd899f05160ed406b872304ba12ac1648cd501e21ee43de815b00ee20bc0ff809b25ca030c08084c88a9713942a585a1174d152e09484e50a961684569454b81ae09640258051008e04a4272848502220cd400b854b09561c8c2d08c908a97089c06b833501e248046748ab90e7208d42938495250231bc7d483c52b1209748509065056e4692255c61f0ed21dc4879887b09560b22242c111066a121456a8ba917fa32542a585a11919152e52b80d71f1a1ddc62b884510960e8c87990b30a7a480463a448582220cd4242834318662dfc51d80d70b4230ac9528777070e2114879878d0a7b17642c78d3d051512164ff8afd15621214393839729ce1fc442685a127fa2bd2297d3e120562ac41a28afa89cb04a425dc1110cad12ae12e828b0b7218c2253c2350a4e44b2242c22d044e2b5223ad1530cf24e92235c46b08e911de23b93e3171a259223bcb8516e60cec5d54475987e2ff419d8c9288d72f744ad4439829245ca1f2ca8b06862d121bbd31506ee55ea1d6c63d075906863858d350e3a0cba001c415000601842499022812f05b40b8821a80c316bc6d78e5700623a82001c49508d6000c2498ce280070a1420a846b0216041c00f8021012e11cc001802f0bd20184245848526363a941c2911b086e3ed40d084710a5a410436385dd08723ab443286071dba3ec21c2c0210841025e1f28285082a00bc010846b020e042c08480970c1a338c2f4848b0912118c24a8cd3028a11d44d282a505120e143648215207e31aa23ac73509ca0dc20a2c4212235025e00f81450c1a025a235c415005e11aa031c16b00c511ae01080e3025e04c40b589a288cf04b414d81d48897025c2f480e1020e04c221bc55f0ad619c492c44218b9e340a20ac4211c9610549818e3a8843392c20a84271c7504fe010813f0935107e4218b76882b3fac75080391de90f2e2cd888c878f08b410c439d86e21d4488d42f38cea3112124d0751b6a1bba11ec13d12bd0826104879284331c9cab283d2836f2d7c47f85c3156506367928f1d05fe0bcc7b341418936110c248413f81c6152a07ac17b01021284022874a81d3190c056865a818700c43a0873d02ae1d849d040c1806215ec910409182161904297408b89664112041c08b0122067a026c12d0b3e3c7a024c12d1b963c7a01fcdd713322d0201dc3ff199e10b2013c76f2a55003e00780272069003e00782b520320a8c7ed82b9207203a47be86cd1f8621942f3803b000600fc9738f1f06b60d749d38fee807703a47be800f05463f6c15c82d12071009e013846b001d009e8108083001e0a8c7ed82b92072178c15a901901d23df47bf86cd08ca40d2007c04d01860a9407480271cea003c20980c1083e3f5a007c04d01860a8480c82a51d9640dc0748f7d2072160c124803b004e39d485d879d0eca03040338049012e055c0078f1f02de05ac45e92f501e6095a024c0e91efa009c73a8049008e408478f84c3036240d437e844f20590306074844b0181003e18081b12b02003c40940c3804e39d40618289206d030e7ed85b901ea030c76590390bc603a467c8f7c81eb16e47658fdb018640e42f180e91efa15fc01d8027217653843ca879d0f32179c3b293150442112c16d8f7f26224e5481086a901ae15e442f40e9804e09fc73a40c3804e39d41f2846708c61144765902d04fe40dc810857d206a3df490d8e77036e203480c4083807a010c04140c1a9363f5a041cecb05623df2026cec1004f030404190370186013406084650186009c04190372042030414080e9082e40a42d485db1efa161475887951d5a40d473b84c30c823c7c29e913d1fb6114c270931f205903a6041903705023f5a061c083206e0a0406184131fad030e04190370502112c15c80c19d9600c406080c31efa117c8108cdf0f3a1d9415b9019054a3f6c765883908c640d2060c0c3089640e481083c701863df411e8ecb0062020c81b80272a163f5c3ca879d0f32104c20b8ead04a609e48148fbf00b6030407380f5205a178404f81c1179e07f4702843b0e921874769818d01d103d62d485db00421204210848d003a25ac1df40e9894e3ae443840c181863df476590392a161e743b285830062020c81b94f91c6e055c816844d2042496c060811d2052069c3c18f1e8187020c1409036810737140418fbf018640e409f81410c56086420e902907963b2c07a803100ba08f46948edb244a0b843ca80e701d220049838665027a0e7444392b4879704fc10c841d205201741e480c32072371405c82b105463df47ed80351a523b6c17085e30f2a089c40082411bfe4c1c06c813d082905060a08219a04204fc20983cb1fad050609f80831f7e1074814821901e904fe061903901063efc01381410832106c09f9029204240b48488bd708e63b2c702803120b603d20a0c1410796014c81043cb8186) (ReplayFast.packedGroup 6 0x137609d84dc8e3b0624242470b81ae08848e683990e131fc42ac877124d51bf68798709058d102e07890b308151bee30e872f250515c62b882df05391afe0b882388d7702d4ab745a38d761afc2d1443399c64a1c21986d48def267480c467b817201d429a44758f1613c2234c5130a2e30ba1aec0b50466077a1a5c74f24ba0b1a141c8e303ee3a0213dc7110de61b4210bc0b517a5072606781c883a302d421e41c9816a54540e4838717f60d2c42087df03a201b462a8217190a1484a0f4217a1b649fc165916d1879074614180b5042e5454647834b1076223c0e483870a060744648912b0d5209ea1a5d51503920d2c1d48c90869754541a58503210e01b462a835d0a4232121aec87f2846320c24e8e2c86970a0c155c0b5042d0a0e0e4951517f607446488351187a0d5c64787cf04f70e8c62a41d187520726a8a8bfb016a272411992b322ea1284889938d05063d2a0e3c0b504f505dea5886f6825300944a1412784ce0c82071cf031dda3c947778ef906ba11a2065c0b5046605dc50a80cb03a5031e48391dc816b00840938129018e05b415581d101c6072498681c702e60d5c05a951504664c2c6968c4d08ba37a2155c0c706ae195c0e380c70466185c94080cf1a5a01cc4118470838f0ea448280c681c311d419840c7846602d4155843700da4e9c8b686ef263204a4a8a802101c244343d5914902fa43b40e3828b0696031c850829f1a8a115444d8d510281071e0e386470cf51bde5fe838d17d91bbe3238d1104dd17a61a291f68b1308c41178a5889e735d48d88337068a3142155c2ab0cad1206240847081c3545404a8021011234cc46e80e08557049c094951500420aac04a80890fc20382155d09f055602d4119910d069643b4007895709e64b340398e8c89e7014c7468807081d0aae119910d069605f415582b1025208cc01083a9053e30d42278d44855702d41458073265210b205ad309016a07862ec86568193003c523895308ee565423540b58dee04a42c481272a2a08cc010849b019e038c10d89e3019202d40f081d9055611c20f0c2812a2a1bdc11980cf03c2140c01081270252126c071821b13c6032405a915b012e13cc88f85e92612162437788ef24991bbe84591ab27960bec37746f7841a082c4d18233050e05f2377c5b90722240c3c48541109621dc377838d186643845c146ef97da43845b8457988ba078a2b1c70f00dd119e2b1857882eb119c9234147828e05d2257c677095d1a4e398872c8a47185c03440438086148a325c025252518de2c886928c070d4437b45f38be615da2e2d2a9032e192c1be4247848e46ca176c71305d916be1e48f5e89eb142c27a4245848a26422ccc081123116162c391768afb454492244c3810223e225ec4c31e8e3cbc25e8f3e898736f4261907e8af315c43218de68abb2fcc5189147181114de7fe950089ef14dc041c08322191396289917b225e150a264c07f07e207dc3bd4485a39a0e6491e87b487ef0b2c84d409b8cc20fb201dcc77072a2d42017ca43149900660948111013600bc264803b0aba00641a18a1680772e0c1a18bac80330454094811104b2012c02384e5090a026c01784c90e5e4f3c424882f108e21bc42887f307ee24a428884f709520cd402382590032139401781290222026c264855d067a0d0c5b7804b090a1cbc9e788510fe623645b88115109220bc423886f07ee0e1c0cb92530af2144442590b30bf60af4263803b1d7a426c5bc849f16f500ee24e8047051601440258c0d00764b6c238915719fe3a345ba403b8a4207445bd80d1021e127c9008b7900762dd22aec2590096011c09484e5090a026c01781110992045439793cf109220bc423886f10a21fcc1fb851116e60bec19c94af0aba2e122bcc2790baa0b7c1e2455d893a3eb42908ba5093e3aac5d144f78dea1b2ca6e43f7a34e2eb428892af1352131c5d286a107ed13265488a8f153e04061cb92a4805f0964025804702521394242809b0e5e044419a8115020200bc061892909924a944f944c9a54a4f3c288884924ee20bc35086a7098e294c1fbc49d0a424d02080c33502020fdc3fc8a3e87ef0cd4061410194b6030e06b853c805f0964025804702521394242861f01361cbc4948683022a00bc0fb80d701ba030c1cb89f3279e1444424937d1b3220b43bc816108364f0a061c61f076a1cbc4f693cf0a222124426937d1b321de4365816107ee20b42cc8d0c805f0964025804702521394242861f01361cbc4948683034e0cd408a802f095604042648397018627b468a93cf0cea13dc28894ed03de16f45368d0d1059132630f872f12520cd429e8a2f13e64f3c288833929da2904416867509ee106c0f78a6c820309640238335009604a4272848501361cbc1c384c90a7a04022a5c76f22fd14f6aca952b0b72152c422410193e6040452644c984b2011c19a804b02521394242809b0e5e12ac1c38929034e00bc1cb80c3146227b4080c53d23424f3a061c38d2b8254ac87488451ab2487a04dc2590096011c09484e5090a044419a80c30e62040426480d7095615642ae8343240215e404d8c2e8af30e1c24c84a7894e422a04dc0c304b2011c19a804b00a204a427284850202044426485590e62035c25588430aba056c9008343070e309c11683af034e0454604860d0bb2))) (q (q (ReplayFast.packedGroup 6 0x1d220e3c503019e071a373d075096e4a1489844a99a9212a21b9c59f1e49086e1b9821a8dc32fe4a118be28d8b0eac10a8f248d332dcc548811b16091a565b592628c470d4c92845ef864641122edc1e12766372a2eac12d03c23c7a2e8cb67072e474a2d3cd61265102de46e80b68b472be4a6d8ad88b0b3b7c834906f03823e722c0d0e92b522e820e2c673038915c6746911b0d0d158e037906a8ab7458c7d745078a46195a274c07f09d113fe6988380895b17842cd83c90af61e4c02e83c91d5a1cf42ad84ad2a99124638086c885d715c487b82ea890f1ea4948442b813a47949ca4421983220748bf43e5868a2baa1e9c6e1236d0e9e8e283d2870b0eac10a801a868f1444a05877686330c647c1430f86e2123427f42ad8882124213cc211162e29dc19e8b128423084453e833714f108461a183391655070e66c83a7068e0f92037c421084a032c2098385051201bc156858704f20a1c0078281249a121ca42830f1f2a3e747d885810386194c41f41c39ea64a747b6821105de070c2e487871f4d0c3e2c3806f04f20ab414484210826032c2128287001e0a041c2924d090e10ac3ca90c10a0e41547e4929d061e231a283c42108261094143800f05020e148c7924c890f39f46348e5a88570bec01a8d8f2466418a210c06f1a0d0e16037888f0ac50cb69398aa084572a944f68a8f0ab22ac20a6c1ff0f7a0b22074cd411a56219a064c6b724e102061788f1880df176406480810b9e09e403782870b0e2afc0a680e907890326143800e81030a1c06480210842173c13c85d901961a5434c806f0b0e16e4115849b2062020429282b5090d08ae30c8623092a0cb4007822b0f65032601080c90a7e173c13c85d900de126c1c28ad5085645649d98387029910ae2c386950b9e06fc2888afc870b032429f806f070a39442dc806f13d6187ca7643858bb2032429f849b0b0e1a542e78021037e0a04065806f050e16e4117959515222a7c9098a75019e53b430c83bf0ea2168c15e8a97070e141c10c41bf9ad610aa064c06f037e03241c3828105120a1c57a8ad313fa156454c40c9856a16842e78587092a03241c2951b090e008410080e91f11121e01080cb0d2a1a6497e82630bde11c21c2c5a1092a0e1c2ec806f0b72140c3748519070a186470584870b0a169c57e919b1519169e393821907822bc44fd8d8b15c9161656a8ad915a23b4c43992ae890f2b8c56d8219159506fe0df84870b9e032c2c381d5010302042928dc6890f173c34c8587010212542f9414d8d2a0a1c2c3814d157d0e7606b8993131a1bf43f441bf80de16e457a839d1ca22b4c0df8a98873b173c13c85d90d2a0a1c2c3839d029b169c1e2832d0416053483c921d27190e7603787b285c70bbc78c41e1a8aa04740908b2081931a5434c82871eb60e72037c281050e248c144806f0b9e03240108d028193161406481e100de121c17145858b0a01bc4998c2d0b0e03240f082790b9e1eb43d18287221a008405a82a3180e408c15a845305c614046b58495134a14b410a88ef18d5161603780c903c2173c143802122921a64373849105c7126c232919880df03242c381e100420a1cac69431051201bc8a48585228a126c2298e3283c3161c06481e10b520a1c2ed828902f602d41718e2d113a4b32171c2870b0e078406485a90bb60a240bd82790f5a1e8c06580b5221a008432092f3185a17542d187b520f21b2415e41e1850e248c06482e303c22104a3a41e181920b8c13c8021050e161c2e88b4b0f4607822e8d58d0d6a0efa0f0c2e30512032c1439149221a032401092fd0b0a1c3c8a281e085c70a24143910d016a032413c806f0f5a174438687a30d920e042e780cb0b0e4c4c83c829d05c6462a2e8c287051205ec03785cf01961a6481180210dce1d4498986c508e10786899814112cd032644781e10bb221ac05a8021050e161c2dc881901960a242e88cf3253a491c8998de701924c4c171918b12cd03268a480b513b208dc064481990d602d4143910d020e2062447c5d90b0e0784371849317c92226333868a8cab19544c1821490d70a1c6ee468b8d1622246b34805900a3c7a433d1291541217e11682231425216630e90eb239101060208ef490ab187c39486309083008497e84210c4624fc24d483d874a48c241cc89d028d1f8609687e08f6b0d5c77885d90f6920de0a5808f0e5a17ac0944195816a0652419c0cf1cbd13a611793cf09d229b2409c12d280a3c7a115c22b29d91bb637686f50c610f661ec83aa901f2c842828b1e8b97172c05a90b6901b067c1c14809973e47dc5d847f98b3a22323f0c39b1fd11f7e4e894811c05128605a84a08f9f04b44b88f1e8f6b0d5c4998e2d05363bc43208651084234ec9f79203113a05ea050c7bb01411e361d291328f1702d47b54783816a55c234ec23725bd17ae44e860b0262042c12b455da64244346a84417882e39ac7374417882e106c80340cb856e032a29cc0b51171032e14080ca81eb02d4119914d01e9032e306861700de1a642c39031092a183430b806f0d32173c34a85eb050e161c04085d5054a444413c832d051207d430c863f129e17ec2dc845f0aba032c72880230d3a14e48d540239572008c7b9455d842a1a7447782650aba118c614477b8b264e123b0c6e9208a406a396c0b51031) (ReplayFast.packedGroup 6 0xadc13f86150c2e09dc32b806f03f6446c174938d0c1e081a174c6150c1e19bc888837f070620cc174820b0c45081e72881fb0bf622540c6846d040e2afca6e90e90dea498c5b98e71170515962b2952a9117222c0f892948e2b345438a8343067229022fbcd7104ea3af2211c735056a1baa0bfc8e1093208e42498d21082607ec472864f08461b7436f86b70bee11c413e82a306a60b9c7a5817e8bef07ec24984530bee34b2211c7350932124c69084230b661fd400e801f001a069428f90d3088a0012472c2150d8a0784a6d8dca91c3108c45c48d187c24b0a360c63f0d8215da466c17b005210b2463ca07162e2c8c0998afe87fb0ed406b83fc91834c6c238457d8c9e19443fb81bf0afa30e474648bb9e2a029a1cec22d142106be38281ae8087187c1ce40418fb6010c02043678716029a010c02106cd0bae01082ea81d3008407441bf804206fa016c0210059020e010808288cf00842334129804204a22f9c0210be5031e01080c68493008412441458042051227bc02109ed18260108608915b00847b841f5804207d20d7c021035d085e010821691370084978445b8042116a44cc021245d00ce0108032833f00840cf43a180420e8244bc021167122560109128911f00844aa436580420d92442c02123c521ce0108b4a8a030084280475b80421d6a435c02113bd219e0108e1e908300846f3474b80421d2a41fc0211dad20de0108988800b008400248338042386a079c02101e520760108da68ff700846c4466f804219ba3fbc0211ad51eae01087aa8f6b00846a24751804234ea0f2c02103c91cb60108cf28aef00842bb466b9e8a3ba40d9908487a746dc1a183d28ad346444d2452b8f6a3e3a156c569081e0ab228dd31b003511ee231951a8217042c023872d25fd10ee04f931d034e07f62f087f70ff63ab4129843b03fa13849c44417a18e02d495b43f78826408ca3c43f19cf216e41eb947902ae15ec41f805b1f8a09c42dc83d706e751e49264367842e0aa2187c41720063ffc20c8e68860b2d045fd8c7b01b22c9214ed1fb27a1077e881920e837332ac653850b1961029e096837280d331d414e8cb51816077c56f80a7037201a41cb8e6519460aee03788b4853b31d4053934f03be2b7c0348c0b0686204a0efc0a7037254548cc81df196a146433541df814e24fc0dc40a7814e077c56f8c750686302a0efc1b90ea231d20dcccb303be2d3c63a81b9053a32b4289916b18150a7660581df169e31d452e8237196601a40108123068a251c78f8ca3106e4e6a0efd51503be029e0538cac83bf255c0dc8069046602d492541b9a906003c034c069070e450c63a81b92a2a2d3c19a81df15be466460582bb0a3232a20efc069070e0cd40dc9515169e088c1dd87eb10de1fb43e5873918160aec7328ca9194619cc0ef8cb50a361adc46886510402080c18788c083bf2d3c3938517090a3f344e681f1219a177c52e88ad07e106e6a8a81b91966302c0348387066a2d3c0918c750756399c15d87ed19521f2c1fb8304837332cc6058069070e07ec19a934f169e048c1d28c7518be51947338223030e0d9c3f687f128c6140c3e5881f01720c2c3878263092a093452e8fb508e2327421780d9125a11ec23e88850df21a2a053d1f718e901a60538b4f00d2545465680b504660cd463a90dd0fe221340dc8cb50a560a1488981de83732974a8a8cad045e4ffa034cadf18ea302c0538b4f00d2033c0dc406983f60e241cb8c5f196a01a495041b98452029c5a7833507761fc442681b9195a1ccc9e741b9a4924d3c6548cb50a160862053cc0b014e0e5463a40a7834e302c0918f25014e02e409681fb04fa0af40dc8017053a0d44a47429d834e302c0918f25025a05c40b680a7017207ec13e82bd117a0d5c65980cd0cae06044669161195906e6096817102da22f430590c7041a0d5c066d2470cae44cc14e40a79816069c0918f2519da04b40ab80a710662072053cc0b034e048c792812d14ba08840b8889d014e276406682a312f20344106837d18be061c8c281b8906738fc13e81fb1daa15ec74f8d1304ea3aba40ec2872099206629192a08cd732a45a7850f0d8e29741108d0f043231d231cc5172821077608a815903b91376037828a87670ecc26e431f827619ac1f68639063d08262fe8208901b4efc6f844f9816a13e2022c021008a0a8c40648058a5620ca3dfc0ad0cad1ed63ab81b31fbd1e1e9ac88048e2f10bc38b8ceb20c9091692382448ea332b46058751169e01b414d908b254a32d23a8ccad072a459a0eec0b901ce07740c081fe89c71aa44654133845a035c09943f98e4e08b41e087f1103e1dc430e8a6711d622846be919b017a17fc430431181ae0fe427187bf06221d3a003c8c3000d1c2605a941e8cb7072c8ee44ff92fe45ba17bce710dea5404633418d831a0a9e6218f1f06020bdc7b241338e12539a014d02300a21bf41198131218e45b42c8816f02e21074212860d08c2446c21b8751026613fc1538028826705c422e8591040200842e58133046605bc8cc84370b220abc14f8dc70cb6269410a86331fba39ec829904320a23b4425190488ea3109421b889d16d91bf61ab86fd0ea210f23bbd1490c151d463a880510dfa074430547518dfa02548a4473d8d7e1b6237ed023260605ea09cc1370272)) (q (ReplayFast.packedGroup 6 0x676328864f05321d440fe86c70536140c30c821f04aa01ec1ca846302421ba4a5f8b33174e067466a87690ed643cc3c082c703760a3488e419d83fa1b1c14d850305321864328864f0ea2087c12a807b072a2ccc090812d0356147c1e7819d0f6609cc7558c8284e7147c642849f1e7506763a894bf08c60c141d98c73033a30f203dc463024209cc5a08b0b297e2d941c483430e62564c94d9197131a01ec6ac42738242150c4248845109620bc40b90b309960a0c59e8b430b02402c139923a84ab087c0fe864f0ca20a643a886190a060a6c12a8a0b14220a0e1a193b284ab118c090839514aa295c2768a1b149e1cbc2a192dd01be21244228a41269620bc40b83e7098e11f424e842f23ce36e412a8a52843f07f414d821f13d20e544f9421f8a4a193c32882990ea21864281829b0d060a0c5438a8914ea2a04117872f043a360caca80d7043d0a0e0fe839515aa08840fe838f072a1ba428182a683fb193c32882990ea21864281829b0d0607f453b89ed15622a3c554822101ae1494557872f26ee08746c1821fa9ba4d2c2bd8d8083fb0a6c0fe8b2315fe087c2928b20843f0a6c50388f111da1b7437480270b1a2c5a0fec64f0ca20a643a886190e26140c08e821f03fa28ec5198a17076a037c2928a390a861cbc4248845269620d4417883b07ce131c24e851f146e512c13d813509be28d20fec525043e140c0fe8c2b16fe150c1da80d7109642cc5fe8cd501e2486439981ab02b622420fec6510c9e0a643a8829b0c321ba4341821f023a140c36381fd0e5e4dfc8c68283105a13a44d985571a1907f610f811d0a0630545be94bf17f62ccc1da835f0ed21fa44158871184e03c490094df0996535c0d580bb1ede056c0fe926e86bf43cc40b88311076441c6be828d07ce4d2432492bb184636e413d8c1c85732b54153cad313e62a4446d88df158a1cbc1db42998ca21b7439a86e9053215f415386dd0e6a0dc4339865f077e283c31a86e505361d3497b8be705721494599800f04f21c54a46872f2a56211427a8f451e863c642b7862917c60d7c1f644f5823a13d46e742b98a4a1b7439a83710ce60a9c14d86350a060ae22bec6dd0e6a0dc433982a7053618d450787a30dd204b410083810a06149415ccb330572147c3d342a78ca21b7439a8a0f0c6a1ba414d82a707120e5414c8b2905df0cdc00742a78dba1cd41b88671141e18d4374864f0ca20a6c93685b705de3e8415342ef8dba283c14d87350c6a1944374829906e219c4327926d0ce611741df889d05de448c36e873506e219cc33883bf141e0a6c1c5857d0ae10bbe13f800f05f60bbc7b642018402082c10681790eea44322dbc12d0092372c17145338826313c00d43b78ede460214cc63506e20edc14c866e86f719cc9fa866e85730a6ca6d91f712ee211487985b706f6536c14d91f712ee211487985b705722f9c11885328b6f0cd4504833728be19d48e8945904ba54cc59a458d853608c4011873529b647dc1c386eb0b1a0ae41bd8be7162a35b428f8b1e8b1b0e241ca834314f514ce58a8d6d163e008c1c387350d6e147c375437ba9b60a6c15c8be712ee211441d916906f61a8435b871117d10dee14d94db05722f9c1bd853309ea25dc42590b323ee0cd41c380230e6a1bac2b78115036203b403a817a8adf45a42898977109220bc263849f0a3e2fa2299c5130e660ebc09e811d11c6222c07381ab21490dee503916914590ae68fb833529b60a6c11887350ce60ae41b88619291a53b42dc8ef0857325dc42590b3108a20ec8fb833529b60a6c29f86a10d6e1fec1c582b9140e2c544078b1f28461274716823914ee09e49008ebd02aa03441bd42b98e6645a45168be924c2127471682b9154513d653b91691545051e259814689cb008c84444e399d22952261c39309c50d1e0908346837f19440df44b9815a3e2a23dc1fb1a59068638081a080d7084c035446d816a1d2a010c3a9004104a600b812888d302d43f2446382ae1f7a060c23f0181117e84885b688a3089c6fa444b8db63dea1d6c07b230d0e7611284e4828f051c44d41458e1a051212bc0470895068638681a080d701ac12b437f8e4213d2124c67f04910c561ab8313816a0bde4028656859b0b344ca42e9816a05ea0a0c8dd028105361da8313062a053215cc11d09d10a9629995be807f26646eb839d007d095624f8a50840f52a43e7411392a20132086ced91f2a41841938fc881973e5485f82548047185c32b806f03f64c6408680cb054a081c30682b3056e044c26e932908be24f474691490045081e0fd93190e720eb2086c0cb03f63af42c6860d0c1e22546f791c70406084c32b860d03f611ec03793191279032e15980cb291e07ec065810d003e09bc9a387190ad60a9430b82b721be1c043048d64821b04240fd810d0c1a13740fd811326c2338a065c60d040e07ec065906b0b1a4a72103c11303f601bc321924f1065044e10381fb011e185430792070cde01bc15c82a508a21ed4174846f016e00b4089925885d3081c0fd82b7011e0a9404482e90f46130c03792072236118c22888970c2a183c337931906e21c7c07a861704fe17ec10a837f18522d7c86184b9045a0bdc4b79019066e2e3a1bfc27f03f6231c234904a85d3481c987820799c6495415b820708c615ba103cce3054a) (q (ReplayFast.packedGroup 6 0x59c03d8dcb025a3d02075cbf3145e01ec58b8221015603642398c0102fe2a946e5807f0aaa421c0758bf70eda4a3c3bc8bd1027605820bfc0ab17fa28bc03d8b1704423004391814f0c3a036423982370cae466439c83eb06ae14645e88839028a2fe45ef86a7031224cc5b18bf682cf2fcc0a7807b162e008c5fe850d0a2e2fe460082d500061c3c4b285c3056a3b9a0a7c07b162e28bc5fe80ab019703645fd872f0a264a5203dc167145e032c5528bfd015654545fd872f279e1bec422842f21e6205c6be807b02fe472c600814f037625920a7d51517f628bc0658aa517fa02ac37d842f02fe472c6008511033201ec5f9872f279e211440b8d7d07ce211c437816717ee1764a92814f2aee080c109883f038a2f8c35481e1070e074c0ed85cb0859078639786d2838b0e8cab3417f81962a94a8a8bfb015628bc5fe872f279e211440b8d7d07ce059c5fb81c52a2a05fa0ddc7c70b9206ea0bfc96517f62fe428280ab145e2ff40658aa50e5e4f3c42288171afa0f9c41d88491106059c5fb86570222206452486e128262f4203dc0ab00f628ba0b3c17f269e30040b38bf9099a3bcc5f186a907622ff439180cb154a04f4055861d03c212740f3877d09a1079e0b38bf902fe147433292d912c9078628e890b268105fe0b38bf901962a945178bfd015618745fd872f0df64f3c2178849108a472c41a8817180235f41f9817f037f127426791e7086a2f8a0bfc0ab17fa28bc5fd8e0f154a04f41138473128225146aa84d10cd216042e9878882cf032c55284cd145e2ff44a0894509c2059c5fd92fb0e5e4f3c1d1876f16e5059e0b38965015611cc270849f099a032c5528a2f269e08d424c85270e7230045f988b10a1601fc1f48e8320da338c25a4167893e032c5528bfd015618746aa837f17f64d3c60040ab97ea059c2498bfd17e6000c0bf80cb092a02aa0bfc495154a28bc5f98bfb00fe05fc5fe416797ea06fc5f9896517fa28bc5b9861f02ce2a940658b170442233c24a8bfa837f124c5fa41bb97fa28bca998b72835f4dd49f886f90d21032ea8a80ca80f701fc03d419d8d920e02065c19d00ea032a0cecbfd17f628bc0bfc56501ae2dca065c31505d102ae5b98b1717f628bc600928b109621dc85988450fb243cc28a872f1b2225044a2861f01ae087488394e90592480403a896504ba2a943d6835717a214f4157876f17c608540c3831725a901ee5fd807b23e228ba03dc72b0e4a25940018c0080cf1be44b9401b82ae2fdc6e5813d08a1001616990b8800701bc0ce807b0036000c14d80052332019c88d84990db61ae436f82630156208c22982bc81571b6c35c86df0d6a032c0558470819705fc19a86c7019505fea3c80a6819701047da948d0716279c84c879904a6032c089c9711b96370c021c7310085032e5f88f7f1f863c3a033c0230006001439a86eb2332067403d801b05361a0c24c8263092a019c50782a100820ad4238848d21ce3a342cb859f01963d247898f2f1e02079c74c40cb911a415c77a40678006125413184992332006c14d87351de241ac34385711572044a002c19d00f6006c001864f0ca21cd40118067070e02b436f80cb02f610dc778869f000a0dec1508da30bf211345b089810455032e03386df0046067403d801b00061b1c1ab8423074a0a840658e3b01f33d1477e82d11e21019e033849b00460674001864f0ca20a6c39a86eb0d72446c3fd920502fe06ba033c7f70046000c328873500ce1bac50783710cde0a8422085f880cf008c03d80030c9e194439a86b92236019c07c81bb17ae112a0ddc72d0dbe10040d7c275035d03e600a84932415019e0ce801b1172446c328872d0d721b7c3fb819d00f6006c001829b0e6a0d4c13a88ab0c4a019c9028efb097a154c2d289c5214603e44b881e10b3e01fc27a8d36833b0a6c0968357028a01ec00d829b025a0d5c26e80030046227439a86eb015a45b472140cb8536372c2c681e080f7000c39a82af00461bac13e911a803701bc142801a80cf1b7c00184130ff648144e2935b0aa6428c79394ff215d006e00180230c9e194492c9237056a4c6c13f864f0ca2496433a82770006008c91b80ad0cde177414d86830d8e006c2098095025a10540968023001e09e4335873f0195006e328864f24b219bc33a8ef12236008c001829b0376006c8cc812d19c61e1c55c852b04f1006e24d84411181000e00d80030dba1ba439a80671c5611742d9406780ce1ba42f8807b08ca11ea03dc06f2631019e00186dd0dca194439a8371141e0efc339866f0036113c249845d0bf210b48b7829f09b9006e001807b2636104c13f86e92499000e03d86dd0dd2194414d873508ba06743fb8371077e19cc826801b00ce09fc341846504ee000c7e289bd1f0d019e50783bf08ba0dc4339801b014e19bc45c9149113a0ab200dc5330036019ca3c41bb8e6a22bc9db85ed037d01ee03d864f0ca20a643a89429033b149424d407b8a4a095410f829b08c607f4090864f0ca20a643a886190dd2140c34186c700f60e541c7819d0a8621244228779106a20bc40b883b06d2132c263849d03762ea45c88b85174210846be842f07ce479c6dc8ba504f62e8a0ddc0d7076a150c42590b3108a43cc3a782c72b7e4804078828d017202f40d587f9080a4df40ad847b1025) (ReplayFast.packedGroup 6 0x4a2c42290f30a2a08744d389ab1b0600c405d884b10ee1cbc97780d7058e178c06585ff0592016c3ec8c59166e0db421a431f83320c1c64b8a5919260b3c64785210a220c7c210842f09f6033c24e870915ae0d1c4b2431f859e323c52c8c93060e325c288917f109220bc2908199004631fc21f91cf093a033c23883d709890c1e1678c8f14b2324c1838b4523fe472c63f842f0df50c1e64982cf191e1cbc00d83070302068c62d83118246457a183cc93059e323c52c893b238610bc63f851308410b3e1679087192d0b3e649849518fe296428c82cf085e3064410877318fe126463b914514b203649008ad6859f185c16a82630a3214a20a6c61f01ae0ed40a6831084c3113c91b425f800608520e2c6e30321015e164874f00ad03ae1ab80ea828f052c0e2869c81d708dc39c80a102fe03ac9cd855d0dfa01bc74640eb846e545404780eb265a051a075c2370e7205fc01280eb0aba1bf48cc95150142097c2598465089e456c144838484bf545475b40eb8906052c68d40a181d632c40508ae318f2097c13083eb188e0cdc60742cd8026007404487aa84c331e412f8cb7068a303a12fc00f176a31e45308069066a243c3f490f301d632c40508ae32a2a187c94d874f06ae0d4465b8c471e2a098412f82cd0b7e31e40758cb1014254545a989c314c2270403487e90fb21fc43b88843184e01ec8fc42cd996e31e453080eb196254545a982211111028605082cf18f102860508a6100d231e43988316814331e40348bb50c3e298448787e921e61d3c3f687d125361cc41da8227138627044b991970af616742f180a10d06073418f92228143303c53080690e62243c3f68cb71102311c5da861f0fd243cc3a7825d138627040508ca51ae20b2c83a88830f960484347824f060d03ae63c80eb15c60b34167c343181d0b368fb8c7881d72984034832100ea03ac10e8bb481d714fc13280eb0a06033c15540eb864201d41678c4701d601a43978a61066a3fc463c8c0f00da43748d48c6121160b32190c3210a060d547f880b50d760ad4ad043558642140c29f878b04c90c86190833523750c8617480690e5e298411789c3138231e48ac838709de0edc5da42cf81d614fc0a48355060a31e41328f1522b105f61aa87ad029219d40be958300ca011c8cf40eb859e255c5da8cb700d21cbc530822f0a7e270c4e0861f01ae31e46df91a912e607ac4c6919725361fa42dd85bf21e61f6407582c8859f0c345308069196e3654425887721662114879822f176a035c16495c110aa03c402d8df100621ea43ae8c79258e0212133c6671b2a21243e8822f067606bc19082cf0b76099a18bc22907861fb43bc8ee1235108f6090834304790c3e37d861d085e569c1f64305846602d40bc42dba516212c43b90b30a2a1c8c30e80d9252e35e49a588a1257e02f455642d9846e19cc43642d7920a04b2168ce8b1f9e420c13e824f1f590ab640e84fd08aa140214cc2a11dd90a3e31e8245000654e2141c0d501e109ee19285f484e70b6475542559c0e3862057c0af01c909061d182388457036406b9275297e07ac54a41c995220724582421f87a646dc1f28acc83fb40946348f8083cf073c00341e1807e0ba472841b3815e3f8a01cc1b300724c520edc8a126f60b8460241c5a3321ce4a9284751c4506fe178830e837715742d485b10d3d05fe2e786710d3d022e3d1808a82c317641ab88cc829f090414780cb81ae032a075c05b00f5032e0c38183069502ae6e98d7c80f7178c04e8031010a1d043aa87590bce1e4c16d82d725cd006e00d8a2f00f62c5c11080ab17fa187406c8941128a03ac5fd872f0a2610849a5814f180205842f080cb084a1174841859b0af642e4319816780062e02065c0ab145e2ff403d8b1701d62fec289842102c217840a78c01085e187411080d90e5e4d2c0118941128a032c05c84711af2147c2cd857b17f242e435584a508ad032e0558a2f17fa01ec58b80eb0195058603d8b1701d62fec5178bfd259202aa0a7c0ab145e2ff403d8b1701d62fec2898421085e08843979181108a187406c934b02c22fdc8c98bf902ce06fc0a7416780f62c5c5fb919317f2144c5178bfd015608843979181108a1f64210842f059612dc96b91e717c5053e03d8b1701d62fec2898a2f17fa08843979181109220d40b08bf709ce2f448c98bf9029e211c437916d12ca130c84d8be282c3053c0758bfb145e2ff4055807b162e1b1c28982210e5e187406c934b07ce24cc32b414f8d8e02ac5178bfd00f62c5c0758bfb0a2610842178aa51b9604b4362814f093a479c2968df2829f01ec6e58a2f17fa2c5c0758bfb0a260884397940b230103ae24c801b829e03ac6008bf3145e01ec58b822117fa02ac30e80d908e6006c769887510f6220c3b8881f240222846be8aa500ea0f9c383927912664e6c32f8965066a4f5200dcbfd17e6170c4b280ab145e01ec06c847302c22a946e5801b08a24a3c6ce416197fa2fcc2e189650b72053c055847307d60d5c45a8e72829f01ec58b80eb1802145c5fe872317e628bc11080ab0c3a03645fd934b0aca10646bc40eb97e601ec58b80ab17fa000c4b285c301d6552c5fd40eb945e03ac5f9800312ca02ac5fe87290b8602e401180d904c61494238842f10b103ae0a780eb0a4a4514075814f0a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc0d5824b0036484c8b480db142e1a242e18b7501ba18742498b7681bb01ec00d9169027a08942899101109a2114879884b10ee06ac0fa824b2426036c5b8890d1212285c1d790b31076205c39793750c5e16fc34283ed0bbe078c3038b7b10ca068c8e188011d5a07fc5bb40db8e5e187c1f790e90b7e1a140f685df0c0e21942f390c101ba0a5400580db0c8a0b2206ec2c7058a0374134424b8b76186c9bf41ff844a1bec6be88a12476495c98381e30e2107d600d89d500f5078e2ef86a70d5642e20d5c07b00360cfc4ea419987fe568a09ec01b027a2ac403d873314760664619921316464a9411980b5070e05dc23481972a621e841ae80b901a2140c94a4199833204f4558807b0e6628ec11794db070e25dc422884b10a243cc85987f307860cd4235860316fe309c42180b900ea1284a2b910d14762dfc06b92d32266494c146829704960bac161825b04ba13720ccc13d156201ec0cc91590a22000c6194199800630cc1cc817700da2c8a09ec07b0e6628ec117819912ca078c60f8549109221144258851106a43cc85991f70fe604f40ab8733147608bc19a8abf16fe035c613884329ce0ff487880b900ea0e1c0d5806900062c8c2ec8c3302ee28ec5bf80d7048a09743a782c30df20a3436893491849078e0cc896502ae01ec3998a3b279e211487981e3066a2afc83a815504ba2dfc06b8dc921e2305c451806883c747dc03d419983d601ea0a5c5210332078c27d85cb08e104e60a5830480f728e4615801b00f60cd409c8aaf04c607d41a4833d08261ecc5be8203070e187c0ae815b00ea2bdc2ec8003185e35ec067824504ba1d3c0ff90f310e20fba122c8c9078a0a2c103cbef03a507fe1cc80d70c3e08b439883af0e9e1edc3dc87bd0af61b34417877103fe132c85e8c268407187c1168731078225bc85387e90af60734160414fa66a0a2c3818713048904e651c8c2b00f60cd409c895316fa035c30f814912ca006c1168305029e3024a7485c3114a21c4853807521e60e1c5998d7b221a48420a7c07b0272254c0a48335060a30ac5be861f12ca28e400d822d012a37748a4814f04ba09ac3a790f30fd221c48d68855070e2ccc6bd85b90106124c00d8a3916fa30ac30f874f0f7a1dc461380b9103e30548ef842f1afa0f9c8ad842d07c225e20a7cddd012a052430180e1266a1c0c389814f0516096c15784f6829f16e42eb90a7070e13da09cca39185604e400d822d0e620f043f8881f029e3024101801b147208b461585b9214e2df2101c01b147208b4615873102720f043f88771040601d41034203800630bc09c801b00f60cd46158a3905d205ec59083f7055e1c2c5be414f80f60cd46158a390bb202541394139800635ec036839080f704e45be405d921e1fc440f8c190bc200c49bd8c050b3601742bd80d90fd21f6421582930f8201ec09b88d30b2904e615b8a391856006c48787ef10ee1fa43ec90f30fe21dc411683af0406104c4ac895d0c3e035c421929b07de1d3c6138031013a178c2bd859d00b601ec0a78405027604e4243414f8e9e016c04e8031029d0ade51c8c2b0036243c3f788770e624bbc5be4203856e30ac51c801b0e62080c8d442b79812003c6158a3900fe2abc1ab89650036243c15b87ee859f4d3494342b790ee53a45be4273919a0f9c6be84931829098e5be8a39181230ac00d885712ca000c03f822710861da485990f30fde441c8d6828d070e35ec8568145255107d600d8c2b0e6228e41138157001e2bdc3d982630ed242cc87987ef235a0e1c0fa80031af642b40cb8b7d01ae441c255828d04b64e141be41f58cea43f42ec801b01261a7c0018c2f03ea47345f58b210b32424a131c01b1472081e4218b7c8407035c5be41f59472236400d4153878a1dec14541138916189a024c5250091020e04191328147385c02d8cf680cb044ca0240498e6e153c10191410092185c37586b30d6a48dc38282d525a2125424c826300064d3c032857703ea0d9c0a984090a624e0c74640658006201a024c2b7009209d40018499009245141ac8065107a09ca032c83d269e0124201914504c61cdc2a7820306b2382c24a9247066a1b1c056870f100e17cc18f83330b26197c1678285054242fc74687db0b3e03e2026c0ad22a501268a2800300920194056832c80934d3c1c384991026012470583bb0fde21dc0968f1f009a000c6e194e9068d019624c8263040e000c387832f0e6e1b7c2d5934f06420d2c032807112a2013411b80a28697081c39b86df1c850d1e6fe8964865f1cdc36f85ab269e227413743218e6e1b7c2d5820704de081c032807100061c3c7468956840f1cdca618207015a0cba103c67f0cfa19d412e8387269e09ac19085870b220d1c201834b040e382c092852f01ae187c3a787bd21e61dc43f480f1235a01d46e584990fea2f64570434b880608dc3e941bf837e3962170c2f118d20b847ff43478642164c1c384030cea4d3c78f8277226e081c40980490ab2370a190c6750cf2196218fd33708bd0b3e4b28d850035084e10985ee81970c1c64b8a5919260b3c647831f168a4a2c4258877108e1e0442290f30a2a1cbc2c489ab134e2eac30f80d7043a360c16392ef006202ec2f180cb06b60edc1a583870232006a065cc931756187c1838c9714b20b3c647831f168a) (ReplayFast.packedGroup 6 0x227c0a58155028e138406c41558d0603bca958849110601ec3468ab70cbe05549748ebc8297044456a93b30a0a03620a3c72b13e227ec0c785050d6213ac41d87468137026c04589e9151203bc6e5413d8d06195a087c22f2a564ffc57e409b8d06026c32b40ef868a25f204dc08b0d06026c28280d913d22a2453e81c312f9036608891f713e62b545688d95239647fc422842f1f962b3204dc08b0e561504424882f098e1274441807b0136044495a93b3156e3aac567409b893a04b453c8eab15063d0424f851f1509022e289916b0d06195c1128fc1108e1e043d88ad5044a14fc56283a5054d01ee19d8a488037006c045849900f5022e03d809b12ca1684077813d0e62052c0c2808b00fe0364a1094e70fe21dc420f40d98116055c0c280d901de026c4b2814b027a0e6458d89150c9a09e4947819a811701ec04d89650092043c11b919907d6051c1c3821506ae1824100808b0701051e03d809b12ca043c8cc85190a06061406c80ef027a052ca1083c71825043e0c280ef027a052c03d804915522f84a1040d980f6012406c8495183503660a5813d01362594077807b009203ac55a810f00fe1cc411680d92842193493481f918420f9c93d8b2c821f168403d40ef81de061460140ef80f6012409e8731029608b430e80d9021e18c443d887d0ee21fcc07794e701720e1c2538f14821f043c5538949129601ec0248c0f013604f4398814b02ee539c0a38f1482ef036430e8731045a0ebc3f887e90fde1dc440f8877114211fc95f80770b3617fc2fe92230b8e1a8c42e83ed100219a41fd410f80f60124607809b12ca052c09e822d02ae54548cc8b191e2a140c8e685370fe217fc3b8881f21ca125405e8c030c3a0364450847f10c2466a04dc14b027a08b403d8049030a065c08789491806187406c809b02ae545458c8f15239a466c475932f0fe202f405d87710fce207c45091c908fe4d443aa8ead095a143c92b409b829606140878c03027a18744a4894b032e1a0c398822d075e2b84553890f125a25cc60291970fd216fc2dd85fd09624c1c2c588290136214a087c1850d06052c09e807b0092215c0bb8aa9122a5084269833515420e1c5f08f2915564a240aa823520ea1924087853a82ef065c0c2813d00f654540bb814b00f601240d5891528420cfc59641ab97aa34e458d417780f6545409e81970296170c0c2822d02ee066c2698b1b0732429c5bb419b829630444888b1c832f0614341814b027a01ec02480a11836215c48a84d3156a13cc0bb8c20828f47cc845413d828e04f20c2c49500f505de1a882371d564e6c4f28d5f059a20dc047819f0771051e03d8049186601a40a581772a2a0fac59191cd16fe1fc43b8884300ea12540a3881a82ef01ec0248c3302ee2c8c1cc814b00d22ac403f8727045a1b3c5bf4177829601a4558807f00f601246198727046a061419a8abf0cea2dfc87e884321661fbca73838702ee094432588ad1f6e0064a98418580d201ec558814b00fe01246198727062d052e0a5807b0b4204f20a5c07b0036052c11481571476012451f8723140e468c1e087f10f0a25c40968517090a1c7431c8f250a6e061451b87c50a320abc77f414b827a27b41ab813d00f627b40a58a3505b2051c14488b4829701ec09e89ed2332146409e807b13da0fac515866d2a2a281c00d83af1476012451f8723146e125442d861d146504f603d80dd8092195a06dc0cf0e1103262fe824b0e5e1e443c7875f218a032494b929501a637e2064d17f109642cc4228817045e02f47048d791afa03fc450407b81ba032409e807b003608c488088510fe6036c0a58965142e451c4878387066a049410b867b0941052e0a580c9142d052e06d800301ba01ec09e801b0462440442887f30192008c8a3890f070e0cd45c1838d16e201b4547833d16de19d432590fd115a06d41c38675066a192c87e88ad032e494c14f82971f6e00640e983312b1209dc12383e300a9036e06d80c915fd037603d85110192036c57f807b027a006c4bb88510fe608c4281802301ba28fc0cd80cf29b60e1c0a5842f087e1bec60d40dd8036000c1d489651ace0cd427c8110819301ec06e85050a22140c06d813d003603240adc0d70462187c4bb856526ea43a41528845006215ec879919d220d03260118a07147e28dc2a283a9103220140679341254e0324048896681bb04f430f80db00f6008c00d8231276645649be918d22020e1c422884d21e60374503815b058a0a340d58003147e0e3451680cf036b1714ade41ab866a01ec00d8231027a2594a5488cf042e0254518415b8b720e1c03d801b046204f430f825d029a056c4b2902b119e06d4518415b84fe0e1c19a807b003604f43978023000628fc1c686cb145a07b4067806d0cbe0af438a82970c9623247dc806303a5053619a8217051652a438a82b104890376880884521e62134428861f231a4df43978d83043a441c3a780311ab20d841b183fd03da05340ad8685069a1f546f840db80f6144c06d896501ba01ec112813d2202069c00d915924260e1c00191a312da25a43b788be81bb036c4b2800300f62e0c909801a81b701ec112813d0a26440442887f3109621dc42290f3109a069c0d581f50496006c9099169234e036c34a81f500f604f411285132202213442290f31096)) (q (ReplayFast.packedGroup 6 0x2a6c0d781111795071e0d78bcb00922f0c0ab8003011506be3638657038e06bc2d08b0c838f026c5e141af873206bc9528bc2835f071c54d81af17160cf40f487ed0ef22894618849900d106be1cc81af23d22f0a0d7d1cd0fe21dc40e38a9b144a08b40d78bc906a619d4479806900fe289424a88a11771071e36381df01462f0ca8a81c71619077e0ef8b8b0d8e0fac0f541df8506077c5e4428386ae0bbc00d41eb83d62c349098bc283d701b4a8a811f1785077e36386831a72028c58695151785071e5e481afa39a1fac4378399144a08b446586f31c8e006a04dc09b2549066e2e1834500cd047e077811f175a066c1c4801a8337047ca6d8bac82cb484c502411f81de3e3400d411786a6357a051c1c70145040624a8bae81df04045cd80ef038e2e5c08b95151605045e50c8b9901de2e745c8839902022e6c0e381af172d03be5cc8101173628640248b9701de2e42080c16500062e74080801a81db057408b811f01e203b4141819a82cb01245ce81df1606059400d41df97222e6450c8399035f12645c99421092a2e520b2d5150202000c5ce4101972e04045c840a3818a2f32019c0230efe012c15e401d8826028c04580b5024a006c44e9247100e09bc1a891490106119c0078b49065200cc1a28051085a2c14a8185130d02158200ac015003a0a5c3bf40a38116049405a811500361cac0ab80c9045e012401184dd066a0d4435f87a3050e426c3c68f97041a0a8c8bc8fb50bca01846d48ba9167e06bc168882d0146113c4278c69007904960648bab024a2c3c2899147072a006a092c08b022302d4402408b824a006c04580c9045e04443958ba91226245c54893d1063621245c2877903be2c1434c862d02ca48d409b8e850a260e742df882d075a1ffc42741df855209d4548801b28922e8c2918d7082232eac045c08b02222c3c54e88d50035022e0458111822247da045c1eb14ea022c00d41c7819203145d68bcb01df03bc00d40c9944e006c2f48a1a818b0314513801b143603242b687f1109a4ffa064c2311435031606280c91756077c00d8397038e451a0efc0c5153a2eac5e4902b12f9031614a80c5153607ac5d440c5852a08bc29f81df122e244c54893d11092211444188170036049418e80c5053a06bc99f88090b7e16ec37c866129ba17f43c78743260a35f41494295819208bc05a8295062a12cca9588510fe60a9c15b84771acd0ade1538b851a2e006a153c0b5046605244d18e20852b2ea418a80b5046608bc14a8b8b0292388403a89a301a2253214ac22f0cce0cfc9a140c981922c3c5868b0503bf0ebc117872527fe14448fb94db09521a2442286850d9618a41f640c98192484c5d440c9a4262eac48b8515122608bc00d839b28724b040ef85ff0dea1a8c46780c9173e1084149c493174109e690a8ba484e705140e8910d0d9109a6014817a84330e6428b821884c700a40f34251a0ee3eb477290f92109092e5618abd242629e2123d49d0d2621e46474243858648a416280d70c3e2992113c0c315ed08965148397143508065d38bc5128e2efa072c49301c906fe0df8950807b3d5c7a88e9b0ffe1d9c01e843a83eb0d4432e41e78826079c0fa81ff80a6164494e90a3003507e66a0865483eb079c20980531f0e3c9422e801b05f218dc2c8929d1ff212fc7fa41ed8e36321c5a1850f1929079e209902280cf019c345417782ee4dea0f1c2dd1f6d036e29080da83872d0c0d98b04836b32545d681b381ae15920d5c2f91cd9056652d8a530a1e282a07bc0e7080a056407b86108337034c9b94197844e1804abc418f88ba10b20c2c1270c5e15ec70b84290b8d049e37c861b024d0556121952a801b0034208414b826e16ba07dc0fb0e81051e726841b1e7104f6240849a821f106c85f40d9892a2eea063c2ff1e4902be0c6801a80e301c424780ae814b10fc24d4025891e06ca00bc02513d2005c4fd818913fe27cc7058731014a012450186a719c2006a052c0c713f9005e00d802513d2005c501839b018e27f44ff89eb0c3e138445988b713e6382c8e691f9214e1fc43f485ff0bfa207c87987d90a3212544fb80df245248b421780a5236a48344f882d325ad031e00b8a03004a27a490989f2802f01244fe80031402005c00d4025818e000c501802501b1031e00d802513fa005c50040258092280c00d89f3072e031c0878025027a27ec28589b9066a357c38a413d8a3a012450192d9210d031e0248a030d52043c4f8402593fe033c4fc810f13e2031c4f98499092a27d44fb83e90c3a04f44fd9249004a101c217847910421fcc0f3801926e104f628583a710fd043e8f980d9818e27cc95289fc818f27cc04dc39700350096203851d018d005e34180170136009424e84bb01b2043c57680ef159d043e04d8025093a1a0c25d845881b311644fc402581361cac01280d9045e043ca9591812156141457840d9802e27e42b989f2804b1a0c00b88491106036401289f92952357206cc683002e2bb42978d5c804b026c341801701de2b3c33280250cad005e0458147002e27a4544952b1092220c03d8eab14f1005e0a38155002e17dc09e811123ee052c012c1110e561a34443884d01b214142a040179d560b9c1728677002e00944354155903204f20a5c667156d051e09e809b103204f404d8111093a) (q (ReplayFast.packedGroup 6 0x215c02e407780ce12640338049000a004405f8077126a24dc5e68bb323e6049c0774077817e019c293823500ee012402c8011000a40ac0d787c30fe2207c3b887ed0f9608a400d83af10ae2ed408088eb14ce306445085ff013502fe0088005205606bc3e18a2723b6287204dc1dd24360c2a03bc0670092006c34a838923e603ba033c0590022001481581af0f861fb43bc815700ee006c0338b0b13b6026c3f680bf01920044002815700ee019c511885701b203b41d4807304fa493206cc011000a055c03b81af00ce24ac49787cb205608a400d83af1c8e159c75a86f90cc616fc10487951a521bfa064c011000a055c03b806711061f2c00d82a9178e0c745df8ebd05960484ac540bf802200140ab902b06b2003a04dc389072e03bc40c80ec80b3004402c80bf000a055c03b801b034e019c0758bb10f7624ac511902b035e1f0c3f8881f0ee208a4398849304562edc83e89e119aa165404d8d7c817f0044002944f00cd016600d83950022001481581af0f86012402c8a27126a24dc5e68495177650840bb40598092001400d811b072a004481581af0f861fc440f87710fda1de411487bb00b228a449c94c9176a125c5de8a670b2a35f4450937b013702ec05e814a80b3513c002c01b002206bc05f80db000a012434a80c90136088c02c409b803606bc502809b00bb1264583405981b60014024869500b2012451481af092a2ef424c94210141016606d800500921a5400d80c9035e1cc41a283bd0fde21dc24a8059143e204424c8a1c80b306bc3988345077a12543f887710fda1f2c3f483af0136126448d891f175e299c45081db00b20172064c049002206bc5138b0f179a0fe406c400580220014033cbc5024a028a002c01b002206bc1a2800512fa0322002c01b01b603ac1a2803f035e1cc41d78a23125e24ac5d88b0b121e0e543f687f10fd21f2c3b88005178e01642498bb720fa299c0ed805d817602f407b830a80b307c41a2890f0fd621bc3f687cb072a1cc42e88067131a17f42ff85bb035a06a4895830b0d4610c2002c6c701b62c2c00d80eb1762288c1a281af000a07bc2ca805c800b006c06d8b0b072a03ac5d88095000a03bc1d28e790d8e0d140d78a23125624bc01f805900bb124c5db4059921e1fc43b887ed0f961fa41ca83af14ce16540ed80bb017a03dc02c830301fa1d02002c6c700360d140d78a23121e1fa43ec87f1103e1dc406d8b0b072a03ac5d8892b125e00fc2498bb711d6299c60c8d7d11424dec02e85e10b3616fc002836a81d70d140d7873101d6510c3f8884d12ee398451140ebaa262c2a06dc0db00225454075811101db028c5e340ebaa2a006c00881af018a2f14511809b176202543c1820081b7006c00881af017f005c54e809b1526004403b815e813708b40cd40778116028a008c1af002208c403b829b023e01b404d80bf220221443f9801b072e4ab48a38016817f0044288809b80ee004414d811f00da2a7c04d91f680ef00440018077017e144458840bf8022144c03bc011000602fc00880030d2a451a008c01100ee036ca8a8bb081b700440d381af023a03ac078892f1256036c54c80ed022d049e0d381af11b203b63f887710fda1de4116819701da132206dc011019e0474075800306ae01b406d82ab17820e4428183c681e35454008c1af023a01dc001801b16d600440788b072842125458440f1802206bc08e822d00ee000c00d8b6b235a1fbc43b87eb10de1fc440f87710f0a1fb441780eb0e62048c7e6851704321b5c35286a302d206f42ff80bb03e21bd437680f10232246c48f920d0201046620d84ca802306bc08e822d00ee000c00d8b6b235a1fbc43b87eb10de1fc43b8878501d61cc4497892b17622c2c0918fcd0a2e1b5c35286a30dda439408c81bd0bfe16f405d80bd03e21e4407880790021047600d8a2301d6000c112811d002e049c2d08a04824f0d0c0b1411d8e7206bc39895152282281428c8123044622a451040eb80062f1c03b8003014228a40758a9f00fe06bc398831701370d0c00d4077824e000c03b809b023a006a093c00300ee026c0e88695228e14442898b1080ef06bc04d822d00ee000c2ec8731024e0d5c04a843d03a2233408a83e709322f1c5858399239a145c1ea904d0a6e1fc40f884930c52207c23f8bb6824f049c0afc4991531049e0d7801b047a04841a1807700061cc40078e1306a604d409d8b8f17122e1c1cb81630e7219cca9284db1e4a2c0496581d52a0613c208ec1af29b625f41cb8343153d026e00184991446026c5144117a55a006a05fc165145101de03b80bf0932288a03bc003070e06bc39894e70fd621bc0e38077074603bc35491190a064b6405f807700360e8c07781d1035e1cc41c394e70fda1f2c3bc822d15320d0c09090cb1b1a2efc08b8b8880ef126405f81af0e620e1ca7387f1103e01dc5c48353023a2a6400d83430ba9047633a835321fa176404a843d0c0605240b083f52246228c1f38d7d176d01de05f8003038e0e1c2098683061a01dc1ab8095087a1e8c1394077961624ac49781af0e62539c3f788770fe21e143f687d10ef208b454c811d0c72121419e813b02be02ec05e818300ee0eb4093874910c6466c3d48184838f02fc24c8bc6835f006c0d78bcb00922f0c0e38b0d296a000c5e441c7838e) (ReplayFast.packedGroup 6 0x155c8aa820527824d52043c7a303ea0d4c0154077808e3c1c797824f1c9101b67978f071be2392202bc06f0036002c02b82fb001d015e126804706e5002e03b87a300160d4c1a880770057141c096400b8f7e01bc00540119fb2409cac28ec8801701dc341801b0046042408a83870596011c126828b04ba4e9c3d1802b06b60c342b182b500020e8c0088413025a055c634824d1f6a011c6d790990f2e20943cd87d70f3a1d743ca85e700da021c492800b0132154430f805704061ee41a7942e8133419c9738fe4802309340118fb5000602640968c6902ae099405080471b5e42643ca85e70d060044036ce4100da39fa008c069010e080c0088c72813309340238fb51b5e42643ca85e7013101de05680770cad026669389af262226da03bc07704ea0a1c32180470d060d4c34d948f1d22435400f8a0f224a313c7468c69056a09340238e8d021901de15a80ad0cae093402384dd00de01dc67e838701460262038c0a3085a16d48b88471224601c486a8d5f048202ca051c2bb134102662098c69003601bc20980a3049a1a0c02380411f6a42643cb88250aa205ec04c80170002156406b853d15a501de1508643101602b41c38657049a011c26e805500de05ec32180b700ee011c05f407780d2011c1268acb00ee005a05fcc69013102f6565915915b902de74691c719fe22d486a80b70491028e126932b03f90266a788e7c80ef1564000406da622398a031c637000625d2023c2850036018c007807700da0bec178808d008e3fdc04687dd021222b2023c01b001e01b4023931b082609342c7809918d2028a04cd3a71a7e1e8a03bc063084e018c04a809900ee006c0318075001e09dc000852f158252a406b910b00f649cc05dc56515ed026603b80630bb21a0c15a801b001e0bc4209827700f631a48018ec3064e3eea03dd23f0fb901de031800f00360bfc2098c691e59018e981807b00ee011c0b9816f00c60ad404c8289011225e40798867014631a405d806b293502ee00d80ab85f60bc47fb40a38036003c17d82f11fe5026e15a800302e6051404c816f016a011c00d8089051225e40798867008a1b6410a84950912116c28d82651851018e03d807702de018c011824d0116026c15e805d005b011c044802d12f2041c066409b849a01ec03b808b04ee442c085808902e602d402380750262095c32b8417250a03440248e77148e11ac2b2895281170a240b7817300c6008c001911b02fa1e8c04582bd00ba05bc0b980b5008e0224016886703aa041c0ce8c40811702d43648899075501de03b82b5050a006c036800e80ef0a1403b801b001e0bc417f8f190036003c3df806c80ef09dc03d801b001e01b415082890f5a0bfc178911b000611bc011807718d21d5c2f68437264204e488b85cd0d9101de03b8f1706b64bda03dd31b059e09dc14282890036003c17d82ff1e4a01ec5708ac10eae41d499094c5242e1bc203dc01b050a003c17d82ff1e4a0ad41788f1919c60a24142938d06b609dca4790750046006c17d82ff1e4a0a8403b8c690eae10dc99040779d2a3cc4ac28f0c80db0bec0634067957e1c540d987b280bb026426b4059876a035c205401d87764dc442f40158a2a00541c98010802b1cbc06b83b50a2a4a2c008821d252a21140c380bd017603dc8ae40118c3e035c946821d1b0645fc2fe8031108a43cc16482c700b6449c9e68084800b0f9c0554001800200140088499173d00460088005000201248438bac8023004400080150b4204b200ac0010e72104c0028ba9143608dc1f58357092a0b345c2817f17421034525893317450046002800100922eb400d8011210e2ea43918a1b0b422c141108517073622a47a085191749004600a8005000214fc00840158242006a008c1c90246006a000c005002200041c380151756028c1d483a500362c149f380ee802b001400a800317590056008800500021b1c08f83a3160a006c0918011000a2ea43978a1b00021b1c08f83a3160a14541c3915d03e606041ed8ba52516211c4378849105e211400d89a90de63f4c24e9569061e2e82000c0150022000400280b90d8e047c062801b003a2a440368b05024643ba00ec01b000a02e4363811f018a1d1458280590cea0d4c87e864b1159005600880010d8e047c0628023002a007433a835321fa017403381d31192562413b8271212e0af4593905880cf19d41a990fd0c124aa4a598d3f00bf0064007405d800a006c54887e1160900760088001003600540028a91003a2e1202cc005170a006c00ec33902764e7a00ac01100020314363800506ae047c2508b05002a001400d82792ace4344227805e802b00040088005018a0d5c2508b051752286c945884b10ee211c4378849105e145411781570d061eb400d8277073626a40918e790dda0b6c08c8ba109262e7a000c011000a00540778bad0006022c092801b000200145d48a1b2a56212442388830f0201ec4988b85160a0d442504001800a00540088bad0036000c092808b1752286c48b80ef017254ac1528535108e03440fb80d301aa00043c0826712622e145828351054d00560028bad0022000c0458005024a006c50d8ba92a562124441807b170a0d4400a86890b72170c5cf8095029e09ac138801d031a23440f14011974e0016008800500b2019c03b8a05161e)))) (q (q (ReplayFast.packedGroup 6 0x2761ab924703020d441f383870346032ca4580012a0647ac1ec819109aa066463d83111679016e023801f004a025a023c01f025a0d4400f802902da172c028802b00921afc20e84d90c16201c9238113038900e60058e571f323e6c7a68ea11f263da47c883cd0c76040c060400d98a60032015c2d7003f00e400f827d066a002c0328efc803f011c00f908d00560a8c25c402b808e007c01c802b04fa006c151800b1f0a1b1c22980e31e7a0042023c01f007209f4015801b00b63d2c24c8239013a0d4c8228047291d027611c842d06b21cec19180a91a56540c04e83d08103002c020401f807200ac00f8049010208e4216827d00363d2c32182130522021404ecc531fc5021610d90d88103002c8468039005609f400d8f4b0083433c9ad401f807200ac216805b08f6010424c823901020d4c00f837925ed02061098d2b06b21ceca8193271f8e09ea020c00b007200ac13e801b1f0a3c6c02d827500160cd402084130cae1a0c03287f91dd500e6015827d00721ba4036c00b13ad00e601583ab00b601b401c83ab213612649c54039875600ac02d803900db0dd400f83530cad007e3218359291e4354507801f224900e602d83ab2136002c13e8335093200e202dc8b90cad00e64d2805a804b10b40128470805709f401c8591003600ac7a54039807209f413a82a108ba02ac03680030dc6124c042406d80c61644040809d00d902ae0058fac813b164424b8739206102061b2820b0101016e2ed8efe8073006c2c888b904fa00e494e8f4a8073018c2c891131172055c13e827508260ad4150910b00b60204371800b1c76104c20e808508e600e472d40858b222f9201cc00b1e9e02143aa875910021d8c6ff8f9f1dee3d7401c8ea2810344541d5405b801638ec72e8f011eaa3d8c7548fab047e016c04e83cd01f5011e6299408806b01a45068043167500467c3800b803600d400880810016011c126806f09ba02dc0fe82f118d2400a008c035003602ac1268035008e16e4145857f0102006c00582b51b5e42ec3ce87fd016e004400782f107ba39a2008c01b006a02042dc824d008e0a2c05b8023056a36bc85d879904a61e743fe8765054215fc05982f1008e36bc126884f25563f640088377204d02ce00d8035010216e41268047051602dc15a8daf001602cc341922520ae165c064842d22e225fc3fa40c980160e7c80240b3803600d404085b9049a011c14580b7056a36bc85d879d0ffa15fc00580b3018a054475e826d2246006c2dc80b700162b841cf815705c10316994842d12ad02de0058047049a104c1cf81be816733ec7f64081849a00d4023806f05160204126800b0b2202bc028806f016e09340058591015e011c32b8807248e0084096889d108209ba055c00b0156003a040c08100a2093401a804700de0a2c2c880b3016f000c014843703aa4d3446181e5068209ba059c00b008e195c5c086e300420bb431e4081806a006c00589010102003a01ac275050e006c0058047006a02dc15a803504ea0a1c00d800b008e02cc05bcda10036002c808801b018a002c023947908360bd480040b3806a09d414380b3017e032402381fb016602dc6348e7c81930a1c0fd803504ea02cc05f80b7019231a483040c998d2093c7e440b78826011c05b8e8c817f076437482d6816f111c09e40b3816e02cc00d40b78036002c1268ebf021e02da01ac461006a02fc2c881fb00160934064812d02ea230c6a68966819307ec005824d06ae05c405a80c79702491c8bc8eb70c7e08341c08966818b006c00580c5049e4042062c00b1f8a0bd47de40bf8036002c1268f4a806b00d48118051017e001e09681cf0926001a05fc03500a2408c0b880b50c16227475b80e4806b006c059828704ea00d405bc01b0016093475f824f1e1100d601a801b0826408c059c00b008e06ac727403588260a1c01a824d0016408c75f801a810f1a6c8184035810e104c20c800b2046006c126845d201e011c71d90bb0f32094c272857f00020e1c0318335089a161401a847301be18847e8847f04aa126ca72886910420d6402487f30d361a5c96c83ab12f6435c705835b02b2561487f4035808e093471d90bb0f2a3ab400d800b09ca00d417c8e971c0a3cda043c4132046018c143800b008e0d5c889845d062a272c05982a1008e093471d841303f6006c00580871faa3ecc24d844d08e63e9499988150f3e42642c18f49097e4202043c413089a021a059c04909224502043c00b0036093480780471c7607ec0db849b0d8e11cc07c82f9006b00d40fd800b049a09448098ec503824022005c6430016059c5934077868e50144b88dcb1cc2167a036c3ab25b6269202bc051027d00ae94e80032709002e00587a30016015c1a983510055002e0368057050e09d40438057219e002c00d807701333c9481e84c1208d021e005801b00da015c143827503f60cd4023824d06a6423432b8523010e01de1808c6900ed021e0328f2480db015c3218087008e015c143801b001651e412683011d1a07ec69384131f6a010484c87951d5a01b4867855300d6113c82284650a9a26bc46b81471e5501b602b81fb049a0a1c7da8047001651e402090990f2e20943cc82530f2a430400d83011d1a349c13a833500020c34192835300da421c92386570c0a3dfca8186810c3e) (ReplayFast.packedGroup 6 0x394438a8abf0f66035c3978e810266140c24984710e2e1af201bc009000e0ad4012801b084e09fc83582bb006e0e8c20392f71b46260201bc00b000e0024012906b084e024c0468145000609fc1d5819f00821b22015c00f00ea019a012c0070012000403a800f012a0374010d4a901ae02ec2974007855e001c0048049000600840008013001d0086004800700060e9401084130516003c012842d22e203142da8d5f0fe90096145817b000602b437182ed0ae9001e1578006803b2b3419b8aba800f0024003842d051645c42da9329003a009409683a31abe448a012c00b003a002432b9319028a0ad4003828b085a4ca431a871f0146078400083e7070e104c3298055002e124c27f85a70c860e8c0388503004a156446f8ad315b2236c00a8a7c804b005c06b8ae929462bd200ec00b0012195c98c81450036001c145842d265218d438f86750146078400083e7070e104c0ab817b05d2052408a8ffb0f9a1f2c40f87ed23d60f042498c7b131e293c63e8c81167a262c00a40078012195c15a801b04d200740288006803b002c2c88683003a4e14a7a8318803b002c3298e3b083a3ebc72d88611f39004e29782272951003663d8a4f018631f2004c28504fa002c00e8013007a0034004801b13ce156c015829b00861644012402b801600744f3800d00e6195a00ec27d0036002401e8013003a003414d80a1005600dc7da80cf00b500de0058e5100d21c8c1eb8f87072e2b2c6398121244d00ae00e85a10019007600580090026003400d827d04ea0374000801d1f6a396c7ca80370071007600580691f0e01cc84580a1072e011a009c01d001a0024015803d001609f44f3855b00861174009404391864d34aae80510b9630e42af886b081d004e00582b504fa156c4f3829b25721a6c2c8920b2b3207540318013110a103a00ec04300120034015827d070e00f400d82b50096140c8be80bd08ba048413a801c80970e8c14d804b00da230c23880a51126184a025d0231d9e4ae4005829b089a018c32d81b91f59010e00685a1005500f61ab8313001900ae00683a90cad003613e803d0096002400d833500560d4c000800b13ce11740058077001a279c0018f872346085405590d103da1b3423080430b5a2d1a015c03d0096000c01580091175012e01e802b0012006c13e804b00c2012411c800b00ee0d644f3855b00c63d2c321832308c201ac042406180360024015803d04fa09d403040778016408c4f340618096002c7c389e70b2207e4105836480970cd403480a7201a083c0248001006a0e54023ca4d130a261c0138c72807b00ac096803d009601841a9827d00060eac15080470d8642c44d280aa808f002c02389e680c309f401e804b001201241d582a100161ce402489e70ab6482cacc81d51bc2018c2c880130d82190c6d891ef189d012e005827d0056002419a80771df900f6005827d0056002401e86830b3e3c0c78080030016167c13e80690af60ad41d580a11d260d6c14c85fd224e1ebc41282750b8e1674775403d8016002413e802b06b209d4186859f1c8a3c0c7808eeb1be215ec3d282530cae1b1cabd82988057002c004802b009605b40b8803d04c6279c746804f0bd500f61ab827d066a0024034801b005600f401f910f000200d4008820f072a29344c2898718e6144c1db404b8056002400d804b00c2002c13e89e680c309f419a8009003600ac025827506a2000401a8061010e0a8c25c8f4a810f048c00e40618016002478a8f868097012c1ab81e68097002c0298f87201a000c0ff402b8016002413e802b02da05c402589e70ab601442f5404b856a09f40258fb500b7018413a803980163e5401c83dc80970024015817102da0ad413e85cb00a245e4aae8417026208342af82a1009617ac094404b8016354472d8faf1f623a9c7b08fa720f6128c7ce402b86ae002c015827d13ce00ac13e80090016156c32b859124161b8c36f8807248e1d6c80b4047924e15a4055402b86ae00ac885827d00d900f602489048057002c00d800904fa00ac1c38efd02464052015c049046e1bf432b401f809208dc78a86fd03cd00360058fb080130a1400680cf04fa104c004827500c2003400f8683001600aa00fc01f06b20bdc9a688070a0e35c4891403980163ebc72d823b1ea500ae7d78f530ff23e52012d3851e950026249800d04fa126400f827500120a6c1ef8086801339441ac841d00160c342098803031e35bc7538faf1f62396c7a98f9d29ea3eb47d180311e9e37c411f880d00120f242e481cd013e1ea407386290c5619943ae90c50e9203fc92b8137275d007e0ca81d122161e2a00ec00b1f6a38ec7228eeb1e063c047498ef504763dba006c01f001a012c24c84930e79003600f801d008e00ac02486bf004a04b40848193085a0d448ec90cf0ad6445c23d80b1001a025a012c01f025a007c01580490d7e0074012804704ea05b423d844f117a002c00d8003082609f47da8061248e055c02489671d0e00e41ee803d11fa36a2012c01f025a016c00f8047003a05b40b8835108f6009480f405b808e007423d84931fc211c2023c01f00a2105c13e801d003e04b40b88029018d007600f812d003e02fc0058047085a00ac0248387003e045400d83351d6e016c08386e306161f343e5881f0fda007404e83a50349)) (q (ReplayFast.packedGroup 6 0x9dc67180010756008c33a90fd078a0b7c83a93df226201da011cabf0f661c54a47890301ae43c4579821c8013008c003802900121ce411b856302fe443432384dc801300a400280090046006c29c8033000600b2019c02300060e1c01480231172045400381e1221a14e40a280010012006c00286c9059600ae034861f09ba012c12e87c90f9643cc3f6874f235a2932014c0090046006c003800504ee023c01587ad0052012411b91992a2a05e40a284b3201a1d8400840298012008c00d8007000a000c01480f5005b403400840298056001c259846f0046000c0a282770f5a00a47168827219e1b22014c005000e008c13b87ad0512000c015846f26064c640a2808f005200b40a0846c805b02043644029800a001c01182890006566471840098036001c01482770512023c007802b00ae001c259846f0046001415a82a1005a08cc453846d104e072c37e8009212900b6011800708de000c3d681450d92433c002930300ed00ae01180050136022a014c023117200a4012c06f00f5008e06e802b000a00f403a801b0046001c0448001005a00d400880f5201a083c01d86b9006601140124035800a00ac000910f007a01d400d8007070e00d4007803380d2453c1a281b3149900b601e80890056001400d802302de05ac05a804100220174806820f005a00ca020c03d02d600ac002910f011e09dc00080890036001c1c380352216042c00780b512ae453c1a281a1009a223c638402b807a01d400380010056013c02482372a2a11bc259800f02f20ee4020813508d6291c279861f01ae1c8c0998cd10442229402c80cb03123222027c02b0036001c007804f00af004417e8042809f001c01e8075000a0a2400782770002006c15a804f00ae258423581b3148d015e94f9152809f01d4007802300e6274c02785030279013e4b0846b043a291a015c0dd007a05ac0b782770002001414480750036008c003804f00ae0174016802a80af000400382a10055013e0b5832b266a53f407082dd0e26015c039402b801e0184015896108d6291c15f8564807b01bc0278007000a00f403d800b0b963ccc145403d800e0a2c01e8049046e10e471386ee807b001400d8007000200f4007404f800e05ea01ec069229e00f40618a5e807b01a48a78345001900d60348c770266297a012c001000e001478f8047036200d2006c0c3149900266918072800f07ec1438008800b01bc00680050c1a0024001802504fe00f40278007269a10dc4619539095e448a003c025007a0014306800904e2000404885932632045413f8007000600341eb8bef025a4a8c1e28437051e12640d381070e3e3944156800f029a2afc3d99227105a056c645403d800a1834012801b007a001c00180092a721dec320800f01320bf4171403d8036009414f82b1000a1834003800d0af209c413f80070006002498c9539051e054c8888739042a1b1437b800f1b960cdc1254025800a183400380030012003401281450126017c08a812d007a230c0ea8417025e52cc4b381d700d9017e012860d0012001413b8007015e017c2e6807680bf000c921403d884e0096002860d00060024006828b004a00f44619599269a09bc33a805f068100f6012800d0259009600d860d000e0024057864305160014001800d028a01c4008801306de4aa4593842d22e2142469f9328802751bc1cb839515190036002860d0012001c0a281d1001a00a4009827f053e44341c1825f0079004e002800d0c1a0024001931903a20514003809500021d4c0b084dd09320f9c994825d03c245b431a93a70e3e0e0c146801109263f446bd82430f7a21348c085110a262d6a006c60d00123772002c60d0012003435680130c1a006c006802504b20024138825b05620a7c56083a104fe14bca55806513ba124c4018005043d019602480e8804b183401240138c1a006c0068e0b000e00240098075084e003c56094ab0a5e000413b80d72152187c3b490f3058e0a3403286d50fba4a12032c18d118a01da009c60d001a002400080650932004a032c60d0012001c006812d00ca3c7a005c00b0ab501ee00589e680ef002c9ad4073801627ba038c00b0ca501b600591c080d7002c72c406180163d4a02dc00b1eed01560058f7480a3002c7c0404b80160c22023c00b1d39010e0058efc8073002c72a402b80163d82006c025000e002407a802b001a09fc14f817b221a09c400d8039007a0104969804328ba316c668404380360cec1a28f3519a1010600d8ac906762cb201ed04d207a0fc48274039a2a6497c99a400d8056001c00480f5004a104c04a8753051610b400080c50872003405c82a3002200e496984930b4d00e600d8247159208548d18d7b068a4d2406b8da52529003600d809508260a2c0628439085a0f9c00080f50b1e0a347e880110926003463f839516b100360008345001900ae003800901ea00941eb802b04fe05ec886811504e200042e58bef0cae454c363804924fa291c235895303c21cbc416851302b62cfa01bc337040500ae003800901ea37740288657082e491c0418eb708c2259a012c009001d001e0038009004a000c0a28277012a024c0008037025601ec8be86c9078a4b6401540378012001c00780250002025413b82b504fe01d41c38427006e00e400583c50c8609fc373935a8073) (q (ReplayFast.packedGroup 5 0x3c001801100260d0c6d5401395b20cdc5614011957e1c5406b827f002239e403f8013156e2b3c0a184950d5d004e38a827f1cf201fc55f9421092a0072008c39b042208d429391e0801b09c43bd83c48017001c0078009055e000c12c825b050209c400d829f05620acc13f800700160034008801315b20cdc1228ac2802701fc1a18a5a8023003400482af0006000400d80050022005c009839706de138c56a88db11be009a009c00d0022005c03c807d0002035c002800700120abc15982b1053e006c138828104b6096400581a71ca2000c826801309c62b5446f890327fe43ec30f85c102aa43a44228d59258a43cc3ec843503160db4164401380120abc1408271056209fc00382451b250046006800700120abc15982b1053e006c138828104b60964005827f00fe0532006c00700120abc15982b1053e006c138828104b60964005800304fe39e400680110fc60dba008c343192206d452d400d8012006c157827f1cf20bf400382b305620a7c138825b000209640058003072e00344818011002e06cc56a401194da04d44648066801b002413882b1055e001c3d986750662081c1e2400b800609fc00580111cf200342d14011a34635ec00982fd120613a2005c00304fe002c00891a300fe004a008c27f0006002c728800d00222b4c53e85150a8e0ae2008c0171ca21c9ca6d8d9329ce2bd417983a11b16110c573400d80fe057438a90f51e49002e73c8397234635ec1cd81c2801300140058007001200440028007001a002400585631572003a005c007000a0064037800b000e00240068049003200140108277001e1644074402180de158c981802a803300340048007000a006c0128289001e01cc00c8ac1092a459200cc739089100360048007000a0034014801195c2003a005c28b005a002a006c0210002001c0028019000600a403480a10022006c1cb800d18e500a60108007000a00ca00cc021001200040038005070e0ad400c803b157200d401c804700e200c4037868305164ca48118028807701bc015c28b2652002a00cc021000e00140048001070e006c019803500e204540a28e51000600ac165958904160414364800f003204ba01ac06913ea1564565403380de0a2c005807b005b018c799402980d62ae402a80510796016a011c52f13ba06cca55402180420024003801b00460014167402380ae003a010c0750002002400380230042003a011c009000a09dc6718007004600a41d1800f15724e341e240298046002400284330b3e010a011c277000a002467180750002001c007802307464e341e280668047001c0028009000601d400784330542) (ReplayFast.packedGroup 4 0xe003c006800904fe0abc003800b042e096412d8271053e0ac4159800500220004001801712ad004611b827f0eee3e82000c009055e09fc003800b042e001400d800d201a39e4050800104b2096c138829f05620acc008914f12ae0e84439844511fe45646384011807e001403481570d061eb4017803718e6261c4c2801516750036003800f001209fc15780070016085c12c800104b60a04138801b053e0ac4159800d0092000c01f81e70022004c00b896108d6334430f8a47119e526418389ab134e33742a54017a66a09841d0401380120abc001827f000e002c10b801b053e0d14a2e910d25a5004600482af04fe51e2006c00904fe0abc003800b042e0004140827100360a7c002800d042a4d240098011046e03749cd801f0e7206ec7464011807e00446bd4013868a0cdca3087ad1659004648191a31b4a00441cd8c95135a26c41db4011968623ec47b83b6801b0a0413f805328f1002e00280070012002c0078ab915c2000c006400b800e003c00880490016002412d8271000e03a2008c007001e394400580010012006c157852f004652ac4ee861f00fe233c56b88e711d2009ca6d8389158d002e00482590002006c15882af000e000c00582bb001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33530 : (runProg 6 (evenMask 217) (s33530,get4 s33530 0) p33530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h102 h104 h106 h108 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R (R Z7592 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4749 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1797,(R (R Z5541 u90 90) u96 96),Z1797,Z1797⟩,⟨(R Z2775 u22 22),(R (R Z6583 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z162 u20 20),Z3858,Z7840,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4913,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2004 104),(R Z5731 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3068,(R (R Z6851 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),Z4158,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1305,(R Z5089 u87 87),Z1305,Z1305⟩,⟨Z2347,(R (R Z6011 u44 44) u108 108),Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z7050,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4498,Z618,Z618⟩,⟨Z1496,(R (R Z5429 u87 87) u90 90),Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6256,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7235,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3688,(R (R Z7647 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R (R Z4808 u72 72) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1850 104),(R Z5576 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2826 63),Z6668,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3884,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4966 u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2086 42),Z5775,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3124,Z6907,Z3124,Z3124⟩⟩,⟨⟨(R u42 Z475 42),(R Z4332 u87 87),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1366,(R Z5111 u90 90),Z1366,Z1366⟩,⟨(R u102 Z2383 102),Z6080,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),Z7114,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4540 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1526 u22 22),(R (R Z5456 u87 87) u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2609 49),Z6404,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3498,Z7262,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R (R Z7700 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4827 u72 72) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5606 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6721,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3998 u72 72),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1142,Z4989,Z1142,Z1142⟩,⟨(R u42 Z2145 42),Z5831,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3165 127),Z6944,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4377 u90 90) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1404,(R Z5144 u96 96),Z1404,Z1404⟩,⟨(R (R Z2475 u40 40) u44 44),Z6132,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3319,(R (R Z7163 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z696,Z4585,Z696,Z696⟩,⟨(R Z1630 u24 24),(R Z5499 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2659,Z6455,Z2659,Z2659⟩,⟨Z3553,Z7343,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R (R Z7760 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z935,(R Z4867 u72 72),Z935,Z935⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5671,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z3019 63),Z6782,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4084,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,Z5019,Z1277,Z1277⟩,⟨Z2295,Z5915,Z2295,Z2295⟩,⟨(R u122 Z3215 122),Z7013,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4410 u90 90) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1455,Z5185,Z1455,Z1455⟩,⟨(R u113 Z2526 113),Z6188,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R (R Z7197 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z721,Z4716,Z721,Z721⟩,⟨(R u102 Z1751 102),(R Z5520 u90 90),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2706 49),Z6536,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3601,Z7442,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R (R Z7607 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R Z4756 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R Z5547 u90 90),Z1812,Z1812⟩,⟨(R (R Z2779 u22 22) u38 38),Z6590,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u84 Z175 84),Z3864,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4918 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2010 104),(R Z5745 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3092 u44 44) u58 58),(R (R Z6869 u44 44) u108 108),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4313 u87 87) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1313 u58 58),(R Z5094 u87 87),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2352,Z6019,Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4516 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,(R Z5439 u87 87),Z1501,Z1501⟩,⟨(R u113 Z2570 113),(R (R Z6276 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z7244,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,(R (R Z7655 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R (R Z4812 u72 72) u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1860,(R Z5580 u90 90),Z1860,Z1860⟩,⟨Z2860,(R (R Z6679 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z225 65),Z3903,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1108 86),(R Z4971 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u42 Z2093 42),(R Z5780 u120 120),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u63 Z3128 63),Z6914,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z496,(R Z4350 u87 87),Z496,Z496⟩,⟨Z1382,Z5115,Z1382,Z1382⟩,⟨Z2390,Z6088,Z2390,Z2390⟩,⟨(R u63 Z3269 63),Z7128,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,(R Z4546 u96 96),Z676,Z676⟩,⟨(R u86 Z1546 86),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2623 113),Z6412,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z7279,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,Z7719,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4838 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5628,Z1911,Z1911⟩,⟨(R u113 Z2955 113),Z6738,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4012 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1154 u24 24),Z5001,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),Z5853,(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨Z3185,Z6972,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z544 79),(R Z4381 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1413,Z5149,Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),Z6140,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3325,Z7170,Z3325,Z3325⟩⟩,⟨⟨Z704,(R Z4638 u120 120),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5506 u87 87) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2672 u20 20),(R (R Z6476 u44 44) u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3563,(R (R Z7357 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7771 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R Z941 u20 20),(R Z4894 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1967 102),Z5701,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3030 63),Z6808,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z364,Z4115,Z364,Z364⟩,⟨(R Z1285 u90 90),(R Z5033 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2314,Z5972,Z2314,Z2314⟩,⟨(R u122 Z3222 122),(R (R Z7029 u44 44) u108 108),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4417 u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1467,Z5189,Z1467,Z1467⟩,⟨(R u113 Z2530 113),Z6195,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7217,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z727 15),(R Z4733 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R Z5527 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R (R Z6549 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R (R Z7480 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R (R Z7624 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R Z4764 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5560 u90 90),Z1817,Z1817⟩,⟨(R u102 Z2796 102),(R (R Z6611 u44 44) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z182,Z3874,Z182,Z182⟩,⟨(R Z1044 u22 22),(R (R Z4955 u87 87) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2029,(R Z5749 u96 96),Z2029,Z2029⟩,⟨(R Z3096 u44 44),Z6881,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4322 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,(R Z5101 u87 87),Z1349,Z1349⟩,⟨(R u42 Z2360 42),Z6040,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3256 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z643,(R Z4524 u96 96),Z643,Z643⟩,⟨Z1507,(R (R Z5443 u87 87) u96 96),Z1507,Z1507⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6312,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3465,Z7249,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7674,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R (R Z4816 u72 72) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,(R (R Z5584 u90 90) u120 120),Z1885,Z1885⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6684 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3943,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4976 u90 90) u120 120),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2128,Z5785,Z2128,Z2128⟩,⟨(R u63 Z3140 63),Z6922,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4356 u87 87),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1392,Z5128,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6104,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z7135,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,(R Z4551 u96 96),Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5469 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R (R Z7285 u44 44) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,Z7727,(R u65 Z70 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4853 u72 72) u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5652,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u122 Z3002 122),Z6745,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z300,(R Z4034 u72 72),Z300,Z300⟩,⟨Z1241,(R Z5007 u96 96),Z1241,Z1241⟩,⟨(R Z2212 u44 44),(R Z5867 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3199 u58 58),Z6988,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4392 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1428 84),Z5155,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2509 49),(R (R Z6152 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3331,Z7180,Z3331,Z3331⟩⟩,⟨⟨Z710,Z4695,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5510 u90 90) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2683 84),Z6503,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3575,(R (R Z7389 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R (R Z7788 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4899 u72 72),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u102 Z1975 102),(R Z5712 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3049 127),Z6819,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4135 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1290,(R Z5048 u120 120),Z1290,Z1290⟩,⟨Z2327,Z5988,Z2327,Z2327⟩,⟨(R u63 Z3235 63),Z7041,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z603,(R Z4426 u96 96),Z603,Z603⟩,⟨Z1478,(R (R Z5419 u87 87) u90 90),Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R (R Z6214 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z7225,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),(R Z4739 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1774,(R Z5531 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2739 113),Z6554,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,Z7576,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R (R Z7638 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R (R Z4801 u72 72) u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1828,(R Z5564 u90 90),Z1828,Z1828⟩,⟨Z2806,Z6624,Z2806,Z2806⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨(R u86 Z1058 86),(R Z4962 u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5763,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u122 Z3108 122),Z6898,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z465,(R (R Z4328 u87 87) u96 96),Z465,Z465⟩,⟨Z1356,(R Z5105 u90 90),Z1356,Z1356⟩,⟨(R u102 Z2376 102),Z6056,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3260 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4536 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R (R Z5451 u87 87) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2596 49),(R (R Z6332 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,Z7254,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R (R Z7680 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4822 u72 72) u90 90),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1894 u38 38),(R Z5598 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2930 49),Z6703,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z247,(R Z3978 u72 72),Z247,Z247⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4981,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2134 u106 106),Z5823,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),Z6934,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4365 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1397,Z5137,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6124,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),Z7149,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z692,Z4572,Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5485 u87 87) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6442,Z2647,Z2647⟩,⟨Z3539,Z7321,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R (R Z7743 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z4857 u72 72) u96 96),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u102 Z1957 102),(R Z5661 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z6755,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4062 u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,(R Z5011 u96 96),Z1259,Z1259⟩,⟨(R Z2237 u108 108),Z5871,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3203 u58 58),(R (R Z6996 u44 44) u108 108),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z567,(R Z4405 u90 90),Z567,Z567⟩,⟨(R (R Z1443 u90 90) u96 96),Z5170,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),Z6162,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,Z7191,Z3353,Z3353⟩⟩,⟨⟨Z716,Z4708,Z716,Z716⟩,⟨(R u42 Z1726 42),(R Z5516 u90 90),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u84 Z2693 84),Z6519,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3589,Z7424,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z148,Z3830,(R (R Z7809 u44 44) u108 108),Z148⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4908,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1998 u40 40),(R Z5716 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3057 127),(R (R Z6834 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4146 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,Z5053,Z1296,Z1296⟩,⟨Z2342,Z5994,Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z7045,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4470 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1491,(R (R Z5425 u87 87) u90 90),Z1491,Z1491⟩,⟨Z2541,Z6220,Z2541,Z2541⟩,⟨Z3434,Z7230,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z737 15),(R Z4745 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1788,(R (R Z5537 u90 90) u96 96),Z1788,Z1788⟩,⟨Z2750,Z6562,Z2750,Z2750⟩,⟨Z3633,Z7584,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7594,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R Z4750 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,(R Z5543 u90 90),Z1799,Z1799⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6584 u44 44) u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z164 u20 20),Z3860,(R (R Z7843 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),Z4915,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2006 104),(R Z5739 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3071,Z6852,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4170,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1309,(R Z5090 u87 87),Z1309,Z1309⟩,⟨Z2348,(R (R Z6012 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7051,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4502 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1497,(R (R Z5430 u87 87) u90 90),Z1497,Z1497⟩,⟨(R u49 Z2548 49),Z6260,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,Z7236,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3699,Z7648,(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R (R Z4809 u72 72) u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1851 104),(R Z5577 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2846 127),(R (R Z6674 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3885,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4967 u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2087 42),(R Z5776 u120 120),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3125 63),Z6908,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4338 u87 87),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1370,(R (R Z5112 u90 90) u120 120),Z1370,Z1370⟩,⟨Z2384,(R (R Z6082 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u63 Z3266 63),Z7116,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4542 u96 96) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),(R (R Z5458 u87 87) u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2610 49),Z6407,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R (R Z7267 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7701,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4828 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5607 u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z6726 u44 44) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4002 u72 72),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1150 u24 24),Z4990,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2154 42),(R Z5832 u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3166 127),Z6961,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4378 u90 90) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1406,(R (R Z5145 u96 96) u120 120),Z1406,Z1406⟩,⟨(R (R Z2476 u40 40) u44 44),Z6135,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3320,(R (R Z7164 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z697,Z4587,Z697,Z697⟩,⟨(R Z1631 u24 24),(R (R Z5503 u87 87) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2664,Z6456,Z2664,Z2664⟩,⟨Z3555,Z7345,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R (R Z7761 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z936,(R Z4879 u72 72),Z936,Z936⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5681,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3023 63),Z6783,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4106,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z5020,Z1280,Z1280⟩,⟨Z2300,Z5954,Z2300,Z2300⟩,⟨(R u122 Z3216 122),Z7014,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4412 u90 90) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1456,Z5186,Z1456,Z1456⟩,⟨(R u113 Z2527 113),Z6191,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z7199,Z3375,Z3375⟩⟩,⟨⟨Z722,(R Z4722 u120 120),Z722,Z722⟩,⟨(R u102 Z1757 102),(R (R Z5521 u90 90) u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2707 49),Z6538,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,(R (R Z7448 u44 44) u108 108),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,Z7609,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R Z4757 u72 72) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R (R Z5548 u90 90) u120 120),Z1813,Z1813⟩,⟨(R u102 Z2787 102),Z6596,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z176,Z3866,Z176,Z176⟩,⟨(R u84 Z1020 84),Z4919,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2013 104),(R Z5746 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3093 u58 58),(R (R Z6874 u44 44) u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4314 u87 87) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1314 u58 58),(R Z5098 u87 87),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u42 Z2354 42),Z6023,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3253 127),Z7071,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4521 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1503,(R (R Z5440 u87 87) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2571 113),Z6280,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3462,Z7245,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7657,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R (R Z4813 u72 72) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1863 104),(R (R Z5581 u90 90) u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2870,(R (R Z6680 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z226 65),(R Z3915 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1111 86),(R Z4973 u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2099,Z5782,Z2099,Z2099⟩,⟨(R u63 Z3136 63),Z6915,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4353 u87 87),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1388,(R Z5116 u96 96),Z1388,Z1388⟩,⟨(R u102 Z2394 102),Z6090,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),Z7129,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z679,(R Z4547 u96 96),Z679,Z679⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5462 u87 87) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2624 113),Z6414,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,Z7280,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R (R Z7723 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4844 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5643,Z1923,Z1923⟩,⟨(R u113 Z2956 113),Z6739,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4018 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1235,(R Z5002 u96 96),Z1235,Z1235⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R Z5863 u120 120),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨Z3186,(R (R Z6977 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z545 79),(R Z4383 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1415 u20 20),Z5152,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u104 Z2494 104),Z6148,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3326,Z7177,Z3326,Z3326⟩⟩,⟨⟨Z707,Z4678,Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5507 u87 87) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2673 u20 20),Z6488,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3566,(R (R Z7365 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R (R Z7782 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u84 Z951 84),(R (R Z4895 u72 72) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1968 102),Z5704,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3031 63),Z6809,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4130 u87 87),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1286 u90 90),Z5034,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2318,Z5978,Z2318,Z2318⟩,⟨Z3227,Z7037,Z3227,Z3227⟩⟩,⟨⟨Z593,(R Z4418 u90 90),Z593,Z593⟩,⟨Z1468,(R Z5191 u120 120),Z1468,Z1468⟩,⟨(R u113 Z2531 113),Z6196,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,Z7218,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4736 u72 72) u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1771,(R Z5528 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2727 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,Z7567,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R (R Z7625 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R (R Z4765 u72 72) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,(R Z5561 u90 90),Z1818,Z1818⟩,⟨(R u86 Z2797 86),(R (R Z6612 u44 44) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u84 Z183 84),Z3875,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1046 u22 22),(R Z4956 u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5750 u96 96) u120 120),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z3097 u44 44) u58 58),Z6884,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨Z455,(R (R Z4325 u87 87) u96 96),Z455,Z455⟩,⟨Z1350,(R Z5102 u90 90),Z1350,Z1350⟩,⟨(R u42 Z2361 42),Z6044,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3257 127),Z7079,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4530 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z5444 u87 87),Z1510,Z1510⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6328,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3467,Z7251,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7676,(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R (R Z4818 u72 72) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1886,(R (R Z5585 u90 90) u120 120),Z1886,Z1886⟩,⟨Z2912,Z6690,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),(R Z3973 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4977 u90 90),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5786 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),Z6924,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4358 u87 87) u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1393,Z5134,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6108,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,(R Z4552 u96 96),Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5471 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z7287,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,Z7728,(R u65 Z71 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4854 u72 72) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5653 u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6746,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4036 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1242,(R Z5008 u96 96),Z1242,Z1242⟩,⟨(R Z2214 u44 44),Z5868,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3200 u58 58),Z6989,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4400 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1429 84),Z5156,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2510 49),Z6155,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3341,(R (R Z7183 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z713,Z4696,Z713,Z713⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5511 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2687,(R (R Z6514 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3579,Z7412,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z139,Z3827,(R (R Z7789 u44 44) u108 108),Z139⟩,⟨(R u84 Z998 84),(R Z4900 u72 72),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,(R Z5713 u96 96),Z1977,Z1977⟩,⟨(R u127 Z3050 127),Z6820,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4136 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,Z5050,Z1291,Z1291⟩,⟨Z2328,Z5990,Z2328,Z2328⟩,⟨(R u63 Z3237 63),Z7042,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z605,Z4432,Z605,Z605⟩,⟨Z1479,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1479,Z1479⟩,⟨(R u113 Z2537 113),(R (R Z6215 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,Z7227,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4740 u72 72) u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1782,(R (R Z5532 u90 90) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2743 113),Z6556,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,Z7578,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,Z7639,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,(R Z5565 u90 90),Z1834,Z1834⟩,⟨(R u63 Z2811 63),(R (R Z6654 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3881,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1059 86),(R (R Z4963 u87 87) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z5764,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u122 Z3110 122),Z6901,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z471,(R Z4329 u87 87),Z471,Z471⟩,⟨Z1357,(R Z5107 u90 90),Z1357,Z1357⟩,⟨Z2377,Z6060,Z2377,Z2377⟩,⟨(R u127 Z3261 127),Z7104,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4537 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5452 u87 87),Z1519,Z1519⟩,⟨(R u49 Z2597 49),Z6336,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,Z7255,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z7683,(R u1 Z41 1)⟩,⟨Z811,(R (R (R Z4823 u72 72) u90 90) u120 120),Z811,Z811⟩,⟨(R Z1896 u38 38),(R Z5600 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),Z6713,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,(R (R Z3990 u72 72) u87 87),Z249,Z249⟩,⟨(R u86 Z1121 86),Z4983,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2135,Z5824,Z2135,Z2135⟩,⟨(R u127 Z3162 127),Z6936,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4374 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1398,(R Z5138 u96 96),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6127,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7158 u44 44) u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z693,Z4574,Z693,Z693⟩,⟨(R Z1627 u24 24),(R Z5486 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,Z6444,Z2652,Z2652⟩,⟨Z3540,Z7322,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R (R Z7754 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R Z4858 u72 72) u96 96),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u102 Z1959 102),(R Z5662 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),(R (R Z6759 u44 44) u108 108),(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4077 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1260,Z5016,Z1260,Z1260⟩,⟨(R Z2238 u108 108),(R Z5872 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z3208 122),Z6998,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z573,(R Z4406 u90 90),Z573,Z573⟩,⟨Z1447,Z5171,Z1447,Z1447⟩,⟨(R u49 Z2522 49),Z6163,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3355,Z7192,Z3355,Z3355⟩⟩,⟨⟨Z718,(R Z4710 u120 120),Z718,Z718⟩,⟨(R u42 Z1727 42),(R Z5517 u90 90),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R Z2694 u120 120),Z6527,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3591,(R (R Z7429 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z152,Z3831,(R (R Z7834 u44 44) u108 108),Z152⟩,⟨(R u84 Z1006 84),Z4909,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1999 u40 40),(R Z5728 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3061 127),Z6835,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4147 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1299,(R Z5054 u120 120),Z1299,Z1299⟩,⟨Z2343,Z5998,Z2343,Z2343⟩,⟨(R u63 Z3242 63),Z7047,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4476,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1492,(R (R Z5426 u87 87) u90 90),Z1492,Z1492⟩,⟨(R u49 Z2542 49),Z6222,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,Z7232,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z738 15),(R Z4746 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1789,(R (R Z5538 u90 90) u96 96),Z1789,Z1789⟩,⟨Z2753,Z6563,Z2753,Z2753⟩,⟨Z3635,Z7585,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R (R Z7600 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R Z4753 u72 72) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,(R Z5545 u90 90),Z1800,Z1800⟩,⟨(R (R Z2777 u22 22) u38 38),Z6586,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z165 u20 20),Z3861,(R (R Z7844 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4916,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2007 104),(R Z5743 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3080,Z6854,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),Z4174,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1311 u58 58),(R (R Z5091 u87 87) u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u42 Z2349 42),Z6014,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3250 127),Z7057,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4513 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1499,(R (R Z5432 u87 87) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z7238,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3701,Z7649,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1856 104),(R (R Z5578 u90 90) u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2849 127),(R (R Z6675 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4968 u90 90) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2089 42),Z5778,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3126 63),Z6909,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z480,(R Z4340 u87 87),Z480,Z480⟩,⟨Z1371,(R Z5113 u90 90),Z1371,Z1371⟩,⟨(R u102 Z2388 102),(R (R Z6083 u44 44) u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3267 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,(R (R Z4544 u96 96) u120 120),Z669,Z669⟩,⟨(R u86 Z1535 86),(R (R Z5459 u87 87) u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2621 113),Z6408,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3501,Z7269,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R (R Z7707 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4833 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1905 102),Z5615,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2952 113),Z6731,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4006 u72 72) u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1151 u24 24),(R Z4991 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),Z5833,(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨Z3175,(R (R Z6966 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4379 u90 90) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1407,(R Z5146 u96 96),Z1407,Z1407⟩,⟨(R Z2477 u44 44),Z6136,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3321,(R (R Z7165 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z702,Z4630,Z702,Z702⟩,⟨Z1659,(R Z5504 u87 87),Z1659,Z1659⟩,⟨(R Z2670 u20 20),(R (R Z6473 u44 44) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3557,(R (R Z7348 u44 44) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,Z7763,(R u65 Z117 65)⟩,⟨(R Z938 u20 20),(R (R Z4880 u72 72) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5683,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z6788 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4110 u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1282 u90 90),Z5031,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2303,Z5960,Z2303,Z2303⟩,⟨(R u122 Z3220 122),(R (R Z7027 u44 44) u108 108),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4413 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1464,(R Z5187 u120 120),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6192,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7215,Z3378,Z3378⟩⟩,⟨⟨Z723,(R Z4724 u120 120),Z723,Z723⟩,⟨(R Z1762 u106 106),(R Z5522 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2713 49),Z6539,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3604,Z7450,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R (R Z7618 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4758 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R Z5549 u90 90),Z1814,Z1814⟩,⟨(R u86 Z2788 86),Z6607,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u84 Z177 84),Z3868,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨Z2015,(R (R Z5747 u96 96) u120 120),Z2015,Z2015⟩,⟨(R (R Z3094 u44 44) u58 58),(R (R Z6875 u44 44) u108 108),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4315 u87 87) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5099 u87 87) u120 120),Z1341,Z1341⟩,⟨(R u42 Z2355 42),Z6024,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3254 127),Z7072,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4522 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1504,(R Z5441 u87 87),Z1504,Z1504⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6288,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3463,Z7246,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R (R Z7662 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),(R (R Z4814 u72 72) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1868 u108 108),(R Z5582 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2880 u40 40),(R (R Z6682 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3930 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1112 86),(R Z4974 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2109,(R Z5783 u120 120),Z2109,Z2109⟩,⟨(R u63 Z3137 63),Z6917,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4354 u87 87),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1389,Z5126,Z1389,Z1389⟩,⟨(R Z2397 u106 106),Z6096,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3271 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z680,(R Z4549 u96 96),Z680,Z680⟩,⟨Z1553,(R (R Z5463 u87 87) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2632 113),Z6415,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R (R Z7283 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R (R Z7724 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z864,(R (R Z4849 u72 72) u96 96),Z864,Z864⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5648,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2958 113),Z6740,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4030 u72 72),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1236,(R Z5004 u96 96),Z1236,Z1236⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨Z3197,Z6979,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),(R Z4384 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1418 u20 20),Z5153,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u104 Z2495 104),(R (R Z6150 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3327,Z7178,Z3327,Z3327⟩⟩,⟨⟨Z708,(R Z4682 u120 120),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5508 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,Z6495,Z2681,Z2681⟩,⟨Z3569,(R (R Z7383 u44 44) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,Z7783,(R u65 Z128 65)⟩,⟨(R u84 Z952 84),(R Z4896 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1969 102),Z5707,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3037 63),(R (R Z6813 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4133 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,(R Z5044 u120 120),Z1287,Z1287⟩,⟨Z2319,Z5980,Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z7038,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z594,(R Z4419 u90 90),Z594,Z594⟩,⟨Z1470,Z5192,Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6212,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R (R Z7222 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4737 u72 72) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1772,(R (R Z5529 u90 90) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2731 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,Z7568,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7627,(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R Z4767 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1821,(R Z5562 u90 90),Z1821,Z1821⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6615,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u84 Z187 84),Z3878,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1048 u22 22),(R Z4958 u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5751 u96 96) u120 120),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u122 Z3099 122),Z6891,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z459,(R (R Z4326 u87 87) u96 96),Z459,Z459⟩,⟨Z1351,(R Z5103 u90 90),Z1351,Z1351⟩,⟨Z2364,Z6050,Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z7096,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4532 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,(R Z5446 u87 87),Z1512,Z1512⟩,⟨(R u113 Z2577 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3488,(R (R Z7252 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R (R Z7678 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),(R (R Z4820 u72 72) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),(R Z5586 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2926 49),Z6695,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3974 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4978 u90 90),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2131 u106 106),(R Z5787 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),Z6929,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4361 u87 87),Z512,Z512⟩,⟨Z1394,(R Z5135 u120 120),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6112,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z7142,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,Z4568,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5472 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,Z7290,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z87,Z3767,(R (R Z7736 u44 44) u108 108),Z87⟩,⟨(R Z888 u20 20),(R (R Z4855 u72 72) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1955 102),(R Z5659 u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6752,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4038 u72 72) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1247,(R (R Z5009 u96 96) u120 120),Z1247,Z1247⟩,⟨Z2229,(R Z5869 u120 120),Z2229,Z2229⟩,⟨Z3201,Z6990,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),(R Z4402 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1430,Z5166,Z1430,Z1430⟩,⟨(R u49 Z2511 49),Z6156,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z7185,Z3351,Z3351⟩⟩,⟨⟨Z714,(R Z4698 u120 120),Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5513 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2688 84),(R (R Z6515 u44 44) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3581,Z7420,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z141,Z3828,Z7794,Z141⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4906 u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1989,(R (R Z5714 u96 96) u120 120),Z1989,Z1989⟩,⟨(R u127 Z3051 127),(R (R Z6824 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,⟨Z1293,(R Z5051 u120 120),Z1293,Z1293⟩,⟨Z2338,Z5991,Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z7043,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z612,Z4454,Z612,Z612⟩,⟨Z1480,(R (R Z5421 u87 87) u90 90),Z1480,Z1480⟩,⟨(R u113 Z2538 113),(R (R Z6216 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7228,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R Z4741 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1786,(R (R Z5534 u90 90) u96 96),Z1786,Z1786⟩,⟨(R u113 Z2744 113),Z6558,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,Z7582,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7643,(R u65 Z24 65)⟩,⟨Z758,(R (R Z4803 u72 72) u87 87),Z758,Z758⟩,⟨(R u104 Z1845 104),(R Z5573 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2814 63),(R (R Z6655 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1075 u87 87),(R Z4964 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2083,(R Z5765 u120 120),Z2083,Z2083⟩,⟨(R u122 Z3112 122),Z6905,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4330 u87 87),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1361,(R Z5109 u90 90),Z1361,Z1361⟩,⟨Z2378,Z6062,Z2378,Z2378⟩,⟨(R u127 Z3263 127),Z7107,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4538 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1524 u22 22),(R Z5453 u87 87),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2598 49),Z6338,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R (R Z7260 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R (R Z7692 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4824 u72 72) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5604 u96 96),Z1897,Z1897⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6714,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z258,(R (R Z3994 u72 72) u90 90),Z258,Z258⟩,⟨(R u86 Z1127 86),Z4987,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u42 Z2141 42),Z5827,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3163 127),Z6937,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4375 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,(R Z5140 u96 96),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6128,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩,⟨⟨Z694,(R Z4580 u120 120),Z694,Z694⟩,⟨(R Z1628 u24 24),(R Z5487 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2653,Z6451,Z2653,Z2653⟩,⟨Z3542,(R (R Z7327 u44 44) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,Z7756,(R u1 Z92 1)⟩,⟨Z917,(R (R Z4865 u72 72) u120 120),Z917,Z917⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5668,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z6761,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4078 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1273,Z5017,Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z5883,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3209 122),Z6999,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z579,(R Z4407 u90 90),Z579,Z579⟩,⟨Z1452,Z5183,Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6164,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7193,Z3357,Z3357⟩⟩,⟨⟨Z719,(R Z4712 u120 120),Z719,Z719⟩,⟨(R Z1735 u38 38),(R (R Z5518 u90 90) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,Z6534,Z2700,Z2700⟩,⟨Z3595,Z7440,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z154,Z3832,(R (R Z7835 u44 44) u108 108),Z154⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4910 u96 96),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2001 u40 40),(R (R Z5729 u96 96) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3062 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4148 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1300,(R Z5055 u120 120),Z1300,Z1300⟩,⟨Z2344,Z6008,Z2344,Z2344⟩,⟨(R u63 Z3244 63),(R (R Z7048 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4482,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1494,(R (R Z5427 u87 87) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2544 49),Z6228,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3445,(R (R Z7233 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z739 15),(R Z4747 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1791,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1791,Z1791⟩,⟨Z2755,Z6564,Z2755,Z2755⟩,⟨Z3639,Z7586,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7602,(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R (R Z4754 u72 72) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z5546 u90 90),Z1808,Z1808⟩,⟨(R (R Z2778 u22 22) u38 38),Z6588,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z167 u20 20),Z3863,(R (R Z7846 u44 44) u108 108),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4917,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2009 104),(R (R Z5744 u96 96) u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3089,(R (R Z6858 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z437 65),(R Z4178 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1312 u58 58),(R Z5092 u87 87),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2351,Z6018,Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z7058,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4515 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R Z5437 u87 87),Z1500,Z1500⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6275 u44 44) u108 108),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3458,(R (R Z7243 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,Z7650,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R (R Z4811 u72 72) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1857 104),(R Z5579 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6676 u44 44) u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3895 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1107 86),(R Z4969 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u42 Z2090 42),Z5779,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3127 63),(R (R Z6912 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z486,(R Z4346 u87 87),Z486,Z486⟩,⟨Z1381,(R Z5114 u90 90),Z1381,Z1381⟩,⟨(R u102 Z2389 102),(R (R Z6084 u44 44) u108 108),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3268 63),Z7125,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,(R Z4545 u96 96),Z671,Z671⟩,⟨Z1536,(R (R Z5460 u87 87) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2622 113),Z6410,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3503,(R (R Z7278 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R (R Z7718 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),Z5616,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2953 113),Z6737,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4008 u72 72) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1153 u24 24),Z5000,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),Z5834,(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨Z3177,Z6968,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4380 u90 90) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1410,(R Z5147 u96 96),Z1410,Z1410⟩,⟨(R Z2478 u40 40),Z6139,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,Z7167,Z3324,Z3324⟩⟩,⟨⟨Z703,Z4634,Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5505 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u20 20),(R (R Z6474 u44 44) u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3559,Z7351,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,Z7766,(R u65 Z118 65)⟩,⟨(R Z940 u20 20),(R Z4889 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5699 u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z3025 63),Z6807,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,Z4113,Z354,Z354⟩,⟨(R Z1283 u90 90),Z5032,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2304,Z5971,Z2304,Z2304⟩,⟨(R u122 Z3221 122),(R (R Z7028 u44 44) u108 108),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4415 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1465,Z5188,Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6194,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7216,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z726 15),(R Z4726 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z5526 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2718 49),Z6548,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3613,(R (R Z7463 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R (R Z7623 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z4763 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R Z5550 u90 90),Z1815,Z1815⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z6610 u44 44) u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u84 Z181 84),Z3873,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1038,(R (R Z4952 u87 87) u90 90),Z1038,Z1038⟩,⟨Z2016,(R Z5748 u96 96),Z2016,Z2016⟩,⟨(R (R Z3095 u44 44) u58 58),(R (R Z6876 u44 44) u108 108),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4318 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R Z5100 u87 87),Z1343,Z1343⟩,⟨Z2358,Z6032,Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z7074,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4523 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,(R Z5442 u87 87),Z1506,Z1506⟩,⟨(R u113 Z2573 113),Z6310,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,Z7248,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R (R Z7673 u44 44) u108 108),Z35⟩,⟨(R u15 Z767 15),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z5583 u90 90),Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6683 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3931 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4975 u90 90),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2125,Z5784,Z2125,Z2125⟩,⟨(R u63 Z3139 63),Z6921,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4355 u87 87),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1390,(R Z5127 u96 96),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6103,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z7134,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z683,(R Z4550 u96 96),Z683,Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5465 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6418,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R (R Z7284 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R (R Z7725 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4851 u72 72) u96 96),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5650 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u122 Z2992 122),(R (R Z6743 u44 44) u108 108),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4032 u72 72),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1238,(R Z5006 u96 96),Z1238,Z1238⟩,⟨Z2203,Z5865,Z2203,Z2203⟩,⟨(R Z3198 u58 58),(R (R Z6987 u44 44) u108 108),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4390 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1419 u20 20),(R Z5154 u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2503 u108 108),(R (R Z6151 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3328,Z7179,Z3328,Z3328⟩⟩,⟨⟨Z709,Z4694,Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5509 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2682 84),Z6496,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3572,(R (R Z7388 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R (R Z7787 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z969 u87 87),(R Z4897 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u102 Z1970 102),(R Z5709 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3045 127),Z6815,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4134 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1289,Z5047,Z1289,Z1289⟩,⟨Z2326,Z5984,Z2326,Z2326⟩,⟨(R u63 Z3233 63),Z7040,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z602,(R Z4420 u90 90),Z602,Z602⟩,⟨Z1471,(R (R Z5418 u87 87) u90 90),Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R (R Z6213 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7224,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),(R Z4738 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1773,(R Z5530 u90 90),Z1773,Z1773⟩,⟨(R u113 Z2738 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R (R Z7573 u44 44) u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z7633,(R u65 Z21 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1822,(R (R Z5563 u90 90) u120 120),Z1822,Z1822⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6618,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R Z189 u72 72),Z3879,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u86 Z1057 86),(R Z4961 u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z2061 104),(R Z5752 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 Z3101 122),(R (R Z6896 u44 44) u108 108),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4327 u87 87) u96 96),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1355,(R (R Z5104 u90 90) u96 96),Z1355,Z1355⟩,⟨(R u42 Z2367 42),Z6052,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3259 127),Z7097,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4534 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,(R Z5450 u87 87),Z1513,Z1513⟩,⟨Z2594,(R (R Z6331 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3489,Z7253,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z7679 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R (R Z4821 u72 72) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1893 u38 38),(R Z5587 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2927 49),Z6702,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z244,(R Z3975 u72 72),Z244,Z244⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4980 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2133 u106 106),Z5788,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),Z6930,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4363 u87 87),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1395,Z5136,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6120,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,Z4570,Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5484 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6434,Z2645,Z2645⟩,⟨Z3536,Z7296,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,Z7739,(R u1 Z89 1)⟩,⟨(R Z889 u22 22),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u102 Z1956 102),(R (R Z5660 u96 96) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6754,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4046 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1254,(R Z5010 u96 96),Z1254,Z1254⟩,⟨(R Z2236 u108 108),(R Z5870 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3202 u58 58),Z6993,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z565,(R Z4404 u90 90),Z565,Z565⟩,⟨(R u84 Z1440 84),Z5168,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2514 49),Z6159,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z7186,Z3352,Z3352⟩⟩,⟨⟨Z715,Z4706,Z715,Z715⟩,⟨Z1712,(R Z5515 u90 90),Z1712,Z1712⟩,⟨(R u84 Z2689 84),(R (R Z6516 u44 44) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3585,Z7423,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z146,Z3829,(R (R Z7808 u44 44) u108 108),Z146⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4907 u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1990,(R Z5715 u96 96),Z1990,Z1990⟩,⟨(R u127 Z3056 127),Z6826,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4145 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1294,Z5052,Z1294,Z1294⟩,⟨Z2339,Z5992,Z2339,Z2339⟩,⟨(R u63 Z3239 63),Z7044,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4458 u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1490,(R (R Z5423 u87 87) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6219,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,Z7229,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R Z4743 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,(R (R Z5536 u90 90) u96 96),Z1787,Z1787⟩,⟨(R u113 Z2745 113),Z6559,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,(R (R Z7583 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7646,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4805 u72 72) u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1848,(R (R Z5574 u90 90) u120 120),Z1848,Z1848⟩,⟨(R u63 Z2815 63),(R (R Z6656 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3883,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4965 u87 87),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u42 Z2084 42),Z5774,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3122 u108 108),Z6906,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4331 u87 87),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1364,(R Z5110 u90 90),Z1364,Z1364⟩,⟨(R u102 Z2382 102),Z6066,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,(R (R Z7113 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4539 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1525 u22 22),(R (R Z5454 u87 87) u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2608 49),Z6339,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,Z7261,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7693,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4825 u72 72) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R (R Z5605 u96 96) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6720,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z3996 u72 72) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1141,(R Z4988 u120 120),Z1141,Z1141⟩,⟨(R u42 Z2143 42),Z5828,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3164 127),Z6943,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4376 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1401,(R Z5143 u96 96),Z1401,Z1401⟩,⟨Z2454,Z6130,Z2454,Z2454⟩,⟨Z3318,Z7160,Z3318,Z3318⟩⟩,⟨⟨Z695,Z4584,Z695,Z695⟩,⟨Z1629,(R Z5495 u87 87),Z1629,Z1629⟩,⟨Z2658,Z6452,Z2658,Z2658⟩,⟨Z3543,(R (R Z7338 u44 44) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R (R Z7759 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z934,(R Z4866 u72 72),Z934,Z934⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5669 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3018,(R (R Z6774 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R Z4079 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R Z5018 u120 120),Z1274,Z1274⟩,⟨Z2241,Z5907,Z2241,Z2241⟩,⟨(R u122 Z3210 122),(R (R Z7004 u44 44) u108 108),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z586,(R Z4408 u90 90),Z586,Z586⟩,⟨Z1454,(R Z5184 u120 120),Z1454,Z1454⟩,⟨(R u113 Z2525 113),Z6184,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩,⟨⟨Z720,Z4714,Z720,Z720⟩,⟨(R u102 Z1750 102),(R Z5519 u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2705 49),Z6535,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3596,Z7441,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7837,Z159⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4911,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5730 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3063 127),Z6846,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4150,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1302,(R (R Z5088 u87 87) u90 90),Z1302,Z1302⟩,⟨Z2345,(R (R Z6010 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u63 Z3247 63),Z7049,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4494,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1495,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1495,Z1495⟩,⟨(R u49 Z2545 49),Z6255,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z7234,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4748 u72 72) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1796,(R (R Z5540 u90 90) u96 96),Z1796,Z1796⟩,⟨Z2764,Z6570,Z2764,Z2764⟩,⟨Z3641,Z7588,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33530 ok33530)
