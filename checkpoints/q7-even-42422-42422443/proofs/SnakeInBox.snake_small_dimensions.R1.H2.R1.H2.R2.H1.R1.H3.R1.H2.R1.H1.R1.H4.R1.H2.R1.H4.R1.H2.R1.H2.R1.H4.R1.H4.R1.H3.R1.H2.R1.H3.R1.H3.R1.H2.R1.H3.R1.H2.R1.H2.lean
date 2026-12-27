import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s36851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 76968364376076) (lf 57349)) (node (lf 12953329821) (lf 15033720956) (lf 7969876243231931924530) (lf 12953329821)) (node (lf 50033081294923) (lf 9150485880549023481910) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974503) (lf 891794096455729172) (lf 1974503) (lf 1974503))) (node (node (lf 13624270987) (lf 3506557) (lf 8117513225325939146764) (lf 13624270987)) (node (lf 1581201) (lf 927820696397660176) (lf 8707773037675025088580) (lf 1581201)) (node (lf 100949364644900102929432590) (lf 1080987068757049408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200706640) (lf 1004423674591936554) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 5570453523) (lf 900827139937992756) (lf 3758407716) (lf 5570453523)) (node (lf 1405158271937331252) (lf 1008918477186629660) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441748119) (lf 1080977167783460942) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056863) (lf 990902975072010314) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 109964249694280) (lf 801734195516096550) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 6863008549512073887796) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 123709890977949) (lf 14965571592) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490077) (lf 5369020424) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3342675) (lf 972854491231862796) (lf 1204359)) (node (lf 30239724199943) (lf 783705505637187600) (lf 972885277557686328) (lf 30239724199943)) (node (lf 8634058124478226456770) (lf 864793388674187322) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846266603) (lf 122607492284452) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720907) (lf 900809545336029200) (lf 882786895388786708) (lf 86321394720907)) (node (lf 133602945163411) (lf 123154967003152) (lf 972886377069412422) (lf 133602945163411)) (node (lf 62127843418129) (lf 8855365006862502707272) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389599347) (lf 6375997496) (lf 8389599347) (lf 8389599347))) (node (node (lf 10182981046450943836164) (lf 900819985864613942) (lf 990885382684229668) (lf 10182981046450943836164)) (node (lf 138001260109979) (lf 1080987066341130268) (lf 138001260109979) (lf 138001260109979)) (node (lf 66526426865737) (lf 1080977168588996686) (lf 66526426865737) (lf 66526426865737)) (node (lf 1958111) (lf 990907373118521426) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186381) (lf 1080976071694614604) (lf 972885277557686310) (lf 103914386186381)) (node (lf 97926681115943860034904130) (lf 864790090139303988) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827023) (lf 12818448392) (lf 1827023) (lf 1827023)) (node (lf 3391789) (lf 990889780730806280) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3244381) (lf 846753699786588172) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1008906381753237520) (lf 1062964968028782648) (lf 8633913991695749628042)) (node (lf 51132727140421) (lf 963872583160873018) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016824881924623630630988) (lf 115455096930340) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3154255887) (lf 107212048400400) (lf 945837291111645204) (lf 3154255887)) (node (lf 33538930286629) (lf 1008905283046899740) (lf 990907372917112912) (lf 33538930286629)) (node (lf 133605361344659) (lf 1080987069293920328) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 1004418178241675324) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 102265520816186) (lf 118753161838628) (lf 5838921751)) (node (lf 68723570860061) (lf 7527109347266800336942) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398278219) (lf 136347764326484) (lf 51133398278219) (lf 51133398278219)) (node (lf 1157561459784024256) (lf 891789696731021320) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 270363) (lf 1117005970372755534) (lf 990885382684344362) (lf 270363)) (node (lf 98530627489893313900199942) (lf 918833288352202804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876163) (lf 105012756004876) (lf 1876163) (lf 1876163)) (node (lf 3178809) (lf 1062952873400696840) (lf 3178809) (lf 3178809)))) (node (node (node (lf 108861718642823) (lf 3506545) (lf 7748515293456293724172) (lf 108861718642823)) (node (lf 25841409253391) (lf 1008916277358034960) (lf 972880879511273532) (lf 25841409253391)) (node (lf 121509793849485) (lf 918839882737614912) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194347) (lf 12818448422) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 1080953531236483100) (lf 8117450179329202356244) (lf 44531361882121)) (node (lf 31339772796967) (lf 7379562406379015110684) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241853525) (lf 1117004865827668044) (lf 6241853525) (lf 6241853525)) (node (lf 8389615675) (lf 990899676537126980) (lf 8389615675) (lf 8389615675))) (node (node (lf 14496743572) (lf 107215269298240) (lf 990899676335603748) (lf 14496743572)) (node (lf 105565801365684) (lf 1008919577906233390) (lf 105565801365684) (lf 105565801365684)) (node (lf 9224371956382669815962) (lf 1117024664016584816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 990873288056143880) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 123159665205334) (lf 990885382684540970) (lf 1826977)) (node (lf 44535120453701) (lf 1080987067951743028) (lf 44535120453701) (lf 44535120453701)) (node (lf 827461) (lf 972854491702034444) (lf 827461) (lf 827461)) (node (lf 3522881) (lf 120952453726216) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3490125) (lf 846753699786424332) (lf 548869)) (node (lf 1843361) (lf 131952335093872) (lf 8707755013380910923826) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 981884780365381686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974501) (lf 81370236452884) (lf 1974501) (lf 1974501))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 765693303332306964) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 1080943082922999824) (lf 1062957271447371844) (lf 131954281660560)) (node (lf 999912930287337614) (lf 1080969472007602240) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974509) (lf 882810542271004722) (lf 1974509) (lf 1974509))) (node (node (lf 14161191059) (lf 107214463991860) (lf 5369020452) (lf 14161191059)) (node (lf 33539064487979) (lf 927827290783072284) (lf 33539064487979) (lf 33539064487979)) (node (lf 118211661586583) (lf 1008923978100293710) (lf 118211661586583) (lf 118211661586583)) (node (lf 909407) (lf 115461539381328) (lf 909407) (lf 909407))) (node (node (lf 33537050976269) (lf 123158725419080) (lf 1062942977795899430) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 819754093865517108) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1008927827197264028) (lf 12818251784) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3473695) (lf 882798990016725000) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335435) (lf 3490135) (lf 7231889365801174908940) (lf 1335435)) (node (lf 10847144912192639614982) (lf 6715425569931664982032) (lf 972886377069330488) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 1008916280176607290) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 122608163455012) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 89619862028304) (lf 6936741465019331723284) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 6862972507520915324956) (lf 8117513257211776352326) (lf 8929061900174174208146)) (node (lf 12396716465226540187664) (lf 981894675970031688) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8120868917) (lf 122610042732600) (lf 8120868917) (lf 8120868917))) (node (node (lf 10182981059645553156100) (lf 123157517459510) (lf 882803388063301668) (lf 10182981059645553156100)) (node (lf 9224227824150619963546) (lf 1080949680798302236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509769) (lf 1080981565829988436) (lf 123709622509769) (lf 123709622509769)) (node (lf 8658067577) (lf 1062972121699680338) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914654638221) (lf 112163273277516) (lf 118753162035238) (lf 103914654638221)) (node (lf 97926681115943859833552900) (lf 7527172400960118521908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942040) (lf 115455096930312) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408175) (lf 5369167880) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 972854491232010252) (lf 10000375941)) (node (lf 4093992973) (lf 837748701165731856) (lf 7453367414664683094076) (lf 4093992973)) (node (lf 51132727140365) (lf 123157785575482) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080994218402152652) (lf 120952655151140) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956871) (lf 864780749122306076) (lf 7231970434992514236436) (lf 9731956871)) (node (lf 3825639445) (lf 7379517370382741323804) (lf 1062970465587003472) (lf 3825639445)) (node (lf 1089990970752647314) (lf 1080973870054113352) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 1062954528037240892) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499287) (lf 123158390063162) (lf 891816085010481188) (lf 1499287)) (node (lf 4362575901) (lf 1008908582789791790) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357895706) (lf 981902374833176662) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 1062926485121237000) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 119857706909780) (lf 846770193803214890) (lf 221207)) (node (lf 127007486189767) (lf 9150512901047276126260) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892547) (lf 105012756152332) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 972885277557686280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3309941) (lf 891789697402585100) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 918813494458548240) (lf 8117540273311982485564) (lf 11142328850567594819598)) (node (lf 130305886822541) (lf 927847081992372288) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 122610311200806) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728588) (lf 107212853706780) (lf 909808493958610964) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 9150449837458353291292) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995510293) (lf 8855401037858544992332) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 1062972120760156228) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 123158188548160) (lf 1062958370958917668) (lf 1946378251)) (node (lf 532543) (lf 1080959575597416494) (lf 532543) (lf 532543)) (node (lf 51133398294557) (lf 12818571272) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457297) (lf 97859890610184) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 123159933640794) (lf 8707836073776157229098) (lf 1826971)) (node (lf 44535120453641) (lf 1080962874937835572) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876165) (lf 1062926485121916940) (lf 1876165) (lf 1876165)) (node (lf 3227973) (lf 1062964968028782600) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 945832893064970252) (lf 155659)) (node (lf 1335331) (lf 7379400270195359711248) (lf 8707836078174203740210) (lf 1335331)) (node (lf 129206509478091) (lf 100063880314934) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974473) (lf 990896931314827284) (lf 1974473) (lf 1974473))) (node (node (lf 15944059559941) (lf 13086916643) (lf 882786895388770324) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 1008923973939544080) (lf 8117540277710028996676) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 7896125307828606435400) (lf 44535523156041) (lf 44535523156041)) (node (lf 942131) (lf 105015306485810) (lf 942131) (lf 942131))) (node (node (lf 14161240211) (lf 1116991674574110772) (lf 93462246801444) (lf 14161240211)) (node (lf 103916399648939) (lf 963856087936303132) (lf 103916399648939) (lf 103916399648939)) (node (lf 8191327264458147414166) (lf 1008926177123582030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105583) (lf 120952655151184) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 1117002671837872200) (lf 120952453529638) (lf 85837127537679366701088780)) (node (lf 614467) (lf 7379535397975390371892) (lf 614467) (lf 614467)) (node (lf 123160135041180) (lf 107758515421192) (lf 123160135041180) (lf 123160135041180)) (node (lf 3260709) (lf 972870983906312200) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 8117333081340843999244) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 810727103401459728) (lf 990902974870536248) (lf 58827831894059)) (node (lf 59928820162635) (lf 918836586887086138) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 122608834625572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 123154966274064) (lf 801722101290909716) (lf 7526974222789667537028)) (node (lf 31339638579237) (lf 9150368772665060474908) (lf 945866977925791818) (lf 31339638579237)) (node (lf 102158438020456222141603906) (lf 109959484964936) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918085474065219636) (lf 882808887433527356) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 10537312389) (lf 107214598537270) (lf 972875381952888868) (lf 10537312389)) (node (lf 4362575931) (lf 9150395804158429397038) (lf 4362575931) (lf 4362575931)) (node (lf 14564384969) (lf 1080983764853276756) (lf 14564384969) (lf 14564384969)) (node (lf 8658034753) (lf 1062970465587028060) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730837) (lf 963883583041880142) (lf 801734195918815274) (lf 121508719730837)) (node (lf 8412634141899923931268) (lf 8043681235024925491252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564909216) (lf 122610311200776) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522863) (lf 129749620293640) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3342691) (lf 7453331359479384997900) (lf 1105927)) (node (lf 7315365925) (lf 7379562399781945344016) (lf 8117450201319434911804) (lf 7315365925)) (node (lf 59928551661581) (lf 7527172407557188288576) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 129757338239012) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 927831143905607708) (lf 7969840197942238478356) (lf 13892706443)) (node (lf 3557072917) (lf 9150404801462079504412) (lf 3557072917) (lf 3557072917)) (node (lf 48933972369429) (lf 1008919579919499340) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 909834883244310596) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 107214866972730) (lf 972880879511109668) (lf 12282159239)) (node (lf 8389107765) (lf 1008911881324724270) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 9150666042126304673878) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 81367618715656) (lf 3293443) (lf 3293443))) (node (node (lf 778263) (lf 131952334995540) (lf 8707709972986590625834) (lf 778263)) (node (lf 127008023109831) (lf 1080962874132299828) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 1004410478438940684) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 945864778902454280) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885787659) (lf 3449251) (lf 7969903243938975268876) (lf 2885787659)) (node (lf 131403384971407) (lf 9150503874056812068880) (lf 7748524331441874059332) (lf 131403384971407)) (node (lf 1062962225558880396) (lf 963875879145603136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855513644349823500462) (lf 860285396771553322) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 107214061338670) (lf 990873288056635412) (lf 10805715085)) (node (lf 104465887019158) (lf 900805693018800156) (lf 104465887019158) (lf 104465887019158)) (node (lf 1761367) (lf 1080987069562355788) (lf 1761367) (lf 1761367)) (node (lf 70926889492573) (lf 1004418178912763974) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107389979) (lf 1116998271643877440) (lf 120952453726244) (lf 6107389979)) (node (lf 1581247) (lf 1008926174976098350) (lf 1581247) (lf 1581247)) (node (lf 68725718556749) (lf 120959097626716) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195157) (lf 108856349065224) (lf 3195157) (lf 3195157))) (node (node (lf 1564815) (lf 119857707188314) (lf 97861904039986) (lf 1564815)) (node (lf 48933166948361) (lf 7379562420672666271798) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 105013292875796) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 6272559594774731063308) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 76969572352012) (lf 1204357)) (node (lf 417827) (lf 1008892088101863440) (lf 1062952873400696888) (lf 417827)) (node (lf 129207314800843) (lf 9150666024534118629430) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 12818104356) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167521805) (lf 819744752043212816) (lf 972858889278357524) (lf 5167521805)) (node (lf 102816485367955) (lf 9150566924451595370512) (lf 7748542346939895201862) (lf 102816485367955)) (node (lf 44535523123217) (lf 918844283468480584) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315731) (lf 107764957872184) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190509587) (lf 837769597188259894) (lf 909820588183601188) (lf 46731190509587)) (node (lf 138001394393259) (lf 1116978477548601372) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777753) (lf 1080987069696573518) (lf 1777753) (lf 1777753)) (node (lf 2056431) (lf 129757338239056) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736230924) (lf 112161125466188) (lf 1062952873400696870) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 9150422829054728552500) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 122608834625544) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 882803388063301640) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 7231925394598193938444) (lf 2483101701)) (node (lf 837765199679471754) (lf 810727106085814288) (lf 120952453726264) (lf 837765199679471754)) (node (lf 42336231399437) (lf 1080966172667183162) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 12818448420) (lf 8389533805) (lf 8389533805))) (node (node (lf 918820095555379332) (lf 1080953530431176720) (lf 846758097833099284) (lf 918820095555379332)) (node (lf 4094074931) (lf 7084360458003596869660) (lf 7969939306820854759498) (lf 4094074931)) (node (lf 102158438020456222074355730) (lf 963880279742267464) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 103360469008444) (lf 8121147447) (lf 8121147447))) (node (node (lf 810733704834072708) (lf 900827140340645946) (lf 107756703383588) (lf 810733704834072708)) (node (lf 33539064504349) (lf 1008906383766503470) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711950553) (lf 136354475212884) (lf 16711950553) (lf 16711950553)) (node (lf 17249018049) (lf 765688905285599240) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939732) (lf 123159127375939) (lf 882798990016839722) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 900818889842688052) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 666609717040283660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 103359462211592) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617434119) (lf 3408241) (lf 8707709956493916209164) (lf 2617434119)) (node (lf 1351139265865924644) (lf 864770301614358544) (lf 7969903270327254335548) (lf 1351139265865924644)) (node (lf 121509793849541) (lf 1008916280579260480) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210991) (lf 105015977410598) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 123155771580444) (lf 7453367392674450538516) (lf 7600842263877932630150)) (node (lf 12148162708) (lf 837755298235498524) (lf 12148162708) (lf 12148162708)) (node (lf 5704933445) (lf 963882476215369804) (lf 5704933445) (lf 5704933445)) (node (lf 17249018073) (lf 945863686705791044) (lf 17249018073) (lf 17249018073))) (node (node (lf 14563942549) (lf 918841539252813888) (lf 909834881834975268) (lf 14563942549)) (node (lf 106115557187741) (lf 900815591307804718) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956933029675210) (lf 1117015867520909402) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 909808493555515400) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 10939760724) (lf 891806190077001770) (lf 1319067)) (node (lf 8486430125394151096454) (lf 9150548929844295155764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 122604942393356) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 972888576092618760) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403029131) (lf 3219847) (lf 972854491232206860) (lf 10403029131)) (node (lf 1974447) (lf 8043708236831480463376) (lf 909834882237677636) (lf 1974447)) (node (lf 1695823) (lf 1116998268757901376) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 909820589593149482) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422724115) (lf 1116999921649516590) (lf 8117540251321749930004) (lf 3422724115)) (node (lf 35737953558581) (lf 9150485866255372320796) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 1117004866096398412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 111057050402890) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 918844286085726280) (lf 1062964968028782628) (lf 14698127515)) (node (lf 1581121) (lf 123156980269102) (lf 1581121) (lf 1581121)) (node (lf 12839492372788973043788) (lf 105013292728328) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3227927) (lf 118753161674760) (lf 3227927) (lf 3227927))) (node (node (lf 4362346525) (lf 131956428636227) (lf 846774591849726002) (lf 4362346525)) (node (lf 14564270279) (lf 7527172402059630149686) (lf 14564270279) (lf 14564270279)) (node (lf 16040911047) (lf 122605479067668) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 666609716033650700) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 765688905285795852) (lf 90117)) (node (lf 15100813469) (lf 15033983100) (lf 8707746006181656166450) (lf 15100813469)) (node (lf 58829979639883) (lf 900819989354315830) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040039) (lf 909832138022010900) (lf 2040039) (lf 2040039))) (node (node (lf 11476885643) (lf 3539325) (lf 8117540246923703418892) (lf 11476885643)) (node (lf 1974465) (lf 963849490866536464) (lf 945863679390908484) (lf 1974465)) (node (lf 131405532717255) (lf 1117015865776078912) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194349) (lf 1062972119015325738) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 918833290969448500) (lf 103358119854116) (lf 10134659219)) (node (lf 1405189058262908980) (lf 8855355975473992138780) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135804250415303) (lf 1117005965339295822) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007727) (lf 1004423676739420234) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 963880284506996808) (lf 93462246801446) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 7084369478396991160372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 121510733389981) (lf 12818104328) (lf 121510733389981) (lf 121510733389981)) (node (lf 3522845) (lf 129749620146184) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3424597) (lf 1062926485121449996) (lf 1335431)) (node (lf 56628540137479) (lf 1008901983706660880) (lf 990899676335603768) (lf 56628540137479)) (node (lf 8043708269824413548682) (lf 1008911882130030650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 12818251812) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 900827137522073616) (lf 945837291111497748) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 9150666003643397701648) (lf 990900775847329862) (lf 6863008549520194945170)) (node (lf 62127843385361) (lf 9150512912042392404040) (lf 62127843385361) (lf 62127843385361)) (node (lf 8389599333) (lf 115461539381304) (lf 8389599333) (lf 8389599333))) (node (node (lf 10182981059645553156114) (lf 900827140072210486) (lf 1062942977795899428) (lf 10182981059645553156114)) (node (lf 7010609527555859234970) (lf 1117015863360159772) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12691900403601495457864) (lf 1117005965608026190) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1958079) (lf 1004423677276291154) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730843) (lf 1117004868713644108) (lf 1062957271447273510) (lf 121508719730843)) (node (lf 97926090784102505085681668) (lf 1008911881727377460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345474265) (lf 6375997448) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 1062947375842476040) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3277149) (lf 882782497342423052) (lf 2483200005)) (node (lf 4093992997) (lf 9150404794865009737744) (lf 1062968266563715128) (lf 4093992997)) (node (lf 59928820162629) (lf 1008926175781404730) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 122609640030244) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301739535) (lf 810737553593761820) (lf 972858889278521364) (lf 5301739535)) (node (lf 4094107701) (lf 9150395794262824747036) (lf 1062964968028782672) (lf 4094107701)) (node (lf 1089990970954113218) (lf 1117015866312949832) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 990896933999181884) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044238822162438) (lf 107214866645050) (lf 120952453529636) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 7600896323561772761134) (lf 4362575925) (lf 4362575925)) (node (lf 51133398212635) (lf 1008926177660452950) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 76971182751752) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 113260637421646) (lf 1062942977796014122) (lf 270359)) (node (lf 98531217785703672605851654) (lf 927840484922605620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 122604942049292) (lf 1876131) (lf 1876131)) (node (lf 3211577) (lf 891820483057057800) (lf 3211577) (lf 3211577)))) (node (node (node (lf 40133315338245) (lf 3539313) (lf 7969876222341210996748) (lf 40133315338245)) (node (lf 61026049810471) (lf 9150485859658302554128) (lf 990895278289190972) (lf 61026049810471)) (node (lf 130305886871693) (lf 1008918479602548800) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 115461539381286) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 1116982328255512604) (lf 8707745989688981749780) (lf 10035172900632860393480)) (node (lf 31339772796951) (lf 7527136358968959959068) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385285) (lf 112158508220492) (lf 5973385285) (lf 5973385285)) (node (lf 8255135803) (lf 1004423676336767044) (lf 8255135803) (lf 8255135803))) (node (node (lf 14496825494) (lf 963877535526600768) (lf 1062957271447273508) (lf 14496825494)) (node (lf 105565801365660) (lf 963865983540953134) (lf 105565801365660) (lf 105565801365660)) (node (lf 1810525) (lf 131956428734576) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 1062930883167813640) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 1062942977796210730) (lf 1269911)) (node (lf 48933166964805) (lf 1117015864970772532) (lf 48933166964805) (lf 48933166964805)) (node (lf 827429) (lf 990868890211549196) (lf 827429) (lf 827429)) (node (lf 3547567) (lf 129749620490248) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 882782497342259212) (lf 90119)) (node (lf 12953329809) (lf 131954482577520) (lf 7969903264829696196658) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 123157516812342) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2040037) (lf 945860935041040404) (lf 2040037) (lf 2040037))) (node (node (lf 1155085) (lf 3506559) (lf 801722100888141844) (lf 1155085)) (node (lf 1466419) (lf 1116971880478834704) (lf 7969939303522319876164) (lf 1466419)) (node (lf 1071978770998050958) (lf 1116998269026631744) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2105585) (lf 882803389875388466) (lf 2105585) (lf 2105585))) (node (node (lf 12013723795) (lf 981883685752750132) (lf 118753161691172) (lf 12013723795)) (node (lf 94902964506261946789871642) (lf 1008919576698273820) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 135804116164759) (lf 8855401038958056620110) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138689183988937637950) (lf 115455096930384) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 123158725681224) (lf 103358120001574) (lf 51129237020685)) (node (lf 1597507) (lf 1008906384169156660) (lf 1597507) (lf 1597507)) (node (lf 123160135155868) (lf 14965735432) (lf 123160135155868) (lf 123160135155868)) (node (lf 3490079) (lf 909820588183601160) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3539287) (lf 7305676342096147333132) (lf 1597579)) (node (lf 1400875) (lf 7084360451406527102992) (lf 1062958370958917688) (lf 1400875)) (node (lf 1679437) (lf 9150485882748046737466) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 107764957872164) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479126669) (lf 107212048072720) (lf 765693305882492948) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 7527055294175667142684) (lf 8707809067571555745862) (lf 8929061901273685835922)) (node (lf 1728595) (lf 123158724771912) (lf 1728595) (lf 1728595)) (node (lf 8389435477) (lf 120952655151160) (lf 8389435477) (lf 8389435477))) (node (node (lf 10537312403) (lf 1080963977066709046) (lf 891810587452260388) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 1116978477817331740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930391) (lf 1117010363385823316) (lf 136904298930391) (lf 136904298930391)) (node (lf 8658067569) (lf 990910671653404760) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719763613) (lf 113255335444515) (lf 129749620490278) (lf 121508719763613)) (node (lf 112713432342661) (lf 7600959377255090946100) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764448) (lf 122609640030216) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440943) (lf 115454224302088) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 990868890009927692) (lf 13221601413)) (node (lf 7315365931) (lf 1008908580776525840) (lf 882808886426894396) (lf 7315365931)) (node (lf 59928820162573) (lf 9150666026733141884986) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957302051020) (lf 122610311200804) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 11745239183) (lf 878307490923020316) (lf 7305757411287486660628) (lf 11745239183)) (node (lf 33538661720085) (lf 7527091322972686172188) (lf 8117540285406610391122) (lf 33538661720085)) (node (lf 8929206034056095482002) (lf 1117002667073142856) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 1062972120223285308) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761431) (lf 1080966176089964602) (lf 909830483788398628) (lf 1761431)) (node (lf 8389140541) (lf 8855274920576303972398) (lf 8389140541) (lf 8389140541)) (node (lf 121510733439179) (lf 1080987070233444438) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 81366276538376) (lf 3227907) (lf 3227907))) (node (node (lf 221199) (lf 119859854393428) (lf 7748479281151949111338) (lf 221199)) (node (lf 113812943986823) (lf 927840487606960180) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892515) (lf 860290892316508172) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 990899676335603720) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188989884648439812) (lf 3342709) (lf 8707754992490189996044) (lf 1188989884648439812)) (node (lf 11745452175) (lf 7896125277042280857616) (lf 8707836083671761879100) (lf 11745452175)) (node (lf 130306960629901) (lf 1008919579114192960) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 129755190755366) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728584) (lf 878307492130979886) (lf 7748542319452104507412) (lf 10035389081661512728584)) (node (lf 65424633159703) (lf 864776898684125212) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820693) (lf 9150548943038434689100) (lf 6241820693) (lf 6241820693)) (node (lf 16846250171) (lf 108864469598278) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 123158390112320) (lf 972888576092618788) (lf 3959660571)) (node (lf 516155) (lf 1116988373153251374) (lf 516155) (lf 516155)) (node (lf 68725718605901) (lf 105012756471820) (lf 68725718605901) (lf 68725718605901)) (node (lf 3490065) (lf 3758391304) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 1080983768276009050) (lf 8707854088174666743850) (lf 1237135)) (node (lf 48933166964745) (lf 1116991671956865076) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 1062972117002059788) (lf 15906676933) (lf 15906676933)) (node (lf 3260741) (lf 1062968266563715080) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 972854491231846412) (lf 77978150488493595035746308)) (node (lf 303139) (lf 7526974222785304559632) (lf 882808885621522488) (lf 303139)) (node (lf 113813212455051) (lf 1008923976489680950) (lf 113813212455051) (lf 113813212455051)) (node (lf 2040009) (lf 990873288258060308) (lf 2040009) (lf 2040009))) (node (node (lf 1140957189) (lf 15033720899) (lf 891794094777729044) (lf 1140957189)) (node (lf 92487031319405306755432466) (lf 9150548910053085855760) (lf 8707836088069808390212) (lf 92487031319405306755432466)) (node (lf 62127843434573) (lf 1008918480139419720) (lf 62127843434573) (lf 62127843434573)) (node (lf 7718199347) (lf 1004418177570586674) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 1116999922052169780) (lf 846770192460890148) (lf 14161436819)) (node (lf 103916399648923) (lf 981870486714220572) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061571222) (lf 8855419053356566134862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105567) (lf 122610311200848) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 109962102538312) (lf 129749620293670) (lf 85837127663781805736280084)) (node (lf 680003) (lf 7527109350565335220276) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 122608700391432) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 990885382684229640) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3359067) (lf 8707628891700623392780) (lf 1089541)) (node (lf 102816082649227) (lf 1008905282241593360) (lf 1062960569982206008) (lf 102816082649227)) (node (lf 44535388921869) (lf 1008919578711539770) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 111063492804644) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 123156242235408) (lf 7231925398996240449556) (lf 918813498284261508)) (node (lf 31339638579221) (lf 783712105391308828) (lf 972888576092667978) (lf 31339638579221)) (node (lf 102157552558725185994768402) (lf 8043744296414825070664) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936099872574701620) (lf 909832140706365500) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 12147990677) (lf 864793393975787578) (lf 990889780730806308) (lf 12147990677)) (node (lf 35738222026781) (lf 810743598760230958) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711885015) (lf 1117012562409111636) (lf 16711885015) (lf 16711885015)) (node (lf 8657969217) (lf 1062972122370768988) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730829) (lf 981897979403911246) (lf 6936777505910978658346) (lf 121508719730829)) (node (lf 1026930679425286276) (lf 1008916279773954100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 129755190755336) (lf 843877) (lf 843877)) (node (lf 3162419) (lf 882808885621522440) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 846753701128798220) (lf 1543577607)) (node (lf 7315169293) (lf 864770298930003984) (lf 8707746011679214305340) (lf 7315169293)) (node (lf 59929625468941) (lf 7600959383852160712768) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211051) (lf 105014769303590) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 89620667334684) (lf 8117414150532183326740) (lf 11745222791)) (node (lf 103915996995733) (lf 7084387479601361141788) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995625029) (lf 8855365009061525962828) (lf 51132995625029) (lf 51132995625029)) (node (lf 8120901689) (lf 1004413780731969604) (lf 8120901689) (lf 8120901689))) (node (node (lf 14429642887) (lf 900825489529700416) (lf 990895278289027108) (lf 14429642887)) (node (lf 68723570810909) (lf 900815588623450158) (lf 68723570810909) (lf 68723570810909)) (node (lf 138003407855819) (lf 1080981566635507798) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 846758097832804360) (lf 3318163) (lf 3318163))) (node (node (lf 516111) (lf 131954482479188) (lf 882798990822244394) (lf 516111)) (node (lf 118211393151111) (lf 1116991671688134708) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 909804096918732812) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 972886377069330440) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033271307) (lf 3506553) (lf 8117477196528920117260) (lf 5033271307)) (node (lf 1071961176664260750) (lf 918813497142902800) (lf 7969885260326791331908) (lf 1071961176664260750)) (node (lf 1062970472097464460) (lf 981890277923520576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 860290894329774122) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170764) (lf 123156980588590) (lf 1062930883168305172) (lf 87970662170764)) (node (lf 135252682399922) (lf 8043681221830785957916) (lf 135252682399922) (lf 135252682399922)) (node (lf 48934106587207) (lf 1117015866581385292) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389501021) (lf 972886377539240006) (lf 8389501021) (lf 8389501021))) (node (node (lf 10537361555) (lf 1116999922857476160) (lf 129749620490276) (lf 10537361555)) (node (lf 1564859) (lf 9150566940944269787182) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 105012755791880) (lf 51132995575837) (lf 51132995575837)) (node (lf 3277077) (lf 111055640756232) (lf 3277077) (lf 3277077))) (node (node (lf 1826959) (lf 119859854671962) (lf 972875381952938034) (lf 1826959)) (node (lf 48933703852041) (lf 864791189650931766) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958119) (lf 860280997248581652) (lf 1958119) (lf 1958119)) (node (lf 3211591) (lf 666609714423037964) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 846753699786440716) (lf 1335429)) (node (lf 1400995) (lf 9150287701274697891856) (lf 909834881834975288) (lf 1400995)) (node (lf 120410416439435) (lf 1116992771468492854) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 105014769303588) (lf 7315742763) (lf 7315742763))) (node (node (lf 1946263557) (lf 837759150552727568) (lf 990873288056274964) (lf 1946263557)) (node (lf 133603213615283) (lf 981863891926204432) (lf 7969903275824812474438) (lf 133603213615283)) (node (lf 62127843434513) (lf 927851480038883400) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 122608700391480) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509573) (lf 864791194952532022) (lf 93463857414180) (lf 46731190509573)) (node (lf 138001394393243) (lf 85770229153820) (lf 138001394393243) (lf 138001394393243)) (node (lf 48934106603593) (lf 1117015866715603022) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056415) (lf 972892974609006674) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 112163272949836) (lf 891820483057057830) (lf 86322065875085)) (node (lf 1728707) (lf 837768495059386420) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 111063492804616) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 909824986230177800) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 801717704855011340) (lf 4630585349)) (node (lf 1053944579064422562) (lf 7084369458605781860368) (lf 129749620490296) (lf 1053944579064422562)) (node (lf 59929625469003) (lf 1116994970223018042) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194637) (lf 6375997476) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 1116982327450206224) (lf 882786895388934164) (lf 1171471)) (node (lf 29140480991253) (lf 7379508363183486566428) (lf 8117513259410799607882) (lf 29140480991253)) (node (lf 133605361377491) (lf 1008926176720928840) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 122608163618876) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 918836589504331834) (lf 108856349229092) (lf 1237015)) (node (lf 68723570860085) (lf 819750798014988334) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711885001) (lf 15033401428) (lf 16711885001) (lf 16711885001)) (node (lf 17248952545) (lf 76969572139016) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615939724) (lf 123159128334414) (lf 891806189405798442) (lf 8117414157133615939724)) (node (lf 56630687899719) (lf 918833285667848244) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 105012755988492) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 945859281344233480) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 7305793435686459179020) (lf 4765048839)) (node (lf 1351139265865924620) (lf 7527172381168909221904) (lf 8117477222917199183932) (lf 1351139265865924620)) (node (lf 130305886871749) (lf 8855337980866691924032) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 107764957872166) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 123156242333724) (lf 882786896194338836) (lf 1187857)) (node (lf 103366241173652) (lf 1008908581581832220) (lf 103366241173652) (lf 103366241173652)) (node (lf 46734814781461) (lf 981896874993287244) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477912) (lf 945863680263340100) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10738647188) (lf 927847087293972544) (lf 107757508788260) (lf 10738647188)) (node (lf 103916399665309) (lf 918829987132964910) (lf 103916399665309) (lf 103916399665309)) (node (lf 8191345281055680184474) (lf 123159933059162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211529) (lf 81369229328392) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 13087244372) (lf 8707755008982864412714) (lf 1319063)) (node (lf 8486466154191170060422) (lf 963869284625989684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893029) (lf 945860934504169484) (lf 893029) (lf 893029)) (node (lf 3440961) (lf 1062960569982205960) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476770955) (lf 3375485) (lf 990868890010124300) (lf 11476770955)) (node (lf 12953444497) (lf 1008919575892967440) (lf 7748542345840383574084) (lf 12953444497)) (node (lf 44535523139655) (lf 105561438453824) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657386792662171728) (lf 105014769614890) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5570207763) (lf 95668451377198) (lf 8707854076080038838292) (lf 5570207763)) (node (lf 66524279136309) (lf 900805695703154716) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038389123694614) (lf 963883575726997582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056891) (lf 122609103142986) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 918844288233209928) (lf 990910671452045348) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 9150666020136072118318) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 12839352759550854397980) (lf 81370235961352) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3375389) (lf 120952453365768) (lf 3375389) (lf 3375389))) (node (node (lf 4362346513) (lf 131956429316208) (lf 7969840214434912895026) (lf 4362346513)) (node (lf 14564270277) (lf 900819986669961270) (lf 14564270277) (lf 14564270277)) (node (lf 16577781959) (lf 860290892853379092) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 7748299120674179547148) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 801717702841630732) (lf 155653)) (node (lf 1319057) (lf 1117024659922944112) (lf 891810588123512882) (lf 1319057)) (node (lf 99740291233317385855918146) (lf 918834385179476022) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1892553) (lf 909808494965243924) (lf 1892553) (lf 1892553))) (node (node (lf 13624369291) (lf 3359103) (lf 8707836057283482812428) (lf 13624369291)) (node (lf 1974417) (lf 981863889644453904) (lf 972885277557784644) (lf 1974417)) (node (lf 113813078204559) (lf 123158188228672) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974511) (lf 105015306289202) (lf 1974511) (lf 1974511))) (node (node (lf 10403094675) (lf 927840490224205876) (lf 107756703236132) (lf 10403094675)) (node (lf 1405189058732695604) (lf 9150503880653881835548) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 119311441649815) (lf 113258019848270) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007711) (lf 1062960569982378058) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 981894680869027912) (lf 846770192460890150) (lf 8043618171440365453450)) (node (lf 12953559201) (lf 7379517383576880857140) (lf 12953559201) (lf 12953559201)) (node (lf 123709890863261) (lf 105014769303560) (lf 123709890863261) (lf 123709890863261)) (node (lf 3359007) (lf 93462246801416) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597575) (lf 3408215) (lf 765688906225369100) (lf 1597575)) (node (lf 10846928735012479320070) (lf 9150368766067990708240) (lf 1062957271447273528) (lf 10846928735012479320070)) (node (lf 8634004080183119200394) (lf 864793391358541882) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 14965735460) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 918823943845543952) (lf 1062930883167961108) (lf 112710479093899)) (node (lf 8929061901273753084066) (lf 1080943083728535568) (lf 1062958370958999622) (lf 8929061901273753084066)) (node (lf 12396716465226540220488) (lf 927851482723237960) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8389599317) (lf 122609640030264) (lf 8389599317) (lf 8389599317))) (node (node (lf 10182981059645083369476) (lf 107214598209590) (lf 97860293378084) (lf 10182981059645083369476)) (node (lf 9224227824150620029098) (lf 123155772309532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1549287205854937160) (lf 981902372551442516) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9445859000902036996286) (lf 1062964973599031378) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 1117004870861127756) (lf 108857020432422) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 9150449850652492824628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 14965932040) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506477) (lf 103358120001544) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630683653) (lf 3293533) (lf 909804095509299212) (lf 4630683653)) (node (lf 2885984269) (lf 819734305340571664) (lf 1062970465587003448) (lf 2885984269)) (node (lf 44535388872717) (lf 1080987068354396218) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152652) (lf 118753631862820) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301985295) (lf 819744752848519196) (lf 990873288056438804) (lf 5301985295)) (node (lf 31339638464533) (lf 810733703155580956) (lf 990910671452045392) (lf 31339638464533)) (node (lf 981902380672499858) (lf 123158725099592) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 990895278490615868) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237139) (lf 981886984287633466) (lf 129749620293668) (lf 1237139)) (node (lf 35738221977629) (lf 837765193840148526) (lf 35738221977629) (lf 35738221977629)) (node (lf 104576584825608357357961290) (lf 8855419057754612645974) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3187075) (lf 972854491231649800) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 113262784905294) (lf 7231970447087142141994) (lf 270351)) (node (lf 98531217821732469624815622) (lf 1008919578308886580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1004396184787566604) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 107757508788232) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188959098322862084) (lf 3178869) (lf 8117450174931155845132) (lf 1188959098322862084)) (node (lf 11142328850567594852390) (lf 900799098633388048) (lf 1062952873400860732) (lf 11142328850567594852390)) (node (lf 130306960629957) (lf 9150503900445091135552) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194319) (lf 120959097602086) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907356971112272592904) (lf 1116999920441557020) (lf 891794095449096212) (lf 82209907356971112272592904)) (node (lf 31339772698647) (lf 864776895999770652) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385237) (lf 8043744298613848326220) (lf 5973385237) (lf 5973385237)) (node (lf 16846315739) (lf 1062957277017636932) (lf 16846315739) (lf 16846315739))) (node (node (lf 14496825492) (lf 981890282822516800) (lf 108857020432420) (lf 14496825492)) (node (lf 103916332548252) (lf 981880382318870574) (lf 103916332548252) (lf 103916332548252)) (node (lf 51133398294605) (lf 136354475245688) (lf 51133398294605) (lf 51133398294605)) (node (lf 3375377) (lf 2550431752) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 117660831416406) (lf 8707809052178392956970) (lf 1269903)) (node (lf 40136939708425) (lf 123157382922292) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 1004423672578670604) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 972892974139195400) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 891789696731217932) (lf 155655)) (node (lf 15100813457) (lf 136350381604984) (lf 972875381953134642) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 1080963973643927606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876169) (lf 945837291984273428) (lf 1876169) (lf 1876169))) (node (node (lf 1140957195) (lf 3539327) (lf 81367618846740) (lf 1140957195)) (node (lf 32439284441139) (lf 79173159387152) (lf 8117513256112264724548) (lf 32439284441139)) (node (lf 1071978770998018190) (lf 7600977402648716738632) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 1004410480989077554) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 123157383241780) (lf 129749620146212) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 9150512887853136592924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804116066455) (lf 9150548944137946316878) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 122609640030288) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 1080973872671359048) (lf 5369167910) (lf 51131384569877)) (node (lf 565315) (lf 819754096549871668) (lf 565315) (lf 565315)) (node (lf 1008927827197264028) (lf 105015977410568) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3178789) (lf 93463857414152) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3178841) (lf 765688907835981836) (lf 1335443)) (node (lf 3959808043) (lf 7379508356586416799760) (lf 111056043720760) (lf 3959808043)) (node (lf 44535388921925) (lf 900822188377571386) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250155) (lf 107758515421220) (lf 16846250155) (lf 16846250155))) (node (node (lf 112710479093893) (lf 963859940119330832) (lf 8117333085738890510356) (lf 112710479093893)) (node (lf 1482805) (lf 783712102706954268) (lf 8707836089169320017990) (lf 1482805)) (node (lf 50033618231379) (lf 1080973869248577608) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389304373) (lf 122610311200824) (lf 8389304373) (lf 8389304373))) (node (node (lf 12147925139) (lf 1116992774085738550) (lf 909824986230177828) (lf 12147925139)) (node (lf 1548349) (lf 810743596075876398) (lf 1548349) (lf 1548349)) (node (lf 15101272279) (lf 117656066375764) (lf 15101272279) (lf 15101272279)) (node (lf 8658067521) (lf 1004423677678944344) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 113260637093966) (lf 1062968266563715110) (lf 103914386137229)) (node (lf 1026932878649893058) (lf 900818887158333492) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9445746397716005191840) (lf 118753631862792) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457327) (lf 118753161838600) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 1062926485121597452) (lf 13221666949)) (node (lf 7315218445) (lf 9150422809263519252496) (lf 7748515319844572790844) (lf 7315218445)) (node (lf 59929625468997) (lf 1080966173472718906) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307833233612) (lf 129755190755364) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13892722831) (lf 900809546141335580) (lf 7453331363877431509012) (lf 13892722831)) (node (lf 4094074917) (lf 819740899725983772) (lf 8707836095766389784658) (lf 4094074917)) (node (lf 51133264076883) (lf 927853679062138956) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577650871) (lf 891820484734795844) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1116994973108994106) (lf 103359462211620) (lf 12282159251)) (node (lf 68723839311901) (lf 837765196524503086) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733439131) (lf 1117015867252473942) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 765693303332175880) (lf 3260675) (lf 3260675))) (node (node (lf 778267) (lf 15033720916) (lf 7969840210036866383914) (lf 778267)) (node (lf 127008023060679) (lf 981883680853753908) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 882810539720867852) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 1062957271447273480) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188989885118226438) (lf 3252619) (lf 909804095912099852) (lf 1188989885118226438)) (node (lf 16040452267) (lf 1008918476381323280) (lf 8707854098070271393852) (lf 16040452267)) (node (lf 1062970472097464516) (lf 9150512907644345892928) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 129749620613158) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512712200) (lf 900827139535339566) (lf 945837291111841812) (lf 10035389081661512712200)) (node (lf 93696104730989123407855638) (lf 7527172387765978988572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 963882478765523020) (lf 5704818709) (lf 5704818709)) (node (lf 16846119099) (lf 108858027147334) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 1080969474624847936) (lf 115454224498724) (lf 6107144219)) (node (lf 516151) (lf 95665833803822) (lf 516151) (lf 516151)) (node (lf 51133398229021) (lf 107764958093380) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522833) (lf 103358119837704) (lf 3522833) (lf 3522833))) (node (node (lf 1564823) (lf 1117012565295038554) (lf 846774590507515954) (lf 1564823)) (node (lf 48933703852101) (lf 7084387493895012302902) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 105013292859412) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1062970465587003400) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 990868890009763852) (lf 1106053)) (node (lf 319523) (lf 702640712344371216) (lf 103359462211640) (lf 319523)) (node (lf 129207314784459) (lf 1117015865104990262) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664420122824) (lf 1004423673115541524) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1946296333) (lf 734172510832263184) (lf 81369229459476) (lf 1946296333)) (node (lf 102816619602099) (lf 963849493416689680) (lf 8707854102468317904964) (lf 102816619602099)) (node (lf 44535523155985) (lf 8855355999663247949896) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880275) (lf 1004423675128807474) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 98966986260532) (lf 882798990016725028) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 123155771981852) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002144061472918) (lf 9150566958536455831630) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105535) (lf 129755190755408) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 109964250021960) (lf 103359462211622) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 837768492375031860) (lf 1614019) (lf 1614019)) (node (lf 778331) (lf 108864469516296) (lf 778331) (lf 778331)) (node (lf 3326245) (lf 1062942977795899400) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3391835) (lf 801717703244398604) (lf 872488965)) (node (lf 129205167055019) (lf 8855247882485865283600) (lf 115454224498744) (lf 129205167055019)) (node (lf 51132458688581) (lf 981886979388637242) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501035) (lf 111057050353700) (lf 8389501035) (lf 8389501035))) (node (node (lf 918820095555379338) (lf 123154966536208) (lf 7305712375291212873748) (lf 918820095555379338)) (node (lf 3825639475) (lf 6715425576528734748700) (lf 990902974870585418) (lf 3825639475)) (node (lf 102158438002440724053245970) (lf 1008923977697640520) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1004413780195098684) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 878307492936286266) (lf 1062947375842476068) (lf 12147925125)) (node (lf 68723839311931) (lf 7379517380278345973806) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904298930377) (lf 119855089664084) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018097) (lf 666609712007053320) (lf 17249018097) (lf 17249018097))) (node (node (lf 6936696433977169445004) (lf 123159127375907) (lf 7231925411090868355114) (lf 6936696433977169445004)) (node (lf 1026932878448541828) (lf 8855337974269622157364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876647) (lf 129749620613128) (lf 876647) (lf 876647)) (node (lf 3277107) (lf 891816085010481160) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 7969840193544191967244) (lf 2617319431)) (node (lf 7315365901) (lf 1008911879311458320) (lf 891816085681651772) (lf 7315365901)) (node (lf 100344827939109294114947084) (lf 900825484228100160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 105015306240038) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 107212853379100) (lf 8707709960891962720276) (lf 13892706439)) (node (lf 103366241173652) (lf 7379535384781250838556) (lf 103366241173652) (lf 103366241173652)) (node (lf 6241820755) (lf 9150512914241415659596) (lf 6241820755) (lf 6241820755)) (node (lf 13872528070710259286072) (lf 107758515519556) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14429905047) (lf 900827140743299136) (lf 1062952873400696868) (lf 14429905047)) (node (lf 8389107741) (lf 1008916279371300910) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855771) (lf 1117010363654537302) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326211) (lf 882786895388639240) (lf 3326211) (lf 3326211))) (node (node (lf 778255) (lf 136347495596067) (lf 7969876238833885413418) (lf 778255)) (node (lf 8486466157489772093634) (lf 98964368687156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990819) (lf 1004413776973873164) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1062958370958917640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033517067) (lf 3539321) (lf 8707773006888699510796) (lf 5033517067)) (node (lf 1581231) (lf 927820693713305616) (lf 8117459212916736180292) (lf 1581231)) (node (lf 8707854107422429315212) (lf 123158187900992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946257) (lf 882810541734133802) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 123158389964846) (lf 7969939277134040809492) (lf 1204243)) (node (lf 1107989974220161174) (lf 1008916278163341340) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038939215151174) (lf 123158993535052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389500989) (lf 990900776048754758) (lf 8389500989) (lf 8389500989))) (node (node (lf 10537361547) (lf 105564056027200) (lf 972892974139195428) (lf 10537361547)) (node (lf 1564855) (lf 1080987067549089838) (lf 1564855) (lf 1564855)) (node (lf 68725718556701) (lf 76972189384712) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293461) (lf 5369004040) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 131956428636195) (lf 990889780730855474) (lf 8191210140627507527822)) (node (lf 119310502125765) (lf 1008911881861595190) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023655) (lf 860285395295158292) (lf 2023655) (lf 2023655)) (node (lf 3227975) (lf 6936642381429482881036) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 882782497342275596) (lf 1597573)) (node (lf 1466531) (lf 702640715028725776) (lf 107757508788280) (lf 1466531)) (node (lf 129206509461643) (lf 7379562422871689527354) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 122606955348004) (lf 7181262891) (lf 7181262891))) (node (node (lf 5167620109) (lf 864780748316999696) (lf 1062930883167944724) (lf 5167620109)) (node (lf 133602810945683) (lf 1080987065535823888) (lf 8707773038774536716358) (lf 133602810945683)) (node (lf 62127843418185) (lf 7896134315027861192776) (lf 62127843418185) (lf 62127843418185)) (node (lf 16309182643) (lf 122608834625592) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 878307492667850806) (lf 945849385739436068) (lf 46732801187861)) (node (lf 102816351084699) (lf 1008923974744850460) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882133) (lf 123159127752782) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023663) (lf 1004421478253002834) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 963882481382768716) (lf 107757508788262) (lf 103914386186389)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 1827035) (lf 111057050353672) (lf 1827035) (lf 1827035)) (node (lf 3326247) (lf 97861903990792) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 7969795157547918180364) (lf 1409392645)) (node (lf 1053937981793255562) (lf 7379517363785671557136) (lf 972892974139195448) (lf 1053937981793255562)) (node (lf 51132458688525) (lf 102262903570490) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501029) (lf 14965932068) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973579) (lf 1116999919636250640) (lf 909808493555810324) (lf 1140973579)) (node (lf 3557187621) (lf 7527082315773431414812) (lf 8707854105766852788298) (lf 3557187621)) (node (lf 120410953375891) (lf 9150566955237920948296) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 945860937725395004) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659603) (lf 927843788759089210) (lf 111055640920100) (lf 5838659603)) (node (lf 4094124061) (lf 7084387489496965791790) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454570696) (lf 1117024657037197396) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248952513) (lf 846753699786227720) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414155484147122316) (lf 1080977171206242382) (lf 93463857528874) (lf 8117414155484147122316)) (node (lf 56629748359175) (lf 1008918478797242420) (lf 56629748359175) (lf 56629748359175)) (node (lf 1925349) (lf 76972189581324) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 972880879511109640) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 7453367388276404027404) (lf 13355835527)) (node (lf 1351139265865875468) (lf 7600959357463881646096) (lf 8707773033276978577468) (lf 1351139265865875468)) (node (lf 112713566560397) (lf 9150485886046581620800) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 107758515421222) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361898509) (lf 123155771842588) (lf 7748515297854340235284) (lf 44531361898509)) (node (lf 12617949332) (lf 9150422815860589019164) (lf 12617949332) (lf 12617949332)) (node (lf 5704933397) (lf 123158993207372) (lf 5704933397) (lf 5704933397)) (node (lf 2056315) (lf 1004418178778546244) (lf 2056315) (lf 2056315))) (node (node (lf 118757994446996) (lf 927848738507571264) (lf 945863679390810148) (lf 118757994446996)) (node (lf 106115557138589) (lf 9150503890549486485550) (lf 106115557138589) (lf 106115557138589)) (node (lf 9224371956933029675162) (lf 9150666044325327929434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 945837291111350280) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 981902379597906006) (lf 945849385739747370) (lf 1319055)) (node (lf 8486466157489704943750) (lf 1008926175378751540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 945832893937762316) (lf 7315693637) (lf 7315693637)) (node (lf 3473729) (lf 115454224498696) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624254603) (lf 3391869) (lf 1062926485121794060) (lf 13624254603)) (node (lf 16174817455) (lf 8855364976076177129488) (lf 7969903274725300846660) (lf 16174817455)) (node (lf 61028197556239) (lf 1008923977160769600) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323242064) (lf 93464864358442) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570224147) (lf 107214061666350) (lf 93461307244580) (lf 5570224147)) (node (lf 66524816023607) (lf 918820091528314908) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441748167) (lf 981897974504915022) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056887) (lf 1004418179181199434) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 927851487487967304) (lf 1062968266563715108) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 1080959576402952238) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12839492372788972978204) (lf 12818087944) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3391773) (lf 129749620129800) (lf 3391773) (lf 3391773))) (node (node (lf 1319069) (lf 136354475565176) (lf 8707709977384637136946) (lf 1319069)) (node (lf 118760746303684) (lf 1008916279908171830) (lf 118760746303684) (lf 118760746303684)) (node (lf 16712081639) (lf 882810540257738772) (lf 16712081639) (lf 16712081639)) (node (lf 3162443) (lf 8117234002149041668108) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 76969572335628) (lf 286725)) (node (lf 1581217) (lf 1117024662070427760) (lf 7969885250431186681906) (lf 1581217)) (node (lf 99739700883462732043010058) (lf 1008919578443104310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712081637) (lf 105013293219860) (lf 16712081637) (lf 16712081637))) (node (node (lf 13624500363) (lf 3383707) (lf 8707854071681992327180) (lf 13624500363)) (node (lf 16174817425) (lf 123154966675472) (lf 990899676335702084) (lf 16174817425)) (node (lf 1071978770998051014) (lf 9150666030031676768320) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952557) (lf 860290894866645042) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013707411) (lf 98966985932852) (lf 108856349081636) (lf 12013707411)) (node (lf 1531963) (lf 918820094212669468) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 8043744299713359953998) (lf 135804116164807) (lf 135804116164807)) (node (lf 974959) (lf 1062972121162809418) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 981894683016511560) (lf 882798990016725030) (lf 1286173)) (node (lf 17248559293) (lf 7527091336166825705524) (lf 17248559293) (lf 17248559293)) (node (lf 123160135155916) (lf 105015306240008) (lf 123160135155916) (lf 123160135155916)) (node (lf 3408159) (lf 846770192460890120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204363) (lf 3424599) (lf 6936741460621285212172) (lf 1204363)) (node (lf 10847144907794593103878) (lf 783705508321542160) (lf 108857020432440) (lf 10847144907794593103878)) (node (lf 8634058123378647646346) (lf 7896107285733515526202) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 105015977410596) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 765693304271880212) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 1116971880747565072) (lf 7969939304621831503942) (lf 8929043885775664726162)) (node (lf 12396576851988690042896) (lf 963880277192114248) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389599285) (lf 118760074313784) (lf 8389599285) (lf 8389599285))) (node (node (lf 83418980840616371454885892) (lf 981884785264377910) (lf 846774590507466788) (lf 83418980840616371454885892)) (node (lf 9224227824150620029082) (lf 9150666010240467468316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1549304248486510676) (lf 123159664312404) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2105473) (lf 1062964968028889170) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 112161125793868) (lf 1062958370958917670) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 864790092823658548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474209) (lf 115461539381256) (lf 141302345474209) (lf 141302345474209)) (node (lf 3359023) (lf 107756703383560) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 76971183112204) (lf 4630814725)) (node (lf 7315218469) (lf 7379535378184181071888) (lf 7305793462074738245692) (lf 7315218469)) (node (lf 59929625501773) (lf 1117015865373425722) (lf 59929625501773) (lf 59929625501773)) (node (lf 131957302051044) (lf 120959097602084) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731956875) (lf 837759151358033948) (lf 1062930883168108564) (lf 9731956875)) (node (lf 3825639461) (lf 7084369465202851627036) (lf 1062968266563715152) (lf 3825639461)) (node (lf 1089988771729391762) (lf 9150666034429723279432) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 1004423675799896124) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237127) (lf 123157785894970) (lf 882808885621522468) (lf 1237127)) (node (lf 68723839311925) (lf 8043618181331607306286) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825608357357961242) (lf 9150566962934502342742) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 990868890009567240) (lf 3195139) (lf 3195139))) (node (node (lf 778273) (lf 117660831105108) (lf 7453331375972059414570) (lf 778273)) (node (lf 118211393167559) (lf 8855364995867386429492) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 860285394758287372) (lf 1990887) (lf 1990887)) (node (lf 3309881) (lf 945863679390810120) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 8707745985290935238668) (lf 9740205138888510980100)) (node (lf 11142328850567594852366) (lf 7600977371862391160848) (lf 8117513251714218213436) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 918839885421969472) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 120952655151142) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389073414974177288) (lf 89620667662364) (lf 7748524305053594992660) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 1008911880116764700) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820741) (lf 1008923977966075980) (lf 6241820741) (lf 6241820741)) (node (lf 16846315707) (lf 1062957271447494724) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 981891934036115520) (lf 972886377069330468) (lf 1269787)) (node (lf 105565801316508) (lf 123156979941422) (lf 105565801316508) (lf 105565801316508)) (node (lf 68725718605909) (lf 1117024657305698416) (lf 68725718605909) (lf 68725718605909)) (node (lf 3408145) (lf 93461307228168) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 123159933378650) (lf 8117540263416377835562) (lf 1564827)) (node (lf 48933703852103) (lf 9150666023434607001652) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941733) (lf 1062954524816015372) (lf 1941733) (lf 1941733)) (node (lf 3195205) (lf 990907372917112840) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3178833) (lf 76971182948364) (lf 548871)) (node (lf 15101075617) (lf 136352529088632) (lf 1062947375842721842) (lf 15101075617)) (node (lf 120410416455883) (lf 1116992771199762486) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040049) (lf 972858889748545556) (lf 2040049) (lf 2040049))) (node (node (lf 1946263563) (lf 89620667195420) (lf 846758097832935444) (lf 1946263563)) (node (lf 92487031319406406334308386) (lf 8043744265628499492880) (lf 8707809066472044118084) (lf 92487031319406406334308386)) (node (lf 8781650092016033906830) (lf 918844280784126024) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 942163) (lf 1004413779524010034) (lf 942163) (lf 942163))) (node (node (lf 12013756563) (lf 1080962877555081268) (lf 801734195516096548) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 927827293467426844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061571270) (lf 963883578277150798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105591) (lf 118753631862864) (lf 2105591) (lf 2105591))) (node (node (lf 85835946946058649289785356) (lf 1080973874818842696) (lf 118753161838630) (lf 85835946946058649289785356)) (node (lf 581699) (lf 7084387492795500675124) (lf 581699) (lf 581699)) (node (lf 121510666272924) (lf 107764957872136) (lf 121510666272924) (lf 121510666272924)) (node (lf 3195173) (lf 945849385739436040) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3277145) (lf 7969759128750899150860) (lf 1597587)) (node (lf 7181033515) (lf 7600869285471334072336) (lf 972888576092618808) (lf 7181033515)) (node (lf 51132727140427) (lf 918836584202731578) (lf 51132727140427) (lf 51132727140427)) (node (lf 15772246187) (lf 122608700391460) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 981874338628845584) (lf 8707628896098669903892) (lf 702640716170477700)) (node (lf 33538930286643) (lf 1008901984511967260) (lf 8707854103567829532742) (lf 33538930286643)) (node (lf 47834460741651) (lf 1117002666804412488) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936103172049240116) (lf 882810542942093372) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 99516339626131) (lf 100066497888310) (lf 97861903990820) (lf 99516339626131)) (node (lf 35738222026805) (lf 1008905284254859310) (lf 35738222026805) (lf 35738222026805)) (node (lf 136903762043081) (lf 123159932780628) (lf 136903762043081) (lf 136903762043081)) (node (lf 8658034801) (lf 1062968266563772504) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 113262784577614) (lf 1062970465587003430) (lf 121506572181645)) (node (lf 918844288368394372) (lf 7896107282434980642868) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564941984) (lf 120952655151112) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506479) (lf 120952453529608) (lf 3506479) (lf 3506479)))) (node (node (node (lf 107762072780933) (lf 3309923) (lf 7231970430594467725324) (lf 107762072780933)) (node (lf 4093943821) (lf 837748703850086416) (lf 7969876248729490063420) (lf 4093943821)) (node (lf 51132458639373) (lf 1116994970491748410) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302001868) (lf 129749620613156) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 11745222795) (lf 918823944650850332) (lf 846758099175309332) (lf 11745222795)) (node (lf 4094074901) (lf 1008906382558543900) (lf 8707854110164899299410) (lf 4094074901)) (node (lf 5973385299) (lf 7896134317226884448332) (lf 5973385299) (lf 5973385299)) (node (lf 9150697582724241866934) (lf 1004411581708681284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 102265521143866) (lf 945859281344233508) (lf 14429642899)) (node (lf 4094074909) (lf 864786791604420654) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 123159664623702) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 801722100888010760) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 15033983060) (lf 8117414162626811232298) (lf 188431)) (node (lf 118210990497927) (lf 123157382594612) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 882782499154460684) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 108857020432392) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1188989885118226436) (lf 3424633) (lf 7748542315054057996300) (lf 1188989885118226436)) (node (lf 16040452239) (lf 8855355968876922372112) (lf 891820483728162884) (lf 16040452239)) (node (lf 990904631520952460) (lf 927847084676726848) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 129757338239014) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 95668451049518) (lf 972858889278717972) (lf 9731956877)) (node (lf 135801968418967) (lf 7600959364060951412764) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762089264516544363790356) (lf 1008926176989364300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1130536563082215610) (lf 945864779774967878) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 3959644171) (lf 1080971125838446656) (lf 118753162035236) (lf 3959644171)) (node (lf 516143) (lf 963865986091106350) (lf 516143) (lf 516143)) (node (lf 68725718605853) (lf 115461539487826) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178773) (lf 107756703219720) (lf 3178773) (lf 3178773))) (node (node (lf 1826967) (lf 1117012567442522202) (lf 882803388063350834) (lf 1826967)) (node (lf 44535120437257) (lf 837769594571014198) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 122605478903828) (lf 7986798631) (lf 7986798631)) (node (lf 3342661) (lf 666609713080860684) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 1062926485121433612) (lf 1138821)) (node (lf 352291) (lf 8043483056850111528976) (lf 972880879511109688) (lf 352291)) (node (lf 120410282221707) (lf 123157517140022) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 1062954525352886292) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 810737552788455440) (lf 945837291111481364) (lf 42333143965709)) (node (lf 100617462112403) (lf 1008926172962832400) (lf 909835981749305414) (lf 100617462112403)) (node (lf 62127843434569) (lf 9150503904843137646664) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880243) (lf 122608163455032) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 107214464319540) (lf 891806189405683748) (lf 1220629)) (node (lf 103916399583387) (lf 1080949679992766492) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798001593970114710) (lf 981897976786665550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 129749620613200) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663780156267462668) (lf 927853684363739212) (lf 990895278289027110) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 1008908583192444980) (lf 1630403) (lf 1630403)) (node (lf 778327) (lf 108858027065352) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 97860293378056) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 6936777489418304241676) (lf 1409359877)) (node (lf 129204361715851) (lf 9150395787665754980368) (lf 118753162035256) (lf 129204361715851)) (node (lf 59928551710789) (lf 123157785247802) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 122609103093796) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918820095354028164) (lf 123158389719056) (lf 801722102901522452) (lf 918820095354028164)) (node (lf 33538661834789) (lf 6862999529118679597084) (lf 1062960569982255178) (lf 33538661834789)) (node (lf 102158438020455122562727954) (lf 9150548940839411433544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 105015977574460) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626117) (lf 900822190994817082) (lf 103358120001572) (lf 99516339626117)) (node (lf 4094124085) (lf 819750795330633774) (lf 4094124085) (lf 4094124085)) (node (lf 15101272265) (lf 131956428636244) (lf 15101272265) (lf 15101272265)) (node (lf 17249018081) (lf 76968229961736) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117288054694580748428) (lf 123159128072270) (lf 846770192461004842) (lf 8117288054694580748428)) (node (lf 1630279) (lf 9150485879449511854132) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 860268902083624972) (lf 942183) (lf 942183)) (node (lf 3309875) (lf 909830483788398600) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 8117414146134136815628) (lf 4764803079)) (node (lf 1351112876378849292) (lf 9150449830861283524624) (lf 7969885255928744820796) (lf 1351112876378849292)) (node (lf 100344827939109294114897932) (lf 8043681241621995257920) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 12818251814) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 981874339434151964) (lf 7305793440084505690132) (lf 13892968591)) (node (lf 12617949362) (lf 7527109337371195686940) (lf 12617949362) (lf 12617949362)) (node (lf 51132995624981) (lf 927853681746493516) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130777) (lf 122608700489796) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563860629) (lf 918839888039215168) (lf 891820483057057828) (lf 14563860629)) (node (lf 106115557187765) (lf 9150485876150976970798) (lf 106115557187765) (lf 106115557187765)) (node (lf 138003407790235) (lf 1080987070501879898) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 891794094777597960) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 136352529055828) (lf 8707746001783609655338) (lf 86441664369572614215221262)) (node (lf 7896134315035445444742) (lf 1008923976355463220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8929278100447367282850) (lf 76972189941772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 111056043720712) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597722763) (lf 3187075) (lf 945832893065330700) (lf 9597722763)) (node (lf 1433745) (lf 7896134284241535614992) (lf 8707755023276515573828) (lf 1433745)) (node (lf 1062970472097415308) (lf 1080969471202066496) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577380161132323242064) (lf 882798991828877354) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1543675923) (lf 1116988376039227438) (lf 8117513229723985657876) (lf 1543675923)) (node (lf 135252682399894) (lf 8855337961075482624028) (lf 135252682399894) (lf 135252682399894)) (node (lf 103367511432038939215151126) (lf 9150666036628746534988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389369917) (lf 1004423676470984774) (lf 8389369917) (lf 8389369917))) (node (node (lf 12550643867) (lf 107215269625920) (lf 990907372917112868) (lf 12550643867)) (node (lf 1564847) (lf 1117015864568119342) (lf 1564847) (lf 1564847)) (node (lf 68725718491165) (lf 122604941836296) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326229) (lf 115454224138248) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 131956429054064) (lf 1062947375842525234) (lf 2214830097)) (node (lf 13490512069) (lf 864791192335286326) (lf 13490512069) (lf 13490512069)) (node (lf 1892551) (lf 105013293023252) (lf 1892551) (lf 1892551)) (node (lf 3260743) (lf 7231790286609372577804) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 76971182964748) (lf 1138823)) (node (lf 10773348927598900822020) (lf 6862972500923845558288) (lf 945863679390810168) (lf 10773348927598900822020)) (node (lf 129207314768011) (lf 7527136375461634375738) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040960235) (lf 105015306240036) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000833945388945089052676) (lf 878307490117713936) (lf 846758097832951828) (lf 81000833945388945089052676)) (node (lf 133603213631667) (lf 1117015862554853392) (lf 945864778902536262) (lf 133603213631667)) (node (lf 44535388905489) (lf 1008919579651063880) (lf 44535388905489) (lf 44535388905489)) (node (lf 1126035163082014898) (lf 12818448440) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10182836931262867980292) (lf 900819985864507427) (lf 972870983906312228) (lf 10182836931262867980292)) (node (lf 138001260109995) (lf 1008926173768138780) (lf 138001260109995) (lf 138001260109995)) (node (lf 66526426882121) (lf 9150666037728258162766) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023647) (lf 990907379560972370) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 123158993854540) (lf 945863679390810150) (lf 121506572230805)) (node (lf 46734412161093) (lf 7527136372163099492404) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 122609103093768) (lf 1827031) (lf 1827031)) (node (lf 3375405) (lf 972875381952888840) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3178845) (lf 8707664920497642422284) (lf 2483134469)) (node (lf 1053944578863022218) (lf 819734302656217104) (lf 990907372917112888) (lf 1053944578863022218)) (node (lf 59928551710733) (lf 1008923976758116410) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501005) (lf 115461539381284) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973575) (lf 89619862355984) (lf 81369229623316) (lf 1140973575)) (node (lf 3557187605) (lf 810733700471226396) (lf 972892974139195472) (lf 3557187605)) (node (lf 133605092909203) (lf 981894678251782216) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 945859282216828988) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659591) (lf 927848738104918074) (lf 5369167908) (lf 5838659591)) (node (lf 8389107771) (lf 7379535394676855488558) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 131949717749844) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 882782497342062600) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414157133615890572) (lf 1117005968225271886) (lf 972870983906426922) (lf 8117414157133615890572)) (node (lf 98531217821735768226848834) (lf 9150503893848021368884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 122604942032908) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 990895278289027080) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 882782498147827724) (lf 13355901063)) (node (lf 1433647) (lf 900799095949033488) (lf 945859281344397372) (lf 1433647)) (node (lf 130306960629963) (lf 900825486912454720) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449731119) (lf 108864469516326) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361898505) (lf 123158389817372) (lf 7969876226739257507860) (lf 44531361898505)) (node (lf 1499191) (lf 837755300919853084) (lf 1499191) (lf 1499191)) (node (lf 51133264076869) (lf 1080976068271833164) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615707) (lf 972885278027612228) (lf 8389615707) (lf 8389615707))) (node (node (lf 118757994446996) (lf 105564055699520) (lf 972885277557686308) (lf 118757994446996)) (node (lf 864795044787683484) (lf 927837186387722286) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9224371956933029609626) (lf 1080983765658763354) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 972858889278226440) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 123159664943190) (lf 972870983906623530) (lf 1564833)) (node (lf 1646665) (lf 9150566944242804670516) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1004418175020449804) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 118753162035208) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476787339) (lf 3416479) (lf 7969939272735994298380) (lf 11476787339)) (node (lf 16174669969) (lf 9150512881256066826256) (lf 8117477227315245695044) (lf 16174669969)) (node (lf 100949364644900102929465358) (lf 1008926176184057920) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657395039200723024) (lf 1004418177033715754) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 3422773267) (lf 837768497676632116) (lf 97859890626596) (lf 3422773267)) (node (lf 66524816023605) (lf 7896125283639350624284) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804250415315) (lf 123159127425102) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056879) (lf 1004421477716131914) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 109962102210632) (lf 1062970465587003428) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 1116988373421981742) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890977997) (lf 6375637000) (lf 123709890977997) (lf 123709890977997)) (node (lf 3473693) (lf 107756703236104) (lf 3473693) (lf 3473693))) (node (node (lf 10805813393) (lf 136354475827320) (lf 882803388868755506) (lf 10805813393)) (node (lf 1663051) (lf 8855337975369133785142) (lf 1663051) (lf 1663051)) (node (lf 16175128777) (lf 882786897200971796) (lf 16175128777) (lf 16175128777)) (node (lf 3195211) (lf 8707529812508821061644) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p36851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166c2d653ef8cca4bb22b0c59d0ac115762ce855c8ab716742ad455f8b3a157a2d5c59b0b5516a62cd85a88b5f166c2d753b584364ed20dfc21d037d4cae1ba932aa7db07dc04a92e90396063a3c3c78703ad4fae29b8be2a7d306740fa53e78ace2f4a414c84910511ef643887bca7cb1bb45ef53e38d620e9c3f68868a7c309ac03f823ca7bf1dd443453dd841214dc0b1519f81a6033c01843a7871a0e9a86fc3750d86052417a50a3a146133c27284e321b9428e85184dd09b2437a851d0f509da4a2a263c39b098d428685090a309da467a850c4dd09b242829edc16b03254f6626e928c8f071f8c3c153d782e21b8c25685468cc708140ad4191812a4d7c0c846618cc619842eb53d586ea0524178486f90e221ba9cdc38d008a04949cd83a6898f1a7426343cd8b3e1b241e68514a7a7082429b815e898f044c26353d1873218bc2eb53cf80924c521dac04b07690c9e1b98326a79b07649e5c1e302b54f260f081ef02b54f1e9e181fd03c606e29e2c109099113369e284d3099a457a9e2d17509be4572148c21905214f0e0fe815aa7830e6c08484c6a77f0e6c263475f908e1d7a9dec20502c54eee1cb83f90bee0f629dcc0c104d10ca61b98328a76f05dc0dd53b58c5e021c11f53b38cda19a42eb43a3871a0e8a2d8c73b0b614ec652d809515d94ebe54f809516454e365f38bdf271a2faa9d6d3ad275e419421b9086a75f4eb49d7843520cd4ebe21d93ada0ea41cc226905ca7571124222843324fd4ea60a58512a74f10f421c9294a74b078c0ae53a38bba0ea23f6c8470fd94e860ec81e302c54e7e98c81248eeb211c3ba539d8d161a14392539b8fde1dde3ea8776a733080c38d870d0b0a16ba7e5cfe709b23f2a377c5c50b8e1bba9cbc11d0325122e2cd80cd09154e561b8873f041e0e229c9c73f0b5d4e4642f885d0cfd4e3e32c836f0182099a9c6c72b0dbe18dc2b586f90cfa4e2e43e887f10b14e2632c86390cf94e1e396837ea70b0e3422185dd07494e0e22280e114d94e062f39162a6fb1cfc9be47b390ee1eca9bfc6390c7633d29bec59b041e16c29bdc20526f3033407941658bc6176c8b1416182c2076c0b253778226132a176c36d05d94dd601d83a500cf019c9b9c75b0fcd4dc601d83a4854300c497a82a105e94dbe942845120f14db603e8422a6d71f5c3d3c8870f4d4da60ef81f101e51df643f877ca6cf081c313c14b02c502e63138670816b02d400b80b8a6cb01f4212535ba6c64a249ad9278a6c74d8c21c843720f94d8e95b845120d94d867e28fe3086e3f5a9afc1cb01d14d760b68548a6b710fc21b905ea623168406b9310a6b301f421353579f8a3f8c2288f42a6ab4d54944844f20f94d56226845320bd4d4e83d92c908a24a1a9a8c5e7269f188c324534d8092018c018534b82924d261038162a68f1b8c0b8830ca68b0dcc37586610e494cb62ce83730dda1c920dfc69d02260a9a0dec1bd03b206fa1e2c5f100b60f12994c069264f1e3c3adc8790eb51d4e99385e92442179c921932d0f261d4c3f685e924420e348a080470bb24ca29a1c107265f01240d68138a64f17a49109141008e084c2f392430bb2170c2de821f048e4c9c997534180ae01aa99fc1870a7e163a99ec42d246d4cee37984eb0d654ce60fe815ea66f02bc0cd81a503e9214e4368852a65f094415e932f237d4cd616693338dea1aca998c1fd040e0d7a997c23f242e0c448f95329a6520e92996c443246d4cae366815505e91ff63fe88770fc94ca691b83ef1f594c9e1238253237e01ec82453258ffa21dc3c643b38056005c1d953238bc2011427683a8a643174c2df83b588ce0ed298fc6870d061c9298ec69b0dda0aa298dc4dd01f6049a98cc7910ee721543b9531780960ec298ac07b015d4c4e2cd85b0a61b1b5c082c6d90e49040e1cc862f010e109206fc39507f60eca003c007000a4c32031c105020607d2004c0c101be018c0618008a62319bc24552ff8b4219bc24752fd849644821d7c395075d002697f8039221217a41ca803300124bf2987c05f00614c363488290a61705240ad53098b42122a3ced2f303e91d5e3ab879c8013002400380010be2089c1e1879b0ff3211c3fc53078e1619fc442888710ad4c1643b87fc8fe30e541da47458e8a1fc288cc61b0c32446240ec02702711d263a487fe8fe7052c0fa474f8e9e20723dac74f0f691d263a487f2a6072004436881aa6030e541d952ff807600e48ad479990f21e6297ed16507ee0eca97dc039006a403a97cc107027120163a988048f2f21dc3cb52f78f2e21dc3e04769821204e2327c85f0ed1053e0a781530061192e32785bd0c954bd60a8814d00614bce0a3814500614bc606080eaa5df18fc04c8454a5db1674207848a83a7074c0e586e1061e1be4975c7c9110e21ea1c0c36907014ba604a80e2a5cf07f4970c14902c54b7e2289248a5bb07740f281baa5ab4b7c97092dca3f34b548fc82af058244ba8fcd1f905624532972d037057a402296fc2c325bd4b8e38a870d02ee0c9a970c2b5058e449a96ed2dd25bf0ae41669124a5bb44dc15e91eca5b7125c66852d9893e124453d52d7893a124c64f52d5a3e244fc15b9214a5a3012c96852d3809204e279ad2d31e6a00d401c8fee9e6b4b4c7a5803f1e694b4e01b803d00863cda968c45d0769) (ReplayFast.packedGroup 6 0x221c4308863101a1f84a0781c527d64dec2968bb717924ffc5ec540397d62f9ca34832d280607eca418ba4a8072f9c5f5872b28d22f8c2c2832d0c7252245d28361281e05dc3ec87dd10aa217433e94030e062f7c9f386f8a91352145f3541b82f2506a9f1c7dd10ba4f8aa43c1ff01564de2a42d469065a520e1ac8b99282a09d45985481841216baa3fc09528e951f602583aea8f7072ca055479843e51de3ca87eea8eb030411680e9271e51ce3d38764a8e307ac0ad546f8dc610042a4546da5ea0bdaa35c0c5090151a65618beb06ce0a0413a8283146e2cc45f381f7012a030432c872b0c722f8c9aa84a328cf4df429b8bb6a8cb1bb42b054638b22157aa30c6bb028213e2a2fc0c12815517602480b0a8170e04a0580e8a8b706fc1955459a7fa19f2a2bc8330ef5515620794538306157a3c3c77d0f0d514637c944f8f06220aa26cbb7092e2f22a25c253205951260b886e3061d511e817825323d151160ca9443a74e03a2a20c1710a9150fe0958030a87b0ffc207883b17bd50ee0ee81eb02b950e60a482f6a6bf4d7c0ca54378bd60eb2a1ad40b070150ce3968380a863080c2c285aea85f158c2bf8bdf17a605b436f854709ba064aa16c5f7090d50ae0bc855ea853195c23f542789ba4a0aa12c1e501e5508e0b6856f28431b7c2a453f987021f643ee885510ba19f438193f90df1507e5ec85458ac616045ef8bd30dbe12b437c8545283b1f54440541b881e157aa0cc20d0b5d500e5f5872b06c218e4376867d0abe195ca015417881e4c42a0ac6e1110e196411693f590ae1e9c3e493f504cd074e37086f903a621ec3d38266a827103c340c1830dda157a33dc6810dfe19eaa08c1f9281f1ccc1c0540d8df21c0c33e540b8ed61f7aa04c38104ba1e8c3ee540782da0652a02c0cd27dd500e2078bc8a80301f405b53ff8cae0ee424053fd8fc2218a9fdc2090a6e4c4a9fcc57117a54fde0d985aea7eb072c18753f382da1b7c2568546a7c7195c33f53d78aea2f4a9dcc65f04d14e9e327877ea7471d3c3f553938dbe151a9c4d38b0df14e1e0f58162a6eb1fb43c2537188ee11c4207858a8ea31d443c2535d83ae21329aac0e90cfa1db63b68862a6a71994246533b8bc24f8a99bc3c70a2920ee36f883a81d7030c075533582261a7415452f18f420962974c015004204e2446c5db0df106460fb81909117012499b42a186ea0a82444c38d26e9221e3959388910b176c99d487f8bc64cd243ed35526a521e60fb92e890ef16549eb4871887e4e9a436c36f2771219e2cd939290bf0da49c34849871a4e8a423c38d26e120ee2ca935c87070da41c1426786de099a206c39108191f8e0fd92f0877f0e3c1df4229842a08a2113c215044d089610a822484d30dbc134440987221022132c36f04c9087e109821e85270864149428f84320a3a1bfc36906fd0df61b4837c86f70da41bd43a5871a0e921d0c38d07410ea61c683a8896b0e4c25a43c1871e0f021e1c38f078512c61c984b089730e4c25c44b3872612ca2a4c5950a9111fe2cc847e8a8b16542a247e18fc61f823e9c7e30fa51ec63f187b08edb1f8c3b641d79092075a3c0c8490f0120264248808901b212440647d5909220ea3b5c8490ed5004e3ea80128f2b1f543ca47618faa1d823dcc7d50f711d464238750908b211c4224831908e20c240fc847103d217642f885c9017217c40547ad90be1eb23d1c85f0f45208e4388822904f21c4413485590fe21f241ac87f10691f2e43f87ca8f4321fc3d0484b910e212a3aac8870ea920ce44388328f93221c3e447bb910e1eea428c85510cd210e42a8842905f215441747c590aa1f12420c86d1081204e4368812900321b4400476390da1d8a408c87910211f0e43c87c28f1721dc3c5474390ee1d0a40bc877102d1c2e446870a909f2224385484d91161c2a425c8850e1516e642685b88f17212c2dc478990a216e23c2c84f0b71075e3c581d68ef31e240eb47558f0a075a0a1c7790285004e3aa80128ea31d44009474d8e9a004a3a5c74b00251d1e3a380128e871d0c00953f1809a1fc2185c36b06150c361b5830c861f0dac18745478b2a151a27ac59709e913de2cb84f689f7165c27d44f98b2e13e2240c59909014b6e24e92da880f0e44203440b8722102a202c391080912de1c984b6a7c3086c9f045b18b3616c21dac39507694ea62cf93a8a7a3086c9e853c587364f129c0c5e927014db61cc936ca6ef1a749bb535987324d62991c38d26454c7610e931ca68f0dac9a3536587324d921e2c38f07894c860259320a62f0e5498b40df8bd2037a139c37704e5123e2d0848e8473086c11c423d843608f211dc21b04754b461cc92d087630e541d845598b3a15621d6c395075910a61cc842888470e64211442187321082244c5a10911121e2d08486891b168424642f386ea0bca17bc37505ed130e1cd84c286570dcc195432586e60c92191c373064508fe10d823e8547087415142a7843a0a9a265c39b099513161cd84c487b70e5c1ed45178b3e145a28ac59f0a29144e2cf851285e30dd417842f586ea0bd2155c21d05550a9610e82a4855308741544241843609021eec39707b90f661cb83d887ab0e5c1ea43d7872e0f5a212c3990849109e1cc842689930e6c264450f8b3e143a288c59f0a210e261b883888b5b)) (q (ReplayFast.packedGroup 6 0x192c31b857124d909ee3bc81ff0a8a09ec24b8bb717c62e6629b85aa922715143bc827b08aa244c25084a309362efc5f18bb71792080c9cc85af0b562fac393873f0a522e945ec8bd303f60e043ef87d528362f7c36f84ad0ace499c2a3887726ee059c1938b988a8b415c51b942f0a8a4f5c5f5454597d62f8c82b8a370ef24f9c5df81ff285e0a1c5d2872d0c7e507c5e480cd0cca4c241ff873b0a8a4c4c2968bd8a83f09ec2488bb717c616042d88bdf0a521004a0f542fa0ae28dc5f5942f0696528aa17c27b0ef24f9c5df8be717c62fac2c08bdf0dbe18dc3958bd3093a2edc2b184550df2220444187d50fc2192c29b937d24d62e9426783810382151a82bc27b20ae4f9e3bc858517c54f5e1438ac296630dcca4b4ac386962e923bcc45515864f9c5d28779285e2f8c10685af0e762f9c5f5834d16622efc2bb86370c9649b2598cac327ce2e945f1942f0ef208342d78beb069a1cec5f3872703f24f5c13b8b310c724fe456193e7174a07e45f1942f0ef208342d78beb28661f5c3d3870d08aa1b8436f8b9917be504c0c18bc9065203141159494a85f158c3bc8ac327ce2e940fc8beb069a1cb4a1987df0f0250bc5df943d17ce52e404594b1291a059c0b68b9917be5304a6254c98c5e4c22a62c59d06e609ec5db849117c62f24106873b019a199498981f5091a4cb402f8505298717ec1ed54b995864f9c5d2834d29715306a338be2a973115431f809d0d124162a1ed42f177e2b0c9f38ba503f22faca1987d90f421cb41a685630ef209ec22a84930c6e2f8c5e493f9041a1b7437086df17322f7c0c1832904564de4045825aa85f2b0c9f38ba503f22fac1a694c317c5415e5df94b917c51de651b93e7174a2b0c22a8beb069a50bc3bc8bbf012e15dc05a90568ef328dca178be30ef22f9c9f2c73b29011de6a178ac327ce2e940fc94330fbe1e043ea827b09362f24a60808b27ae0d340fc943d032a52340b6877927ca2e62a60cac327ae50bc56193e7174a0d3422a809520ad50be5f18ac327ce2e940fc94330fbe1e043ea834d04f650bc5df94b98942127c5f38bb728cf1cec9fd53e7850228dca5c827b0946519c5f152ef8a6e4df213dd2ef04f64f9c0558bbf298a2e9422a8beb069653029f3d2ef27ce0a145f353e797d62f8ca628ba5069609ec22a86730c7249949f3864aa98f05240af5453847a08e43179452a98b0a04977427b95862fac13d8bbf17d64bbc22a8355298318fc93294ab850a192a13dc27b158611541aa94aa84f72b0c13d845503f22f8c9ca8ba484f7158c56192ef17c615fc5ef86df06aa530c5d2827b050e2cc4a608be6a98750cc3ef87d50f0250baa60c6390e564e269c48886a97f07f40dc54bb87961232a5bc247239152b61158328a5df52b451b845517d652dc5d281fb0e5a0d2ca5d808b28be502c59880c317924c445f1820325de16bc39d8be70c724994a5ec4630c954bbe5f594b7174a28dc0fd834b0e5a52ec045940b01862f24a2f8b3126222f8c1ff83810fbe2024a5685630b0a4bbc5df54bb97d652dc5d2834b146e52b422a905317c602649f38bbea96f2faca56820129762f8c39f937d0b5e16140d78581177e2f4c31f94b7264343cc27684dd25124b0c0259321075e14a426154bba95a08045f58a3717c61cfc2d78585177e026431f907d296f0a0c32554ad97d628dc561809508aa52b41aa8ba520a602d4a5b94b985062f9aa5bc455146e02541aa9053295a2e9431c8be324ca52d639f820f08d616baa59c2030b0a51329f3c20308aa16140dd93b702f22e645ef833527ce498aa58c381032a52be3c087dea95b28dc0fb94330fbe1e043b5834d291603a49af8b31018615dc2b78bc9177e505c5ef54aba7ae498aa54d477074d529e31b948ea94b052c28b538d82d64e32a51c281174951560b9817500614e361a094548ef3059c0b6938c8c9f193c3bc54a190ae19f29fbc72d06964fdaa4fc72d066a502aa4ec6c50e49526e20094998cbe11faa4bc6e7064e1a5e34b8724a92b197c133549384024edaa48c6eb0651523e060865926a952360b58333032950ce1a69432a917030407454898e3a09caa41c22b271d51a60b594558dc20c3aa26c73b0b5d50fe312823a8f3b0e7c93c445588aa0a143ce47f38b3e1fcaa01c72d27f11e7651b845528d20cb45f1873b04061e745d281fb0b5e158c2c2858117d62efc5ef872d0dbe18fc9fcc3810df221543ec53f783f60264a0553eb826250fa488c22d061d1e761418455a8d2244c4888be717c6166c10193eb177e11542508493146e2f24066937927ee068405080a70e2a1e729c6c55f17bd11565f39403174a1ccc9fc8a3727d62efca348be304060cb45f5863728aa51349c6867d02f2218440485af0e1a157ca418bd307fe022c2b88454a90b14b4313544d97ce4fe4a268a36a8ab4fe451b93eb177e51a45f18be7065a16049c6944d8cb209dc59853f9a7d62efc5f3832d17d61cac31b9403174a07ec9fc540397ce52145f553eba8d22f8c1018be70b0a500c2d59455146e02ac9f5937b289951565f194690b0a080ca0185af0e7e2e945f5870d0e4e2f9c196849b03f62f24a0787d917a621541b0863928aa2f7c36f85670df1500ea348be30b0a080c5f59403146e02ac4338ba5290751a45f1820304ee2cc42d58be7065a) (q (ReplayFast.packedGroup 6 0x553c6fb8d831d46362426d805500ce0fbc74f4e0785a256826bcc4d901b6360c6bc8e072afb01541f780669e4b1a346e68dfd2afa3c92ad0c21f09ba03ec9cf557d81b60b440218d83043e1e4c3af8d8f266701540324f259e3e3b94aa182471ce93c7e1bb83710d120a226f3c4dd0d1e4cca346c37306ea560ca0f85cd05a61a346e68eaf0482090c73a468d86ea0dcca0f82ad008e1a346d9d56f10d51a36023837506e6507c16982ad2b0616fc2e6868d2a9e36cc6ed8dcb09b221fc10f8de70f261fb478ac3a908561932784c5bf2af909061b98377048136ce1ba8373283e0b4c15695830b7e1734346954f1b661ac426c84e70d5e3af478f86f51e4a11ac3264db386ea0dcca0f82ad008e087c3c987ed0ebe1b4416995830b7e1a342e395a507be3c2478a8d8d0c2a21fc3448db29e2b0f7c36883ef0c2a1a2475b887f1e293c26aa795a107de136478455a5aa9e360c1d395a12b47015403555a189b2369aacfc0fb024937062318dc0ab3b0dcc1bb86250481566e6e682451ce91d263a48408ab3300549805597858e0b446fb5595843e51dc1d2559387ca0fbc7755591808e00ec6be558f81f203ec70f954f1c7d5636163821e80cf00ec03383a6aacb00ecab2558b8ebe4d02ac4c2dd2b060b5aac3c5bb2b0b1714324558386e60dd4ac0c107055555fe3119364aafb1734326557b90a21ac2abcc0432a0555deab283a6a95352a410f55758fda0e9a120c07b048155ce1b983772ae318bc0438240aacb1fbca92c76100d539ae3ba81269ccb18742044e618f1a087a72dc5e3043d39663a787f69ca7178c15e821e9c33166406281d69be34b6464f849514c1370631193589b0755946f88d831cb6370402687f11b0617a472d4dc19b06396c72c8e6b08d2370470c9525048a394a72cce192a4a091c7294d839cb239946c184411cc1360e72c8e6509ce386402385e51b060ab4a3c83a8aadf1e5410f556d809206bca00556ba95e064aab4c5e927e1559e2a59358aacb045caa2556380ea1874205554186660d3461e4e599c320dcc1b895412a4a396472982451b8255860d98362aabf1a24325555d83660dcc1b88362aab711a43f85559822e056aa92ce192a8654b4a92555787f60eb2aaac0430249554e1fd95518bd20eb2aa7c37306ea5536089869d05554c5e2f483fb262d552e2f4954980961fc206fc04d01bd551e23483b0aa83386412882432a8155160f681df02b5550e1b983772a7955067358e532a5b0dcc1bb943ea7bf1a4407c93df052254a43db53df85fa395e09293df0d6139560d6835e9b073864a968e551b060ac472b553f835e4b4aa9ec07b047154ee2f584650759360e6c18e5b2a4307b40ef952107f6058aa9cc0432a5554de98c821eaa4317a40f681df2a41397e1bb83710511360e2f28047043e1e4c3f6952f1b06395c72f83ef1cc1398e27e93c09cbf011c2f283a72a0a136402880571cc6397ca9ac4fd07f254ce2fb83daaa631a4c08084b4aa5f07b40ef8162aa5b0dcc1ba82a3037e507c07a8e631be2137416880430bc654ae9cf821eaa531dd409255278d6221443c855259cd6094c6e055238d221ac2a90d301009a056aa8fc36b0dc2212a3ddc33502821aec14682f905da217c3dd87d6aa3b1ccca05c1fb2815546e3f0870aaa33330464f849b14c12e4655d8bb906822e4234bc69b0d2d545e37086f8aa2b42fc168913eaa271ceca0c5511841a16c2a87c76f024954360f18560a9330314a4c550b82960572a84c08100ee11c2a83c0ab03fe06eaa82c0390bc60b1ca81c06b264f4c9c10f550180aa00ec035937307454c3e0fa810d261d53fe0c186ed0ab953f639b86daa9f7031c0648030a9f305ac370830ca9ef083c43354f5841a4c4aa34c355045a51a2a79c5e5074d28de1a08a36a9e3195c33c54ef90ba1dfa9a6c07b04364d32a76c56f0ad234ea9bfd37f1ac618fc67852bd82aa145a088d3ad10e249fc22892bc821b044408681f4a9d705dc1ad81b4a9d31cb436f856b27f1539e1b9817703e953962c085aea977035433294baa9c705dc19454e1a9c2538c663849b1945538e24c84a31a3d53865518a7f092e298aa6fc537260153760ff80ab019203caa6dc1fd0c4d536611f8272a99308f433394c8a9af358454f849b1a35535633794d381ae1232a24c331045a5122a68d31101ae19bc9da8272a99f0ab4a0f92d4a99b0c3c1c094cb8f961f62a62c07b2983189411e536ba6d6099a37fc22d0662096c3cf87a30f4e1f7413386ff070152e654f8d61094233ca521c2f914854e5e0b68569272d528e3719266a943212ca50535f83ee1dac3c0935e8c9f193c074549780aa08a2a46c1eb05e95146316823ea87b1b7c37c542f974a064a98ec2a9263a1a742ae5347851a4d1aa0fc10705454f9e0aa8514a7af052c28a41d3845a074a9ccc39b0732156a933c22d271e2b0c1875057845a4e3a20bc41717d706042af4be7881e2f4a5f1c72b03ee18e45efc09526a92f660a086bb26b92f4e38687111793157c5dfc1e526112edea278194974b1e043e84ac38f961ea251bc16b0dc251440ca4913809202ba3bcc1e50abd151638186f884f71de42a2827b17c61156101944c84f709ec2a2877917c6080c2d78beb0e7e2b0a13dcbe70a8a1de422a8913146e07fc13d8bc917a64de40558bbf17d6) (ReplayFast.packedGroup 6 0xeb425583fb07ee3d7c7ad8f57099e3842705ce0b009a3d2c1228f4c9c730c4411f4e0b8c4a17a43264e078bd2013470584dd1c0e0c247b98e391eda0b3c7ba843305ba2eea71cce4d1c0e00cc2f483ad1c720c247b9807309ba1a3c07d80151c663d9c30e8e470b1e161c0d58f750866396c4038821081212d423c847b09e23dc41fa83dd0b62561272dc4dd19c61ddc98d86a719c2192c29a85b09c8f3dcc03984dd0d1e03ec29f8e469c9b381c2f48e3906123dcc03984dd0d1e03ec0c38e330b1e3d9c29f861d1c8f12dc40d8801081610cc7ba4e399c0e13742f48f7b095638e432686210c463dcc2ac8e3f8a82336a71cc4491ee9381e26e868f01f617a401982d11c0e38e498d876f102e12dc122864d0c4a188c7c985411f1538e670385e9031638cc1228f929c0f00cc7034e338d12389e31286489c0f381c1688e5a9c0f0b4426e868f01f6381a70dc6c90bad385e31184249c1717a41d6803307f60fdc07d84ab0d1e137470b82d104a63fac7ea84f3096a20843bb931b013a382a70bc4ab1efa3de47ba8f711c23112c2798e0b9b763362703c78d0f26205c3ba84b7267e4c6a701c62f084d37ee6b982929beb11e46e44df38e6a1c926f6c1790ac1376e006806a9b970af485b4dc980e618646e44189859e379c0c488690eea4c6a6e4c43f0811371eab788209b77052c2884db78d9a4af26d3c03f00723cfa6c3c0492b4a04e26b9cd73043d1e663cc878e9afb152c9e24bef8bca011c10f42cb856606341658e891bfa010c15d80f917de35e62f18691043e0a446b9c7b30f192fbe0c68e891b060e361708e9885970b2c159818d1b06011c2f2838d1b8e36dc15d80f917de3722610d4330eaa1f5a5f7c2e1043e1e343cb87b3052216dc11480551ae50e361c684e7071a13b4aae8e1090ff07e4a58438daa8621fc6f99543071a39c243fc5e5008e21fc6fa82d1043e1e4caba8d8707de3a4243fc38d057a21fc70182471c2e2fb62318b838d124d4243fc5e5008e0dcc1b884e9075210d4ab08e1089d317940239478871b179402382bb043e03e49cf4127aa6e049a16ac1010d2612da165c2b3031a0b2c7438eaf1bf6372c02385e50576087c3c987ed05aa3b24274838d109113a62768dfa871b110c75b42d59bf6011c2f28e8701f20aec10f878d0f261fb46c6959d1ce60e346c1821500aa1d0c03a8eb30c460b541d383ef1d6d0b5626d84e91d7a2ad476142cb856606340ef81e70596371c0da82b705aa360c43f82e11b910b2e159818d0596090c5c14b9585c20c0a5c1d5431ce90b2e16a82ca8613188c32642cb86e62fb41658df5056e2e541848b8285970dcc1b882cb172a0cc45d04bed848613b45c1d5431be52e063f088748567063471582b31c452ad623095668f130a4c3dc878882431fbc3bb8120856736ec1598ab506e60dc45c08ded09d2369a5c0c37306e206b41b14ab59c3e360c170837306ea0dc471395431c360c245f6834b17dd21fe1b9837506e22e045c1833315690ace2f08e1f1b760acc6f6887f06e60dc415682af1caa389a43fc87f000a003471c8d7d07de55da43fcded1b7638e4ac88d8305c21a4414887b70f66207c3f68865075221fc2208443085a12dc7238e4d1c6638fc2a58dc090ff10ac29f86b30ad6391c0d7858e8d1b07eca4f42b39c3e360c17080f9008a0acc346812527361dcc3f583a91c720dd424f8a3e8d1b38e46c180db2afa35f2120c341184106363468e2b10fe36ec0c682412b0637b4022837306ea0aac07a954f1c7e13641568d7908564c8c3f78777024935e6346954f1c7e1a3c43f8dbb031a0ab471584d90482560c6f6837306ea0aac00c80f5004e01147058d791c9a370429f84b710421ddc7034d798d1a553c71f868f10fe36ec0c682ad1c560904ac18ded06e60dd4155801901ea009c6bc83711bce22146ed4e0b9c7e13647198e0b0fd64c8c2168e389c1701143b98e07824e061c05b4d79808a136443487750fda049c9918187085602da120d54f1c7e136434785cd0b7e090470d8d791c9a382c703842b08d6118c7238e3300ea18742a084b72606102a705cd791c9a553c71f84d90d1e0ab4002958f1bda0b4c7138e0b0fd6214435986f71c8e11ac7844e0b8b9a16fc71f84d91e29381e34486489af317341208e1b1af2563c7034d798b9a090470d8d791c0f37b4169824b1c4d35e62e6954f1c7e136434782ad1af221a470386b29af31a3c6bc4e0786e60dc437a86f31bb7389c6d3d5611c8d0636aa7837306ea0dc4151941f054a03d41b0818c9af31fb46bc842b264535e626d881f0fda12dc991853f086e4d64719418d9c7e38ac6f681df03ce389c1678d791c9a3c242358e4703721bdc0c68ac49af313b4022837306e20b3c37a8de717362e9c43483331cd521fe34685e11c551a362f18f250d1a35e443f8db72a9e381c6ed487f9b4e21fa703c0471c0d37de00c80270165369e276804705a2087c3c987750fda4c8c6d381870251369e21580b490ff37dcaa78e0b008e369c6fd82c1043e1e4442884d90d1e21fc78f8e169b4f553c70580472b2e136410f87930fda0ea42158f1f1c2e02d422681b31c2135e6792868d2a9e369c6bc8e0a9b4f360c75180db1e4a011c162821f0f261dd43af93331b4d569601380b69b4f553c276959f1b4d3a8e792868d01b6)))) (q (q (ReplayFast.packedGroup 6 0x9c05755e78d721b529bad375264557960bb8326abc711849b255e190de216a828d051086e413aaefc4430896402aaeec43920b1576e03d80b2abb306bc6c353e38d2203e4149478989464f8a1c9c3930f114f7e16493de8543174c1504de7859e379a6bcc2bd1af155e61629578a82b0cfca0a545f83f6517aae0c4e32b8156ae2f995aaaa07010ca814f0980823c2270cc36f1c31575e103815aa9370314a4d546f82e251baaeac1fb29154ffe24b93fea7e715a49f955cf8bca573aae9c15105ed57461a494109b4f011c6d354f9868253e2a72c20329c950ce0fc9432a90b0824a42541b8b06506a433c20b10cd4d4e0669352ab9f011c1d255cdab9a573c4a7833311cd573e19a834d118d5736499897506822322ae5c21d043657261b095c786ce57160bb832aab87012c22e9400ab8317841f883a6ab7f152c21355bd80c604e2addc41301a212229f3c6cd27cd56e62f985f50e492e561588b94ab6f160422a5519ab5a5462adac1790ab956ce10185aa8b9317242e08614ab63017c1eb4fd39fa60fbc1f492729fa73f4c1f08fc8ab5f078c0ed81b6ab5b56b424c84a31a3156b653d8497153956ae30f85e70bad56a62c184c8ab4f17e41ec55a580ba07d296cd2d914da126466855a1ab422a7424e8a6cab43128c24f8cf0ab3b31ac24c8c58980f301c24c8bfcab2f07fc06481f49b970b446e550b5857a0b4485a55918d2e0aa2420c5a1019a07d240dc8411035563eac7844d086e496aac7d25108764922ac2c5971a99560e5bb80c1153d55f633385d697cf15fc2078be72aef16bc0ec81dd0abe55d638c9308aadf18e4395867caacf030c24d865709015596107873f0b5955860428551084d556e03d823eaa9f08041c455478d220a42093c043024d54de0d693ceaa571d840345503858a087aa58c31106c952a600c9300a93f06b448949ab808626aaa4ac4dd0d611d363d982190f160a4c30b874c8ee31d6c3b84853808603eca9546418fd2214c320547b89b23bc2a12c11727914fe602394a89c7f01ec11e44d389a610d471f539f80720154a81539b8bd6012caa3539180964c029bbc4cf1a5537166e28ec31ba94dae02a933faaca211a999c2a706554c6e78385411e511e2608086930f114c0e1428646a57b15bc69750b78d5234fa7d0c68f0d613a0e12982451d053e6e08082929f2711ec7af4e6f80aa39ba703c59b0b3a381a7c5c625047d3dee08382a89ecb18943234f6188c24db27afc05b0be20f0a7acc04b0bd6556a7a7c74b100237227a6c1b106cd000e21b861910361d3c40087eb0816000c4244f258b36167423385869e3f119478ac5eb27e13c2621c83a88997167c2ce85a10846108401385cd09953b262cd8d3a9d8716742d08ebd810e18bc2144eb3803e02ba751c59d0b42108c21080170b7a1fc2705c59f0b3a382a743c31106bd39ce06294948ec7031432f936a8ea303ec34787508ebb1d8c3ae4e718e66195c0fd849b1c9a0e0a735c0551111396e399837c9c9b4e443ee4e478b3e1674708c1090989382e1cd93769c0f06c42c549ab85a2087a434c59d0b42188c210481f8aee128404b81f70e560d34a3d94b0900b1bb40c183288f6b1cb436f93f88f0b0764a12476f8e6e50623a6c307047d186e02d82268b7309147ca44b5896a0af415f8f4a896b3d3c1688f68877b17dc1ec43bb8b9a08fa0c4c311276904961dd80fb1c0e10ac01980170d1e13740c4845b08ca0ef41688125031612d498d876f0f66093c1228fb71f16189411f830706220a4c7cd412585a2137434780fb024a1dbc12782450f663efc7c98625047e0c1c18882931f4112d626e868f01f6062c2a0931b096e205c3b743bd81f63dcc7bd818b0a8212dc40d88410af506261dd84dd0d1e03ec703803300320e4c1de85c70bda186c7be85db03123db43a68785096a1d3c40b8865110a3dec22c8f730c3216e410a8f648f0b137434780fb075600cc00a84f10f6a219443493050eea4c6c0c58f7b08b21e123dac4f1075600cc00a8885024a3dec3b78459260a1e167ba8f731b9211e423d83d71ee11d3615682bf1ed20aa4188824d1ecd186e12982d10426171407d8033002e0e4c255861b0be617dc7c18fd5048a016c7ca874d00e63f6c22c881e877b0eec01983bd1efa0b443b9c5e32b41186e26e80fb0ee604921dec61b0066176c1dd81891c0e094c7b683ab002e00541268f671c1611647ba8f73077a200c6e4847908f60f647b843bd9ee601cc7ba85db03123db426e868f01f60e4c3da874f096a13c41ed8f7108f6372440388051c2208e498889ab1936004c1de87849c230c1c1888f69057e0a4a705ce07075617a40258017002a12ac239862f1c164f4230dc0330bb60eec0c48e0704a63db41d585e90036005c00a83950956185c30d86190bae3d9c7b984591c1708fc11e8319062209b434f881f0d8a0f6a1ddce07009a3d2c1dd84651c150eee0268f4b1c0e0eec705c2531ec5207e9f0823f091a53fc21443bb809a3d8426a868f1e96178c10983ab0856005c00a83930956116c7ad8f5900e61504705881f0816200c402874f0f0a12c42f684f107b63d5c23d83bb193632a424387190ab1207e34786170c3a3d3411f830706223d3c15e810105260b543dbc81f0f6d382e1278f529beb37d41ec4e079c0e01347058f630bd2) (q (ReplayFast.packedGroup 6 0x47a4842824522f95b7eb6f940eae5f139c1d456dfa7fa5b7a732c0751cc95cb627284e1099e43dab95d05522a209148e64f3984863ce2b94d11509b24472b93c2491ecd027e038818b013d5c968bb84dd21355c8e9798662ae4313647bb510780aa015c8835361a1761364860533b89b24cea093c4db024d3f6e9b0842d08863f6ab8fc03b26753d7627684dd243d3d56b8f8f5509b23d72b8fc4ed09ba3f1ab8ec4432d495c6e3f2930508155c6634786b2ae2f457426e9090ae2b147465a54a5a94a14f2b79c3332de55b96b728c92ae27267c24e89f6ae23199c9ac96b4ae1f3ce41238f368b733d242dc8f7cae1b01549945447848e511a2efc0550bbe4ca601c9329043d5c2e24180b8ae13458c8eb824324a55c1e9798162ac1b211c01d960cae0b090c93552cda59a4a4c267928ea59b138c26c92cc8e43087439051a780ae01548d35703ad9e145a515c69d14555c060218f54adff177c10f56fd9f0a091c7b556fba372091c89c56f980ae01548d256f5adea2b8419e8c1c9c9b1ccc7269410a3b34764b1182472be95bde298862697ff331c17e8bfeadeb0d241988ad4ade705ac43f56f183f25b02b77c15b02c2052c29e56eda0b247441229154add70cf460f56e9821a1312b73c01b005202dab72d2d71981438687b84d921c158b662c962d19015b8e2f28e6aadc31ccc1c156a78d6e5a9ab6fc7330cf909961168264adbb0b8418555e1abc219e2b6dc13305b95b662ea84c313fa277c4e688db13ce14742b484ad25955b5e3998678adab103c24456d38e6619e4b68d3fd281d5b3e0ed81eb01e55b3630f925b8bce1922924d25b088210bc924525ba4b610b492856cb872e0e541fe56c98dbe05b42b78546a89f513c37c53ad887248b2438c1e303d602249794111a75a04444388453089e4a02114c33b183d016e02d8228ad175a2c9c6542b8b0250aa5b0c0c301822d825fbc4951a31290e5d382fb17ed1c86390803081cb4e9c0724a2b82261322514ca291456295a514ca4305fe0bf45144a43948609eab63c13327855b162c5846cad87045c16c56c18d720bf4b0556bf8d4e1aa454656bd84064c4aaced59d14a95aee7bc83e922cd5ae61e58060ac970cec56a4f9b8d223e6ab15c7190e3a592a390c7230e42042cb1556b78b961744338437f8e620dfab5ac0cd09115ace3988c80ac171cc4b0556b1819201827e9cfd31fbe4a141f292a0ad5f17a4b3456ad8bf20f52b55c023003e005497a80608543574c15052c59382264424889a4a57f25544ae849112b1300617f8c0089a74acc94292bf09a64b12b54cc8118d6124c63156a78d72304ab52c5dd111152bea57818ead471c8c39096a180f201dc0fa569f809602bab4ec015002e0362b4dc10f06260a8ab4cc05d07b1120635b83b9090213e2b4bc62904795a5604181f4acfb4bccb3e8030ad2704cc9e35691833602dab47c015003e02dab46c6a70d4a2afab45d2eb2a2d5a2600f83d8ad0f0e6ca7f89f2a8b753fca29945aad0b18a411d52b78926100495b56838c7218ec5e055e586b60a6caf256818a725442b3fc1492779372e6e584b507d242d2b3ec12d02b559ee0b3832aacf312443ce56778b8e173433856758b3251bc371966aace7076c2894393ace60bd210cc219072559ce0f1832aace3187c323566f843a0bcab36c59727e61b7cb35c835109d50be2ba94f9068205aca1756698be61852b33c61f0c9155f6335957caccb0a6c19355dda4ba57749295663803a00ac05b56618b0a5062b2fc18306c55976289850f02a60f62b2dc21d07361a742eb565985fa579ab2bc6e302e2151ab2ac179036d594e06c81f4aca301fc11e564fa77e1582b26cccb19621aa45dc4cf999f21aa45e0564b8ac2078c28b544fa89e064ab23d64716d65926356827aac8f1a9c3528b2c88af15c41cf8456ac8b05e42c1855eac871f24a345641862208eab1fc76b0fa158f6013802101b158ee29485b0ac73050427b4dcb9b96425415f912eac6f0d5c15582d88ff31fe430d563583c60bd2b19c0690e8f1d6c3a356178abe15640be93bea16b42d4b0b4481839e1202993d32700c958c602383a8ac47588c7f1562f97fe316c17e8cc6ac5b125c635562b821e07d2b14c18302f613220aac15505ed589e24c8bc6ac4b01ec7c651dd89b24772b11d28907ca4a9230dc5f10c35588690e8fa907ca489a8ecd1d323b20f947c65603821e580a42fc1f9069a217ab0fc8350fb12ede0b68bb728794ab69568feb1faa0f8c7e652ada55a49dc1f59292a55b0f941f892acac3b468c1f291a6ac37581c2af419986220b6208ec11d032f065c0e0819894770c441b14a2b94760bec5154c0d9a7a31dc17e8c0cac3344e47b583ef227d585e84982bf225557ee03c95faabbf577c8b18445202d585666f863919c5584e31c863b19315846b08961307e60fb47b75613a2b60fc47ba56119ef245bc1f7915eac1f060c195560da6e601bab05d60906fd57d67ba95f522b558265c086d4a16f1a9c85b5607830605e41b2560580be14141ed560386260aa2b00c75900d13ace00a8eb2abff0ad489755f3a27257cc7b555fd8622556aafdc1a1015d1fe63cd87f9078957e62c28366abef14b49eb55f587ca4592033c05700cd57ce1f2913aabe300dc7b755ef862e08faaf6c107054d57ae0d980b4abd3) (ReplayFast.packedGroup 6 0x9446f18ec500fa527a782c7eb10864e8c2218e4f1e0a39229d1c5d900760e9c2598de71e0b0b44aca4e4f8b2a5f6a6f3c4411bcd0e9e26c83a69bcf11142168de6874f0e9c9d184b09bcf16f42f387e99e6237a47828ab51e4d12c62ca85970d1e12c2259c5e71c9d0e862cc84a70fd20e82019c5bd0bce5f5477384b30856112c22384311b9e3b84768807d156a578c9ac8edb0aa257f440b8865006620860d781b31bfe379c758403380fa16f4af18ab51db64d642a895fd10421e542f38ee71c5a500401980491bfe0b44b7f57c1840a2102afec68f1ada170c2e085950b2e12e425880f501f6133c6ff8edf009206bc01880b1028e056442044b3afaa12cc6e3cecd07d2364240dc5950b2e1a3c26a8dc7103612c26e3c5950de613542bc44b3afaa38b42ec97dd1db657f46ff84dd05a212cc0218dc6abfb5f54bee8edb0bce3b9c71685bd0bb2364401c82531b9e5f043c68251043e3ac412382bd1cee57f474557c180921a3c2ca8597260a205c41784b11da21354be08ee0afbb5f541ef97d91dbe0fcc6c857d98b7e16ecbee57d58bce0f7c1f783ed07c25f54bec8dad0b7e16ec6bf8d97008e5f5c6d497dd89fa0f6c01093beafaf16542cb84d90d1e5f5c42457db8de615e2becc5e71b695f5e9d184b0afab110c6da57bf81c25efabe9c07700fa4c22417c5990b2a186420248158ec22052292c82f0a495f460398406af9f062c2bd44b38b2a165c07d84b2907f4c1441f57cd88d202d2be5c5e90fe15f2602b83c0af8f0124be057c38b325f0abe2c049035e5cc2be1d5cf0fd2129a252c59909495f060d7940085231a4c148440b8c32102abdfc03500d15ef622d9350af770fdc22c96b4af73126c5e257b79be2324aab8d6852ae24c22701c0871c05181e10485aa8bfb181c2fe85d6af67006c01480b2a1675ecc16882bd21655ed63648514a8a30c64a2857b3a1220afc89457b18956151ab26d64d2c922eb43538cae922f5ec44ed8a0f0d52245abd8d64913ae5ebe3538908ac931a94b2457ad8d321a5439257ab8d8a1c9434c8516af5313548ae517789b245dabd3c4e709da426abd2cce317761a9c67044a5ab9e1fa425252eba5d60c3a3f4c8130fd15e8e0fb8355012a06529dcc1fb06960e025efc1f717bd3aa606293b89d4f3aa475381f4af43179c30a579f89c213940cb46bf8d7e1af42eb579d8c4a556abcdc7392ea55e6632b849b0cf948f691e84d924415e5e3609795878e4cdcbc9c1eb09195e463619438af1f5344144578d878e5352bc5c7070cfd1426284805f07b55e26360851480df13042b0406d80de0004036578786b6538abc2c04b2f0717a498057818c4610a2bbfc5fb0e495df6adc8614aef711cc237976d8bd64c02bafc51f10b516b639b85390b594c66098812b06ee467c0fa817527d5219e433827526315986251849b17554c662c282030b5e1c44bb38867263252ccbb596610a6e14b429c83772966080c2cd812b02ae04c4bb7919f29ce07d40ba803100c209ccbaf93b5262159860de81b72b5e05dcb638360ab9701741eb54dd8cb25dc2433d3190b0a52cc10197792cc2219c386977b2eda53743c280f3037606dc06395cb27d55dee0998785036d5de62c294b32eef53dc144577583f60e02bb9c1fb0e661e241c057718e5e19fabb6c399072a173c2e0864708e94c662c294f72631216e32b872f0cfe216c43088272ed94c66bb385370a7202ac05280ad2966080c2cd82892ee217240ad976f25e5047e021821f2632047abb8c3770256055c445976f0b92467abb7c5cb0b861852bb6c80d090150d60fd943501c55dae1cc83950b9e1704323846caeb75d6c24357698b8e1852bb3c5852b655d96bb28b9d06962ee2bb2c34306a2317abb1c5bb0b8a191abb0c49b2a395d7eb5683d52b620f5c2e2805d29ce5362baec3d52eb70f6c02e9308aeb307dc1aa8095176d0ebe02683aeaeaf18ac21057558c42191aba9c35d2a9d5336198822d0e661964ba98267038a072ca6657538f521e9c3e587d7061e0704a075751841214e4a2cc7372625214e399945906f904a62f284db10a5048e094800502452e0e22d8b82ae2b2f445d08a311ce22f0a33bc4010cae1cac31b856b0dbe19dc43087d5101a152423fc1cb08fd5ace6628c59069a2bd26f3c5db1bcd579639796b2a8d7197ca3555c180765702366c6e72bc905563668154a61f0e5c987552981f654a2a53c4a1294d4d6eb8a8cc2a0eb4d6c83a8443089610c482e574fae9e5d44221844b20855d46823845124395d3e91d9225088a4132ba6c25322215d2e218921aae93113c2209046addb400cb765715ae2a32aab9dd44b2e7641f41229172a8031184a005281a502094c1269114a50340a4123900aa007400cba45075a0ea10cc2229280a0eb419c2169074a0070954125825120055d26b999009048e409ab99c2532e655d1e041831d021e0612ba2c5f30ce15d0e9da846ea5b74b6c67892db09223462ba0c43520d915b62b68d2ea39309148e455958bca011caca573f89ba4182b9ec4d909da425ab98c07d08c602daa23d4472e615ce6b9c9736ae77512c8f15739a2220934803544bae72091ca255739a01e093488d5737a28a413412291c2ae67093412a9112ae1f5cccb875447a88e447c1269012ae6b0934129911aae6709341298f66ae63))) (q (ReplayFast.packedGroup 6 0x15f42108427002e02043fa83b11ada371c24685050b4a32ec677849f152e07fc2c64dc78b2a164c38887190cca5df42958cbb19de12746ab47f58a52161a2bec7e70b32165c215845908c2373c2be83df07f23b346c880e100ae129c3fa83c08afb11643f38461020a002c2cc85950afa371c6888d571976128c54b80cd040a374a6e3c00b0b2a14ac30a8d6f0bee371a2bec7e708b21184082852d0afa373a66bc7e7020a101400581d903ca0214213842908b211846e78cd71ba614b42bec595050a15f454b4dd39ba614acb3486150bee12326e9c5951aae32ec2519379152d335e6e785950a5236443c28cd68fcf14b408285950a6232ec69783ef09b21f9c2ca8cbb07de165465d83e11b2d36f62988cba9adf32a465f86a51979335e0708a968a0b141424281f4820b14b40824cd58bc235bc6b483ef074d20463f2881709da12c43268f26820b33540058405020a20442a7854b1b7a13b426c8e0d19ae3c9c6e981af0b21374e2218ddd0732267c3ff8dd31bce0f1cb814de799260fbc6d44dd3a70636a266bcd6f0732164cbe28ddd088a267c66b4dbd8016101408288111ad633742218dd30a6232aa6b5c00b0c9933560058405020a20442a783990b2610949b28cd50052110c2228de91ad6335e3ff931f0c8920462a7854b073216642c9845f0afe103c4db8cff1a3a13b426c86a50d5a3c9c6b78e0d1a362f143ff86f50db23afcadc82d30d3e175a082c54f0a9610141cc800b0b32164c082845908be15fc2078d6d1db63b9c4db8cff1a3a137437a87ff0d4a1ab46ff8eb11a362f1416986d90d3e107eadc85d6820b14b42a58811020a335c66a41059022002c2a5841f2aae3b6c26e8dff1ada153c20283990b26106c6de8df1020a01246f38c9326f656826f8d713131104161cc87ff029e145c2fb8483020a18526f3c00b0092373c225864d1dcd36f61e383df001616642ca85971db63b3434784dd1b2237fc02b83c10ff61fdc3b0874f09720404745821d0ffe145c0a780492f7e373a66bc4050732002c2cc9365136e346496b84a114f60fe43ff9702902314c420f85510a9e152c202800b075a3b6c26e8dff19ae204466a4cd79ada0e6429981590fe6364424294a51d9a1ffc1f48988902335b41cc85990b264d944db8dcf0ffe335a20fc551083e204266bc44b263e3b9a408c00b0a6233742cc8cff075a32ac0a58d6d093e5f04543441f8a9e10141cc800b0b2614a42d1852b0b020eb46b6977d2b721a2420f8cd513321994a4e85d6883f3b9c22588111b9d101600585990b8a188c6de854b083e105420c855119aa101466b85290a56326c24f8615050a29d266bc59919fd10166f38cd50896110c0058405001614c46f883ad040a35b46e780ef0fe510162e285290a560eb46e78edb0c2a13746ff8285080933562cc8cd10a56333466b86a519a9379e0058f272aae3b9c2f08dd3074e00ec6da4dd387de36d268acd150d4a345a6dec5990b2a14b468884110b0d36e627e854b2b7e17342614d9d89c23b8255ad57d090e123403e80d5006120fe70984e51e55204e27084eb1c1d1fd640987f4904301041d087fd0749206e2cc859500ea187420648198b3216542cb8d43078e3442408c28501691ffe3628e1a801717a400547f9905e20fc72747e987aa36b43f3c4fd1b5115ee79084fd1e5512a62429698806716542c185851975002e2de85990066002c2bd87e70856179c773844b0862373c768807d156a578c9ac8edb0aa257f440c8817102221943ff863b09511f9e2f3857b001600cc2de85991dce1fa43fc880f094e036c71687e708c23b4441788070f72094475881b3048e39dcaad93cf060e0c446ff8e8b21664f8a3f3c0db2bd61f9a3ffc0db0b7a2ad476d882101691fe62de9305102e20bc768807d156a578c23084271db61544afe47e98016373c0058ee704a638b22bdc00b0af6373c71685e704a63b9a2bec0e11b2115ee00580330bce3b9c77084470de616642ca857b1da211b441788030ffe210c408857d094e061c06d80b48af7002c6c8800b1dc2179c773844710363b6c71680330b7a165c01c87e9048e39dc9da8e3f0622097c72e8e8b057a1fe4b7f8ecd0f2615ec4228edf09c2393a3f4cee70fcf0944758457b87f25f622bcc4d509d63b6c7318dfe896701f402480b2894b01f405944078b2e33621d0c5990b2a5f42005c0330b7a179c2bc87e507424c140058db51afe110c41780472fae36746d48ab504a635d2005c5630fce20443f293050f2e16f42ec859900760e9c0058443105e129c07084071b7a390455a8e34880f036c3f29305105e176401d83a70b7e16f4aca824705a212946ee84071b7112962528e05156a3832252c40500fa01ec73c44079afa374a202c1af12250a3e34882bd051d002e2de87090b3216540ea87010966379cbe184a501c21fa433c8407080a215c00580750b6a1e9c13382271cd915e62ec85790076211c1d393851bcd15e66da8d7f008e4e121d0c7eb10860e846da8daf0886139c72743a18fca1d142df85d90b32165c01d83a70742138c27384ed1e563c847098e632f923bd21d0c5d900760e9c3f588430e1216540e681c70e023c141d084b31bce3cc4be184a50af215ec07086f7031e53bc33c43a18fd6210c3f29305088620bc72783a11c92384c78080db01c2) (q (ReplayFast.packedGroup 6 0x304c25e47798afa1a9408287790a66330a3bcc00b020a15f453586a500021de428484b30e3237b45e985910ac20f4c2518bbf133a304e29989fc933b05f40c081d9072e26740184bd38cca14cc6b04bbf8a662a7a284c00b000204142be8a6b0ef21ab41cd850909fa12ec24396b50cca55f44c488b3094627da284c597196a2f5c2848ab5890e5ad43328a910946352a284c5f70b2e32d44ef854d0b2614241ed96c7002a007c02e859126124fbc3918d4b261e128c1028a908ef31ab40e385970d0229dc1cd877909fa17dc4ef853d17ae30fc28484070dae50e4b63855f279a304c58e81170aea50bc75582e11ccd1de624384890e321de253bc5590ab61c645df4a6b8b3204142cb8d090afa347435285331a351fde0c194648e4335b4392457d820a165469781050b3233fc0058001020a15f43908487072e273425e47218cca1c6438e800b000204142be87f7139a32ac4e78d372afa127425184bb19ba2a1cb1585610d3e03341e981d903021c844cec0a926f11fde2cc859519fe273469789cf078e12f4b15874f897655f22bec1050b2e349a082d7510a6e0412202ca83094234a2082c52d000216642cb81050b461d3c2bf876f0fee33ec2be840509151fde4ce86a50fed26762cc85971a1a32dc202849f09162a4a3fbc5990b2e32e4687849f080a122c2c6476f99d633b43528cd88e9f16542cb8d4703ff07fc69241058a5a0414000874f17a655da3a7c52d074f16642cb8cfb0b32165c1d3457b8b32165468a45798d0a59a225ec487261213f41e881e5080e1582259d62b090d107e54284a31a61101e37286e90bad101600585930e321c8c332977c861319949844001880e14b4202800b2aae002c1cc8407080a0c24000841f097a12cc2cc840519a21654677899f080e00041cc800b09fa12ec66e957d09ce12346f180cd270636ba25ec59919a21654677899f096613f425e84bb19ba2ad43fb84e70092384a259ccdd09b2139c790441f80021014184859919a2165467784191dc235ac77386f319e90c26202800b083e1104223844909664c5c1848ee68967373c6f483fb286d107e202800b2aae0004202800b1dc2110c1848f30880f10140008399001616542cb841f080e339c6a189df0832106c693857909660fec2bd8cb31c263b847908443088a04247988de3009200c4a5d86488af7165c69385711a9d15e620385971a4e107c2ca8d430832277c2028ce700020e6400585930a7a32d43fa83ad0d7e0e7c2418ee11ada1b643b78578880f165c29b857b194e1014000857b080e14dc2cb849d0e9e50642be474f8b2e1cec694457b8a6e107c2028001073216542c985970af61d3c4ce8ce519d6324420c87370dae16bca0c81df14d6128c67486650bfa1dbe37287248e9f165c10497510b5e32dc39d849d1aa115ee35282090b5e1cec6768cb9093a354a259c3fb0fed107e20280010b32165c6678d09083e14dc64e441f8b2e1664684849d093e342ca898a76880b16642cb84050966103c000841f1a1a343c3528cfa883f165c2cc8d090a6a1dbc64e8a770946183c68544058966103c2cc874f083e14a42958d031946348c2bd84e709aa13ac2ba86f3080a2c3477395b7151f5d8cbd0457b8e9e1664259840f083e14ac2948ca31a06000428c8cb30af63bd41f48dae883f1d3c259840f082a000400585990b2626dc68d86d919fe2a3c6b8841f19af3c84659c4d909ba3b8406f8e12883f0e6420f4a8f8b3212cc207874f1a3633fc2978c9f0db226dc20a83990016164c27384d509d610146b68edb083f154c25d841e8fef13b42758ee08e9f12cc2cc840f0a5a347420785990d4a33fa259c001020a14b42ca8d2f0b2a12cc2d9cd5909731a946ad44b3800214cc082440581be35ec70683e909fa38021e0c04d260104162ca85971a8604149f28d44820b165c2ca81051a8e34942ca859703ff1a946a441058b2a165c6a185350ede32cc2518a8e800316542cb8105000207fc6a18d251a921a941dfd7511a8d07fe2cc85970afe103c684400183fe184400043a79a1a1a94687400183fe002c202854b2aae0fe41ef85990b2e000476d8da91dde00ec02b83c10e8a1f949c293511e4d00060ff83f90016555c1ef85950b2e1a3c1d380010ff61fdc3b0874f096212e426c84dd000a00346c88dff00d2036c07084b31b9d0e9e7668cd71b2d00062cc8597077e0f042d9800100ae0e9c6c84cd7807633562f083a6880b07fc08285950b2e14dc6a141ff820a16642ca859703fe1fd42028ce51a0e32cc24e849f1a8a4d4c54747f58b32165c6738d09196a127424f8d4b26a62a42202c1050b32165c20287f519f63274687849d0d4a342c3078d0c8feb04140ff800b0a9e168c20287f50cca5d44b3447f58b26165c24681f1019a1c9436b857d0b1a127c65c87e78d4a32da2c6ca950d4a2a4a2becca7093e2a0a202c59719b233b4352975119d507fe08285950b2e07fc673858d19c907fe08283990b32165c0ff854b0a9e10142c68d09196a120c2be87e7093a352a3f3c59713be002c2c9853d0d7e37ca2bec00b2aae15f22c6c5510a96041400585930b4a0eb428284850bee58140fa857d9ada335401d8d688a0b17dc1ea44058b8a10641ea41ff820a16542cb8cb3093a127c6a28285151d041600585950b26101408287e719ae) (ReplayFast.packedGroup 6 0xefc1f383f31b2d0efe77983e91b59044e2fb85990066327c2cb8d090002002c1ec8015022659743608d1b0b32327c67f93010a423c6c26c8ede82270f6400a8001001612ac980841f0fd20fbc76f4033820a000400587090b26071c380811307360efc25d8483131232acabe84b90a0e0f4420385d708324c449848b5503ca07c4066855f0e4a298425f8cc10942324c0198cc50d4a330c39c8c592d665b4cbba86330fae18c4284c7a7290512fe39a8cc50d4a330a25cd57d090e123420c81eb2f6a175a241c113020a0efc25d839b0002002c24184b9075a4c04207801b2afa121a25cc4b91dbe0f8477944b987ce0fb47664483822604141df84bb0736000400583d10906103c20c854b075a175c4cf89cd073e367476f4483877e0f44089810509760e6c000800b09060eb4980801b009655f4203930903ca157c23284b907e6378472282531e5d12e66ba8d7f04a636d2241c41f0002120a1dfc0010b2e32d425c8597196a04141df840f097e165c55a44bf801617dcacc83da877f165c25f8cb4822704142cb8113196a0efc20784bf8fea17dc000800b07b600541d884b9883e120e76f83ef1b59107e1f983ed1b210efe2cb8113020a00043bc83bf0ac20794984871d0e22349c35286db2b090efe08285970226277c4f0800b0e3250b420341ff83c607acaba856082270414000820b02261c7438c84832a1a144a089c14b0002082c1e88397020a002c28987170d8a044c98484190bae2624000820b07a2002c289810508321c5c08986c1072e18549f787ff133e127c14288b2822707942428560820b00040828113077e107c0ee816282270414000811303fd107e08285950002044c2cb8d430b323444105881919760f444f389e900164c241df85130d8a175c2088cef093a127c6ab8285152d0efe2ca85970296350a105c5110a1e07ac38e848c83ff16542cb8d430e3a4ea2082c5950b2e04141df85970b2a07fc082c1130002002c082841f041615ec1e383d10c2a12ce10485b0841751643609672820b041400081130a26076c989873b28b2143c00584b3078e1422082c0010b321654387871d26260774082930919f9041600081130e1e4c4c0ed8511072e16a4b5e86c90d821b1400585950966163c4e48104822716542cb84b91a92044c2cb85950972082c9fd87371a8e1a9469244b98002044c105841f078e5d44259441f84125164989870f0e221454bc984b287930f24335848c8417044c25f80010016164c10594f52a22083438a8737021a5da4264420b822600042ca85170b521cdc39d8d6f0416107c25184b88a2f044c00085170a5f0824989441f883e32a228bc113097e002c2c987110e2a1cdc2d3873b0966043424684c50a130f4430a44bf800216540ee945926261cec6b784b3019a082c2518d31097335743528d5e896716642ca857b19f9082e5428a990d4a2a6a089c001001616642ca85971a8634442598cbb0a120f4c1e8852f041607740f880cd01a2121454b849f094633bc6ab85170226006426485950b2612e4bd687351ab1044e2ca89e70b2e350c1cd8031097e044c08485d71a5e204c321883f08e2356c2c581b30d5a0b6c5ee4517a60216542cb8d43009a542a105c52f0b2a165c6a185090a0e12cc65d80010016082c677849d1aae145c697839f278a0eb476f84e51bfd145e2ca8cef1976164c34c84b91a5e0eb46ac839f0e6a1c82105c5990b2a344429793090b2e350c28483d107a612cc4f3839b00161044209965b0bae1a6425f80310416145c25cc595097234ba105c5951976355c2518a97015209dc105452f8b2a165c6a185090a0e12cc2cc8d110002002c38886650db659a2105c59516e2166468887050f0a03cca64820b065631fca668c428a1316542598cbb0b3234442cb8d4307360004284848d0e3a4f5a284c59513ce166468885971a86000400581eb019a5ed428a8a970e3a1b1424f84870bae104467744b38b2a34bc2ca85991a22206400085971a86002c2598cef0a12355c2508a97019a123438e97112d9e1452284c5990b2a34442cb8d430cca5e5c2d944b38b2a166468888190b2e350c4f3839b2b7612cc0a783ab07f912cebda93370e3a1b1424381058822175a000c5990b2a165c00081050966350c688850909fa121cb5a8665152e355c2518dbc8a13000408285990b2a12cc68885971a8615f425e88191976142498480cd152e128c6ab85951ab61a9428bc60f1ab1142625981050b2a00042cb8d430b32344425e8819197619946ab849d094633bc54b8509290e2c7a284c105096615f40c38595163e356c2c5857519ad12f624384890e3a07ac28b44b3800229ac25984bd07f2121c244871903ca158225eca6b0002142425e84868a130fe425944bd896629ac2be81050016165c25e8d4f0d4a184cac244bd873612ec297957d13fa1a9450044b394d60414000800b0b2e1424259839b097a353c500874e897b165c24384fd1a9d12ce2848a6b020a0004005877909660e5c4ce8a010979267653581050a121de400586650a6659a23bcc5971a9d1426535857d020a000400581c70b2e14243fb877913c2277c65a8c3f133a1c7438c86652afa37b42b08d4b0d3e2c740f184a305162a44a1781170cc52676984848701aa54ca3bcc0010a12002c082857d14d61a9425983970ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x162a6b5c437245935a68af917509b6426220ec0d108393556267921e9aa7138c26c907e9a9306c409c4d47889640726a2c6c10a251ede231957e85271edc1494d43a46e110c9214d159a2a10b421c90789a2b4acc222907089a31344a94441d883a4c22687c45f269d34362f293f89a1703341844d0782961b0429985128cef124c33b4cfba71619e267cc54b145533b6103930a99d7021c317823c99d35eb42644ce58a32058266bc54b0991333e2769250996f14ec0b04cb589ae13da659c20925c1329e28e86d4993f0ccca084c9d82d60d040ca4bb78ade2eda648c66507a61232621c739022530fe11c80d12ae12e6e5cd8331174d1d0e1b983711ca9088e3d982150d2203e43c587430446551a609c59f29392f4e34b82aa977f126cb6f431382d60c2a07dc68f01f6395a0e2c0630272055c9f440ed86260aaa073c0e7038a03b25b8c72f0fb61f74437885d2f161b5259cc72d02da15bc43f4ab581865d8253bc6392eb129ae3739664933b158ca7b4957813a18fc12e485b847201fcb4a484983ee51fa41fcf5d26c120d6bd2964919f120964ac89570061206624b885a90274924ac79264902310ac1ca85a720e91fd6224844720cd0a4608082908fd3188c21347798c06182c2eb476f8ba2170c326474f8e9e410c823842d20891d3e3a7921d0866486a3a7c44527591d3680b824320651c86237978108ed145e22185168e2b0954803470586960cc461846fd888a11448b94643a6de112c22190628c2f18ec31f8d3e896f12dc93945b3a4ae498423d92588b6317442e186448b4f173c2e086448b2717142de86148b1b086c1394297852e0bc21c6c53702c10a3e94091d722c609148334005800a1c540ef837506ee16341478eaf1b9a550c1c68e75045a55742d78b38800b00141c6cd83051e06341c68e88800b0a3c0c680051d110a3e715808b04a6566ca968ee4800b00147158d790072363a002c58d1d5e0a3c74480051d310a3e07a837306ea553415182d31db203ec6fe40059c56001415885e31ae60a3a2c6ce2b04a2090c772952d1ce915ee3cb82248a2f0e7443e84450882421a25cc4b91c9512ee2cf85a107ee141225cc4b91d02091c12182451e663b1c6f284bb055a0b4415e8e1526863a5225dce691d0216746e08f030c3a0e4478984bb0bc6084c28b8ee31b6200e410f878d0f1617b42c94517885a56541f78db089733b0c781857b0a2e379403982d1008612e42f182131cc23b0c78183910e8639a402a8db08a2f15ec16884b90a2e3b0c78183910976178c03d858d0b4e3a542d8874d0bda164c73445b185a2010c2f18e608b4f01ec16880431d863c0c1c884bb0bc6084c188823f0c2e171473485930f1639822c9c59f0b4217c477b83f707a9163603d857b05a2010c28b8ec31e06178c77184ed0b1a3a541888f8b0b2516362bd84ed05a2010c25c8ec31e0612ec2f1858d0b273ccc21b94791091163616880430bc63e2c1838dfa8af713042bd457d8bc636ccb8c457b8a2e385476184bb0bc63ccc1298de500f601240d680b71b623ab42368039058e391c06f96ff1e463cb43c884cf0da655ea28bcec704a23ccc260c625097f179c3448646897303ec07c84b889771a4434784b99d2a382c79144b789b24a9a245c0fb09ba1a3c25b44838dfa1bec25684f70a8e107e41a882487a31604ad9418183020f4220cc14b26710416ad08104880b2c842518a18877f08342d543ad8b7e5da20e6c1830fee131c0e643a78fe241d2105c183039b1bb41934113840e0e22082cc9314c21284660403387ee0eb2000c033290a0002005c7110e1e5e52000c033020a000400585990b2e044c0e687110e6e1cec6868d551aa22f9c67584a10c6e2a4c106848b0b56152c9a78f2726ee3cba0e6c0010a5e00ca089c033020a000400585990b2e082c0e686a502264c4c0ee8d0f074e4c22089c1cd0d4a082c01981050002002c2cc85970e76343c5f38ced0226122c1d3c4bf077d07362cc859719f604140198be7041600049be800b0e0a07340e387010b2e31c466c852f0e7634a4696849d094218dc6538a83019a0834245848d0b5610642a5934f0ac616047978b1107ee0d347738db5289e2044ae0420b8da200cc08280010b2e1c442d494f50afe1dbc1d38665080a044e36886a50b1a12846a940338b2e00cc089820b083e0f1c3098d4d0d4a353a20fc001083e0ff4019420b822600cc2cb84830972044c0008597041512e608981050002002c2cb839b0972044c01985970905107e0898033020a00040058597083e130424183950b2e12e669384bb139a12e2260c5970002044c019841f07ee082e1058d2689070f1c693441f883e002c0008105022612fc1ca803307ee121cb5a84890e3a120c0f580d101aa4cdc0898665072a00cc082800b0b2e277cabe8d4b098200c425083ab19cd143e38884868907165c4598a91078e12ec25c441f801600040828113097e00cc2cb848314ee0ed49f8841f0a2e133c2878da88a2f044c01980010b2e36b4287c3f72f7603841058a90897f103c3f8804d102620fc2a584838906139426e8f1a8907383c2678e0c883f37742678de087a305f401843bf877e138c27084cf1dc2152c76d43bf9dbe13642738f1b0a963caa089c599006634742cc8cff0d4a184c68d4033800216640198c9f0226) (ReplayFast.packedGroup 6 0x1cb45014d55869a2ce26a4c4e31aa934560fe93a50369263e328848693071ccc33f496792ce14641ca839713060ff44c549839b5a273a4bdc6570cb226ec6d988f492cf1464b6589671306146c28f897a9307260428e9751132120461cc881092cf14644b389e1138e1464b6589830a425d444f1450f8a1e4fea4bec8e50b0a26924bdd75113ad25deab5977492e71b0c36d496f83f205b40c9496b850e594a4b3c397073636ea4b1d4cb29f12586323847092bb025443f495983d21c92491c25322a124066a9906291db094c82448a3895e23c2429c03d27bd10360bb832281cb065c0fb80e48027004c403840c8ba7350c91043a3857a47ca15cc395072e3f4c1cb839905720ab42e9890107465654429929b085a4a82429c5e52b2a10ac015801d0732015c99480db11d90e8e2e982b907320e8c8b5842d22dd0e8e1cc916b2d96240442996cb0056173c1cd917522f60e8c2a0823f060e24e2429c97b072e0e648b79167114645f402b847b2d4a25f49888a7710a5240615689012b2a3de2480c3991fb210b47ef48a3872e459c1cc916b08d645bc809847b01c225f4b5a88a291db02cc68a485381b6259c14445d3872a48841ca915f072a3f241cb92730b53015ca8242b9ad960e5448082b922be16a4429839512b248822d4c3951202174c01782a7057a480215cd6cb1202174c017839507320e6c2d4916b22ea23b449182a722620a3449c854122f60ae48a8895d1ad226024aec02f003a352215cc2b9226123b6b6585a9120245044ac8853ad9612bc0628283050225ac45145b3835a02ba2d4d6cb1202214c13c8283050a23b406288a3068616cc2d4865f14ee25f22d9c283018a0a1445181fb12b20dea2d4c0c1120203141a1839707321f7c3eb876b0f4e099c12295d514ee25f424a85b3131625ec39d95f90b51214eb658901131e25746d984af04ee25f41a188a312b22ad424d865704a6214a4aed6cb12ba25844b1896b2cfe228a4b5c0db26960a224b3d37d1315258e2e9802f072e0a9c4b1920726820e6490587610fde573c216920c92c70af448049619ef23eb41cd8fe52d9624042e9802f072e0ac47cf82a7055236dc1838983127212b44c0495d8076011c7bc495985f20bfc4919791132124d632c8657138236cc47c491d872a0e641cd927d09b24ae2475c7170e1a1b6a266c5412ac5016e2f8805a87470e541cc839b22ea457c8b5917b1ef2133488f854100760e8c03a861d2e35232e4988db713c9227e14180c490770e5c1cc96b4818b25dc062896a9073193483a480b867e074a3cec5851b39031606288cb1b9e259c433895912c2202c53b895d0802519c3ce480b818a232c433896112b2373c4b3839707320e6c4b785a70c6e4adc4ae84bd2d6a258c44f84ad09424b0a062c83b095e23ac1b780c5101625cc48e8729107225ac49a8db5109e1f2ca344db58b2a16644b38be712b924d64b5893512c6261e0a58986926b202c4b98729107212bc475836f123a0e6c1cc89350fee259cb36896090770e641cd86e11b6920e625788eb072e0e64328865f090e2572405d75112d503166f385a712d6031444f880b2d0225ca405c6a512c103161cd839912d6379c2d38a7712ba202c3fb8935095e23ac06289590aee07dc04b84951b99202e4b389590aee061c25788eb080220ec41c880b29361254249889f12de163ca894de792b2061c1ca83991bbb598c83a4a77872e0e6448449559bba280a3cec959072a0e644aa92bf0f3912be13b84ae93630e5c1cd85970b3226ec4d8852d1b75261e1cb839b0a5a144249cc399073624e43fb898693d327ec50189e90e5629da6f2c6392a2d12be13a84ae9bc73cf479c8f369bc344cc15a91429bbb237c2b789e89ba7237c2ba89ce9b9b510c6e0c097193924761cb839b0d721adc48e8db712c519f614a82d6895f09e42574677a96600ac1ca801d073202bc23744af913e36cc4ae896f093612bc4ac867712aa37041cf89608cef25ac25789591b6625744b78657113e126c6e686771ba6218431d867c9ba7126c061876b101a03a4a1480970802374c465467783ee232c4bb86771ba7259c6e7c58110253736397861312e537064ac896f0b82173c1ca86490c764a22257c89f1b8225aa09ec13d095e13da6e3c5372d9537066d9895d12de195c24d80c310ce232c5f189768b5b08242d64dbd8682545a6d9c66f1b6536d649a86df0fee259a6d9c3970732035c2474db1872a0e6c6d7d2cb09b24a426d6c39b0a42146c4ff8d0713c136a66d4926d239e091c8a94da99b524bf48bf4da9848609448f5481382f24e6223ac5710aca27ca088c8d5139e11544098111072a0e6423785a682230e541cc84750222266a409c813139d24263328486902724240bb89430b82173c6d495130156266c324881329ee2582409c39507320cc44094da99212022c0bb894303ca22aca7b89611b520e5c1cc84550912276c4e989af066a5d826d4c397073203040618da89b3b52ccbb549099b3a24240fe8133037124964928db7138d36a64d792ff11e1367615689cf040616b448b4d97a8fa0ebc0db419983320b726c8c1fd29cd363e0fe96549aff15d45804d7b829614cc0af45538e4a154c6744d75a50a13b48774d738a5a4df26b8c3352a2d083610694588c3f187c31087249adf5a84b294d6d8a96)) (q (ReplayFast.packedGroup 6 0x741cb8399073625443fb858f13e620440d78287138a5ad4059428787320e6c200849321d213749584071805e10ac2d381110c7601c2088c42b13c615c41a088e880e30e541cd8dfa805f276c1cd8399004a250c3fb89cb117a10ac277802b072a0074394863f134a00bc0388111018a0a1c2ac80b320e904461cd8399004a250c3fb89cb117a13bc394863f134a00bc0388a77135e044445584950463030c9fb411186d229dc4d7839b07321fdc4e5856b0dbe165413f88f10cbe212c43d834b287901c646a842b072a0e642d38811036601c41a5925324ca10b492e407193a615ac36f8595072e0e6425788f106de1964426847f294226bc25096b5115500be012894311aa04441ad8916804b00bc241863f090600bc0388025046222f4277872911aa373c4e5856b085619dc40988230b82173c1ca864d067e494a411c42b0b82173c1ca8399036620e2409c5c10b9e0e5432692948cef23546e789cb0ad61b8433b9441106621ec19f943c8cef23546e789cb0b2a1b841b5842d080226bc6d98a7711e2274c32c94a08ab317042e7864c897b0cb49ca448389de00bc4e082310f3a00bc27780250d4a235223ac1c125d508c64e780719bba00be01288e9005e08c44d4402f872e0e6c0178db713ca165c01288e900e213bc46589db06d60e641a0847513e621dc50187d513de282c3978483109a263c4e24475804a23a41cd802f073237b438b94388683158c4098474805f009447489db1406373c1a089a908ea00944748a031b9e27cc277836b13b601c4498802f138a0d044d484010406232c4b38395073251bc41b882711ca27942418a0b2c7659e44ca448386d61cbc47c4341804a23a4118c867140500be2ca88cb12ce0e5c1cc839b1b6629dc47e8a0b005e1cbc426882911ca12f44f2407187320e6c36e86e31bda27ca012c071004a280a017c65f0cb2271453b8a0a804b13bc4eb807113b608c40b58187060e00bc015859b0ab20d043978731141612bc0628a770cee083c2bf818513e620641b88967004a00ac241813b12d515661cc839b0dba1b8c4f9857f0ab10d06277836b13ae01c44ed823111960e5c1cc839b068227146d98a7717ce23f450584bd13ba27cc32c899113c90d0627789d700e2276c11888cb02d60d0450586770afe27cc41188fd095e09fc199895d1181208e2cc836b0cbe21343ea882286831664277836b13ae01c44ed82311196195c42687d5068223046f4857f13e6208e43b8819930e27921a0c59909de01c4465836b0cae213440680c3130e27949ff8dc7132908c61cc839b0ac615a44f98231140501c60c38399073601c42b18dd30ade15d44e58231a732088e2ac81d90e1a16ba038c4ef1bba01c4bd741d184124c2a038cddd09de259c1568071135e07440fc81f7139e031445589870e7e4fec14389c7130220644e941d180e226c46ee89af117a13bc39489d703a223c425782230cae37744e984af068213bc394816b04fe2574455422386821ca4370816b06d61c2c3c187e10fa61a8c0ca8de710be214ca7c41d186821b840b5836b072a0e6432f870b109e1e0c42a8195104636f2038cddd117a0d0427787290dc2275c0b5836b071636cc41d8a7711e222ac4e981f7018219646f881d10e161e0c3d887d30d4606546f3938f04d253e4038803d01ee08c4111950e9be30e5c1cc839b139e2f9c25e848713ba19449ae4961815e25826eec6a509dd283e02b9632940f12f44e249ff8a5227924f7c98713ca0e541cb8a7728ce27144ca8491073e0ee493749e393c615dc2b989da93c726a42ba899a93af13bc4d289a913831a944cd49a5830e37723a3c74700d52646b358876917b13bc1cb839b1179249682f84d920ed23e632b967491cb12b4b1c48bd8d6e1ae449244ef89de27fa411c633011611c2277c8f9117a269433b857f13de261c27789e28cef544c33b44ef91f222f44d294b311ca275c507857514ee270439d8395072e0e6c25693f3106e208c2778a0727f626441dc84ed24e1281e1cb8399073643ac876847b21cd13be47c8a7713821cec4eb8967072e0e6c08b84ef27f626441dc929f12fb0fbc7e8493589da41bc0d790ea917b23e44eb897d117a27bc6e78ddc917b23e445e9511085629dc4e089d7072a0e641cd840124f249ec96284ad126922f650388f914ee270445e8495085600ac1ca801d073249e420089ef1b9e2394058809720bd281e47c89d712fb0e7ca33899091f323e450749358a52278a47cc8f9134a281c4eb8395072e0e641cd86370b4e24d4b5a89c109264a2426c92c2926b0e6c4eb88f90b4e0e544d28a070c6e4b344088dfd0056007445e80b10942373c0d7932091f337f4215897d141e0d546ff84af11f20dbc6fe8a0f0afe27bc36f85951be210ac4be8563140e24d44eb83970c7250f4440887b0faa212c9f986b52bee278a6ffcdfd141e15fc4f786df085625f42b18a07069a07e431c94029bfb5dac4d28a0713ae0e541cd8a0f0b4e15c431b8dfba59e136494a48cb872e0e6c35b88ca93d3538c386954e91bf255445b89e911bd37ce14380c488ff20343ea8493080211fca104df18e561ca450349dd8b2e16544ee4de9aa265daa6eec42b0b82173c1ca83990c9a37726f3c34127b537363fb89509b6b0a0c32348cb8d72232a15cc967057136b632b8bbe9ad3) (q (ReplayFast.packedGroup 6 0x21fa1ccc1fb0e660e6244fc21b071522460fd96e09047030c5f145b18b62219c411485392ea0cfc4994823904600a400d80ae9047214c10e88230e1a086c2fe871104e60794195873f0b6209e444895cd0b86174410d86472dd922462c292dc90a716c4433821d10461c3410d85fd0e2209cc0f2832b0e7e0d8a411c5fd0b624fec411483b9392234c4af89d9012a2ce22c6c21d04360c8c19281e50e32163241cc57f0851208e1048822906f126425189bc90471f0ca1882790b8600a42e8801b0b5e15fc98084290b8600a42e8801b12c1204604a8d548b6317f42d8827910210e9e2e88029084a170c1d3481983f636b2408c2770f862042409c3352ee920462e885c30c925ecc0148425074f006c1d345b18bfa09dc2fe85b12f6609e445287c3132e25e424c85c30ba2086c324973a8b6317f42e1801b13321fc413c85b1102214d410d97b3051e138ca2348119332269c35289a28f87035c337858c883f107c43b479da77e56d23cdc76f2e751e268e490528f0f0a14057465d843a42c415e908c8bfb23ec32e85fc8cef1cac6f2465daea223ca2fec8f70d4a23ba201c1830805173e33482728b9308b432c93f50cf1170600e97228b7305c4371830f04b61e8c3e745a787ca00ec170855980b6562c3cd450f864e0c8c3168e3e896f06bc03e945c895f331457a856f19750f8e7e984b7095e0fb41f18fce89df007437386eb0bf912de2578fc307ce3f12257c3eb07e60fc4937448389c6133c94644818ad215d46ad447d83f207dc52a4403843a086c376832a880307e40fb889c87370e6c1a3834516350e6e5ea834d157d0e663c496e0872f45049218247237d0e561f090b485735bf47d840c58d76239200ec2b90b82173c1ca83970802007432380c5140627ec31c84032c45031600e80c5080235a450188b7018a0ae49dc87dd10ba27ec4bd84a32add007614284011406100445b801d0736341c06284011ad20ae49dc87df101a278453b89bb09320ee4a35827911e90316062828108fa0e6420088b688fb227c20089fa8733227c062840105020ae4251839888035d4400e4399803a031439c84af07320e6c20087f70056237a15cc01d08fa0ae429c898a88fb184c00e4403872e0e6424b96b5137510064a488f513f65054501438bae1e16e21a0c7c30f1d0a1e39c8735051109fe1b4816d184101c636182f6805f03043c397a280570d64aa74025852a0bc200ec27f07360e6401289510fee27cc00e828713ca12b4501807100560e5c01783b9253d0a1e13f8987140509fe6ee801c82230a549ea40e5852a0bca038c0710b4e0072038c02f07be01c453b85c880e3007427786a5138900be00e84ef1b8e1a944ca401d805600942778399073622f44a189db0fee1ca44e585950dbe00bc00e89af1b6629dc47889d30cb24c1a00ec9cf003a371c4c0401d868200ac1cc8397003a4a5c1f28fd6803b0d0401584ef13b60e6c1cc802512861fdc4e589cf003a266c448838b072e100c35186a1050e4a7c2a092a30b0a235408886570cba197c23e89d30f1601c4478827f0fca12bc45583a91e120d3401d80e4822300bc1cd8399004a250c3fb89cb0dbe16542778729117a259c4268829101a120408843418056273c1ca839724de371c4c08287877204464c389c680e31a8c3509374805f0da41b788a2805700ac4e7802b13b600744cd839707321e7446a8dc7130200bc4d78a772d6a274c25188aa805f00046e3898107360e6401289430fee272c36f84ef0e5222f424b849913a622ac13f88f106de197c42587d7286637ca015c07109de0e5c1cd86a509b200ac4ca83e112f900ae08884ef0d4a0e6c1cc802512a21fdc015858b005e259c1ca8397050e11ec29b84b6850f0e5c1cc850f138900ae0888071005e0074277802b072a0e5c1cc839b050e11ec1f0834108021a9426c84ed1352271487b846f2d6a244a200c02507320e6c4aa8dd31b990d0627789670d4a139c4ca85371b610a1e1cb839b09ce1364954411186820442038c28700e20d0600e84ef0d4a26a42c28a02850f01c4088c01d09de1a944d48d9d140501c601784ef072a0e5c1cc839b00e2044435288e92d0e15a49469275095a11ec50389e4822300941a084ee80e300bc01284ef12ce0e541cb839907360444938928b0d4a11ec4a889c50fee20ec53b858b1182282c251807082230094277839907361a944a887f713e6162c2568818805f0094277839507320e6c017927b0d4a135448b84dd12a2156486c87f713e612b44f28133130e162a017c02f07320e6c48b84d909da04cc875402f89de259c1cb8399073600bc35284e7123a13642ac92990b160f84038c537132900be01284ef07320e6c200401d804a0e641cd8071090629dc33b801d0a7e1fdc49f849128ce24e200ec02f00e2120c0888677003a1cec53b842b09de163cb5e8287102211141cc839b09b224d2408c39507320e6c93d86a5138a27cc24884ad13fe265200ec42b00560e5400e839927561564a898455085a02c48324677805e169e27786a5140515661ca8399073649fc26c92ba8907120c017839507320e6c93c84d92561120e017802509de0e641cd828708031fdc1a0c6a512a10a1e0388a77005e13bc35289f308022712038c02f00e213bc3528a0a80e300bc27786a500e200bc21580250056) (ReplayFast.packedGroup 6 0x15cc2b6426181aa5ae2108c6bd29f90706398965882df18444bc412782e2528a07fc4a1013218ec9aa40e38b1a033612f82888027163410e80290422086c00d88f504c2214c13180cd01c6070409380af05b60ba44b489470a7e254411688f70dc21f5c8d99113204e1e9c3e4803f1ce651a4187888f11a2072c07f816f1af2103c1338221238e196c00942db91ea049c00d802901c602bc0e0885304c2163410d82db045a409c23a88c9012a227223ac58d045a25443eb87a70f9239cca24946911ae2f9c46842db81c60334131847504c1049e07180cd0ac6098c130858d024e544c16d822d08eb24c446342db8b86174432380e304c6214c13088f50436474431c894b11c225b49c694cb2865049e131858d128e08b414281268383038c429821b2dce1f0a093c85304c2170c2e8821b0c8e474431c89f681c7174425f82db11ea163412f821b10a65bb40558289296625a42c68127045a086c42982db11ea097cb7680ab23a20a24a598261019a1bc431a808b043a46cc37088f712aa1f7c3eb876b0f4e1f247399449061e072c0e080ff02de086c889821113ce224c45989b701c6103c01c80550026471a16dc58d024e08b4429821b0ede5bb48e884752f65049e066826304c2049c49d85711281049e13185c30ba2049c31e8646824f163447a826310a6097c10d96ed015618f414440cd84c60984066812705b618e431f894b127618f6a59894685b7098c09380cd10a6087410d863d0ede5bb48aa91fd24da06bc86a82bb05b623fa31ec263024e033442985d10c7a12fc936463d8b0a251a093c0cd10a616342e8821b045a473c09384bf23a1049e10d88530b1a08b4889821d2366061c13085d5005a400c31e81af215203e415d84752f66119cad491c5024e472a23ac21b04c218fc801863901560a144d040cd84c6214c13088f50b1a00a410d801b019a2324463822d0dc2533447084750f0e400a23ac6e10e5a35c423a9402819b220c131885304c223d42c6821b11e224cc116816b28d2473c3e887cf0f921e043d6887b2f4619dc44e896d019a22aa478c88304c6214c130858d043650cc3eb87d90f4e1f243d0946911f223c480182472dce454c2bf894691e3163413094330fae1f24a3487df0f0207e41318853043a00a400d88fb015e23c44a492e511fd23ee130885328061c0c13182852da6252a066c8530436006c0668d0b27de50043e148f99106098c429858d0b86174410d91cf1ce624f447c91d104b6191c3b7940511e123e613182610052086c00d86392006252c05794011a15220e47a826110a6098c441858d1192235c46386df045a51240b894cd0fa21f3c3e488e10faa1eb43eb85491ce625441ff8d0b11a1220e131885304c223d42c6821b110625944a2872d045a5a2cb7982532225220e131885304c223d42c686df02da220c499822d28d21f443e787c90f021f543d6887b2f46152433b889d07fe25b468588ab9ce6256a441c16d10a6098410d872d03f222ac43f426390a6098410e821b08060c8c47d817704c6220c49388c503f215bc59c88abae661ed2441c8f9043a086c192870d064605dc20182611106158ca0c82e985d2236a441c21d04360c8c0bb8967011623e413182610e5a059c19286dd0806214c43f8883050a22aa441c72d0df2220c46d87e12ea20df417e88e292cf259c47cc26304c21cb410e821b06460764192870d0dba05dc20188530052006c057895120061f6442a86f90ac616bc46d86f905d315bc4f34263843a086c191816702ee23ec201885304c223d42c6836f0052006c4b2891b119216542b78263113a02bc2008095005e406c173903684c723d410e821b064605dc4648261080625942b7859511f6246c19286dd10a6259c4b588f910a6098447a821b04c6474431c828512d9098e47a858d10a609841b7821d04c60a144b6872b0c721be48fe82e910f525ae10e821b064605dcb7388f503b20c94386846b0b5e25a24b3c8530b86174410d93032dd9214e13088f5043a086c1a5835510a61034464426191ea087410d897504c20cc41a4894f081a239a130c58d11ea25d410e821b12ce08b44a78403064623ec0bb89f102ce24bc473859503f225ac48a82f904c21f7c1bd496b843a0b5a4b3c21d043646148d991b705c24f544974961923224fc4a642618b1a0dbc10e821b05f247b48c591b705ce09840eb4955aeea22ca175c7d70f4e1f7c1b780c103f621b417581d692a31cb4bba943311290ba6174884a929308740cb8943822e0b6a49fc21d21bd24e60008eb8926b1adc42548f38e5623ca498c575128124764069498922f20e421248fd8ace234a47dc21d04360c9419187172c6923e68c29103048e466247bc58d043608b419f918491eb087416b88f5043a4b5247ad395121923ce67d943c91e3231c04a889a91df5ecc3b7889e91ab15fca7b47c38ede5bb22fec21d27a916c628c81628b1b16c42fe87c3136e09e44fb827504ee25a445988d511de0cb4198858d128d23be0fd865704362ad4b9a8bbe91d34b248b8824723c1239639693b891bf251c20189e691ab16c445985b10bfa1f0c465c49b136d2306b6b93fd1cb522f610e821b2b8922de4f388b711b5228e4f388a311b522de2b489cc8b6317f413b85b0915722ac4708a09167227aa455c7330c72239c4f888a382da)))) (q (q (ReplayFast.packedGroup 6 0x18444c4416f877203342e180290ba2006c21297b30ede1fc483a8997093205ba117c37904320ab44f7421987720bac0668013080208644878905092a243448194b306cd086620080e308020ee4066801304320d6c11789c312ea253c24a81fb074e28044d38727286108be2c683b9045e256c49e88130fae1f24a2489b32b6e26da117c3b9019a00b40118029003612542a1873b28622094117893a8a870ee44b48947045f07ec39683a684331004066800100260cb42c6836f0baa087401680290036150c46888c911ce197c39689510fae1f641b180af0f4e2154469830708063aa473988d7099208bc36f8567287a212c446824d048e17bc80282192021150e1dc80cd0a86270c24c8a0128ce264a2a1c3b9019a10042a1849900260cb432784030d6a1f7c4a883b9019a1264200896928ce254a35ac1f700260cb43c086b512ca02542b794068d6b02546aa898528ce279a327c3630025150e2a183b88ab307dc2bb8dc08a87004c1b1840311a2270c4ad8811136510061dc82eb019a100414189bc88031264200828313ed1006141873f27f626321dcc3b905d60a0c45c43b987720bac45c85c30052174400d88b30e7650c4b5e94df084a22943b797b320e90ee644e88bf114e004c196858d112a10041b1840312a222bc3eb856f1aaa27943da43a780260cb42c6822d0ec60e02175c0cd11960bac45f88a90d4a5d4445d42eb8936270cba889bf0d4a26b2066c0cd07720bac1d380130b1a280446d835913b90e9e17583b90ce6004c2e185d10a860d6432389d72f660e9c2c689a7282a24ea2a1c8e70e56004c196858d282a18e444388c710b2100c42a88d711fa50f2066c58d05d619cc06643b985d60ee42a1889b0b1a505445f454387720bac0fb809513b50ee617583b9117e07dc2c680c10806004c1968095291654743b3877d12ea27c41ab8915272e27621dcc2eb0806163432c83b901822f8a1dcc72b00260cb42c688af0dbe15bc31c938885d7150c1dc82eb0c9e1634009832d128e236c04a840303ee522c4f3876702da1df445b819487730ee42a1c64f11650ee6175864f0b1a26dc46d822d03ee0254739947329150bae17582830d690bae32788b314020bac009832d0b1a25a44db872d28be5dd43ef87d70ed620343d387e328d63aa401a821d12524cac4ef83b90ab10bae009832d0b1a0dbc4b489b70e5a166432f945f2eea1f7c3eb87d9101a1e9c42a94991ce61e6c4a388bd08061b744f3824d109650f42a182ea8f3708b42c646b593ee193e3cd864f137a282445c88e103ee163432f859900260cb448e86b513d6100c4a586e102d60254488963f29151ad645c88e103ee16340608013065a0dbc0b686df0ade27444b6872d12a209fc3eb813b10961ad417582f712552746009832d0b1a0d5c4a5809512224d7c3e8491d921e246650486ad13a1193e3cd82830c9e2254200889d117e004c19680290436006c0578363080622bc36f856f2896500a327c79b13e6004c014801b050602bc1b18403123a246410d944b0c9e270c468872d139124762c680c1119225d44b281f7012a05b42b780e9274e5e8a327c21b2896004c196858d03f62464327816d11ce25443da87df0a86247248cc58d0182004c19689f111ae1cb44e0464f83f6163432f859900260cb41b7864f11ce1cb44a886df0fbe1f5c70c87a7109604ec73986b505d60bdc48c464f83f616340608013065a0dbc10e821b012a27046aa902d0c9e40ec80f873105ce283449f891893e70a0c4f7c3670025278e14183668f37086c4f197b30f3527963d3824d1ce526862c6821b1342252c504863f013208b481949e38b1a097cbbc48cb919622ca4f0c01306b216344338a0113bb50544a349db8b1a522ca3a876b129e218444349d78e7e50c24e9c94102b9273e2f386469397017cad249c98ade5d624e3c09726bd27160c186ed29fe131c19349c1812a502a4ddc1fd279a06d24d8c0d5006126be05080a71281217e0b693932c3e217a4d4c5e9009611741fb83b0934b3fac94983ef258d268e2e585f700c200c24cdc0792d212666a7f95e30fed11fe2b5865708fd1de6a9287fa8bf317e4bbf441f883e031200ec01d0ef1101e00e84068fff00743ff4181803a06024cac01d28a91afe00e86be9323007498c498f803a51b24c5c01d2e0d21c600e8870930f0074b554983803a59f24c0c01d2af925f600e95aa92f70074a7d496b803a4faa4b3c01d2699256600e93b28cc300743304955803a4bd24a0c01d25e5053e00e814e8063007401845d7803a175a493c2091731002e00593fa923708749ea891a9233004c196858d045a2464497835b08060d5c46289271282246a4a4c13902c125060fc856f1aaa09343da493384365ce2498c1e712b123ee39594a690271cb4409448389c2120a47cc6591305208621c882091ef4b64bdb40d381a60182150c5d5054123d606a8c9091e314dc65940ed821e03b2455c147277900ce2f48032852f053414b417d88d657aa037c17d00dd224e03d9450883b199c20e488f80023822441c0011da921ee0008da290a7000478847cf80023a823e1c0011cf91eb60008e3a8f0f00046eb46f180023c5a33bc0011df1196e0008f0a8c7b0004776463580023c3a2b6c01d04be16348cf4475873a3f6a16dd2db2dc90a8636382a084c7) (q (ReplayFast.packedGroup 6 0xb9413382e3087a10bc7ac8dd884cf21a413342e385c63b4c2208efa85c70b8c77d84491eb23752173c68f0d223b747058e8c85cb099c171c2e3088e10ec77d42e39e0e10bc78c42678b3a16849b68ea304ce3ba42298dd084cf11342278dea845f126c69b41d383524c5207dc2c901f505c623095ea81c7060c3768805064e33ac016c1bf0fed006e00d802d117d03363c696fe805b006c01689150036004c06681fb03ee25d41ae88e6819b006c2c6825f002603344a7840306b60d5c14489f111ce05b404a897500260cb40b887df0f02038a0b8c013065a5dd4398860f1419038e0ca85691075033600d8013019a05ac0b888e713e20d7407195b7140103362c6822d0182086c0e987c30b1a0dbc10e81d702760334178892e819b086c06682e305ce460a0e9c58d045a004c19687af0fa205be133870312210336009832d0b1a0dbc10e821b061646043e881d705ca46c200dc16f019a163412f8289019a08bc45288b90c721cac2c68659005a225c009832d06ae0d7444d801b03a508be45c86390e56163432c802d112e004c196825f05120d5c1ae889b112a15dc0e940cd8506033445288b32f660ec2066c8b3005a225c141889d019a004c196821d29662f9c44a8951115e07e43ef856f02da10020b7c22f005a0334009832d0b1a05bc14182e906ba0d6448788ff024e242c5f3890c85d30a0c117802d019a004c2c6801b05d20d5c1ca872b11c2252c0fb809528d22e9464e4395874e0e545f389f700260cb42c686590c72074c4a344018f025b0c0c943a78b1a0e9c4e4816d0c725e8c4a596430ef50e9e009832d0b1a238409388c6872b004c196858d13d6251432c863903a50ba6009890f06ca230c395863908062724485401b8052006c05780cd0b8617442b194f705d2103c6da847282df08bc01680cd0026038c0b78395074e0d8c20182e8874f004c1d3835b12190e9e1d3856312d21cb40fd8013065a0e043eb87c9080214d44f3440183f60f7c2c680c10b86006c207977b2602022c23686330dfe251a1cac0e302de08bc01680cd002610042a484030b06103ca0d83610dba25a41178013065a08740fd94030c6611cc1ca82d88a9325a44f381fb0e5a004c19683810fae1f24486835b0a6b1634a248946880305bc46d801306c625a404a840300260cb439688a282df08bc0668029003652cc0578be72966199401185cb080223244b2816d0ade5e8c3bd883328460ffc0b789710d4a257a200c01306c60d9c196821d03f61cb41c087df0f02100446b80950a6a5b0c0cb453580260cb42ba883a880307ec3968013065a0e043ef87d50e76199410e821b0dbe100419587170a6a1ed44e488fc8a6b07ec009832d043a086c319944b0c1e184444f82f301c2355447188cd118a0fccb60440182ce07640f285af2612158c1ff8548845f5ecc200822f0a6a038c1d8c76f0026170c01485d1003618441d89075084e100cadb83628a6b1dbc009832d0b1a086c29a89690c7e40cc0fd94e9045a237a117c2830ede5ecc10d822f09425cea200c02d00260cb42c6890308020a0c1ab835d045e24ec46786e102d6499a200c58d04be0a24308821b2f661dbcb9d85c300360ec44bc828f07de23ba117c02d121e170c2e886450b1a097c00997b305120d5c4d0402d805a087411782830c1e100448d82ff27aa24b2200c2df05f616ca117c5c30ba21004bd9864d045d1006200802d296600b43078a010d4e27f229ac099133d100601682ad13e50ee680382bd206900b6016821d07720e5432e82bf05a244921dcc5c30ba2191c016822f845e24ca10cc2d1216100b610c802d019a004c196858d043a00a410d801b08020b7c86f82f305e2281438b81e30656258409383b913da5ecca0d80ae880308642c6821d0436100432785350bde24aa327c58d043a086c49685ef851a08b4163910e8a6b184c2008307005a17bc29a43b9805a004c196858d045a0ee49c786330f520b1c97845358b1a097c144802d055a004c2e185d106ca191c4c98535077117be2c685ef10ae1e9c82b45ef8e56163432c86390cf116ce49682f912e1150e36086da88030864016858d04be004c2e185d105120e1c200802b129a252c3238613077224dc29ad7b309462782200c5c30052174400d80af0c8e0ee610e821b05d70b1c15a9005221e093489a4219805a004c2c6821d0436086417f82fb12360e1c35382c7056a0b24887908b045a0e542fe82eb200a02544624395802600a400d85b284331634009825f0512086411683870b8600a42e8801b0d4e08bc17580af0c8e24ca175c02b129d08be10c8013043a00a400d8245057a0b4481a85b30cb9086610e821b23620af4888402d805a22ec35388be805b0ab4016801b045e086447581610272058400985d5005a07f40d886270f3908be457822f043224fc44c8013065a23ac45e8613113622849a387cd104e07f431388a9115a146c062422f855a00b400d8949043314e445941c58ade217a0b7c7372612121c0ee93130a6a14ac1ed40cd819a0ee4014858d04be008c06c821902de0bac11781c5050625a20e2d4670b360ab4009821d0046170c2e5801b07b2100424c895b06e24df410781c526020e54859440192fe1ab44c9422f906e26344b692ef13ed05be10c82eb123208bc06683b902de52cc4db8499074f) (ReplayFast.packedGroup 6 0x8e2487c079015d238e48788e315c1243e1a5834915f52436486834b06922c6a486cc7b06aa2b92485c2c9212924165388a690d4a29ca204d14b11ce01cc219840892070b14a9c48ff83fa1fca47ec2d1217123be92a8fb907ca492a473d14b08f64522471c35518bd238600c88b291bf17c405948db932a07d246bc1070061234e07880ef03e9234632b8e4c919f101c31548cd947a298c17e8a5091970bec5fa48c985fa09ea463c367118b28ec16c48c38bc626aa45fc03f043d22f662c82fd17f922ee0a78510917356745148c0705fa0be413d48b798a6126c62d48b38b360a9a457c497161522b65d98bc5092e2f822abc5570c55227644e88ad20d609148ed48ad848e094c815462b8c5610a22aac555126122a6203855e914f0dcc2778400914b0944451c24f2109228639c86da913f05fc01842bb85760b148f9489da01a45a412691169137448480a824d22fd2266123913a82f705fc0bd8030912f1b6c35e82a68a1b1434a614895810a109a446c5e71a1d222e4bd80f290d70774a38486986ea05240fa42658cb2099242fd5c70649216e4028a2a907704b409a856c906f4f443128470904b05b439583550ade50f4a0e93928fc70d5c9ca47cd8bca58c23dbc9590f5315b41394291856a0a423ced3d50f37055426347958b6a1dbe0cd81f4899b10d42664763a1c2135427390dc8e4b020c0fa471f840205dc1ac81b48e37584c64a863f19911c4e2f182bb2a4621ac3ca9502823f047c4e545f9823e17e237fc11f1add187e08f861e8aa7047c2a946dd823e33a235ac11f1b211ac608f930c8d2f047c42d465f823e2f4a32ec11f2dd1193e08f97aa8c9b047cac84645823e26422f8c11f2d41172e08f97ac8b6b047cade45a1823e565a2cfc11f2b71167608f939c8b37047c34b4549823e539a265c11f12cd043608f810c8977047c59844b9823e222a229c11f2689018e08f80628803047c39241f5823e07d21cac6bf0db50b9e89882e12215099e98894c883df047c4e583d8813f00dc22480e1013d07a62da840883c317c43c5411f872a078408f84010a92099c6c981e91aee16846cf9595085a36920f4c11f04ce364c0f084010a925654686842b0872172c2658d9e83c307bc0f0816303d2099e06f93c883d3047c22984bb1b31047e08f83df072a100401c85490b36167c29e86d12792114c72380df0bc6087c3c8885103d21ac413384bb1d9d099e1f2947a83d30b9c34783e51de1047e13384b90b3616742c384010a9210acaca811f0072178c10f87930ebe0e5422993411d9d047e13384b91e4a119420081e90a92178ca82939f1cde094c6e1400d801a047a200c1ef03c2058c0f781e12ab219343688d810a9237bc322845301be38c4717840109b20f94b8f464d9b02166c38f84531c62015ca128def1c8e037ca528e2f07be38f413384b90b3616742f0864d1b7e06bc2c5464d81c2111444445a184ce12e42ce85a11ec1192628e8bd68c8b390c7238dee8b6317949cf41f388ce51f20f4c1ef03c255647128d8b007207cc0f7859b0b3e07840f485b11d4e191429e83df0c923a6c2298e9d268215243ad878f17dd192606f8df88c8b37e47238ea500721524368845301be3a7474d868f07ca4cea2d8c1ef03c216c22f7c6050bad172e6d584d91b2515f601c94f326e600e4ad145498a9215f474b82cd1c4915f62a48e2505a215f22d9c027047d13a61f584e88afb37e41338e07097115262a482c7059237ba2a4c2c704ce12e41618e071c511506170805a8a6b00e42be429185c20a42279c5f707b913a627984e91cb254c2201c5e5058a100a25dc4bb1dae0f946d244e989e60f1225dc3e107d2364a229c59f0b420fe428244018d1e1a442008e42880713a4b1844019c1638821d3cbef0bca51dcb18422f845e33fa1cac1ef03c2058a133c267074e0e5476443a78b36167424083a70ace2c921d3c59d0b36120458f439584ce166c58a859b0b3a4af2185c0c30cae18e49aa426784ce4f22174c51f1a4d099e2cd82e904ce04cc5e742678b360ba41858267035a391c2ce8d2f074e273438d81f303d21c7c1568361025612fc2e686250c460cac04482a72ba625aa185c59b05d2099c1ac8c3706ba2f3c0d68e470b3a34bc1d381ef0e3e12fc2e686231ef60e5418582f50a82302c1468e8e85d3391c174840109c2139c78e80df1db90ba6099859b0b3a159c3568bdc84cf099c75d82e908021c6c2cd835106960cfc20185410ace114c5e78c371d865e1a201c7130b36167425d42e984ce158c0f081e90372391c78642678ac607840f481b91c8e099c0dd95070e26166c29a8ec10a920ba42018d3a8a931c4c2cd859d1ab60d441a584bb97ba5d4c63f42e984ce166c2d085671a3a2a8424c8cc50a923bf423d8ef1097611a476e84df07f20ba225dc2670ac612ec23645498b423b0c3db8e7f04963ca229ac1e90ac610040f081bb0b3616742d084d51a5e150422987b70de61bdc76544538b361c4c75a8403867e0d2c61b802b18e910062cd859f0b3a353c6ad84ad1a750ec624d8cfe874f0e9c1d88ec31d0639441268e1c87634c6c1298394874f37ac6df8ddf048e15046e243959c6e1504721430b857a3a4a174ceff0a823c72133c2670b361674172ccef19ea159c66e42e38b9a16fc324426784ce0b8c21784351dae))) (q (ReplayFast.packedGroup 6 0x34e0a380d286431a6c190406f8dca01ba707c285003513262a584590b7a109c01385bf099100be0fb802e97b3165c5ec497783ee25da13fc59504fd27a61ac89e892bb0d244ae4e0da4424cf49174c6598ca319c3528c609c0315c45924df99be22c5248ac42b1229190e3219293210a11149634d6b9bf2110c6b54df9a46610b491d4d81a3aa49f48d092730c3a4a12220c4411c0120e641c847093ff447c6c0916e93870a1400d89fe922f021c48b490b92165452494c01312d624a2223c42f256a41ec21c9286885f10bc4e144419bf2110422392249c1731ec1a98ae498034f042b04b8785e20bdc10e86ca931f59bc4c74937926e0be460048c9970e23245cf4e0999e62ef417f8c629bf348ec90e844d247111266e28df90892410a703c4372461381690c92150886484a700d2452446110c91c4dff821e07d26fec29b06490ba61748d3892f7004c4bd4dfb804e05fc9994df99b8a488a6f9cba3171609ecb788ac09483290462c4df18ae615dc69d4def9a7630dc19a8c7492c325846624ded8b9a18b45d2840093ff19844ff4ca78d6e329a4bac97527b21d8a6ebcabb173a0d345dc49c39bae4eac4e14deb829614cc0b146c98d92100205bc049026602da6f4c0a1014e00c25c0c6b70e620df45c08ca69bcf1cc41be4de5826a04b40184ddf87d2455a0bdc99502f53776a7f8dd9898e26ca6ebd287275641926eac2451f0d2ae653b8ab906962b126e9c33d15710cc6198834915ad374626390a29337266c48c43218642043c1554ab786620d2455b4dcf8dda593a6e6d72b1b9a40bc12190129b9b0924127911e885f1124217844120b933be6778cdd0ad22c026e3d1e1048a45c21eec7312de50cae00f83dc85eb0d9c1b182f50655266e4cd87849b8b5d2491c84452095370e044899502fe0d8a6e0c37303e9368e6d18f7c9b7f01242da4dbd80724c9a4cbc1ad132e0d9a6dac05f02960f726b7cd6f221935e66bc824704a246126d1cda31f2936ce8db9137048e4862195c295065536c61a594089b5b36b47b3824b1ed936b612382511f0d265e16989968e9b5bb43a68249049e448a6d5d07d22e6093c93248a5a026229482a417b82f60d8a6d2d00f04a2414a4fbc9f7131503ee01b80fa96632cc48b2916f07d63dd26d1c2431f81367e7e684d91fd136761638d0c9adb0fbc6b64d999b320fbc1f991d49b333e241f68f909b275c148f44d91a3c6090c9324d8ba236092c8a64d81a216459c30e916a8e9310b430ec61d0e9135e687e824b22051d2603a847b0e923e4a6bbc2c7265135c68e18243243135be8c48243233135b602a971c9ad31fbc9914d0ba3a6456c12392889a0f3e341238f7499f73f341f49276966b2b4cb764b31ad760fcc1f38f7095d718b411d4ad396622cd4569833f15d513a626784e899d318b420048a3a4d6228c8be4c9da2de4b1c129907899233cec7b58c2184a63ec260fc24f2099307612882532081304e1299224980f44fc8238253247510fe828843f25bd2ff67bc82531e892fc6b9b8bf1049a5d325f8d007048e4092476d24311da45025ebc14b0d9d2f4e4d08ad106e617e4568831703dd2efeb6389aa974b17d43674b99840a260c3314b39803e0ef259ac33106962b7a382c705183e0cfc6334b3186920d5419e8c2495a308ec11c85c52d112b1e5638c5f067e3072563c34b066230b253bc343069e0d445754a4199862ff4b788af4947f0fec237490b858e242a51ec5f1293d28ee311930885e71b2c1794a0d836211ba505c04d2ed92826a1390da940f3d541f78f5507d2435c26e9270940b020caf74a0388ee15fc75e4a0186220a942e6955a93ff18c42eb49fd810608fa4fdc5e7137d27de024816093e71cbc36a49f18e52358a4f7cfa324120f9490149ed8152028c2e0495f86561b9c4af49eba16a42cc25a8067216a42cc1f284b4930704d44c149e785fe0be456849e595d22ae417d8ac693c30bf459a499b8092266a4efc29506c5209631c882493bb1c7438886da8dd71b9c375801c926724cc7d849db8bee5ed24ecc373080225b6229896c934b26944ec8fcd07da3f8a4ecc3f107e64a224e8c6e7065526f638b89bc939748947d883e5245524ee49d8696938710b483949bf8c3e191a4d0c62d134126f631886ca936f042c45949b38dda583a4d6c47108ee10542c549ab8be202da4d3c5d10b86191a4d0c3190475267e2e593be932f0cac1b1499388264c224b0c9611765264608f83da931b009c06c498583e21a5a4bfd61709850bd638b831505e90afe89282bf211925e608f83d692eb13b43b149718c4225b637385d68d93304c36485d69197232c641496994820bf452a49678e5227224b2ca5315160bf451f49618d4e330a4afc6eb0bad256e10385b4929317144a4410d821a4efa4a9cff709b23fea4a8c5911ada11c2365c6cb0d8e175a4a7c25f0b1a0ddc1198317128207d24a6c1810abd252e11f85cd055525262e686ce928f1b3c20049458c4a175a49fc4010656166c367493dad7e28c249dc31703e923be477893b1f6a0f847d9493b87d20fbc923493797e20bec62e4933a44a0fbc91d492f83ba07ac41d815a925b48547d283ef2425143602f850c92573e148de83ef237124a60fe81b4923b027404c8a1092370254570491982ae05640fa4915820641d2488c07b0a1e) (q (ReplayFast.packedGroup 6 0x29048ec8ec51bbe33ec495c247125536060fe828509a612e4300860903b20a0c00d816105a627fe4af8362918b3604aca89fe89a712e413c86010c1207f40ef81dd03b21844141868b0d121a141428ceb26123bf42388e8909a6056446244d3850a23dc675801b02c204b42c88c9311521b7467784d31fc20fc49434efd9d523bee0cc953c9df30064af444b98972056416e4ef79bbe094467dccfb07c20fbc7ea4ddf9dee377c7b74ef787c20fbc7b84ec592ca126467f44b984f2180430481df03ba076c3088689097226f4675874c937b1a24342828508e2371225cc161025a1a2c3448685050a006c72184b900fa3b1416b865f137a50e251ec14b147a5bba77ac38b051e227401d93410ec21fbc2f083a49de702b405289409de3055429e4eef82ae3bb62f889129dd35d3c41a4ee7820e193248ec91d276126461ed8991003e061261ecb6d083b08b461e432b883a0caa772ca15150a15bc5464ee389b23f741f08fd089b7111496184db21e505c614282792e9e35ac220817119d619026ebc9332c32094c6eb90429dc30b7441a455389fe154a76fc3e11ead3a865d283150b393a16147959509b23a82470c91111c24c5221ad3590869388e9df883e856f388c15b8e849237246c52840d5a612319c06a83da9dbb082c2c34da39b5a368a76dcedb2e75375e1f78f3a868b0d146eb4ce9aa8633a4aad44278102109a76dc28f07de0e2a76cc08103e93b5e686913e813b026404e8a189dab11c4703c27919d51bfea7188052ead10ee08f85f103ea1bfc059848508d910d621a843b089a381a21ad225248a10d49194ed3850a006c4ec871729c5382e68692889b674874aca913e983f5bec9124641983e382c6d945dd8bba19049c24bad83ca018221dd2230876486a058c5f1016107160e28bac9a93352491e4ed185a23d42767ca871522147454f4ecd856a44a2765c2c7056a3da2764d1ef057a44e2763c2d72b020b72324c27b0c922f3a6b5cd6b244a5d2c90e4ec5850a006c1b989d90e2e270c2cd832486830c141a0821e9d873b0c04e809914293b0e57e809514d13b0638689968a17142c0864ebf82160a9a75dc46b0169399e73391f09d7301342da4eb5809a262a721ce1902c23aa403d820513ed1cf6103873d07111436286848e9293081c4c5427d84fa390c39e802b134208ecb4289489d63199414297d312253abe751848c9d5b06b400989ae9d570ab41b34ea98436012403d9543128212e2753c0552a093a961c389a108013a8e2fb89909d0f0b4c7434ea1a23a404412691789d3b08dc1394e9b8c7234ea74ccded04753a5e0d680b49d2b05541ea95b10bf60bda749d4c11b99389e713966704e53a363378e8c9d1f45bc9638e61848e477a6c9ce611b26094412391cc9cc339848be4e8d81ae09ca745d4910bad3a2634490749d070f042384e5b846a396a705c24b04a244426b8c68114551e6e3cd954c983f35c48a247158e2a382c60f91449d03042c1554e7f830a047a60ec04d2f051c567058c1d0e2915161aa872b0c7202742bb81970efe1e0442e88810a8a19e273ec1992ab51dc63b881229cf318e439589c89cef1f7442e8e469ceb0b3490a42bb8576430a737c07b1cdb09b4b4b4e69a37a48ec123913e9ccf0af489f4e61a23e092c8a84e478c7219ea087c10f065123f647e91369c871cf4aa74e3b82160aa2714c7392a9d382e820913704a648626e2cda50e9a23dc6759308889311246e2921c98cf26042434333962a31d41998c36986357946b042298452319a5d8cb97066a2f9256cc32f068e30c2501c39b1c162e821a2c34518be0d4c5704825895a2092315c47708e2153c31549238b9a38a2120ce3b15b2090463d4345868e0d1457d48a59c8e0f6a451cc23067632120e2cbb117722e745d78abb095a071243ec8a3124622923faca0308e1145e43e85170fe92fde2508bf69c77550456c47f58fea4a542259064888f5cf4b8b442f885e111c7218e3a9cbb124c2508a749cb715b42e74d1d9ac62a8424d8d1c84c7098c58a4dab97ea31fc63e841f18452f162498bc4924709544914da59b563694129825522991d36801874c9cb313648b64e579fea10cc8664e55899e4182728d15f099e4572725c4e3099e4932724c72b1a751bf6aef86fc9c8f1bbc2fc4e459c064c42721c44f2e812ede3948bb69c835e8ca2b94209c3b078c70e41a38356068c0fa4dff830215824bac1a9034207d2085c10b1bfd1d8e4ba84eb0ec5335eadf85cd19ad3706087810b1b820a9237ed15b0dfa403a71ec54b098938ee82f843d24f12f1e5e384a1092628ba5e3ca35092a2f1a71bcbe12f7228ca71ac35506922e9a718c3750d86187a678ccf119d520de2e285bd0b9a20da678d4d50205277e16e89df05b133465368cd1093633c2717c48d1c5b1c7438c869f130138ae6758470929325242004839907211da457caf5115e2c8256ccad916360cd45724e298b7e191a619c49b186538964c0848c9c431b2c4c74e1d83b606d2453c735114d14d616385349c370fac9a049c18692270207dc4dd01f538660ee938684ff07e413f464583fa19123a4c3e10e912ade1a18ab6936f07b44db4e1589465372709c2852ce1255e1aa89569bfb125cbaf49178c5e245a373c6e71bf927c639789f08a530524b6344b788c212da005c5290015) (ReplayFast.packedGroup 6 0xa1405a81b3272a4b5413d8ee102e228a44de849f23b109f634281db290a519c104954506be1a2ca40891702b605144cf930b062e26dc9e68ea3038a1a2421d89151dd209e474c87f70b1e09f45c28dcb119110ee34586851bda09e471f431783b65214104868b0a5e520418b8133050a1a140e2843b28ce1a2400d858f08a60a0c30486010fea41d42a888e1135a2cd2470c36305a626ca3facedb0973323c64c86a5192d114e096813302ae1a2c342828304f233ac229823b0d2e0d8c2e6958888a70dcc4cf87f6862f5514985815b028a0c5a21dd481016a06ccb6d435fa79a21ac75741c583b652cc2159467290a1a241af8453038a4ba4a9987f511c10716229835f0d1210ec0e293d505a61d320e2c1db290a0d7c229843b055a1a2ca40857f1c221a240e2842b28ce0a141418edb097123d68ee91d2917313647c744b9919a3a14b9d838b051e0e9ca8080e12001114e1af81c503b652cc345820928ce52143448685279a5514985815b1d4605143fa8317136e114a1afc1db296610ac345852f0412519ca42828501163acca99835f02ae12e477682ad06e20dcc00282b306c6565456988ee86bf076ca42868b050a52cc77c94671d6654cc0e282090d0a4f34aa2930b02b60c5c4db827906be114e4f1939506464b5413d8ad311de26f21afc07b1bda08f20e2c1c503b652cca3394850d120d7c22992e92a662fc43fac4710fea53546754453838a0d7c344847103b608242298bf1026a33ac9da883b129d114e0e286890e2910ee3448ed486bf1a2423881db0d1652042bf820928ce521434293cd10d65514751848d1d7a2fc20e2c1db29661a2c297820928ce52141428eb32a660d7c98581c486bf022c215815709723bb4156800505663624ac99594838b076ca42868b290215fc14294b31df21314a3386852a8a20fc18b88b313c64e5496a81c5121a24b218bc68b0d0a0b7416c859b1d420aaa17ac1331375076e21d82f503b6184414186890d0a0a1418b84530a7a05541af8edb17e2134e49b88b886bf0a1434286890c22076c17a843b06be114c14183172dde14f47038e891b020a1400d88f5261201fc4b54453aa5e4e8470c86271d460f8c246935b11ee32721afc61106be3bc41af86110a7a0a143428689050618440ed82f508760c5c269835f02ae14643458a3d1c0e3a2467d88f726124c4424393e10a06114c4c2435f862e10ec17a81db0c220a0c34586890d0a0a1400d816327423864304860104f205244db8dc51d160d7a269c15b279a21acaa2814b1d46123447b973b180e2454704431788760bd40ed861113b204cc141861103b60bd421d89d90d161a24342828509a614640ab853d02aa28f418b837703e20dcc6c180051b8a30fc56882d311ee3bac7488e9f0b4e368251ecedb0e9a0cb45204317850a006c18b88f513061c9603f8724862f0a1447b8103122a369413c89a10d2e2f4c18b85911926518cb1195f519de094c83d49d98d161a24342828502b64f34985886b2a8a052c751848d11ee5cec13c81991d31134e34282852a5e4e8470c86271d460f8c246891d26b623dc83c443b85ea0a146fb80b50116076c30882830d161a24342801b0876134c51e8131035a055c29e95db0166055400f97d30be223dc1de818d23b2276251ec1db0c225bba4ecc64123f222e64de827a89a70a140ed82f5016a184451e443b82c254bc3138e4325ce04cc0d688b31b264b5432442f58d1218440ed84d32dde0bd423b84710362381c3a642f589a618440ed828500365bbc09882f50d0a1a24141868b011606b40cd80a5035e27dc4b5894108da14f447a815513b2190445c86090c0209e476994cf1766476421d82b31d6e090c73d49d99d5209ac67544d385ea1a2414184d308e2381c462c3670e99134e17a868503b60a0c34582850036231426984b902b64f3498589b70c1218044ec835f92be0d7a4ecc6010c121a2c34282850036056c9e6930b136e26b44ec48c583b6184446242f58c22076c17a8a3d82665bba17ac2f50a3218441418689147a11c47038edb0e9a0cb429e8155148128f617a81db0c221a241428eb3118a180477a8eff0a7a5bbc51e8eb1000a0f64ac991d907c2365277fc2851d661a24b778eb107b223bc77b91d89dfb24bc1394ef58c22076c17a808b055a10ac142853d2dde052c7768ec5800a565415948c5850a4f3cb7742f5855a10ac0ed86110d120a1400d81612a5e4e84313813504f23a8c4c582f507c64d6ca23807d1189077e12390aa83b707f414181db06ce077a745c285016a1a243428ceb26123a246c0c8f719f738246034b85926e2ea2470cedb1de90bd66758e4308e1077e142801b0d0a1a2c0ec86090c020bd44d688e103b607f40ef82830d121d3477c864d27aa276696a8ad30a3237ca4decb8505fa2e724d6c4bb1d15238617a81db03fa1a243a684d382c20a1425ccef925a50bd60ed827903fa077c0ee81d90c221a2c3428285003633ac4de8e431de223820edc6010c1207f40ef81dd03b6076430882830d161a2434284b909a633ec6c0828500360d8c17a89d912be1c5c2cd893f0bae140c4d6848d11ee5cea67dc4d30972180430481fd03be076c0ec861105061a2c34486851b0205641b18519050a02d4196801b13b2257c17a87170b3624fc2eb89c309fe140c23084110ec6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a46f6479580921e52185c49b06151e761b68bd88def0dc44ad420b8416192c231846908d614c429b842b07be251c1b88275040e53141c489230e1a1c44b0b89bd0dee1e7477782dc8f3b3be4969886b26121e7237bce751db23b4c1bb86f7090234ea4dec53708560f7c00d9693015a4f1ca71812b0552264c96a8e371d5e3b4c37b8be4928f082c325846b00360a242f383f92ce2034c4a38ef91eca1ea4139804910d5251e7798645278d1e7611794d70d5238da105c3fb04151e2e49197550e82251a1bbcb851629082e3258dd306ee081c49183890e1e09d429885370c96117ca1c878b0b161e741058ec68f3b248c3ce80e3287e248c29b801b0492179c1fc8c671c6d1e761568e068f17248c38885370c96006c4dd8133026204acaf6899325aa4b8c71b943f04910dde1bb864b08de194e31184be8c3f194c32a878a86ef192c29b85310512117c4de801b0c0a179c1bb8923139e1d042c596711eca187c1398ba503ca1e744f149bd85120ddc4de89ba9dc30b1c9094ed99cea3aba14ecc6709120a7406846c58d8a4f12117c22f150d264e1e589929c0f0b3caf692d487970f2c7034ed5a82a2b6a769d2872b2a45c20a7c1e303d6053a75bcffd09ba42023dbc29b0f6d30ee5b58c3b1a82505469e4eb1ae4e3db2757d24b2b2a4532750c9950375391604a8ac0984b0bdc0f5827286a339b4200433786860cdc1a88c249ba711bc652c623139d043e153810f05492fe608395ed194a0a8a5cfc31f08012e4e7228e8c8f13111c5fc8f54849309245c98788956f2adc6e98b8e912b410c686900684e309c4b2847e9912a3b643f44b93849e090c8164249a01e446c124914c91fb442402d9164866b2f045cf833517250b3e16782c705860b2484742cf91fa0b34167908c9ceb39d416182c722993a7e16192629ceb39d489f497192e20ca274ccb9112153a465668b1905fa2b92451c8a31f953a2e7d384d91f55230643881628dcf042c15142998dce0a6473d47078e0e23026e2c48709121c446e24d519aba12b46a84e8983e21c8c9844e85a29a3ee445d91949b5736ac63a466ba612122433583da9ae335c499a4df99bf22eca73fc4eb09aa43b2517ca2f2cc2589a73dc0d11c8726049844a35ac0606da517ca2f092e28d270fca89092e29d270bce17007b00f4021900e9c2f425401f8ff89c134b0426e90f094fb43e426e92ca9177178c9cf441f949e2a54522841f1535042608488ba89231274248849f14f9381e068848c9bf32f842518a329b9f0dcc15141818302278a4c9c03101a2264a4bcc84112f1372e01c8064902b139c1d343e1800a20541f083ef1b29205600295931b4101b60368815094d37160ee85ae8fff1ffc9eb4dc193b65e24bd04cfb8d6e33ea016c02d054936be1ba859b291a4c226c4c4d91fc9076e0ed80308ee31dc40354d4d982e51846a74a97950e2a842b38a969a7334e459185751ac9263697485b5131a04e22b9c03b008a3d2a131c57304c5334627e84c69723353466841b583ca07740da43538102385a19ccb910672592c57d433986a60ce46164d81893631aa6a6cbf714f6124c54e49b19a3a1a9ca6b40d181a226c232fc10b0cbd146e290851b1a9905760d3815c9aff13648ba406f80de0a8a0d3c1a7033e07d267dc72f2bc227ca677c4a114bd333e5298a8d069a28520a7c089029d2fe69cf90a08d332fe434c4ca58d36538a64ecb1709462852637ca651992126c6524c3f94ca12846644c0f893631ba520ca4109ce5ea25d8d00901c24532241c5cb27810d1e1a38482948345dc8b048a389ce13547e3434789c2139c520432f9762228c1a3832f1891098e1318cee97f31384273924e97632ec45d14325900a28ac1924483890636ba34cd26909c64942192c32506461a64b144ba9999e434a2b9ccef0aca15cc58f4b89a58213649434b85964a159c58f47b785321eda59acdf919b90ba6174935a95a301048074a6d9642286424d8b0a912b188c44a4a439b820a9a520c4d52515216e42d954c8317454c847818b201128f64b593c291bf069446f42c1867a0d5461642af855e0b0470f45b3962a0254543431f8c5a0c7c2d9865e93c7101c2b041718c1e05c2453c685114d1fd64f187f505fe0be460748bd917a330a118cc55191e297c6588231193527665218c8a92a727644a949e38fea2fcc17d8c788ebb1d7403649d989da5cfa4dec12b0262067c2b68918936f26dc5d9433186625bac571420b8306082c14c8dce936f330c17f8c58935b487426c9234914b229400f80211cfd261656482fd15f124b653680951601245e6bf8cf4919731d460582fd1a710d7e1af827b17460bf45c548c99466295417f8a9e8feb09ec5d082fd17111ace03f891888a718fc35941ef823e07d40f780d1006110ee08f81f500fe00c21afc8cb05f20bfc60a431797f2314417e8c9683b7250403041c58d9650e20b8c1c50d16076ca40831702e25764a33868906be1a240e281db0d16520418b81712bb20824a33948505063d3421d907519e2380c2a895731d4510ee0ed94670d1605c40e29481062e5764a4286890d0a09f43008e072eba369477b88ee84fb323c64b86a9175105c613e831703b6519c344817106bf3b6cb26417184fa076c104930b0d161a1418b815b136e5514a429467279a3a8c0e294810d12) (ReplayFast.packedGroup 6 0x14ec0c682ad02ca055c04580db0856028c40280512d621c6c2828723000a0acc74492ed074e36f42308e1111452016156816501b62e64a9985d50dfe4f044028dbd2df2015402b83ef233520161568f0b1dc60e9a38dc2e3018e03bc48c80cb0a763c6c301860b04ee08141a98533031a0ab40ab8049050a036c02880232d62141423c806506360b5c26383210d625c2c14c85890ce20fbc7b68f7709b20902338cad3228d16260b285579b7a368a18dc8e106c6162c18d846d2e161ac2032c42b02ca342c2ab8f7500ca39642738e110a9a45c22abc42b074e2fbc3c68793260a1d7c6e58f8d1cca139c7eb84611fc106360248dbf0dee4ba40c68475aa660f82065c28101960f7c1718157018e01241a980ef011608140b2818d055a155c05bc9ab016e360c00282b300fa4e7c23a8ec48aaf0b8c063835301960f7c0ab83f90a620814077818d014610ac156816501b65ac45cc85d500264f044e68f131c6a2904451970d2652015c8cd45039a165834aca8f74831b022c6df8d8706ea0dcc00282b308560d9c15b959481970b8c1428f1b2ede055c063835301de022c10281650b120ab406596b11732028c2f896a32fa6360c15983e105b64e7c6d040cb840a031c07782e31e3616240ab804901965a3c4d580b727761c8cbe940cb8a7a140c27e85f705c60a1410280c701de3c6c2c482ad06a6059413b976f0b26045c045842b0146260c02883d30ce2155c169818d1232059c19089310e4e1c6c06588f5100a342c1218e58900b453412392648e370a1406d871b019758b4457834901951c6e68583a700ca3dd22abc20505ae155c3f9837306c5155e16b832d0856045c14280db02ce3c4c236855712621c9c065871b1712139c685471b82ca3c1468545898a3236fc1b98367156d0b8e14082e2896b58dc16e41658bc20592033d0b3096a019c85a42e3818e0d4c2c4853b05c518aeb7389fe85c70b8c00982dd059e27b42c88ab9177a2ea45e742e3840a056c0a5930b06ce0b6410e89ed0b22131c3b182e319b916260638353040a55140ad814b279a3a8cb7780ef0c16162431582dd059e2eca315c20502b6052c1428367055a0b6410e84c713da1c6c1b1859105361d8c71282db1c1516262c488ef05ba2ae22c4c28506ce0b6410e89ed1e0e0d8c96d829b1c49110649589ca86a70fecbc24343850a192c4d389ec85c7232c220417ba382450c123924481e720142c540cbac5a22bc0fc94af0701031e102828501e6032c17185370a72031c2c99650818f081417185372d9e52140bd853901e6031c3319379050a037c2c984bf01b620e421290751dee3afa171c20501e6032c06480c72d9e198c9bc93690f0a0a1406f82e3043659441388ceb298224544c185c50b7a173431684710d62164c1408531137a4f04131858919b22f1467996a905fe0d0c6738b8119b90b8e1429369040a03cc3158f21115a032406396cf0cc60a0430282e3134e260a171c5310bce08149bc80f32d9e198c3c28285147e0d9c0098df306a60b8c4de85889be70d9c009845f0b16248c4de4ab7856e2ada4b8c01312e128fe32585e7147e188c3234ab7956e37ca790c5e70dae1b644df462b8c560f7c102937901e603249dd96cf0cc6037c06d86fc9dff17347bd46fd97e20e2c44e8ebf00ae541437e4ebf87160a3c2f0960c99b32e2466e462b850222b4102937901e603249dd96cf0cc6037c06580c726d20a14462898300265adc3588f130c56145c77f48ad840a03cc06480c72d9e198c9bc82852ede0a044c18f1b1d7e0d9c96a88ac999b323c6668cdf19b237f4670489f82ae086c0318919113e1a5a78ec2551ed92226444959526523f32444cf7d1112458a78dc1552f2214f278cc10d2cee267a78bc5cd08493c4e470858a9297020c085831d12953c46041831d077638ea456c8ad049122ce08588b29e1f0f948724ab994ee2ae2786d153232e49442be8fbe9bdb54cc1f140a9814602a44a04bbd977a37b45f2493392660ae41f796fa9e0b019478283a71ee9382e70591729e173f341238f889e0f4dfcb114f059eea0af47ce406580760ea49b980649d7f0eb4af642c185822bec19f8ad491673afcb3b88b29e07277c1b34f0184761714b024eff99263bde1c5828f07ca227277ac8891ed925e61398e8d2d5910fe21f95dc82f71e149b4897880c301840bd4ef186960d245954bc5977a2f145f04bada3ce49a4121917a8f1759c4bb1878a822b07ac08a80d095b315845d68dfe84532b641144eeb848e4712774c4431e9138d6aca8a4127825e9a55cce351571360652a8d8119013b6680782d11ff1259e63c8c7b14a631cc4b38ae49b9f0d2ca0148b39b9e22ca2b5cd3b0ad634ba46fc0b50092237a769c09516550f2e00a802107953abea6b8e9d9a3a1a941174089a74238640444e07857a47ba619cc331889285e2b38a169bdb15dc5604571979e2f942b88bbc907713cc1fe415f83ba07ac41d815e9bbf147458e4ddb8ebe376a6e1cd031516126c69e4bdd979e2f942b38bdc8acb15942b88d5a98030b3c7bd92d486171cac18546ff9bbe57d215bd4cf059d040e08186fe855f0abc15b4bd986b2524a067c0cf1d3909c631482708aaf02142ab48d7843a235a4a2c21b12892e1600f8dc2927f0dcc49f49bd880e30024adc1f7288900be1b7802e928f)) (q (ReplayFast.packedGroup 6 0x2b82092cfe7024a3d1a0c6ccad18aa326c40c8a5e8223378c758824f1ba90436316823c81930e7c50440ab9de2322c1aa8ae881535d8c2f589a71eca257a053ce7f1c11028630b961480cf4b2483d825322e1019670e86971c3a1522019c38f141d008e28385fb0d2a1b3a002c0a100260014033812b004607b41b98375050a036c032808b0156550c6f480512d62192c019816505660adc2ab40a18046019c00281ad26d1019e01181ed0cc501969b48023800a081408880a7004604cc0544023800a044405080a70046004c2e04023800a04440d981a10156008caa880a1014e081414280db10d64f0c2e087f3028e174410e85d52a66496c086876305b205940334023822200140328013035a008c0b04065800a044405080ab014e08140324023800a044405080ab014e0814011801300cb26bc51e85c1177e03243ca40238c1a14ec29b83f902220d4c10296f7000a0284053828501b606b40d9930b0b820a0410e878b05b2175410e886b0a6e5bdc1ef802302ca01920a2cbd117aa18dc5dd4111800a081414280db022204c409596cf26f21e1444581630b424eec10d80df031a5dbc7908ef70289063610296cf02c60014088812b0262222c06f828526f217f42e187850b424eec14080db07be184c9ee85310f16051610d86fc82230814b67815a815304ac7568795265e25ea002c0052a5e09dc05440b7822235fc72840a9831a07fc60e818d03fe001410282851156058c70c8627028a0524b678ded25a6012414082ad04c6087416988d7015201f433580b7041a0b6c4718e84816f131c1d685930556496c4cc80b70b1e0d1a131c005040a058c14081452d9e4b4c4558e1909964e8416b826311d6265a131c005040a058c14081452d9e4b4c45586271bda052470c82852ede0eb454789830152043403e866b016e3524966962f0c760c5a0ffc00502c106360028205050a058c70c93a10c4e0514b6782810c1a184c0ff83f72b860ed41ea96b5077e06342ad96d883ff081400281632d9e18140b080491c3236fc140862711560f7c1fe8db507c2087416984c711ae02a403e97d303fe1c442c79313068e098c4868f0c87c318143068281040a00140b196cf1c3205846df88ab09964e8416b83e10c5602a42108ec129e91086789834713990f8610280050c4e058470889b306c50f56b6780a92a910c8623b842085c7374416c42af9aa639520c6c7411e3104462718e50818f17e41ed406d899e3f1a033c9eb120d01960338bce804755140868762800b031c00280650a6614c40114065818e03bc002954300ca24644cd82772a7a531471f8ceb030616f403685390a764e44b62406d800a031c13b8e3f0b8a550c0778065040a055c03d94c9099601b429b83d52d6101b629e8065018e0014aa180ef040a055c26583f92d610196140806505ba01940638005040a4f3498580ef04ee38fc48885cd14850196063800506ce09dc77d4023850a164c13b8e3e800b031c0778519040a0a1406d80050a5a14dc29c8353075a5dbc2c98281004601240ab93c100ca12fc471818d02ca0c84156812d133617c421589831346140c02896b107aa222423c84a700da203c6d1930505a60bc417182af08821184b948e651ee5019628c80c701de001429685370a720d4c14282810046055cbb783ad040a063419080650be25ac44c14065818e0a1400285370a720eb4140820501de0d4c28c852d00460634190812d0a0a54cc2fb968f17ce2644088806486430dcc1b1958880cb001429b852d0a0a031ca99968f17ce10ac14285390bee185402884790a3203bc1a98281004608141d6818d025a0ab42c984bf02ca4f0406d8919132201941838321055e11841f082ad08825ca42c4824b08e916261f7972088eb0ab48ac914722ba3994169880722521ee47cd44419b7a091c45c8f8887c305946cf83ef1b7a458a190c28501b624cc60683210c720d0e63d8c1105fa3502190c32127020fbc7be43219b7a0e9c7e642af855e228a011c2850b265dbc1d6808b040a0b2c985815b13da04340a2925b0046238c0b282e30f1224dc71142e398aa2fec57896f1195d008e14285932ede27b492d820501160b2c9e68ea3075a4c2c08680db0dfe0b8c156816508820c840118f5486430c6c606849d0c76588a18dcc0519c20bf463042e386ce2ae447742af9b7a290214ccc5517f60bf465740cb9996317c17e8c02816f333462a8bfb195e0bf46b54023a14201546de4005818e008c05b80492e62055c2f3835301de022c10280db01960ab40968e1326120a64b4789ab2776360c00282b307c217949cf8d851b2a36843a48d9a85330ab41a980ef01160a1421580a313460a64299853b1e420f541f08ec48533179c142861507f25ac44d38b9881970124b988353011636fc97c92e91b0e360c002874305663a2421593bb07c25654b7182af1b1902de0118343018d008e1408205018e03bc1a982e3019614cc29d818d055a05940ab8049011611d401180b7014626245cc402388ea0b8c065853b1e36180c3058277040a031c07783530a660634156816502ae0124045828501b60144011968f2d6210ac2828ec51082238c18d82d706421ac4b8582990b123bd43384475819614ec29982e302ae031c0248353040a1c6cb47847513551c6e10280c701de0d4c17180cb0a66) (q (ReplayFast.packedGroup 6 0x297c9778989a866294a4c1c00514422a34ba88a8b127a26043f1946914912606a1988ae92f71374acf48078f222144403468f8bc60b443474505872201cc7a742cbaa420b2a264c45909910cfe0028a2885970b2c19f437389fa141219fd369067d0b2e04583730595092e125970892f30344244496389fa258a4b9c54b1c05258e71e80271b711c862758720927724ec1f78f0e92773b7c7ad438f87de211a0f0c38f03c106d67728a1d0ad22a6a032c1b500c9092e12582511dd5092e88a824b228d22ae6c8917283bf43cc0ef909486e35a141b848659e6e3c747be450d99d61a5c57596850a1a1002134c65904d1210631c8c488c2f015c30b481788ce57aa264c4c90fe2005c00c8cd6884b020406884248d1f010c46195391bb61e4a268c0050169122e00295ea88a70b442ed868f09ba122c40b886508a507c63c9804305a21342014c029108101fe0f8807e83cf07940f346298c5222aa38dc3730e351ee61b987b88e9300ec3a448df86e6237a18fc70d063d1ede0028ea889970dcc265410d821a514a286c71d0a1919a600295da819f19a4067476f834a0dcc3b740d59302035210ec21d0f6d0a7610e829c91c31b1c6d745538aa6267a26dc8e106cd10ee22884da8437086c21d437186e23a9249bc0131d4124ce1ef8a2e92631a246e0492b89c6362248bc3731dd90cd62fb975c863f1c6418f422984520cd248ac4a1092a328220ac5d7082a270a483ce9527cd2406392823c8ed301343b445ef8c1a17ba47cceb709aa13ac7fd48f7ae4a1354275909691eb18944e748b9af3a5d0a444c72b111106161ae818487b3144c28885fb07b122de6e3907a915f31dc2518a52914f5d442c54897922e2cd239aca2d012a2aea391d37d0511159e1178d1d0ace2a5c688849b1aad1c862728a7c8d0710ac325461780e600d407081e92c0101be2f483b4805b06fc01687f700dd11ee2f395870c290f0e0f281dd036d07a6982874500ae11ec0f483c28a1f3a34ae5897889df4a547f683e5255d0bc6307832282a305441784429885248fc26c92228853139c26a921e86730ce4257926886e70dcc0028e5e86e7184460e8170867f05c472f433784f62e3417e8ba68647179cbb18f210c290c8639187110e3a1a0c4fd42db866e2e6c19f834b171d040e16d810302c101fe03f861685b710a40fe810302620c9c16d8133000a006c70c92e70c4e0c8c6ee8359035a2e1430786eb0c260dcc7468dfb183a17344918320885307f40818131064e0b6c03d823317b20dce002860f05110c9e002801b13150b6e099812b020605dc002801b0362310cbc882db06461bf409881fd000a006c119898a864705dc5fc832285b71cd42778897064d040e0bb8373000a006c29c853305b610a409581311232034428781b11dba040c26387f70b0d143e16d80050a7610a4095817706e62464098856d075e055c46f8bd902e20a22138c48704e21222214c2db0a72001429d817703fa0dcc2998ea30852535447b86d90056006c287815b0c161bac0f58e270d62242c136978729c615c45f087212d0657ac96444298db200ac002801b0a1e0a2216dc5330a7214ec0bb837303fa001400d82db08521524779871f1d461c861b9801b0a1e0a2479094d50dd65464358826d2e75143e36b88a6885321ac16dc53b02ee0dcc002801b025604c448c856d01a2143c2c181af05b614ec299813102ee0dcc48c812b0ada001400d80d1085204cc206979117f10b6e0ab81fd1d7a0b6c39294c10b7a3a0a287c53b0a6604c40bb8373123204ac2b6800500360344214813303fa4edc287979117f257b42e682da885306b40d8977b010233ac6ee84290e4216f41e048ada51e137487148ab84da5d120f3c1e303ce24ea451c2bd1f2d227e44f825304a2406a44fd199049e408a44cc2ad29620b3a445c6390e5e0cfc2e4c6e10b91222632c863910150e4e1628233052a1c7438c83929083175c4ac80ce901f1ce44b948078d1e5252402c73306d20bf435c951b11211ee60d7871a8463297c6478c9b092a08c23cacc5f18ae2edc57042c5804e005c11987a8816300140ac8157016104a616281288f17178c01c958c8f1317a43c2c3f707811dc63448f648e930fc4ad1471b82b21c6a3a1c00502563be238dc0051ddd1bf6002828882fb05f423594aa8df3121c98483f52875177622185dc8d6b44f421b914482e707940b989a28d6746ec44c922a8ce319c46fb82a88ce328d40de4663a30e091c8d1462b9d2a36da30bd45104e2100206ec1cb01ba0652286c1eb0a190abe15789008bfb0e9c948450b8a1607d22fccb191a8239e4699418586ae06122f8cd6517c62c8a2eac137009d174645b8a508b870b4c9ea45c196e222422d0c3af02e116261b282d32615155e749887c87770a8c15280270775146e89c8c132085141e8ce8d472345140e1ae82dc86a351441a844cf9fe23ffc1238fee894f258ca194475ada223e2066c7970199110639686f888434884aca914087c305841048eb487ab0b4c97c42e985d2146c9ad42b3843625041594375826204ac10d8031132a1aca16dc157026204ac0fe821b0566007c03f8645113d0ace11f823d0ada1ad2131ca63012a2be2106cc9514b6126c64642059936126c52f41ff89c6343201bc0370ee104560f2811483db2bdc5088aef1032) (ReplayFast.packedGroup 6 0x68e16581a28ceb0b2c4df4669859625d2332c2cb128d197616586c88c9f0b2c48c464d859623fa2e5c2cb11a5047e165811e8b6b0b2c36e459f85961ac22cec2cb0d2d166e165865c8adf0b2c327454785961932289c2cb0b95141616585b489f70b2c3f944a58596167a24ac2cb0b391206165859a80c70b2c0314401859610020fac2cb03e9110639d857f2901104e52f809515e10f2e6988d3f18ee355458b437785fa2b221b4c58b08c237fa178c37729da120469742d581862f7a149c09515a909fe00b881c84e3310c144424182060d82102c71712d9064e5fe8fea82870b2c0fe88da827f128c24b8a66827711a433440f785961c3c38b871d06523b9a072d4d519d609c206ac0e521920354025800501ee040622e84a481fb12547af40f7a13e03948648f5300aa423c01c90cf219a03dc1ef83f721961de47c940f781ca4324bc280d59fea035486a8253211d03967a9908f219e0fbc07282cf2b29039606a90d50886433a06ad0cf0d1203dc86480e508560352072cf5307de039484f40f79eb23fd407e90cf07ee432c07b8f530d12022cbde90cd1cae185a07ec68927363fd4847824511ea42a207bc3df1ea603f407b90cb07d2433a07ecf5321a20fcc86740f785961a242fb82f12f41039684785e526d63d4a06ac42d26a24332048c2cb1201016602c8d010946326a02cc49b01f900be00282092ea20164a2685630afe039406a802f18f635045468d350e620402017c05904f20354072820900b251342bf8563096614b428c9467000a5d440178a8516ca34946398ca91a66030435b872d28661f6c3ef88270ed6257443c81c907d213e2017c0d501ca082402c944d0ac612cc29694672ea2219c002890d012200bc3968100805f0014ba8805928ce12cc2968209289a158c07280d510ce2434048816d00022d3c017813b02b6037c0b840918dbe02440008a8b14422a0c52987290d6e07e4a198d5528061f7c3eb824d0faa1e9c42594231ce619441ff8a75066a242206ac0e504120164a2684b30a5a1464a33873b000a006cba88867142a2b94578849903f62c243328b1916221adc572890d0c0205c4304960b08b203544708e9081cb0a0c02cc867000a016407280f729ee4bbc2b1857f027e050c25184991a7e34c4680816d26220ffc7204143800a219c07b92ef027e53dc2bf80e519622134656413f993a2bc207bc0e500b25d44433800501ee2c6458b8ae5193a2c6c394849b03f62bc4584892727f65e345f385630e1e2c4458986b7027e0e0ca1c8e90827f2c6c36f8ae506d200043eb884b0cea2434a0140f781ca03dc63d8d3f0e66128c24d8cb11a0a249c5f385631a6a04060b6895c81ef03dc080943318ed04060728e7901ee039409f84a30936050c5f3943318e503de07281f700b2001400d9751041200043ed87df0fae209c3de878101ee04fc251849b028653545f393110cde0edc6548c731a66104c49385372f1a0f2c1b4834d0ac6349406e86b70d4e2f346f294c718120bf40a082ed0eaa13ec34982d5020205ac1494143800a33f4102857f124d04fe0728d310afe2f9c4938d0101fb126465640f7909e1f7a072c867000a28545468a8901fa2a1409f92ef14a6333c07280f6827f0b2c00280fd150a2a34ba88a8b10ce285402c820914be387ca6a931107fe508c41e87e101ee1cfc6b988a50fc624f207bc005151a03dc50a40fd800a2a242bf8be7124e387c10240f7800a2622072c56f0dbe1f6442a863908810166433800500b228545468a890a2611e424b820525de249c5298ccf0ac615fc0fc8a850c721ed202cd75110ce000421587cb25de249c2b1857f00b22c6458b8ae5155a2c6c58986590dbe20144788acc80b302449fd870f0e4e5d4400081f700b231ec69f8b6d1a8234d424d80f728220e0c1208a0305fa039460840f79a0a002c696816d018207dc3ef81d7028223c4608405983ee02449fd870d0e1e1c9cba8800100b234c46398b651a66126ca1980c10cb233f43ed87d700161ef43d38d25271e1adc11586a72a3e2f3461a80e518120bf40a082ed0eaa0a2cb3d405981224fec393816d00b22da463b80c1069a25dc13f811702764f4a048c36906de2d3a02cc49b0dbe07dc9fd870f0e4e5d44000805916d62d7c5a7800b069a50cc3da8b630fae19d449a40598dbe05b40fb80c10cb201641208a03069a03946348bf300161e746384059818205b40fb80591a06275463c800b282235543da897704fe34ac3ef809101ee04fc3ea85052841016632c80c10dbe05b40fb8537041201643bd87d7032650cc08b8c690016531c638879d17e5016632c80c10dbe1e9c419875510964e3c43694210a8e1adc35c8e6500b203f440081428f97219c00287cb19622bc4656820517ce213673c8ca88f975d4443380050946126464e8b691a0234fc69e836f17ce1ca4698816d0ade1f2c426883d0f065e8a426c2cb2ea234f46b98d290d6e1cfc69f8d310ade1b7c0b6872904120004a1083ff115e21343288487114a1f8c3538bd0915f34fc698884f8ade05b43c097a28f9715bc0b6895d115d144e4338005142a29d45468be71dca2a140b686df0f962a0c005852d1ae6052c52f852f13021c3c3ef85130faa5ec23e5c0051512288432c836f151a5d44545872910ce285400086b7109e212c3e587d71306)))) (q (q (ReplayFast.packedGroup 6 0x336a000c00104ce0e8444185e107be1e1c020882119aa19dc32d86230bce273c1908e0f0bfe1a1c28985d68743099c1fd826707be00042cb87870c6a0f5c215845b08ca19dc42983a109c2149440143d78c6a17ac1338b830cee0f5c1ec86d30f9d0f661ef85970a4620b4982881b1c661f0a1ebc4e51e2a223a133c3d711060f64447840d085e178413384d91042108c32d8689087e10f431e443f9246398a21ec3e510f510be0008786884710341eb80010f0e220c31a85e109c6099a206c6530ced0f661eb865300021e1c33b88830bc213b413343d78ca600042f587870cee0f5ca9d885287af165421e83a11006210c1e0888f09d65f3a133c43907421ff478441c78a561cdc2a140018d1200045f681c70c9610ac23587c310a619dc273881b260a1f940eac7cd0f59071e325846911050006a6282790c66022c00283d7000201ec31293e104ce118c92d400180021c242cc81c703aa1c0453d93551a310f5ea628005011618cc00087090b3216540e381d50e020f64325846326220f5c53c93551a250f6613c94c487af5e7437680050d0250ac75d4371886e20ba118c50d0a0d069e316859e82bb08ec1b8859d0b8a17340a48bd6828b44e4228914481930f5c0d3815d0a6e14e40fe83ad261603240a294eb10d608a63f482d8828b057429c8867106a03241ec83d702ba14dc29c88670b26496caa8822920ea59347018ef68193219c1ec83d702ba14dc29c859326b20eb429684c30452069c0fe8145036614e429b930b0b26496caa8800510d60b741679395091220d45e38d6b09a603243fa414590ce0f641eb815d0a6e14e42c99359075a14b426181a703fa496caa88229000a53dc2d787631b8a1c44144823110d62074b118273121639f40a243d990ce05741eb8229034e14b4002858102f253946c794f70e1a50ac2ae807d1bee0a249df94d51e2d0f5e0ae886706eb554c0b8422982ba14dc29681fd0d2607f49e581a782ba14dc29c886703fa04cc0ab83af034e067c0cd817907b220d20d3c86702ba14dc1d78131025604cc296853903fa001400d864f01a2069c2c081b1035e4e541eb843f081a25ac1ba808129c608a42179074881b007c211840d08ab05c4325443f82ba069c0d7812b0262001400d864f01a2219c29b83af0a7204cc2c09757081a10be344847a881b41d441a4229845223bc13e43d98a2e1c9c21741a7800a057409581310c9e15b4a7b8455051105763038161026204ac1ec81a70ada00140ae94670e450f660b083d90362181a1ecc1610262219cbe5800503fa0574a33814902c24e541448613003604c44a0814703d604cc433864b087e2fe420692d505b63a342d5808b035e1a641ec45ab82c204cc9ca81fd10ce057400294670c9607ac0a3801b0262250430982890e9a10fe265808704660b6c21f883487b32f545d0834b0fe50576ad985810b56052c0ae83d88b5705842d581330c6f5d44b2645ab83fa16ac0cf869310ce16ac1d783e28b57219caa89339028e37b21ebc11f07ad0f6628a8dbb0d8a10620aec14b000a006c0fe933902ba04ac098819f00ba03440f783d90b8e4f12259c6bd0db5129e73b88e487330e64ba88b668733129c3088398894f1bf41cc92ef16cd0e665b38b6d073214b45b18b53094e2d7c5b584b31bfa0a0c5b444b3800a28845a98b4f094e2d7c061849909664fdc5ad44b396d61ca40028a21094e2d7c0618b530932219c55684b313822d3a259c867155a0e642968b63000a28842538b5f01862d4c24c8b6b0e7e37f45b4844129022d942b1809506aa05b44ad4399894e0e645b544ab823e0ef21cccb5f16a600149be84b3169e0e645b48dfd05fa2d8c4838b36894f2d4c5b580051442129c28c851f16ce2d8c10484b316d21cbc2518811169e07ec2d5852f0e1e2db49d484ab10da2d6c31b867b10c61f84369838290db16145f38aad16ca50ccb0f96c89023129c28c937d16cd129e5b384a716d20a0c5b68b69102255440b84811969e2da40028a2129662f9c556881116c9129e2538b4f16d61cbc436964716d921b639f800514425d4c9ca8aad06ae07dc5b68b45012a39e431c8b65146e2f9c2bb8b5a894f00145108b5309462dac2c685c105fe0bf41048b2d166e0524a4296c726162ab409a812d01a221a4436815105160a545a284a716d921b609a858d025a03446f280850cd521565e890b71a79213e44f90008e435cb43904735899e093412990888cdb19b414442bf8e6a213a10cc2bf057a0862427ca2d173a2ed455a8baa909b05ac186484b85a2429c1228ff2903b0f7c40e466d8cda09ca40ec0591c3d0e665a78b6916be0e64510480591ee23e4122825310091c863908a7d09aa43d2402d0af23d6135c8f247f394622f445d08ab517851436286844508a246aa286d0230886407a165c2cb0a191fa61658e808f970b2c790432385960c8a058c2cb0161142e165850a8e4b0b2c392435185960d42032c2cb00c9031e16580c686eb0b2c1ba47bd8596252a3cec2cb1e211de61658eb88eab0b2c459473b859636fa0aec2cb02b91b9e16586e68e4f0b2c3f446df85962e7a241c2cb0905069e16581a68dbb0b2c4c6465f8596197a2a9c2cb0aa51b261658ee684370b2c10d41ef859607ba18fc2cb063d1ac6165899e8d2f0b2c71d469385963a8a085c2cb0215) (q (ReplayFast.packedGroup 6 0xab490b9537029a0aea034d18f00aa196c8a0813b24860f7c01c83f7246e48a42188f930c3a1fec8df87570ec201ec30d806904be036c128953d0b6a5a7c1ac921682770f7c32d914100721a242ff918f00aa52f4917866107ee012c234813b246e48a4b6691bf1f26187424387fb17ee54aa330c3df0cb6450491085e50d1252f48c780551c1a4cfa329d22f08f24c4473286528cb74504824875311da09143448f65237d194ea6291be8c9b0fc40ff463dac4236ca31ac3f92c0918b64518f6a8ae7011c2b94043808a010caf8462b8b8a16f425b46258dde129230bc59f0c2b129425b46118e621cb46b344cf8e6a133c84e8245215d183e24f849d1549088e111855a81ef06b40cd8bf901ee50e2304c0051721180616995ec8bff00149be86890bce3d943238e190b97173c14441b59dca06d42ba8a16896f049430a4101800a04021dad0ad2136091c87d4101af0a0fec00d85e9076a249c0808f5925a2058470c93a10c0a5a4c3db88a9053b0bc46d4421d94d652442f7410180360a74bc283fb009617a440b95fb0202172c25b93152f9a049410e937d0c26181445482f11d5e23a210ed3152bf616d43d48719132e0d8c10e82d8896f5e141fd84b68b97012c00d978507f6009c77c949f0352274a2dac12505110a76bc283f7009653542da801b053a0404484897905120d7477c429d8bd25e141fb804b05ae4b4414e4101809604022dad78507ee17a496896b48147028c03d80770cd913360b68d1688c71bac2cf44179df24c543d443a586ca581c376841728b508e6b248ba083a71ec421e417d82fa42ec0e98ff306a605820e9c1d3218e094c84641d382fa42ec84686890bd209147b290a682fb0e740e990c7211a09440be41d383a6130485341d3873a4234121817da17205f47a841c5800a006c2dd85c5038905f611c81d3214e05f412390c682fb049434190bb007617941d287e503a6429c09295950432212c0be864b218a4c1485d8463217a558c266853f145643020e9c1250472074c47a90c6847316d485d41d3a176094c7f98239211a42ecaca824703a6429a2dac3ef217d08e622190be83a70b3c10c82ad029b0c44aad807b1402173411c82a92c061a5c00c814d0b96074a2ccc24106cd0106020803b008e3cda2c9c593058e3b422c9cf6b05923d2a2c6c70511dd05be0b5822d02dd0e0e2cc8ae30b1a164c57f83830a3a2bf21c1c59315fe16d42c68731000a284c0fd83830fb621bc35b86d48b6b16d42cc8ae28b6b163417e8acb160216d457685ff16062c042d081d08bff001450984a3094e2c1a2ccc58d0da22c041418b0525de16622dac2fd11e22b2a2d5c6391b9d16665818aed000a09d45098aab1c2a215c3d3938f0b3208b456b459996024e541ab8abd0d4e2c1a2c6c58d1609165eb0483828b2b081c6f54593a90a2c022c6d751160115be263855382aa06fa292c207298d069e0d3801c8a470b1c164909a8a2b0a6c4e843e78a2a3d0c1f38f408a2b0fcc1f5906889773d2479b82511e79108e24681eb0a290496092861102e20dd660e8160850b1ad489c4125824a05c2102c0392e010496304860f0c221804142801b01be1a14345837526020064102812528620c260fe96ee840b16d435884ff0a45049630883090c120494980828504f25a741ba845901be183c300801b097608149e689e30a4908162968309050a09e43048611024a4c04b4e81f30d161a1414180df0c1e1a24300801b0a7a4f3410484230b1a081432f44bb8c56074429e41258d16183c30881250aa90816142801b040a24fa211c665118e175c25d823a882b5cec4638da4824b108c142801b0c02184430486850d160c2413c80df0d124f34296886b02965e14980864d08e6005400b8ceb077a233c2b7841506121a243089785050a006c3008609260200541de82790d0a1a2c2a980df05e204942398ceb100a164c44e83e91955164e2398ceb2e750c26304861127220c2406f82830d0a1a2c13c84230c121a243008285003611cc2088ceb0bae120416c874d050a006c1b082052b91163616c88c48613037c1ba845910d60c222a9d4a90aa516063798fe28aab520429e45538aa61ac42da88a909fe1552295c3e90c2d149629e864d0b15148e20384008a271784b97450d88f6151c01382390215141e6bc8d6e847309ac11c44d3802a007c19344b7835a0582229c01b08a512c612f858d12b111ee136968488a7198414440018002528221fc0012a3d075e00081d6887b0004385442f83fa1c9415944238c225542206c1fd279a06da1ecd143057a47d21d0ccc514c22bd462c872d06e327040e5895c84cf331457a85751955075607a890280070324974400187420004378878703aa000c133888309c613b431a888f009206bc00280b110f612dc21587cf0f5a19dc41793250f15000e001888304cf07541d0806f0f0d000e0ea80010de2176c1d087870b2a1eb402380030cb60f641d487e5260a0dc433b846104cd0f66001865b085610dc33b8973048e1f0a001c0470b2a12c4beb80030856114c33b956d111d075600086f110a60f642068883089a393c42187eb03a910361d0878710a60f6400086f10bd2012c3f892d108561fe433b43d980021bc41d0878709c213ac31a888f0f5a094449c83d7835a1c6a1d0c0010de2094c3d642678a96) (ReplayFast.packedGroup 6 0x6bc642835b18ea0cb40028a5500ce07f42b1820b1af65e4463e8bf50d7605040dd87a50f7e086c631858319ca36aa10dc6d1055a026431f825d0d563cd416c828b06820bb20ddc0c903fa019c1058d7b18fa158c0d78c8506b6308c63a800514aa1f54404887718fe160c63180990c7e067c0dd853b18b1082e0648c85038731d43528c828377127c22b41af80ce26ea0cfc06702c10676414876b09ee073c0e180e88337171419541738c2630720a1c10107f901b6495806c8213009c08441338cde1b7a098c89b048a091c129903082570e2c99f828e81c71c2c17b40b3866e276417c82ff1835019e03381fd2dee02cc09993a102620c9c973860d0c0a184c09280c9000a006c07185b5005204ac0a1864925aa0d84119895e82870d7c034412b9246507c34d8233065206b41af8bf081c7019c309813303fa5bdc0598163025604c419392e70c1a0494064800504ea038c4f48143054601f465294470c920adc0d894470c923b3c1dc82bb17e20e2c07086d309c230ea0a1c13302620324002801b10e206bc0d68ef3056e19242b88bac81c704cc0fe96f709a604ac09883270192001400d807b1eca050c0d8838902e60adc07185870e2a0b0c1638711132626c48a641738c9221f20a1c1fd17b2057449b40f7a7e20fdcadd40b382ae019c1fc817301be184c0928133019207f400281430336067410580b3035e237c2368ceb01ee4b5471b87348167032400280b3172236920cec1b1035a0d642ce819d1ba611da0cec64b17225cea0a1c12b0262001400d80d104c2050a0cdc06702ae0fe40b98175824a1bf20b9c0050036034c3224067824a019c0d88133025654fc09897830192001400d82c10166179c491888d1eca39eca8c8248816704ac098874d08e220dc04382b280cf04cc0b981312f06049409580c903fa00140ba81050c9602cc0d685172e76324c033857103360284b1189a50bee581410d419b8d5a33d2059c64b01920014082813103fa06ec059807b0e6905d60b98131024a04ac06481fd000a006c0ba81ad1de607d42b680d12a32066c3159651139e1cd20cdc00504e105d6098978303fa11dc09280050036179c19189cf1eca188c460417382ea04c40fe80050036066c0b9898a8337078c002817902ee06740cf8125026603240fe81631e360adc6fc8bdd24c505ce098817302ee06740cd813302ae04ac16d8e29086e18ac217874c8e430d1c505872087470b1c1d147bd826632da39ec14702b5078610a81e08d0b127c48a417383c605ca308c0170e7908163998610808f011c10241e783b2079a314c6850c511e760f287bc8ab707943ce43e9ac0e156a0f4c3e903d11a561638e068b83128c2e0417382ea05ca06ec1f701b9183e3078c3e81630124058450b8d2a142a3dec1d90f791e760ec879c8f5b030c680478786ce0d8c18a82d88ddf0ad4164908a87730ee416386ee8ec35b2426e896e8eaf1c0c2d5475389d613540c781c909ed19c67bd86708e93081cb7744bb89762194129824f1f810ece1d994508e7b009c03d87a88e6b22ac6c58251296d1c9e16482c72139190632086d31b251c8e8ce805b24dd01b60368fc88e174f543638f7a8e130f7c6f647058702503c30847018702503c61846f19be2380459a4245a10e09148f546ef856a401236ed69d0db91b561638e668d8b1b14023803f20bd1b16568915a87b301046d38f6f006a402a042c58b08dd00c60688031010a4c220b7c7a70f9205ba15dc2bb07b11af66588c5515e2355465446b582c20ae47d882511f4a1a66002953688ab10ac7d384551f62110c7d4420daa12021604281f4827f083409f8cd3093229ba343c3f906e50cee056804e861b1b6423186d719d10a36370828d06760c32341c48712f2041c7164677800a5462332ccf10e99198600993cf00f6066c0d288d70062244413580628cb7126c6a5465385a21bcc2758bd48c6b201c46142438c6a570205ac2070712004c05a83390e221cf49ca8005131601ecbe995190cb645bc930824323bd0ce600b89f6816b02d419c820702c6051c05a93670abf5e0c6f64339802a058402693671bd902d605a86531a290b06082864b1b4902d632d82c1040e0e24386873d272a310c00281611c324e849a58069075a454433083290fd247ec1588dcd009202bc05a807d08565654927846705ae157c19c4661a79e18ac4e7887c8cb7081c313939518860ba2160c275040e0e2438682c12692078c1948ceb02964e54621800502c24f3c13382e9039a162c8bd824f2105194e0998c43272a2582003c6d305c20c0c3e087c70f661d7c00395a28a9b178c16386d32a4e1e2a02ec4fd1c221534a9a805d0c9d18d63f787610e9118762fb86348ba717dc25b42c5804e0b1415444378bce12da218c0050415108623e8ae6872f0b3c16e8df885770b1c6f0406980d23eb209dd7512a3101a632d80692f0a01a432d91412442179491b83ef231e04ec92185d3072e09446b68431084104ee0929221246e0fbc32d94bd245e3834735884701b61f943a293051f26194c914820d2a320ef4bb38eb280d3196c09d8069245e0aec4d4845d19e20e5a15dc13b072e4884034922f027633ac13b8d430276490c1ef865b2282108412882ba80d3463c09d924307be196c8a08069244210dcb718421072e0944218c0db0577))) (q (ReplayFast.packedGroup 6 0x1c8e21584d08e170b7c1804703846637940cc46fb9eea094c7f14115822a390a378cf010b390fd6ba784490bce1a24687874e86e70fd41b940838106193a377c2dd05b20d5caa646e984120d7a324c0050036005400f80211c32076a143c005050d155e26382d6869f310c9ca8207016a058413a80672dee38649a586f70e761de400b85570c920ccc96a834f037e392a339cd750ce6139486d46e5aaa64c4a36fd0a307951aee13686de8c5f18bc2e7468d87f253522e4c2b5226105160a2900680c3078c0f280608b5718ac11e443f9ad601f4ba744199fc63dd412982472c4a3d0a1f5c3eb07e6489a1cfc06706cd0cce1cf8b148087010c848406badf201aa17ac7590eb61e5c3c7872317de23f2158c35d05e90a3602b874682cf4a24066cfc522b646748ff803905c20ac40668722820713b449d405986660f2c63a8a8700b230dc69d88130fae1f243708def0206037439981fd00ce1ef420c8d7b1956302c69384a32ee61aec67f843f0cb20e6406b8167061e08ac28794d482cf019c0fe86e103f6072c0b3868d03ea022c14695ae86670ccc69d441982921af2199c103179e016461b83cb150e31d4199979118150cce03381fb0f76349c2998418851b158c2d54103962a03741e58059186e0ccc5e78c75193e1f5c3e48d3b02d653e4146828b02050cce1e58c7501ba016461b8a87162a327c3eb87c90fbe1e040b5833303f634eca7c828b0b9216cc4a1818e8b9301641e583628207437c60540598c2632ac54383cb18ea0374251873302062c541a4837100b25dcc2b1831b19fe504c178431384560c4a23fc47f10c25e621e5d7510796040c61b8c4304ea0374724832d073234ec31c85c887972c541e597511a751b56974873c87975d4406e82750732196454380c117c6128c3098caa81bb34dcba886e5162e34fc1aa8005151202540fb8d3701ba31dc36a827507320304a45876502de30e43f1885481d35594340852d19d6377206ecd3f1a6e1b9458b8005151202540fb837911ca0f2c3ef876b01ba15dc18d802f17ce1eb407440dd9a7e001454488e50fb21e843ef87811a7a34dc3728b1706aa1ca404a935f032e037401794350636255c24f868e8dcb032469b46d59a6e0014544802f25de0c6c24f8cac8d7b019c9e146ab8c1612c233fc6fb0e0619fa217c51d085d1a16033876884e30f1c138467389c635d2337c685027d196e29b85fe8c8b2b8457d87b515e5104e20986bc8ba717a41fb85d28b73164c16382c921260f94848431b99ba5d4432d85b919ba191464788f10a6e0c6c034465b824a337466f865b177653dc9ca856306ae09d46718c2f11120e622dcc645191e184c002812519ba14642ff937d19be338c06481610c0e0e0c76185630b71196e66e975119c20ab436888348c8b049466f864518c2001453484a3094e338a322c645050229a2322ccdd024a337c25182750732030432c80c907062f8c67145818b023f822fac2071181155673c8d58872b1ce41ca41238eee13b40914343a5ee0c0a16ac15528721c3c36185548533019c9e7400180020494606400191960004002896501923a44ae887dd10ba016418d802f1c8e0d0a02cd5d10fba217431d84a10cf5000663c872f0ce600144b283430c721914465800105323a442fa805905aa31a2322c65718d2232c14cc3430c7200144b280c91d2217d4486896705322f9c251831b1c8e0bb443045f586863a440028965012a232c29b838d28ce17fc60685b90ac6249a2dcc639022e24340cb877f0efa1e8c3ec825b2ba208ac63c896709b61902284c50910ad15c662e834d15f114aeba88571133a14aa2b8d751000a15c45328c5f19962bec398858782da15a44ae45718ae25d442c380050fce4fcc352883d18ba298c3f0872d069a5dd22b8c52d2bee1c3c297452b9ae614ac2b88c270fc61ab45d745718ae205b42c345718ae2161e3528af88ae312b49c9883d0f06001435685710fc61a946154571af4628b2295cc2d0fc6593227bc8c705b9121e033891288af0fdc1974433886614aa217c0051d9e196c684439f9bbe2c8a1b0c6e50dd2007219bc2ad18010cbe2fb8436865717d421b430d8a62131a17cc10700ce04e217bcf3f1dd24d5a176c577138d0b0e215864b0a2d0b0673386d52bfd0ade652827085670e141444271890e199c4e7421984320b1c37742618bd65ef4b388486848b1bc444b4241951634f46818d4110462c6210dc067297d0766a19961f2845070e4be859e837700140ec81e3122e4f32000c0c9190a00040e141b980ce0d6c16e41af824a3202006c00d2af100060008067278e00140648a55037231640928c81094606bc0dd846b0c9506ee033800500361cd40b0807b1cda0c320dcc067196d00060338cb7024a00140648a5518b23204251832d0206308c0dc8c7f0dc60dac0d7808b00ce07f46bd8c7d2f22321431c812717ea1cac2dc8b510d7608ac000850f0ca2195ca698c6a837303240818c2306d6001452a806703fa06e45d18d7b18fa321437087bd18b25e445fa86bb024a320431c872b0946000432b978f18d506e608180c9055a0cbc0bc806703fa06ec0dc8583196e03246318c75035e001452a8c5928fa127c1cf924a83770ab412041af819232140dd81af0482032464181bb0d4e2e8a105c067081906ee033840d0192) (q (ReplayFast.packedGroup 6 0x2605e8271130a00144668009017e0304a1987d70f4e1f7c3b5872d03f609a404a863910f23a9c6d840bf93c22d5a004c271017a09e45ff8005119a00242508317117a00bc35294e1017e2be2004c0bd04f22ffc00288cd117a00242b88af9103e0c5c4688ca3017f4c445f383ff03b232f2004c0bd000a23341308008817b032c62e86a500010026004834b0195002617e891f12421cc400288cd03f60e04a0587df039602f405f87810ed6039c0048747117a032456480010232063a138c0c91179098648d809506ed09260fb81fb15c1088e0648067061107ce06689ad1dad07a6214831a838708bca6b801b0ffe10ba09dc13b0bd606dc9808019141602a4a9d81c32f7a53dc49181e904461a04aa689df055107a60db8a0b015228aca9d94f703865ef4144931103d21c8440e841283d306dc19141c38c9611942f59671036e4e6cbde8a0b07864c240649518836f196c09dc01b0276070c0db95188387192c23289230bd65d54b3897bd18ce4c245e483f7066a115c0f58a2b0646351209dc005022a04ec0dbc3f70d1209843098eae8277196c08aca0b01531a24002864b08d21194206864b08ca17acbaa82d908d23d9408a80ef027606dca7b8df904920d949e680a8836f572442f82db037a092449982be82770454325846908ca17ac7b296712f7a0b640779311261207941e180a906ca0924bbb8df8822b192c23484650bd63d944919755134e5ef416c80ef000a0eac32d813b04e225fc08a413b9c6e0924b0d8e3717ba22da077c2191416086406f82ad1e3e0aec16092d50d0a013434485eb000a17fc1fb801b2f7a1a0c1f48566813f019c10c4075800a3da404f83df0d12179c7b2910f194a44b403a864b085603bc1fd83f9225e44a489585e103d21f9442340ef8d12027c3099125226217fc36990ff048644a41fb912f056e535a04fcf69225e179c3448647064644c431583f321fe090c894809f02e6422a05cce192611027e2f58f650c96443c2348465225e401489980e10eba027a02cc6132f0601340f981610a6621ac00c8015027616b4002801b0bd254ccaa982d9043237e402c80b92daa166c71740598db214cc2d680050d62016205cc1f30b5a0014bc1804d0276058416c82191bf2554c29993cd10d6012c00d87190be603bc23980b90c5209d4ae4824881df17cc38c95530dae17a422d81c3115203ba09dc613183a058429d81f3000a006c0ad93cd027606dc7798d96827721ac985815b028e07cc0b08533098e4f342ae86350a7616b400286d12a6612541cb8105027656ec335848d2f7a117438e871106a204c224ac90b092918d60f985ad05e1016605380588abb1574a7f869b0fd11256878917125820dd62f1863483e7184c1ba81f30a6654ecbc186d701be554400a886b08b219ac34f8719092a001409d86292e751a7e29980df10d65e0c00a955108b219ac00b85e92a7607cc092800502761b642cf93cd0dae14e400d8603080e162c49483512e7519ce1ce85b483af05ac0eb4447888e0b1c41f461b89b24a7a119c23306a10f2e115825a8247048c6b442afa59a0abc12980b680272e0c1e585eb002601347ac80df0d12273c7b28067274252442fa8ad28b8b01ec2dbc00512250f2e90a8fb907ee495402b83df2a0a4532140c281079516d660e80cc8a9b019c38d44e9940a5cea1f5c6fb1e850f562f484b683cf00fc0664167800a4c520a6c743265d03c602682f8807f17a406f80f1055a0b4c080803f235201a47ef920d22de1e2c170878d0f2e016c3c292a0807f037c3c4814d1f523e047ce8fcf1eea3d0c170803f00b61e64729414d829a4bec0b3913f221244bc598800682cf178c10f87930ebe059c70d91a482cf178c10f87910f8a1e4c3af81671c362e5490241678bc60fac9cf414d8da646347d483eb117644fa09cc2b5000d03c6033868501be01340b983d50272174c70c93d500c61bdc374918d00d248d47d491f109d2489a077c59b0d3d03362da91d3024a23d42da91d3243a456c944825304a2417c925814d019a54dc13b80ef01e2059c0f3811f099503360a691ff0b6a474c8ad928904a6417c73780cd04a2492c449859f243a1b4486d86730e2505362da91d3019a4a248ad825320be09449259791243a0b1c36885e306220534aa682d3250618d486d40cd8e7a15342e285f7019a48722a6c7590b7a1da412f8fc5233a01542df873d2512456c2f1921d0c360b1c3c592850f1a1e44369879710a21f141818b95044e0b7c8ff85b70a9a1abc33986f50c02492a3b4c73d251216d48e9915b1c7e094c82f461b9f8a456c90e878b0f1a4c143cb85b523a61d642de93e10b7e1cf4944919d00aa1834066861d0c36097c13b822505be0b848ff879d03ea094c82f81fd1df2556c9e78199054d186e2da91d319d608f471f9279003e37d482f40cda33a3f148ad878b0f1a1e5c94485b523a649bc066861b04be590471f8da48eb3456c7e284b707be467402a950524391cf62da84c123a516d68ad873d2512487434485e3058e5d8c2da843707be46749cf8fc48b6b1cf494486892ec61cf4944921d22b63f143c587930ebe00e436882c70bc6179c344822b0eb24a143098e1b068249bc8ce837900aa36f406d86470b6a172c3adce8d2d311d6639e92890e9f1a243e5473d848e456a39dc6d30605) (ReplayFast.packedGroup 6 0x3ee40ea81e104a63cf20f0cfb9009603e47e08dad00f6040400295db08ce3efc243865301a9075607c8fc083a30af48fb41bd9bce0dec0fd8a62831709240648c5882e30a9c10c415d8426085c12c40bb81765d44660413b84a2093c833406f9a0e3f8a01ac0350276455201ac06f006a307406a4035822e00d4672915082470014a5c406f87ee048c8a9806f229a18cc7b6900902ba1164332415da29210cc8a54123806a45447b681231762158c27086f3151a0efc69d4123aa9600d48a8914d07ee1174473845d0ac613843798d3b1b8a341201ac03506a6402207cc689023100d6aa980df011600d42328122806b037c0458f6d22aa00d422c8bb122a606f40c586f300e7001450e4035a2aa176c06f80d50bd20fec7b680350116452c07c839100e618648a7815d096e174c2f69103220e08543a8415d8da203ec89b40f9a2aa452c30c900901f2372423c83730812453207cc1712012452c0398117006a20040ae80f9224e0b742b7417180aa440a0aed14b07221d2c10a91028247062c215813b0246451a09dc68902324532091c0d5059e048a086c681021a2bac5f5413385be15ea094c45106350466002813a81db001414c40db80921982065c20702b9016e188933100af0c44286403d89b213b48764011807a00441ce8170807b411c008900f0bca0b1c01e80db1e8636f402a901e807b00f47a1404f89c60e9a01ec011201e17941ce86c5058e087c3c887c510a21e4c3f680cb2b8241a483c804f060600f480f82e119a240ea027c011201e17941ce86c5058e087c3c987ed2b8241e4065906907f2013c3c687970da20bf419780570022570483c900f019641a41ce8129264641dc215936312c6145a027c04f0022403c2f2839d0d8a0b1c1a086d320f23d0c065906907f2403c16380110bca0e74362821f0f221f1418082df019641a480f82e120760d0436883ad065e41f412890530c020462027c011201e17941ce86c5058e0de41a086d320f2087c3c887c506020b7c368801b00b63d0c065906907f2187419785f7203e0eb483e82e12076094482982b30c0203b47fc804f03de13b40ea405b80b641e400884e3002241e48078f4307e215f480f40cb87ca16a202dc05b01961b44008900f0bca3d0c823861d0dae1b6480f8071058e1e2c3c888510f8a00f45ca8687207604cc74640cb84be016c7a182750022403c82383f9075a407c3c580550f1a1e5c11282df019604667fc84ed0001032e008839d1cc62494000405ba0d2004480785e5208e3d0c80f82c707ca4e7a02bcff9203e0494008839d292e016c2f6906907f210dc1d6907d1cc641dc49285350c7e0e9a01ec011073a41dc4928fa08023403c0089079007a3fe4272905f00ae1b442e98f4307ce1a3a02bc03d1ff2403c46187930eea3b64008907909ca555407c903b106207c483b84c709e2149a01ec1e720be16d40098da48023403c82f801120ee037c7fc8e171db21dca008d05f01be0fecbc18ff91db23d0c00a8019118654d43c6879120d21d143cb8851007a131c515869d09e213fc280805707aa407c2f685f3292e0f1416f8011055613ac996907b0b46575c054c68b0e81015e82f80df07f63fe4461878d2f06006476c879110a200f426384ff0d3a28ac7a180152a6a41a402b87c50bd2178c36886d9208e36f4181830501b60b7c1bc82ab265a12c4229403d87f65e0c00a953520d2037c7fc85e3207602a4348907d110a41ec264906d0c32078480f401187be16d47fc905f11861e3401e87930eea0b442f1897b20ee4c140658011207603e4a9c401187be16d47fc88c30f1a417c01e87930eea0b442f1897b20ee554c215907d108a4c14515853f002241b422c97db20f5004629f907d0856102c00895388197554c21585e90d1202a422d8a2b20da14fcab18f65205902fe2f483fb07664c042cf8017019502ee66380dd0d4a3322035c06b017502f60ba806b8c5600240358149287224bc012871d29b101ae004827702aa0ab409282df002e007c1c980bf2a6602f40a481c528721af421b83d50e3a105c362841905ea01aa05fc00901760a5c0a4943904121c7405f80170e4a1ea205fd4390e3a052401280cb1df902ee4db80c9068a00240aa820901921b5405f93d528721c740028125023207441388273017609e417f8269194509e65288c5b15c2314c24d865717c6317a138c00927aa156c135886884d30bfc5318cc704c62ad20e8c0d71d1a156c43441198192001409294d5057d032e315823e817f0f6c2fd9438812f00240a48005012e049466182ff1bf2009404b8125017b0014bc79518812f002400280c911c602f417f8a6319962be40fd94330fbe1e0405f8c970232025a05fc0c915f200bc05f9397197902f60028009019609ec05e8a6281970024065802f03a21cc4064826115f609a42c38cbe84d300142208be718dd0986352802e83a300143528a648197032c073c00514ca1a9452f40cb8192039c06581198ac60b5430340e7870612840928af68197032447181fb0e62032400283810fbe1e0448e80ca812f025c065c197022e074205ec1fb0192332c2b88af90e5a0e043ef87810faa02f464b802f0aea02fc3b08cbc817f00142208be729c102f6665872d03f603242b883810fbe1e0457c81490ab200946154009819602f4004812517fd))))) (q (q (q (ReplayFast.packedGroup 6 0x248c03a80072ce2191cbaa8f65021e0ad434484311c621b0c6128286856b1a240e2422184ea036203ac68900ea0716191800680eb07141ef80070d1203341fc82c10c9610ac31e959500ea3dd488485a722c907161fd8006822b1cbc33c4007822a17fc34485e701de0f7caaf842b038a088423480070a7e38641bf4221856a17fc08a861301de0f7c0e2816100ce4f5415d844115822e2c1af809505ce09d47a29021165e0884a8242bb822a184c15a80ef0da609ea15ac5ff022a03bc1ef816100ce110456080951e76401c45d901881df179c0e2868925aa0864bb180ef057606c47b28365274215c2077c1c504324b542ff814d07460b0407783b9056a3b2431684df01c20c0a15ac2c7056a01d208ac689088a0cac19785e72cd207142ff955f022a10ac1f180070cee17b421182e90745001e16080cd1b66565403a916f1eea001c8844445838a045422287390a86179c3018493081a188c24a89dd066b0cd41f144458bce180c2498444892b1a2449186030bfe27742f381c50d12103431184950e72150c2b9975b0cee0b022b9c5ff176512562f38603088b10343448f651c32172a1d1c069074617220e2c1c50889124e344892288933a340ba41c5a6960712177c6891eca5d8c0f182ef12e20e1c33a41c5889205849d0943902921af40e2860d01c61b1c1b3894512e11126344843d0bce191c3b8844500e2203c0f585ca888b1a2449195ed02c110f63448a8e885319646628c290e56202a0f4c44903d1109e03384d0884b4c4437e441f8ad6162a1bfc6890c8e59c451d4103820603321bbc61b07ca3b8a01ac035228d0436675810c86e700f4066436da322488ca808fae85ef19a42b241a3834607d4b2f858a8383070417b844b1f990bd61bd837706d607641b94277aac2109432742698a9635f42e69561084e193a0e0c2f7088a4d5a0dac279036a09e4134887505ea0db416f81c1077e14dc03482090a6e0ddc313851d04ed070613881c10a420dda134c2f506da0b7c19687e104d209c41bf81f904f20324039426984f206d617a836d05be0324141829904ea102c32c937d0a3214dc2968377077e09dc6fe8cfb07d210a431d835704d22f9c0da841e88530b7c24a844286db0b7c35c836d05f60bf4221827109260b7c14182990e5e0d5c214886304f209d42058659087a1b8c12782df0ae64bbc1df4573aee2127446a857c89270bec221835708520d74039816b05060a64196826504ea102a132c7d30f6208b4b6e8264808f07ec15f40438ae6011c02143b38cde04fc24983b2800b00142e841e1800a07820dec0050379036e00280da8387001433641b7800a06da030c0050385006e00d80608d37006c3814691800a1b7a1cac01b0729124600284908cdf0014337468f803625222fac01b0be9104e002841286c3006c1b0468b800a2322084c01b021109060028240856700141594687800a25a20edc01b03b51a0e00286dc8ce3001474b433980360ce2018c01b0061108600284208ccb0014b1e44638036118a20bc005082d087600d821c8b9700142e541a78036069a1d0c005074116ce00285b28cc300143f9436980360da2212c01b084917be00d85ee827f001409f41ed800a07b232ec01b0dd5195e00d8de48ca70014338418d800a06321f0c01b07c1098e00282628c7f006c7164635800a3a72314c01b15b118660028d80829f006c0a7441f800a107a307c01b12990bce00d82f28bf7006c6ff45f3800a370a2f6c0051bf117960028e98880b00142024105800a04120c0c01b0301178600297148bb7001463740d1803603422ebc0050c1d174e00289b08b5b001477c45a9800a245a2cdc0051259161e002891a813b001404e41b5800a06d22bec005120915ee00d8ef28ae3006c4af456b8036278a2b3c005275d15960028eb28abb001472e4559800a347229fc0051c6d14d60028a6c845f0014117452780363882280c01b0cb913fe002949e89e3006c36544eb800a243a23ec00508f9007600d801c880f006c20344e1800a37da264c01b0d7d1306002978e892b0014b5f448d800a560a243c0052b5911e600294e088cf0014a6b445d80362552057c005015d036600280d888b7001450f4457800a22d2229c005116111460028a308887001451c4441800a28ca219c005149910b60028a4a885300145274419800a291a206c01b0bad102e0028a268813001451143e9800a2a021f3c00514fd0f6e0028a9e878b001452f43c3800a29421dfc00514c90ece0028a5c872f00145484393800a2a4a1c8c00514e90dee0028a1486ef00145464375800a2a2a1b9c00515090dae0028a52868300147674317800a2a72184c00514e10c160028a62860700145434301800a289217ac00514890b7e0028aa685b7001450d42bf800a286215ec00515450a660028aa4852f001452a4289800a295a13cc005154109de0028a9484e3001452c4269800a29ca127c005153509260028a988037001400d421783f21c1210ac2d106e9084e168913883e303c496a41d786d6075a0f7c5650ad5078601780dd0636127467741d58c72044609280ba81ab3db40ea8fb31f7204447e0844301aa3e92088c1d51f663ee43448fa50222035421694bd1f6d03560ea8fb3058e0e9caca84e309ce136427688ef1f7a3efc7dd805d01a90446260811083ab) (ReplayFast.packedGroup 6 0x49460c427d824a2ca213bc125164d09460928cf6848b0494644421b824a357a0f7c1251ac507860928c4c837b04945be417f824a359a053c1250bb6049405341799da60b7a0a9c631081904ae2738fec8253253c1b141098a560c1cb2b96f5107a1f840de40f98f0e3c0c49f836281e3118420f40d982a60bda068c563048a07bc0bc821a8103020406c40c78276402a058c0b108cd02e638c860f05e102c6217822e80a30b440be40219f5200267b580211e7600247d380f9184100860048fa701f20d4c35a400980123ec402882b5055a3dacaaf842b074e00247d880130042557c2bf8493073a13b474593c502f9014600481091f6100867b580091f62557c2158021055a20547d74021801203c47d84009804218cc0048f6b04a2035434c82b880430e743198c911ed611547d38593074e3e9c27684e709c605f47d787b900d100263198c9080071684010948504120324ba8800302c632cc003937d0c0e051c1d7870900120d1413e974f09163812001d75100420ebc05880032abe145c41a40038042000cba881e1106a59242eb40038b46008400180b1075e5d44a4285b50022014413480b90a9e557c063964d06ee04a4b1140b98192163a028c0b10b6a0084ba8955f26c620d2010c0b902fe168c05881570a7204b409a83af290a0824315955f024a09dc83a802102ca0a4c15b80910576034433580511db604aa15dc0752e750ade497931103ea01d42744293a72a0eb45d2817505ae1aec3a6402182fe02e429c955f075e02c409681350c5609dc83a831b290a04941d693bf0192170c9ca867d06620084212807482ff02e429c8157025a04d416a862b290a082409283ad29ee05d449781f505260b5c763879d02fe143c0ed4293940a006e287801a8173181c1048135064e5d44064829319660ebca42937d0e12163c00480b92abe10fa05cc0b92ad20ff4ba883e3097102e62978711056e0214303816101720c6c20d854b2f8e0f8415742b784120adcad88162856f13cc0a393dc832302543c0819d09ba13540c842b198ca5d44631423984725d445d1423984722e9a14fc0d726220f24260862f0c1a103414f82f28527005400f8209064d0a1e0928be0850704942f6411982320a3a140c2830501025e1bc809683df07bc17242298a624d9a0c5c1fb0315042632d80128033006408440b180ce02c2077c2ad01dd08869be801284175e7c3a941b986d216420dbc01326e106ae44c82188337004c4a8416f824a172a0a7c33d02dd050e765862c827f0a4c20c411989da133a044c17307a902162ff8012804316d426c925e80271a240098323002614c4010403d870e1002009c021029600f4010955f0d1204fc00983cf02c2195c08c808508d25ef40444085807a04fc0b0802100260f3c32b868912460f3404281430b52081c37e860d0051050eaaf86891ba604fc0108013079e046401e81610cae557c22f808882331a243068f64802704fc34480210a22248c042803d2abe18347b286470c460ff40a18119075605842fa93c509b6004a09fc02112620cbc01086890d821b6c2f389db1eca191c143875b0b9d021601e81b9007a1a2404286fd06ba557c09f846b2d2504fe344803d010a0ac437e4085807a008404281550d12248c763408580421a240aa8085124600f40d581b1027e09ac114413faabe0214232845f036211ac01086bd0676053a042d55f010a1a247b285eb117102161908efd007b008401e8689056a0f1c15b402181e21a2449182bb03360884344853b08620d5c1ae80850e360082042c207027e21ac67687e88043088415d819b0d1214ec218835d00420e740db81e680430084aaf8689194a02120cdc2bb0d12179c1108f65194a557c0cd8469075617d20cdc2bb0d12088425f8ca52abe0ff40cd82ef0402082c19342ef8042557c04285b702c10aee01084c30d120aec3e5853c85770aec505816085770aec17482ad0042557c21582230b160bc414c42bb84420084344979b0502162c39042218d12088437e4299868e043a110c6890bce3d941908efc841702b42ea404788fa011a0e2c7311ac10606619842c804300842f386892ec6101c4918ca52c2d043e2fe917a808f011c21040218d12248c08780212782131c09fc2d901e1043e09f868912464efc08780f0827f557c3448923277e117c09f818127420d842b04181827e557c3448923277e5d8c22f8437274218342b5413faabe03c409a868912464efc22f81570e9e14f42f783f90c4218a2087c0212abe117c3fb86891246160c16c82dd05560d8c1c2930a8043557c22f86892ec6006401085e70301042e6b28d610aaa0f6a078c007056a1a2401e83f9056d02ee5dc8be9088617045d3403d8d1200f40e240a7814e0a6424c8d20814f128c24b83e8807b001c29d8689014e00f400385370ba5029e344803d000e14dc29f4075827e12441d980ba807b179c344810f00ea248c01e8387070a580c32386232abe59c405386c92bda03c417781f504ea1a0a053c689021e01d4491803d070e0e14b3880a70a8e0a9c177815a814f043c03a803d070a009c0108221021500f6087955f06ce00f42348465041500f603a810f0d12557c323862306ce03c448597552c8a0cb406680a70b0a28ac01e8bce814f11bc0458d71014e1982078c0f1035a2832087c5e70d12)) (q (ReplayFast.packedGroup 6 0xec45b08bde8077019c38d804902ce02bc03e817b00ee13ac0ec820709f621a4169822109a24df421585650b5a0ab40768113007a1c4413a81010c2a05941ef810f0c1e158c1fe83b702a600ec0fd84e3183e44147b78139225107eeaca82411e1500ee03482ad04723a3c0fd827b22be3de488c82650076177213dd59504823f22132c2e70d4a0a4a120d595273e198a0fdc63903f508e67f5917d252616c48d641fb865a2c945bc8c49182e35340b582651055054e1cc80dd1a76222461b410f8ca2162c17884c5068e0db431f8153021e1b4c120411380ce1c6c02480af00fa01dc2758207044213449be85650a1606e408941d98442228430589dd11d618c4264417b8092019c057807d00ee1c6c110937d02ce13ac2b2820709f60e242ab870d037217ec14e41718ec60a02078c447050103b6076873900f20d5c00583590b2a5e44103805901e21c6c14081bb035616b40b882a7277e26cc453876282e3002c4e8869d088d03c619c865d02ce02bc2598dfa81db01e41ab80ed06b216b499740ed80f20d5c00583590b5a33b4076838d075a05c2076c16110d6081c0ad807906b206ec676835700161344009861d0356086418a81bf148609d41c384a50b7e1034b6a80f105e203b20bbd4b5002503b6291817a80f301e40bb802b0e1a0ca40768108822704042364079821216dc2e2807906521c340894109859e0b7400540bb89421cac2bb835505da2184440940c81671cac31d847e8017002c084975104f610f4222400b82120324084800b04724df4ba8827b0a6e02ccb468ac4816702cc084975103b202ecb2482ee83b318dc08440bb81660424ba89649050e07dc084800b04725d4413d82751666025470a876d291502ce084800b04725d4413d828701ba2f5455f872f03ee09d41cc8639012a523a005c10908761b4422080bb0da202cc1438109080e2f6c21b800b1ce22f2a05dc445017602cc143837902120a0c0fd88910fbe1e0421786a5157e0e6c40f85370636001c9fd89270e22158c2bf935f179a022c0ec896f07fe045c1e786f908e110be14381fb11221f6c4378731194e2f520fdc6d1016604240fd8431086d07ee0598379021223c400040bb81920422059c109087610bc14180b3094e0a1a059c0b3085e04240538bcb1bfa52145ed40b386f204240648ab9021211342178283050e029c0648ac504121b440fd837908ea3934599865101ae2f5429080bb016621a4139855b27a911362178407880e0a1a225c6d12c9910be2178440888b10fc177444185de09ec21fc6a501b90a1e143842faea20422143c42f04f504265f28109088208e414384078506129a084c40702122f941438283088219640608887282a2f8c42b8b9715821e9caa78177271e1c34a564109850e2f9431c872b0506110421f8b9706b22b0408481f7291e101a21fc28717ca0a0c21f4443a6be218221fd415080f09d459741d783ee075a141c43d0506101c309827a887b101c21dd75104f5101e203842f88861b44b248450884b0de40ba4407880e1b445e7964917c9101e25186d12c9a101c2178425005e07ec39786d108622f6c35b851d0b2e10de1bc88f1016510c63689648885f4bbc11c442589361b442128bcb0d4a2f0a212c00b09465932203d75109422f04b24831a879b281c08143bfa09a405c84290671e920b1c3264371a88e1394267436b92a610ec066844b11590a1606e8c6909360daa0a2c39d028a0a1422697c7228508be13b80950579054e06e822f0aba00bc18d40a38026196c0099751087901ee0ba807b014a028c1b183670ae20c5414d84b102a50c9e009853708790bfe203833a83ab075405341099c8a110205dc0bb04f502f60b08135064d029e6629751024e317c0538ccb05fe02f45dc40a7824e317c66280c915f60efc08888910fb6209c1b880a7079a5d4464c8ccb005e2f9c65f8569290a32e428e84ad0d6e13d41db810886e333141b8975119950dc60938c5f077e044444887df0f021f6c4138733198a032457d81f7196252144718cb9012a0dc435b820a824f33140648afb077e044413a939516b20cb421287e3185a049c4248cbf014e0f345f38c98884b5934ba88cc48847097c0ba427184f2128c0f74245848a303c13843c9876615d41e4412589460f6a085c125021502ee09280ba830304940c041c5824a071214fc125053d00160928004842f049410b41c3824a070a02cc12500b1018609280608843049434840dd824a0372058c1250161028609280a0858704941614241824a0902159c1250565107e0928700883704943824205824a0812051c125014501d6092807483db04940f6418d824a063220cc1251aa110360928754880f049431a43ad824a0eb2202c1250c31100609285f287d304942f243e1824a1012082c12502090f3e09285e0879b04942eb43c9824a15621e3c1250c110ece0928534845f049411743af824a27c21d5c12509810dfe092967686ef0494b574369824a121a1b0c1250ced0d7e092937e824704940914345824a11e219dc12508cd0cc60928c4a865f049468f432b824a3462191c1251a950c860928b20862f049418b4307824a321a17bc12516f50af609282bc85e704945a542ef824a2fa2172c12518890b560928b74857704946ae42b9824a27e215bc12513e90ad60928d608527) (q (ReplayFast.packedGroup 6 0x118a02fc0e9018e006c0048c430212044c4ee81750092041c20b856d0f52017c60e83e281d303a4063c01b0012028c3a68da509760fcc063887c8157028c05540e98a9a0422063cc430db205d4089826d0902069a055c13b014a09548b1403784d6017c2e2402981463b6a00dc0c7003600a406f81088053006c111802902ea0d9c49783d5183a231c0e1401b818e03a411180ab005205d400480a30c56006c01b812106ce0d8c497812505a60c447468273019a077c76d8e6909da13442b2842b2b4e0472092c36702ea028c16c871b02b204d469c81a3025204c2090c0a302121c6c0ac874d04d61c940fa823f03065d1c089c2d725aa002a00dd4850412056c2d4801b01aa01141f78112803705d41b3892f026a07d4094801a8227028c6d2410b82162c8a063c16101d2058c1048009006e19cc1f1802902ea058407481630412002401b86730446028c4d2961104a600442e280c70e6903a608981610296051c0148175001254cc07486730e11047620186fe8227052c0a3802902ea044ca9980e88227055c0a58147044600a400480a302260d4c20a4113814654cc08488c723b102ae01482230155017e0d2876f00be132a07ac32f0c72348a074d4d50689031e34c84ff1d1a2ce2057c0a31bae301a056c1550a1e54cc00f8e3902a1025e3f480a0808b028c01a904f04a6494a014c275005100de09282b4805300a41ed8037001200a415a812516ee196406085f0806f002401482b500ce00ac5bb81251aca5054623402b81da1c7a014c009272a0cb4064802900560af417b822f04ee07dc01b849f068a53dc1288be70ac6037415d816d032a1dec41996c9290a106201bc2bd03ee03049ca832d29161d943b3814f0efa0cc43f1800b01ba15d408e402f8fc6002a015c009019200a4015849d094653dc6b9830905b60e4c2bf802f104a0922015c009019200a4107873f006e002c3f185af008a505456e802b08650116180802b156100de00480c900524e541568365006e03a4b2480ac806f00dc01586ad163100de3568374805718e439580bb03ee025473c948f16e615fc5ae402982fe05e416f84a3015e003607680108013044400680a700125d4439f8029005630ac13a8b57133a2222014c00d2ea20c1405381d502222be413180bb03ee39e41858c97197a2f9c6514009801a029c0ea8111006e0cb4014830518ba062c20d8819094e1f646518097001203843d083cb089100a62cc81c700520324050860b065a05d40ea80a309ee0d8c3c38e8d05360634355801d08c618c417192d106e100a616990df022e0ab405381d50222028c0b9802900423e0c7be8fcd1f46565468682e10a8a04ac0d88ac8805305cc30586030e6e071c0ba80a703aa0444051853913ba08442418029259a13fc62a83c5077e0384253403783aa028c084803722aa486406a8ea7233100de0ba80a711c60d2c563976518ba1b3409b812f1cb60072006ccc3008a03d40ba825f03aa061c0518067018e0284084800b06b600dc0068021232605f402a8215118649043c681332a990036022818703aa019c05180c7001604241ad8037014200347b182150f363fa2006c5e301464e7c00690a4806f028405180c71efa443484e8055006e13743cd9178821f0b1c0e840f5af36075400580a300ce031a04ec0a110d61b9a022ccc3008a027413a8c4303aa03d2086c2eb17e103d62b180a716aa04341ab80f500150436214811081eb1ab4140409d9986182c0228563014603d408481d511c604341e0921922aa112492982c70b8a565404e905881eb330c022836701ea182c1e08563021a112434c81b70b2104361b083a081eb05d40508363118e0a6c3558efc818f1c9c0289144808b330c05181d5008a310c471826724d901160ea8111065a011413a8b550cb2031c0868267014645fc7f691af248a04c402a85e3007655e41da40c7814e075408884af11e632ea022c32d0222029c39581d50146011c1b18367055a0114257864522fe3fb48d780550bc64ca44e48cba808b028c34080450b0246ac91d8ea722e502e6116825b029e1e7a057cb7f1656313c42482de815b03742fc8374814b031c82740a185b208640054045820a103c1b0403d807a06cc0058353007603b410c93350ec6011405080a502ee1c9a052c03b001600f40d9835301da086499a8763008a028406e89d71d350286aaf80a10e4d01161a9803d036600ec076800b04324cd43b181a104020114270955f0ca60c6c98e85cd0869011601e8387001600ec10c80ed040200f40d98353266a1d8c0be80af015a029422e866905420aa407a842b042601140c380b90bb204841d440b9814a02b44c7871d0e2e0804076800b0076086428682a10552149c13a8665286210440098630815f037400582a507761b9c249838705a21204888914504de18e461e40778cb251d44209354807b042401dc0670e864b4c02482ad00ce13442b2871b09d6059c057842b26fa01dc03e817b040e21a427d81d9007616ec2df93c10d9e040430682e9021e06e401e80b9053100ee033871b0092059c057807d00ee13ac0ec820709f60ab401d870d0e32120c080810f84ea1c6403b820709f601f411084d126fa10ac2b280ed02ca043c38481fa821f02dc1cc810f186e08b488f410f81ba0e6432c8e491a760ccc1a086392612) (ReplayFast.packedGroup 6 0xe043ef87810fb6209c0194037803e011c0148175000a146415c8317035e0adc29d8531083e071415a83230fb61f7c35b88270f02009c19580c3006750d4a0583c9027a05d400283df12ba065c0e4816902360a3427c402981ba009c1818c75156a33fa013c1750d1a001200fc175000a14dc2d98175000a007c04a85370a76159c2988519072e011c04a809b011e009635b8175000a0f7c18b829708ae114ca0787db0fae209c3e4813d004e008434394390e3a1a2c9ea828b0292009477e83130859009e3a3803300a613e200fc175000a0f7c28c801f011a02640498383004e011c2d988d915ce0c8446e940f0a7614c43ed87df0ace2c74413876b101a1adc09e802907662c2c075828d2acd00a6a0b829f163e0314567402782ea14dc002401f8a6e0afa00dc56705fa1a1c04a8ace800b00a400d80090146001400ecbf10da6511a002c029003e007400486d10c56307413a801b000a028cb0883e3134a02bc056825300220004290819307de418a00fc01d00121b4431583ad003600140508311047e005c00f8027055605542af4029803a0024368862b00521a64aad8311014100a600e801b00121b440028e8d0052012ca3e810106ee105c00581ad2ece031a014ce8d00360014014827303ca077425583e280533a3400e801b000a09bc1f183bd01b2143a00ec01b0012028c00e887d0da61c5200ec009000a006c00e826b0212044c36883ad01b600dc4c395ed02020f8a00ec0a30c81006e00d801d0052153416e4029803a006c00486d107ae18ac73e8275003a006c01483d70142002436884d1085615941568353000a3a349dd80411dfa1c74a1c805f290a131c1e6800080bf0d840668103074e1bfa020c0a30042307c1f286b28053006c0d4801d06b60f5c00486d1075a14a44358096803b006c1a9854d00121b4431583ad04ea002c00280a10212580c0208e8d018e0d9c10184ab0b7205f416895f28037028c00d800b00522fc400e82c9099d00a600d800b00121b4431583ad000a09ac01480410432050c06f808307de0b02020c26d06220b1411f402980160cdc96a805f0211006e051801b0e9a09ac020811305ba028c3a680090da218ac014829502aa27f40ac86928083028c00d874d04d6044c16e804100bf0c74327404184ea006c16e80df01461d3400293b520ea11c42c6402982260b743ce864e80370024368801b00520ddc77e4029803a09d40518bf100121b4431580051dee04640568000803b001406f802880370024368862b04d6281432780090da218ac136826b075a00140508199031208fc00b8027055602b42479783001f028c23886ff00ea00441299622800b09d4002800f0696029a007c005003a006c08880a711c6003c62b8c592ece31445c980b318a5003e47183d118b100160ea80090da201ac00280a324750016007801d0316075400d81110012001462c84a126220ac420797670b0e1e52007c0a703aa044400486d100d6007444887dd10ba19ec0ea811100121b44035801d11221f643d0815d0fba217412f80a3022a195435086a300821e343cb861f001e089c8c9404180121a8c353801d02221284368806b11221f643d087df0ed61e040ea88190316006c397804100be08ac7468c8d06c25d9c0f6405f84b622fc12c4041812a36c410f88c300724fb200ec0e70011006e00486d100d6146400e8041022200240ea80a70696006a020c0a3000a010200ec0090da201ac051801d0083075491d401d81ae3a3408894d5075600741e18c5909420ac40538be718ae39e457082030c3a152200ec51900121b4403580a3003a0cb408480370e290076004811103aa006e397837d0fb621bc38389f280130024ba8801a8013007402f801b0b320ab400e801b02ea097c02f80a300820024136806f014205cc03f8165023901bebc882d3063e167c0b04009803a0024224807106d25e140664041803a022400d979102ea0024051839d02ca010416c81610db21b5c29986bb0a1e131c224806f06d20f9473481df01f64a7a020c0a3073a059400e82ad003605d412f805f05a601fc0338071008209b40928069032603c410f87910f8a04ac5ca91ad04a64082095c0a32422094c81e40f1a2160b9c02a80f0824b118c1b14089855a007400d817504be017c00480a30a3227740af82730c06067c0b080891d0e1edc0b2811d07e20fb41f5411d87b2028c28d80e9023a087c3c887c5172a407412991a2823b3dbc882805505c203c61a1822481d3028c901903904a644a2041cec90d2a3b32037c01d0012028c224836900dd01fe27f83d713ba1842038c01d02ea00240518e8d06d25cea02bc2790c720c5a00ec07100ae007401d8029001101c600e805f00361ce403886d706a201fc041407180361ce42a189dd00ae002413a8ceb066901661ab800a80af017c1c280590035007602f83850036016400d979100be028400d801d2f360d5c1c287390012028c377842100ae07ac30e87e90cbe11ec13a8ef706fe1344244846102e1015e02f838502b5007602f801b0016086400e81e300e25a6a00ec01b00be0e1439c800b0432015c0049751018e3a3400e869d01e1031e1b4890a803b017c1c2801b0e72002c10c80570012028c301801d14861a5c0fa880f01da581477b401d803a07ac03881bf054e0a9421086650cce)))) (q (q (ReplayFast.packedGroup 6 0x6c51b4071840e4f540a494390e1e01c41c44041841e032402093950b124f52038c36505a6056a020c06b26fa14640148009009601c420581bd16762acc5ac852d012a1ae40b5833d09462dbc1cc80410fa22184439867b0cfe579c426830f05c2091c884404183ee1e049af8041033901c601480090d4a0e62035cb4900d60324554406b88b60bcc5a68071167a207c5a0834d169201ac5a3857f17ce249c5a19773167d01c60388b3f25de2d22038c07116922d34179845b094612f404a84431c8d01c600d8b4c80d701c41cc406186ba002a02fc027033d013602d934a80971cbc39481bc807f016c084401b8aea0e6200cc05f07f602141ce81610032079c025800b0202369200cc05f07ee0fec3248161009a3864309803f00d6006c0ed865711ae006400580b10745006e02f83fb0c2600fc035833b07ee0f1c324816100fe021413f8101003a021c239856300c201a443e82d327aa006c13a83570195006e1d9833b02ea101434d818100360f72030c05f07f6021401f806b0c260cec1fb807f02c209fc080801d0bd201840588237045205d2035c05f07f6058402683f70bd2039422480f70d1d00fe02f83fb033e017c1fd803f2ad2058201fc05f07ee0fec9be817529aa184c042807300d6105401f8da480e7020404182db00e61a941bd40838106126c5868b090d4a2c3a041c0dd04fa1a9413b4081a6fa020412282850106022424d86a518d9022612286a5060d020e352828881030d24040808901060f9c35283908113085c3ef87810c0e158c2bf824f011225ba041c349042e1f7442e8205010618e4a784083887e0af2040c349042e1f7c3c080950102126c06e80830aea065c044c1170719020e10286070ac615fc4ae816d0435020610280810c0e158c2bf84cd12b902061a482170fba21740fc820504c203d4200832f0cf215d43ab407f80be0fec0cf4071a8661f7c3ea8781069a15d43b0406f8da218acb20405f983a058460e85e90212028402f857900e201bc03f800b1dfa1d240ba407f983a042402f85e90af202841a9807e80e33074084805f0bd215e4050835300e2002c03fc06f006d01c602f83d5183a04242f48579014201bc77e817505661cfc3f194f70dca15fc312406f862202fa035c39d0202002c025c04b1ce90196b4c848508e1016e02d806725d209fc00f854d0016028c00280090da254cc0aa862b075a08f4af6810c80b7016c026806704fe007c2a68065014600140048ef70da216aa032c01f0896002202dc01f00b6017e368800880b7007c03381590a0a0be42a6800b0c564f84193810c80a7013434284590bf5011e002817480630f7c103838904ea4e5405a871100a6016c033803b02ae04b409a853d00be307427e8013040e0f7c0188361008e1644032847109f6047c0404047808e0b0c0688b8906350196009858b0b221544238403187a600c202fd39507be02d402d853d02ae081c1c4870f04ea52940aa862b0226024442d405b87be4e543a44053840e0f7c9ca96ef00160f7c9ca805306c239d2029c3df016a002c10383890e1e4e54029853d294a154c96a405387be02d401d806700164e5429e84fd00a604142c880d12aa63a7c0f440538076019c005939503e206da025c1e71215011e0098476804b419c06680e11aed007e014801f00ce07f498585370a7605d402394d107be028404e83fb061a0ab417f8373000207ca00fc02902ea011ca68853715a60d8c00f80250766042438d8010808f00a40ba83f929aa181430685310a6e14ec05180a9008e012c0298121021208d438d874c80a714dc014817507f2535429d80a9008e034c051832d06ce009434d892f076605bcb9d85ef03761452025c17503c6055c08480a1118e0d9c14d84b101f1011e03386bd021202841ad805b001600dc2bd83e8806f028c26782c917e100a629b8613008e00a413a8531006e0cf40b58b791a9e09e40f78d650d6e02540fb80c120ae053c3d5877b104e06541058d3a806f00dc0148c48806f00a46b28d3b006e0d5c354800a806f14c4014827904ea2de406081ef0cb235941d7804703ee03fc67a80951a76353c0768027014600dc4e2847305e2356c67584ad064a420201bc58b006e03ca023c029004e2c92014c0290a6e184c0138b150d4a2c8a019c65906de1cac37081d320ad00a629b803303ee011c01440338c2600cc21f82b4806f33ac0e64033806600dc023c6a5060500de0198095061618e405d809506aa09d429880a307be00dc12e825b04560fec0b286a703f500de31c80bb1cf202541aa879f0f4e1a941cc8d2f19fe0c6c06080b9271e103c61b822b1bb21fda019c6390e56184c1aa8275004e2ddc24683db0ace23ec05c948f19e6311c19d80ed07f606da014c1f70a760f6a013c275004e00a4051874d0402019c032402986ba0d6401483870402143404f800a80530d74005802701462fc41648067099d009e01d850300790096023801f02ea001428c8029006e009c14b853b0a621ccc1c083db072e1f6c3ef86b7104e1e04105829707021f7c3c083db10fe065c0b4811b0049009e01b801f008e00cc0138c6b06163212020c4d7031d00ce01b801f008e00a40ba80050a322ad439983810fb61f7c4138781004e14ec2988d1b1a121adc01981cb039e257465a818e80671adc4da89b9008e) (q (ReplayFast.packedGroup 6 0x3c01c8007055a0054089816507ae087c1fa878d0f66009483a82310a2e258c02583ef241e0a4402040258072001c1568019007a003c0028165043e1e343d98797002a044c1eb83f50856011400889ef2c3a10e422783e505224a74277826925550016007803d0072001c1568015000a0064089816500ce0f5c34c821f0aca00ec3c687930f2211243cb87ed0f8a009402483bd07be573a002c00f0072001c1568015003200140b2821f0f261e443f687c50092573c00789a48093489490191a325260b8439d4025800e0ab400a92ad2b2a0112002c019001e001c1568165000a565491291a300aa0092002c01900920054003811307f2187402180051db60acc1ab859c8097480c8d18291251d012600c800f0072001c156801502ca087c3c687930f2e1fb402295cf071e588a022d225240649dc2a091a28023408c833903f209a169c835400f802210ac00780190072001c15696ff0f261fb401e8015022619c400b803d002210ac00a81130ce200640078039000e0ab4b7f87910f8a0112008c007055a0044aca800f003200e4b7f87910f8a00f400a811304a6091c028869900bd011612980508023003c00c803d00220f7c002801502260f7c0038175056600ec1c3835700960b2c5e9401180320f8c007c045001e00f400a811307ae0042022c00f085600f400a811307ae00641ef80450bee187483a8517095206c400282b303ea15442c7404587be00141ef803d002a044c1eb8019000e05d41c38357008a3bda007c03d0032003c02482750085012600382ad2b2a005408983d700725bfc3c6879702ea0acc1ab8253009201bc1fc86f080df407482d90430a8240e2007c3df000a0f7c01e801502260f5c00c8007001e05d2022c9a12d0a08ec2de86168023094c00c8039000e0ab4b7f87930fda1e343d98745007a005400882310a2e4e142ef80fd0089017e00a918723aa46d402691b880a3005480e90432072418c026c6d31729012e025804d019a0fc4730404d849a3662025c01107de0fcc8314049848e40a2022d01d208640e482d829100ba418201ec0150141005eae08642800f002c028805b000e00f401d8016807b002c00a92d500160e7c0284017802a0ee4129810e802b006400b800b01460054026810900920be200bc015055a005c00283df003e00f4051819f00bd00f6051804503fe21f200bc03d00ce005a01ec017020e0054025806f0016016c15382a3000e00f42e385cd0b7e05d41ca84b700f20d3c1ef8d9d0e290116055804480df0ab400b801502ea05ec62193950026059401884bb273e227a025c017002a012c005805b000e05d401d804d858e1c52025c0150cfa01c40ba403d859a3b8200bc109002b00f4025801504ea005c300802b0759005e01e82d30099005601e82d305f2005c037814d0ade012c02d800b01de0054157800117e101be16983111dfe08fa00ac06f02aa00f416982f9002a016c224883a80df012c01e82d300b60eb47bd831102ea3864a44943880971b443098008807b058405180510016012c01e8165008603b413a835d2a7a134421581fa8087007c023403d8086012c03780ed00e601dc01e836480ef0ab41ae8723074d01ce3cd8f5507de0dca037c3df008d010e025805100160f7c0b28043043e1e4402380050012009c3e2837906ae1b442d6953d075a12d43858c1e8097058400f804b00a30b1c028405383824d5a025c1610146014c03795951a1a012c28b406f81460014004806f051d014e0058047000a003e76d8357070a0e1c67586f10596003a025d07519f20daa011c1050b69007606e84a305e900360c38095001a007c039801907fa00cc009801f00320efc306861307be05d402580a9003a0d9c1b18233055a08d42788023055e014a039c01f07be004c00c860d00be0584035c4d10076012427f84eb00fa01ea02fc16509a210ac08485c50a0e368c9b5824a80a7000444a401d8892004c00e833b2895012e43e884f0976006412180a4806709d4015402d84ea006a006c009001a029c3528caa801b003400484a3087e09c2006c009075e001400d80c1008e02540fb948b0eca053c00680c100ee0b92015c6130056007c0cf92ef064200ac00f816100764bbc0098317056a025400c801d077e33ac238835e80574bbc009801b0cb200cc076802b005a2c9413c8d65018207dc1d7801f01fe33d400c8e2b003900b601580ed00361964103801307be007c31c81612696134c08b804b06aa017c1ed810b091a159c2f886ed209a416484290231e92048c19d8357074a04e4121840f005a014c074405f8c72007c00980190a8a00741df8e2b0b35012e32c8013057e2c8c08a8509003900ce00d92ef006600a49a540338452004c02f8033085a007c31c8161033e00ec56d809500320efa019c05f00d6012c60a96a70065012e00f822d0066067c02586b9164501ae02f888b07b5017e13c8d4f182e3124060814120ae007c3d7819f03ae2c92025d38f15864e3200dc04b02ea4bbc004804b02ea006c3f1800b0d520e62025cb79084a2d4400d804b06aa017a025c04b084a2d4400d840905aa004c31c80ed20b2025402fcaaf0057019c015404b873210945a8801b06ae2de4356800a8083028c961401b80be010400d80090c262dda00dc04100d6012c5bc840905aa2abc0fb80950c72) (ReplayFast.packedGroup 5 0x12001c0130002108c0218019033e05940b08e19008e18343098003001605245c3806d009e05ba005c053001a279c02e40018002032410480430846018c0b093a1001600f402f80470bde0054025836300362742000c0130086058400c8165008e000c302860d002201240cf93a1084602a400a804b06c64f542b8804f0632000402885010d62019200ac043033e4e840028ad300d6013c02a85ee8023184c023400f8046004400a82430075000e1ef8021006a011400e800326d5001606a8005001e090c00b403f855a00fa015c25f0055016e156805a8007000c0a2400b817a002a00dc129003501b615680e280d708740054065800602da031c01b02be002a02fc0cf0035017615689e480ab29ac0054053855a0cfa028c26d0035013e11a801a809b097c11d404b85a6002a024c12d00150116001913880830ab41b2403d826a002a01dc00322c500e60018256806b000c8a2402580060972011c003221900760019100802f000c881401580063df2008c00322f9003e0019150800f000c8aa4005806a000e0518003002a001430681130142019c035400580060054050803b008d000e05180191b4e00140108007055a00540b2821f0f1a1e443cb87c50006003c7bf8f9900220fe40268fc8801f000c1ef8019000a001c15680532b29000e0078015002e00646d38007055a059410f87930fda1e343d980a1000a014c0018015014200646d380050042008c0828f811f3a00e414885131fba01747f0400f8856005c00a80a102260064002800708ee11c40d883ff004a15fc007803d26fa00e4036801d082500f600c84770afe11c42fb80650c3a14e42d2820d0c56018c0fa8839140a06142244025803211c423b80170bee019400a80a102260014010802503261b4c0044039800a001c15680cd009e3f7a012c1b10c3a05640fa85510b15005e00b80191b4e001c1568165043e1e343cb8005004a01d4072838a804b001401080151f023f3c2a08f9c802f00646d38007055a059410f878d0f2e004400a80a1022600142159595074e006423b84711dc606c42a5800f033500460028021002a3dfc7cc85411f85003e9e28e11038e0eb2002c0a3000a10ac01e84270072001c156801902ca087c3c987ed0022001400b80110032003c01c8007055a059410f87910f8a0054024401180320014215800f007a00e400382ad002a009400883f90226059408883d7043e1e3483a82310a2e5d3c3d989632e1a012c2508d0d09b20102008c025007a0064002800f0072001c1568015234e044c0b2932907ae087c008878d01c21e5c022974f04624a942d3920e804b00f400c80050856))) (q (ReplayFast.packedGroup 3 0x4df4000802d00064e54030832d005e5d4428c8029001214b40388005024e06d4060800703c209f41168095029e1e7c01c40078946385443088570ed61e9c9c79057083a2b7c62086b7032100160008003005a4e5401780290012018421f80012ea200a4315804d003200240519395065a196431c8115111621643d0802501163b6c09f4003800200b400c80030026003c02b8001001a00ac0024003800200b4013801f0012000c0008013062e09e402b82bf06aa222c00380590859000e000802d001a000400486d1000600c457a4005816a000e000806100b22bd459283e11daa0c82000c0010006032453b8eab007e) (q (ReplayFast.packedGroup 2 0x16c00740078012001c13c4009800a0004004800b26f90026003800d001600240088001024e147c59294db1a9d00460058007001a0024001806905f600045928c1700ce1492005c0010006016c013800b272a0104076800f835600da005c001004e0034592800780061a9c004400580660002001c0010006) (ReplayFast.packedGroup 0 0xa0004001937d000d000e0038001004e000c9ca804101da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36851 : (runProg 6 (evenMask 217) (s36851,get4 s36851 0) p36851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  intro h22 h48 h58 h76 h84 h86 h88 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R (R Z6901 u82 82) u83 83),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R (R Z4718 u48 48) u126 126),Z7592,(R u79 Z787 79)⟩,⟨Z1873,Z5615,Z1873,Z1873⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6135,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,Z7023,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4882 u126 126),Z7746,(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2002,(R Z5747 u48 48),Z2002,Z2002⟩,⟨(R (R Z2885 u24 24) u52 52),Z6336,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z4384,(R (R (R Z7176 u82 82) u83 83) u92 92),(R u1 Z426 1)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5161 u48 48),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2219,(R Z5820 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3235 63),Z6615,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4564 u106 106),(R Z7294 u83 83),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z5509,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2378,(R (R Z5964 u68 68) u82 82),Z2378,Z2378⟩,⟨Z3456,(R (R (R Z6772 u68 68) u83 83) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3706,(R Z6927 u83 83),(R u65 Z25 65)⟩,⟨Z934,(R Z4806 u106 106),(R Z7647 u92 92),Z934⟩,⟨Z1918,(R Z5656 u106 106),Z1918,Z1918⟩,⟨(R u113 Z2731 113),(R Z6184 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z275,Z4010,(R Z7058 u83 83),Z275⟩,⟨Z1277,(R (R Z4900 u48 48) u126 126),(R Z7777 u104 104),Z1277⟩,⟨Z2046,Z5765,Z2046,Z2046⟩,⟨(R u58 Z2966 58),(R (R Z6467 u92 92) u104 104),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R Z481 u12 12),Z4431,(R Z7198 u82 82),(R Z481 u12 12)⟩,⟨Z1492,(R Z5187 u48 48),Z1492,Z1492⟩,⟨Z2256,(R Z5836 u126 126),Z2256,Z2256⟩,⟨(R u127 Z3260 127),Z6659,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z705,Z4610,(R Z7357 u83 83),Z705⟩,⟨Z1733,(R Z5535 u106 106),Z1733,Z1733⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6002 u68 68) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3528,(R Z6814 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,(R Z6971 u92 92),(R u1 Z42 1)⟩,⟨Z1075,(R Z4834 u48 48),(R Z7676 u92 92),Z1075⟩,⟨Z1935,(R Z5697 u126 126),Z1935,Z1935⟩,⟨Z2774,(R Z6211 u82 82),Z2774,Z2774⟩⟩,⟨⟨(R u15 Z308 15),(R Z4048 u126 126),(R Z7112 u92 92),(R u15 Z308 15)⟩,⟨Z1299,(R Z5111 u48 48),(R Z7819 u104 104),Z1299⟩,⟨Z2128,(R Z5783 u48 48),Z2128,Z2128⟩,⟨(R u127 Z3050 127),Z6512,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4486 u106 106),(R (R Z7233 u82 82) u92 92),(R u15 Z531 15)⟩,⟨Z1510,Z5445,Z1510,Z1510⟩,⟨Z2300,(R (R Z5852 u106 106) u126 126),Z2300,Z2300⟩,⟨(R Z3316 u126 126),(R Z6722 u68 68),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u15 Z726 15),Z4644,(R Z7430 u92 92),(R u15 Z726 15)⟩,⟨Z1787,(R Z5558 u126 126),Z1787,Z1787⟩,⟨(R u113 Z2528 113),(R Z6038 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3581,(R Z6837 u68 68),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3831,Z6995,(R (R Z139 u68 68) u83 83)⟩,⟨Z1141,(R Z4864 u48 48),(R Z7713 u104 104),Z1141⟩,⟨Z1959,(R Z5718 u106 106),Z1959,Z1959⟩,⟨(R u127 Z2834 127),(R (R Z6266 u83 83) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z366,Z4178,Z7133,Z366⟩,⟨Z1343,Z5138,Z1343,Z1343⟩,⟨(R u58 Z2148 58),(R Z5800 u106 106),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u63 Z3128 63),Z6555,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z4528 u106 106),(R Z7253 u82 82),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5484 u48 48),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2347,(R Z5869 u48 48),Z2347,Z2347⟩,⟨Z3359,(R Z6744 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),(R Z4680 u48 48),(R Z7470 u104 104),(R u79 Z746 79)⟩,⟨Z1819,(R Z5581 u48 48),Z1819,Z1819⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6083,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3619,(R (R Z6865 u68 68) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R Z6906 u82 82),(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4726 u126 126),Z7603,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1894,(R Z5633 u106 106),Z1894,Z1894⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6143 u104 104),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩⟩,⟨⟨Z244,Z3882,(R Z7038 u82 82),Z244⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4886 u106 106),(R Z7752 u104 104),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5751 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6410,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4396 u106 106),(R (R (R Z7181 u82 82) u83 83) u104 104),(R u65 Z441 65)⟩,⟨Z1452,(R Z5165 u106 106),Z1452,Z1452⟩,⟨Z2230,(R Z5824 u48 48),Z2230,Z2230⟩,⟨(R u63 Z3244 63),(R Z6630 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z688,(R Z4574 u48 48),(R Z7305 u83 83),Z688⟩,⟨(R Z1655 u92 92),(R Z5514 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2396 u106 106),(R (R Z5982 u68 68) u92 92),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3464,(R Z6783 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z6936,(R u65 Z29 65)⟩,⟨(R Z941 u20 20),Z4813,(R Z7655 u92 92),(R Z941 u20 20)⟩,⟨Z1923,(R Z5668 u48 48),Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R Z6192 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z286,(R Z4022 u106 106),Z7071,Z286⟩,⟨Z1286,Z5090,Z7783,Z1286⟩,⟨(R Z2055 u48 48),(R Z5769 u106 106),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u58 Z2981 58),(R Z6476 u92 92),(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4454 u48 48),(R Z7217 u82 82),(R Z485 u12 12)⟩,⟨Z1497,(R Z5191 u126 126),Z1497,Z1497⟩,⟨Z2273,(R Z5840 u106 106),Z2273,Z2273⟩,⟨(R u63 Z3265 63),Z6668,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z711,(R Z4620 u126 126),(R (R Z7378 u83 83) u104 104),Z711⟩,⟨Z1737,Z5542,Z1737,Z1737⟩,⟨(R Z2501 u104 104),(R Z6007 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3538,(R (R (R Z6822 u68 68) u92 92) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z6977 u92 92),(R u65 Z66 65)⟩,⟨(R u22 Z1084 22),(R Z4842 u106 106),Z7689,(R u22 Z1084 22)⟩,⟨Z1939,(R (R Z5704 u48 48) u126 126),Z1939,Z1939⟩,⟨(R Z2802 u86 86),(R Z6219 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z4146,Z7118,(R u79 Z331 79)⟩,⟨(R u58 Z1304 58),Z5117,(R Z7828 u104 104),(R u58 Z1304 58)⟩,⟨(R Z2134 u106 106),(R Z5787 u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),Z6526,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4500 u48 48),(R Z7239 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u22 Z1514 22),(R Z5450 u48 48),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2319,(R Z5856 u126 126),Z2319,Z2319⟩,⟨Z3320,(R Z6729 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),(R Z4654 u106 106),(R Z7437 u104 104),(R u15 Z731 15)⟩,⟨Z1797,Z5564,Z1797,Z1797⟩,⟨(R u113 Z2532 113),(R Z6054 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3589,(R Z6843 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3848,(R Z7002 u104 104),(R Z164 u20 20)⟩,⟨(R Z1154 u24 24),(R Z4869 u106 106),Z7723,(R Z1154 u24 24)⟩,⟨Z1969,(R Z5725 u106 106),Z1969,Z1969⟩,⟨(R u127 Z2847 127),(R Z6280 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4188 u126 126),(R Z7145 u104 104),(R Z377 u24 24)⟩,⟨Z1356,Z5146,Z1356,Z1356⟩,⟨Z2154,Z5804,Z2154,Z2154⟩,⟨(R u127 Z3164 127),Z6564,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4538 u48 48),(R Z7263 u82 82),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5491 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2355,(R Z5875 u68 68),Z2355,Z2355⟩,⟨Z3395,(R (R Z6751 u68 68) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R Z4696 u48 48),Z7481,(R u79 Z750 79)⟩,⟨Z1825,(R Z5585 u126 126),Z1825,Z1825⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6095,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3635,(R Z6872 u68 68),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R Z6911 u82 82),(R u1 Z12 1)⟩,⟨Z811,Z4758,Z7625,Z811⟩,⟨Z1900,(R (R Z5637 u106 106) u126 126),Z1900,Z1900⟩,⟨(R u116 (R u84 Z2692 84) 116),Z6154,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩⟩,⟨⟨Z258,(R Z3946 u106 106),(R Z7043 u82 82),Z258⟩,⟨Z1259,(R Z4890 u48 48),Z7759,Z1259⟩,⟨Z2031,Z5755,Z2031,Z2031⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6422 u104 104),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u65 Z450 65),Z4414,(R (R Z7190 u82 82) u92 92),(R u65 Z450 65)⟩,⟨Z1478,(R Z5172 u106 106),Z1478,Z1478⟩,⟨Z2237,(R Z5828 u48 48),Z2237,Z2237⟩,⟨(R u127 Z3250 127),(R Z6639 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,Z4584,(R (R Z7339 u83 83) u92 92),Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5522,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2400 u106 106) u126 126),(R Z5991 u68 68),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3493,(R Z6788 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,Z6942,(R u65 Z34 65)⟩,⟨Z1038,(R Z4819 u106 106),(R Z7663 u92 92),Z1038⟩,⟨Z1927,(R Z5679 u126 126),Z1927,Z1927⟩,⟨Z2750,(R Z6200 u82 82),Z2750,Z2750⟩⟩,⟨⟨Z295,(R Z4033 u48 48),(R Z7095 u92 92),Z295⟩,⟨Z1290,Z5100,(R Z7797 u104 104),Z1290⟩,⟨Z2104,(R (R Z5773 u106 106) u126 126),Z2104,Z2104⟩,⟨(R u58 Z2989 58),Z6495,(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4468 u126 126),(R Z7222 u82 82),(R u76 Z496 76)⟩,⟨(R u22 Z1502 22),Z5429,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u76 Z2277 76),(R Z5844 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3271 63),Z6695,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z716,Z4628,(R Z7411 u92 92),Z716⟩,⟨Z1761,Z5546,Z1761,Z1761⟩,⟨(R Z2505 u104 104),(R Z6016 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3543,(R (R Z6827 u68 68) u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z6984,Z88⟩,⟨(R u22 Z1094 22),Z4849,Z7693,(R u22 Z1094 22)⟩,⟨Z1943,Z5708,Z1943,Z1943⟩,⟨Z2806,(R Z6228 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z4158,Z7123,(R u79 Z341 79)⟩,⟨(R u58 Z1308 58),Z5125,(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2140,(R Z5792 u48 48),Z2140,Z2140⟩,⟨Z3071,Z6539,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),(R Z4512 u126 126),(R Z7243 u82 82),(R u79 Z555 79)⟩,⟨(R u22 Z1518 22),(R Z5460 u48 48),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2330,Z5860,Z2330,Z2330⟩,⟨Z3325,(R (R Z6736 u68 68) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z737 15),(R Z4662 u106 106),Z7442,(R u15 Z737 15)⟩,⟨Z1808,(R Z5569 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2536 113),Z6064,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3595,(R Z6850 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3861,Z7011,(R u1 Z200 1)⟩,⟨Z1171,Z4874,Z7735,Z1171⟩,⟨(R Z1973 u104 104),(R Z5732 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2855,Z6298,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z393 88),(R Z4344 u106 106),(R Z7154 u104 104),(R u88 Z393 88)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5150 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2189,(R Z5811 u48 48),Z2189,Z2189⟩,⟨Z3191,Z6580,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z634 15),Z4546,(R (R Z7274 u82 82) u104 104),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5499 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2365,Z5939,Z2365,Z2365⟩,⟨Z3413,(R (R Z6755 u68 68) u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z754 79),(R Z4706 u126 126),(R (R Z7571 u92 92) u104 104),(R u79 Z754 79)⟩,⟨Z1833,Z5598,Z1833,Z1833⟩,⟨(R u49 Z2610 49),(R Z6106 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,Z6886,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R (R Z6920 u83 83) u92 92),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4764 u48 48),(R Z7641 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z5650,Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3998,(R Z7048 u82 82),(R u22 Z263 22)⟩,⟨Z1267,Z4896,Z7770,Z1267⟩,⟨Z2037,(R Z5760 u126 126),Z2037,Z2037⟩,⟨(R u113 Z2955 113),(R Z6454 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z466,Z4422,(R Z7194 u82 82),Z466⟩,⟨Z1482,(R Z5176 u106 106),Z1482,Z1482⟩,⟨Z2242,(R Z5832 u48 48),Z2242,Z2242⟩,⟨(R u127 Z3254 127),(R Z6648 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z697,(R Z4594 u106 106),(R Z7351 u83 83),Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5530,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5996 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3500,(R Z6808 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z6961,(R u1 Z38 1)⟩,⟨(R Z1070 u86 86),(R Z4825 u126 126),(R (R Z7669 u92 92) u104 104),(R Z1070 u86 86)⟩,⟨Z1931,(R Z5690 u106 106),Z1931,Z1931⟩,⟨(R u22 Z2768 22),(R (R Z6206 u82 82) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z299 u86 86),Z4038,(R Z7107 u92 92),(R Z299 u86 86)⟩,⟨(R u58 Z1295 58),Z5104,Z7803,(R u58 Z1295 58)⟩,⟨Z2109,(R Z5778 u126 126),Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6507 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4476,(R (R Z7228 u82 82) u92 92),(R Z510 u106 106)⟩,⟨Z1506,(R Z5439 u48 48),Z1506,Z1506⟩,⟨(R u76 Z2287 76),(R (R Z5848 u48 48) u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3297 127),(R Z6716 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z720,(R Z4635 u48 48),(R Z7424 u92 92),Z720⟩,⟨Z1770,(R Z5550 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6031,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3561,(R (R Z6832 u68 68) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,Z6990,(R u1 Z102 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4858 u126 126),Z7707,(R (R u22 Z1098 22) u24 24)⟩,⟨Z1955,(R Z5713 u48 48),Z1955,Z1955⟩,⟨(R u63 Z2815 63),(R Z6250 u83 83),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,(R Z4173 u48 48),Z7129,Z349⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z5131 u106 106),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨(R u58 Z2144 58),(R Z5796 u106 106),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u116 Z3114 116),Z6546,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u76 Z604 76),Z4520,(R Z7249 u82 82),(R u76 Z604 76)⟩,⟨Z1529,(R Z5472 u126 126),Z1529,Z1529⟩,⟨Z2342,(R Z5864 u48 48),Z2342,Z2342⟩,⟨Z3351,(R Z6740 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4670 u106 106) u126 126),(R Z7454 u104 104),(R u79 Z742 79)⟩,⟨Z1814,Z5575,Z1814,Z1814⟩,⟨Z2541,(R Z6076 u104 104),Z2541,Z2541⟩,⟨Z3615,(R Z6858 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3868,(R Z7017 u104 104),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4878,(R Z7741 u104 104),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1977,(R Z5736 u106 106),Z1977,Z1977⟩,⟨(R (R Z2881 u24 24) u52 52),Z6319,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z4364,Z7163,(R u1 Z414 1)⟩,⟨Z1395,Z5155,Z1395,Z1395⟩,⟨Z2214,(R Z5816 u126 126),Z2214,Z2214⟩,⟨Z3201,(R Z6603 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z4554,(R Z7281 u82 82),(R u79 Z648 79)⟩,⟨Z1606,(R (R Z5505 u48 48) u126 126),Z1606,Z1606⟩,⟨(R Z2369 u48 48),(R Z5958 u68 68),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3425,(R (R Z6759 u68 68) u82 82),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z761 15),(R Z4711 u48 48),(R Z7581 u104 104),(R u15 Z761 15)⟩,⟨(R u116 Z1852 116),Z5608,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2632 113),(R Z6124 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,(R Z6894 u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R Z6902 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R (R Z4720 u48 48) u126 126),Z7595,(R u79 Z788 79)⟩,⟨Z1885,(R Z5616 u126 126),Z1885,Z1885⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6138,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,Z7027,(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4883 u106 106),(R Z7748 u104 104),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2015,(R Z5748 u48 48),Z2015,Z2015⟩,⟨(R u116 Z2886 116),Z6344,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4386,(R (R Z7177 u82 82) u83 83),(R u65 Z434 65)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5162,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2223,(R Z5821 u106 106),Z2223,Z2223⟩,⟨(R u63 Z3238 63),Z6616,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4568,(R (R Z7295 u83 83) u92 92),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z5510,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2383,(R (R Z5966 u68 68) u83 83),Z2383,Z2383⟩,⟨Z3458,(R (R Z6777 u68 68) u83 83),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R Z6930 u83 83),(R u65 Z26 65)⟩,⟨Z937,(R Z4809 u48 48),(R Z7648 u92 92),Z937⟩,⟨Z1919,(R Z5659 u48 48),Z1919,Z1919⟩,⟨(R u113 Z2732 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z277,Z4012,(R Z7062 u83 83),Z277⟩,⟨Z1282,Z4901,(R Z7778 u104 104),Z1282⟩,⟨Z2049,Z5766,Z2049,Z2049⟩,⟨(R u58 Z2976 58),(R Z6470 u92 92),(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨(R Z482 u12 12),Z4432,(R Z7200 u82 82),(R Z482 u12 12)⟩,⟨Z1494,(R Z5188 u48 48),Z1494,Z1494⟩,⟨(R Z2263 u48 48),(R Z5837 u126 126),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3261 127),Z6660,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z707,Z4614,(R Z7360 u83 83),Z707⟩,⟨Z1734,(R Z5538 u48 48),Z1734,Z1734⟩,⟨Z2492,(R (R Z6003 u68 68) u104 104),Z2492,Z2492⟩,⟨Z3531,(R Z6816 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R Z6972 u92 92),(R u1 Z43 1)⟩,⟨(R u22 Z1081 22),Z4836,(R Z7680 u92 92),(R u22 Z1081 22)⟩,⟨Z1936,(R Z5698 u48 48),Z1936,Z1936⟩,⟨Z2782,(R Z6212 u82 82),Z2782,Z2782⟩⟩,⟨⟨(R u15 Z309 15),Z4134,(R Z7113 u92 92),(R u15 Z309 15)⟩,⟨(R u58 Z1301 58),Z5113,(R Z7821 u104 104),(R u58 Z1301 58)⟩,⟨(R Z2130 u106 106),(R Z5784 u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),Z6518,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4488 u106 106),(R (R Z7234 u82 82) u92 92),(R Z536 u12 12)⟩,⟨(R u22 Z1511 22),Z5446,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2304,(R Z5853 u48 48),Z2304,Z2304⟩,⟨Z3317,(R (R Z6724 u68 68) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R Z4646 u126 126),(R Z7432 u92 92),(R u15 Z727 15)⟩,⟨Z1788,(R Z5559 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2529 113),(R Z6040 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3582,(R Z6839 u68 68),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z154,Z3832,Z6996,Z154⟩,⟨Z1142,Z4866,(R Z7714 u104 104),Z1142⟩,⟨Z1960,(R Z5721 u48 48),Z1960,Z1960⟩,⟨(R u127 Z2837 127),(R Z6270 u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4182,Z7135,(R Z374 u24 24)⟩,⟨Z1344,Z5139,Z1344,Z1344⟩,⟨(R u58 Z2150 58),(R (R Z5801 u106 106) u126 126),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u63 Z3140 63),Z6556,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4532,(R Z7255 u82 82),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5488 u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2348,(R (R Z5870 u48 48) u126 126),Z2348,Z2348⟩,⟨Z3375,(R Z6746 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),Z4688,(R Z7472 u104 104),(R u79 Z747 79)⟩,⟨Z1820,(R Z5582 u48 48),Z1820,Z1820⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6087,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3620,(R (R Z6867 u68 68) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R Z6907 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R Z4728 u126 126),Z7607,(R u79 Z792 79)⟩,⟨Z1896,(R (R Z5634 u48 48) u106 106),Z1896,Z1896⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6146,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩⟩,⟨⟨Z247,Z3885,(R Z7040 u82 82),Z247⟩,⟨Z1235,(R Z4887 u106 106),Z7754,Z1235⟩,⟨(R Z2027 u104 104),(R Z5752 u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6411,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4402,(R (R Z7183 u82 82) u83 83),(R u65 Z446 65)⟩,⟨Z1468,(R Z5168 u48 48),Z1468,Z1468⟩,⟨Z2231,Z5825,Z2231,Z2231⟩,⟨(R u63 Z3247 63),(R Z6631 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,(R Z4576 u48 48),(R (R Z7332 u83 83) u92 92),Z689⟩,⟨Z1659,(R Z5517 u48 48),Z1659,Z1659⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z5984 u68 68) u92 92),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3465,(R Z6785 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,Z6937,(R u65 Z30 65)⟩,⟨Z1023,Z4815,(R Z7658 u92 92),Z1023⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨(R u113 Z2743 113),(R Z6194 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z288,(R Z4024 u106 106),(R Z7075 u104 104),Z288⟩,⟨Z1287,Z5093,Z7785,Z1287⟩,⟨Z2083,(R (R Z5770 u48 48) u106 106),Z2083,Z2083⟩,⟨(R u58 Z2982 58),(R Z6479 u92 92),(R u58 Z2982 58),(R u58 Z2982 58)⟩⟩,⟨⟨(R u76 Z486 76),Z4458,(R Z7218 u82 82),(R u76 Z486 76)⟩,⟨Z1499,(R Z5192 u126 126),Z1499,Z1499⟩,⟨Z2274,(R Z5841 u106 106),Z2274,Z2274⟩,⟨(R u63 Z3266 63),Z6675,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z713,(R Z4621 u106 106),(R (R Z7381 u83 83) u104 104),Z713⟩,⟨Z1751,Z5543,Z1751,Z1751⟩,⟨(R Z2502 u104 104),(R Z6008 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3539,(R (R Z6823 u68 68) u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R Z6978 u92 92),(R u65 Z68 65)⟩,⟨(R u22 Z1085 22),(R Z4845 u48 48),(R Z7690 u104 104),(R u22 Z1085 22)⟩,⟨Z1940,Z5705,Z1940,Z1940⟩,⟨(R (R Z2803 u86 86) u126 126),(R Z6220 u82 82),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z4148,Z7119,(R u79 Z334 79)⟩,⟨Z1305,Z5118,Z7833,Z1305⟩,⟨Z2135,(R Z5788 u126 126),Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6528,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4502,(R Z7240 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u22 Z1515 22),Z5451,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2326,(R Z5857 u48 48),Z2326,Z2326⟩,⟨Z3321,(R (R Z6731 u68 68) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z732 15),(R Z4656 u106 106),Z7438,(R u15 Z732 15)⟩,⟨Z1798,(R Z5565 u126 126),Z1798,Z1798⟩,⟨(R u113 Z2533 113),Z6058,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3591,(R Z6844 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3849,Z7007,(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1158 88),Z4870,Z7725,(R u88 Z1158 88)⟩,⟨Z1970,(R Z5728 u48 48),Z1970,Z1970⟩,⟨(R u127 Z2849 127),(R Z6286 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4328,Z7146,(R Z378 u24 24)⟩,⟨Z1361,(R Z5147 u126 126),Z1361,Z1361⟩,⟨(R u58 Z2155 58),Z5805,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u127 Z3165 127),(R Z6574 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4540 u48 48),(R Z7267 u82 82),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5492 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2356,Z5879,Z2356,Z2356⟩,⟨Z3397,(R (R (R Z6752 u68 68) u82 82) u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),Z4698,Z7484,(R u79 Z751 79)⟩,⟨Z1827,(R Z5586 u126 126),Z1827,Z1827⟩,⟨(R u113 Z2573 113),Z6096,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3637,(R Z6876 u68 68),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z6912 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4759,(R Z7633 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1901,(R Z5639 u48 48),Z1901,Z1901⟩,⟨(R u116 (R u84 Z2693 84) 116),Z6155,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩⟩,⟨⟨(R u22 Z259 22),(R Z3959 u48 48),(R Z7044 u82 82),(R u22 Z259 22)⟩,⟨Z1260,Z4892,Z7761,Z1260⟩,⟨Z2033,(R Z5757 u48 48),Z2033,Z2033⟩,⟨(R u49 Z2932 49),Z6428,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4416,(R Z7191 u82 82),(R u65 Z452 65)⟩,⟨Z1479,(R Z5173 u106 106),Z1479,Z1479⟩,⟨Z2238,Z5829,Z2238,Z2238⟩,⟨(R u127 Z3251 127),(R Z6640 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,(R Z4586 u126 126),(R (R Z7341 u83 83) u92 92),Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5523,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2401,(R Z5992 u68 68),Z2401,Z2401⟩,⟨Z3495,(R Z6789 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z6944,Z35⟩,⟨Z1063,(R Z4822 u48 48),(R Z7665 u92 92),Z1063⟩,⟨Z1928,(R Z5683 u48 48),Z1928,Z1928⟩,⟨Z2753,(R Z6202 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R Z296 u86 86),(R Z4034 u48 48),Z7097,(R Z296 u86 86)⟩,⟨Z1291,(R Z5101 u126 126),(R Z7798 u104 104),Z1291⟩,⟨Z2105,Z5774,Z2105,Z2105⟩,⟨(R u58 Z2990 58),Z6502,(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u76 Z497 76),Z4470,(R Z7223 u82 82),(R u76 Z497 76)⟩,⟨Z1503,(R Z5430 u126 126),Z1503,Z1503⟩,⟨(R u76 Z2278 76),(R Z5845 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3273 63),Z6696,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z717,Z4630,Z7412,Z717⟩,⟨(R Z1762 u106 106),(R Z5547 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2509 49),(R Z6022 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3553,(R Z6829 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R Z6985 u104 104),(R u1 Z90 1)⟩,⟨(R u22 Z1095 22),(R Z4852 u106 106),Z7695,(R u22 Z1095 22)⟩,⟨Z1944,Z5709,Z1944,Z1944⟩,⟨(R u63 Z2808 63),(R Z6234 u83 83),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4162 u106 106),Z7124,(R u79 Z343 79)⟩,⟨Z1320,Z5127,Z1320,Z1320⟩,⟨Z2141,Z5793,Z2141,Z2141⟩,⟨(R u58 Z3087 58),Z6540,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u79 Z556 79),Z4514,(R Z7244 u82 82),(R u79 Z556 79)⟩,⟨Z1519,(R Z5466 u106 106),Z1519,Z1519⟩,⟨Z2338,(R Z5861 u126 126),Z2338,Z2338⟩,⟨Z3326,(R Z6737 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z738 15),(R Z4664 u106 106),(R Z7446 u104 104),(R u15 Z738 15)⟩,⟨Z1809,(R Z5570 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2537 113),Z6071,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3596,(R Z6851 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3863,Z7012,(R u1 Z201 1)⟩,⟨(R Z1181 u83 83),(R Z4875 u126 126),Z7736,(R Z1181 u83 83)⟩,⟨(R Z1974 u104 104),(R Z5733 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2859,Z6306,Z2859,Z2859⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4354 u48 48),(R Z7156 u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5152,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2191,(R Z5812 u48 48),Z2191,Z2191⟩,⟨(R u58 Z3194 58),Z6583,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4548,(R (R Z7276 u82 82) u104 104),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5501,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,(R Z5954 u68 68),Z2366,Z2366⟩,⟨Z3417,(R (R Z6756 u68 68) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z755 79),(R Z4708 u126 126),(R Z7573 u92 92),(R u79 Z755 79)⟩,⟨Z1836,(R Z5601 u106 106),Z1836,Z1836⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6110,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3644,(R Z6889 u92 92),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R Z6921 u83 83),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4766,(R Z7644 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z5652 u126 126),Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R Z6174 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u22 Z264 22),Z4002,(R Z7049 u82 82),(R u22 Z264 22)⟩,⟨Z1268,(R Z4897 u126 126),Z7771,Z1268⟩,⟨Z2040,(R Z5761 u106 106),Z2040,Z2040⟩,⟨(R u113 Z2956 113),(R Z6456 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z477,Z4426,(R (R Z7195 u82 82) u104 104),Z477⟩,⟨Z1483,(R (R Z5177 u106 106) u126 126),Z1483,Z1483⟩,⟨Z2244,(R Z5833 u48 48),Z2244,Z2244⟩,⟨(R u127 Z3255 127),Z6655,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,(R Z4596 u106 106),(R Z7353 u83 83),Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5531 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5998 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3505,(R Z6810 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z6964 u104 104),(R u1 Z39 1)⟩,⟨(R Z1071 u86 86),Z4827,(R (R Z7671 u92 92) u104 104),(R Z1071 u86 86)⟩,⟨Z1932,(R Z5691 u106 106),Z1932,Z1932⟩,⟨(R u22 Z2769 22),(R (R Z6207 u82 82) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z300,Z4042,(R Z7108 u92 92),Z300⟩,⟨Z1296,Z5105,Z7804,Z1296⟩,⟨Z2121,(R Z5779 u48 48),Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z6508 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,Z4478,(R (R Z7229 u82 82) u92 92),Z512⟩,⟨Z1507,(R Z5442 u126 126),Z1507,Z1507⟩,⟨(R u76 Z2288 76),(R (R (R Z5849 u48 48) u106 106) u126 126),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3298 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z721,(R Z4636 u48 48),(R Z7425 u92 92),Z721⟩,⟨Z1773,(R Z5552 u106 106),Z1773,Z1773⟩,⟨(R u113 Z2525 113),(R Z6034 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3572,(R Z6833 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,Z6992,(R u1 Z104 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4859,Z7708,(R (R u22 Z1100 22) u24 24)⟩,⟨Z1956,Z5714,Z1956,Z1956⟩,⟨(R u63 Z2821 63),(R Z6254 u83 83),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z353,(R Z4174 u48 48),(R Z7130 u104 104),Z353⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z5134 u48 48),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2145,(R Z5797 u106 106),Z2145,Z2145⟩,⟨(R (R Z3120 u92 92) u122 122),Z6547,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4522,(R (R Z7250 u82 82) u104 104),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1532,(R Z5474 u106 106),Z1532,Z1532⟩,⟨Z2343,(R (R Z5865 u48 48) u126 126),Z2343,Z2343⟩,⟨Z3352,(R (R Z6741 u68 68) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4672 u106 106) u126 126),Z7459,(R u79 Z743 79)⟩,⟨Z1815,(R Z5576 u126 126),Z1815,Z1815⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6078,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3616,(R Z6861 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3873,(R Z7018 u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1216 88),(R Z4879 u48 48),Z7742,(R u88 Z1216 88)⟩,⟨Z1978,(R (R Z5737 u106 106) u126 126),Z1978,Z1978⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6322 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4366 u126 126),Z7168,(R u1 Z415 1)⟩,⟨Z1398,(R Z5156 u126 126),Z1398,Z1398⟩,⟨Z2215,(R Z5817 u106 106),Z2215,Z2215⟩,⟨(R u63 Z3232 63),(R Z6604 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4556,(R Z7283 u82 82),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),Z5506,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2370 u48 48),(R Z5959 u68 68),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3451,(R (R Z6760 u68 68) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z766 15),(R Z4712 u48 48),Z7583,(R u15 Z766 15)⟩,⟨(R u116 Z1858 116),(R Z5610 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2634 113),Z6126,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3651,Z6895,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z6904 u82 82),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4722,(R Z7598 u104 104),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1892,(R Z5618 u106 106),Z1892,Z1892⟩,⟨(R u116 (R u84 Z2683 84) 116),Z6139,(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,Z7029,(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4884 u106 106),(R Z7749 u104 104),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2016,(R (R Z5749 u48 48) u126 126),Z2016,Z2016⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6402 u92 92),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4390,(R (R Z7178 u82 82) u83 83),(R u65 Z437 65)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5163,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2224,(R (R Z5822 u106 106) u126 126),Z2224,Z2224⟩,⟨(R u63 Z3239 63),Z6623,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,Z4570,(R Z7296 u83 83),Z669⟩,⟨(R u88 Z1646 88),Z5511,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2389,(R Z5970 u68 68),Z2389,Z2389⟩,⟨Z3460,(R (R Z6781 u68 68) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,(R Z6934 u92 92),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z4811,(R Z7650 u92 92),(R Z938 u20 20)⟩,⟨Z1920,(R Z5662 u126 126),Z1920,Z1920⟩,⟨(R u113 Z2733 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z282,Z4014,(R Z7066 u83 83),Z282⟩,⟨Z1283,(R Z4902 u126 126),(R Z7780 u104 104),Z1283⟩,⟨(R Z2051 u48 48),(R Z5767 u126 126),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u58 Z2977 58),(R Z6472 u92 92),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4444 u106 106),(R (R Z7215 u82 82) u92 92),(R Z483 u12 12)⟩,⟨Z1495,(R (R Z5189 u48 48) u126 126),Z1495,Z1495⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5838 u106 106),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3263 127),Z6666,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,Z4616,(R (R Z7363 u83 83) u104 104),Z708⟩,⟨Z1735,Z5540,Z1735,Z1735⟩,⟨Z2493,(R (R Z6004 u68 68) u104 104),Z2493,Z2493⟩,⟨Z3533,(R (R Z6818 u68 68) u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3747,(R Z6974 u92 92),(R u1 Z44 1)⟩,⟨(R u22 Z1082 22),(R Z4837 u126 126),(R Z7683 u92 92),(R u22 Z1082 22)⟩,⟨Z1937,(R Z5702 u48 48),Z1937,Z1937⟩,⟨(R Z2800 u126 126),(R Z6215 u82 82),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u15 Z320 15),Z4138,(R Z7114 u92 92),(R u15 Z320 15)⟩,⟨Z1302,(R Z5114 u126 126),(R Z7823 u104 104),Z1302⟩,⟨(R Z2131 u106 106),(R (R Z5785 u48 48) u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),Z6519,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4494,(R (R Z7236 u82 82) u92 92),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1512,(R Z5447 u106 106),Z1512,Z1512⟩,⟨Z2316,Z5854,Z2316,Z2316⟩,⟨Z3318,(R Z6726 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),(R Z4648 u126 126),Z7434,(R u15 Z728 15)⟩,⟨Z1789,(R Z5562 u48 48),Z1789,Z1789⟩,⟨(R u113 Z2530 113),Z6044,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3585,(R (R Z6841 u68 68) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3842,Z6997,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1151 u24 24),(R Z4867 u126 126),(R Z7716 u104 104),(R Z1151 u24 24)⟩,⟨Z1967,Z5723,Z1967,Z1967⟩,⟨(R u127 Z2840 127),(R Z6278 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z375,Z4184,(R Z7138 u104 104),Z375⟩,⟨Z1349,(R Z5141 u106 106),Z1349,Z1349⟩,⟨(R u58 Z2152 58),Z5802,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u127 Z3162 127),Z6562,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4534,(R (R Z7258 u82 82) u104 104),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5489 u106 106),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2353,(R (R Z5871 u48 48) u126 126),Z2353,Z2353⟩,⟨Z3392,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R Z4692 u126 126),Z7477,(R u79 Z748 79)⟩,⟨Z1822,(R (R Z5583 u48 48) u126 126),Z1822,Z1822⟩,⟨(R u49 Z2551 49),Z6088,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3632,(R Z6869 u68 68),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R Z6908 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R Z4730 u126 126),(R Z7613 u104 104),(R u79 Z793 79)⟩,⟨Z1897,(R Z5635 u106 106),Z1897,Z1897⟩,⟨(R u116 (R u84 Z2689 84) 116),Z6147,(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩⟩,⟨⟨(R u22 Z250 22),Z3886,(R (R Z7041 u82 82) u92 92),(R u22 Z250 22)⟩,⟨Z1236,(R (R Z4888 u106 106) u126 126),Z7755,Z1236⟩,⟨(R Z2028 u104 104),Z5753,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6412,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),(R Z4406 u48 48),(R (R Z7186 u82 82) u83 83),(R u65 Z447 65)⟩,⟨Z1470,Z5170,Z1470,Z1470⟩,⟨Z2235,Z5826,Z2235,Z2235⟩,⟨(R u127 Z3248 127),(R Z6632 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4578,(R (R (R Z7336 u83 83) u92 92) u104 104),Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5520 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2398 u126 126),(R Z5986 u68 68),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3488,(R (R Z6786 u68 68) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R Z6939 u104 104),(R u65 Z31 65)⟩,⟨(R u22 Z1025 22),Z4816,(R (R Z7660 u92 92) u104 104),(R u22 Z1025 22)⟩,⟨Z1925,(R Z5671 u126 126),Z1925,Z1925⟩,⟨(R u113 Z2744 113),(R Z6195 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z291,Z4026,Z7078,Z291⟩,⟨Z1288,(R Z5095 u106 106),Z7789,Z1288⟩,⟨Z2084,(R Z5771 u106 106),Z2084,Z2084⟩,⟨(R u58 Z2984 58),(R Z6480 u92 92),(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u76 Z488 76),Z4462,(R Z7219 u82 82),(R u76 Z488 76)⟩,⟨Z1500,(R Z5424 u106 106),Z1500,Z1500⟩,⟨(R u76 Z2275 76),(R (R Z5842 u106 106) u126 126),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3268 63),Z6676,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,(R Z4622 u106 106),(R Z7390 u83 83),Z714⟩,⟨(R Z1759 u106 106),(R Z5544 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2503,(R Z6011 u68 68),Z2503,Z2503⟩,⟨Z3540,(R (R Z6824 u68 68) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R Z6980 u92 92),(R u65 Z70 65)⟩,⟨(R u22 Z1086 22),Z4847,Z7691,(R u22 Z1086 22)⟩,⟨Z1941,(R Z5706 u126 126),Z1941,Z1941⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6226 u82 82),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),Z4150,Z7120,(R u79 Z335 79)⟩,⟨(R u58 Z1306 58),(R Z5120 u106 106),Z7835,(R u58 Z1306 58)⟩,⟨Z2137,(R Z5789 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3063 127),Z6535,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4506,(R (R Z7241 u82 82) u104 104),(R u79 Z550 79)⟩,⟨Z1516,(R Z5453 u126 126),Z1516,Z1516⟩,⟨Z2328,(R Z5858 u48 48),Z2328,Z2328⟩,⟨Z3323,(R Z6733 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4658 u48 48) u106 106),Z7439,(R u15 Z734 15)⟩,⟨Z1799,(R Z5567 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2534 113),Z6062,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3593,(R Z6846 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3854,(R Z7009 u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 Z1159 88),(R Z4872 u48 48),Z7728,(R u88 Z1159 88)⟩,⟨(R Z1971 u104 104),Z5730,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6287 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4332,(R Z7152 u104 104),(R Z379 u24 24)⟩,⟨Z1364,Z5148,Z1364,Z1364⟩,⟨(R u58 Z2156 58),(R Z5806 u126 126),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3166 127),(R Z6575 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4542,(R (R Z7272 u82 82) u104 104),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5493 u106 106) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2357,Z5915,Z2357,Z2357⟩,⟨Z3399,(R (R Z6753 u68 68) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z752 79),Z4702,(R Z7567 u92 92),(R u79 Z752 79)⟩,⟨Z1829,Z5587,Z1829,Z1829⟩,⟨Z2594,(R Z6102 u82 82),Z2594,Z2594⟩,⟨Z3639,(R Z6879 u68 68),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R Z6913 u82 82),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4761 u106 106),(R (R Z7636 u92 92) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1905,(R Z5648 u48 48),Z1905,Z1905⟩,⟨(R u116 Z2694 116),Z6156,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u22 Z261 22),Z3978,(R (R Z7046 u82 82) u104 104),(R u22 Z261 22)⟩,⟨Z1262,(R Z4893 u126 126),Z7764,Z1262⟩,⟨Z2034,Z5758,Z2034,Z2034⟩,⟨(R u113 Z2952 113),Z6436,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,(R Z4418 u126 126),(R Z7192 u82 82),Z455⟩,⟨Z1480,(R (R Z5174 u48 48) u106 106),Z1480,Z1480⟩,⟨Z2240,Z5830,Z2240,Z2240⟩,⟨(R u127 Z3252 127),(R Z6646 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,(R Z4588 u126 126),(R (R Z7346 u83 83) u104 104),Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5525 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5994 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3496,(R Z6791 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z6959 u92 92),(R u1 Z36 1)⟩,⟨Z1064,Z4823,(R (R Z7667 u92 92) u104 104),Z1064⟩,⟨Z1929,(R Z5688 u106 106),Z1929,Z1929⟩,⟨(R u22 Z2762 22),(R Z6203 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4035 u48 48),Z7098,(R Z297 u86 86)⟩,⟨(R u58 Z1292 58),Z5102,(R Z7799 u104 104),(R u58 Z1292 58)⟩,⟨Z2107,(R Z5775 u48 48),Z2107,Z2107⟩,⟨Z3018,Z6504,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z499 76),Z4472,(R Z7225 u82 82),(R u76 Z499 76)⟩,⟨Z1504,Z5433,Z1504,Z1504⟩,⟨Z2285,(R (R Z5846 u106 106) u126 126),Z2285,Z2285⟩,⟨(R u127 Z3295 127),(R Z6713 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z718,(R Z4633 u48 48),Z7413,Z718⟩,⟨(R Z1763 u106 106),Z5548,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2514 49),(R Z6023 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3559,(R Z6830 u68 68),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z6987,(R u1 Z91 1)⟩,⟨(R u22 Z1096 22),(R Z4855 u48 48),(R Z7698 u104 104),(R u22 Z1096 22)⟩,⟨Z1948,(R Z5710 u106 106),Z1948,Z1948⟩,⟨(R u63 Z2811 63),(R Z6242 u83 83),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4164 u106 106),Z7126,(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5128,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u58 Z2142 58),Z5794,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R Z3096 u52 52),(R Z6543 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z557 79),Z4516,(R Z7246 u82 82),(R u79 Z557 79)⟩,⟨(R u22 Z1520 22),(R Z5469 u48 48),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2340,(R Z5862 u126 126),Z2340,Z2340⟩,⟨Z3327,(R Z6738 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z739 15),(R Z4665 u106 106),Z7448,(R u15 Z739 15)⟩,⟨Z1812,(R (R Z5571 u106 106) u126 126),Z1812,Z1812⟩,⟨(R u113 Z2538 113),Z6072,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,(R Z6854 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3864,Z7014,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4876 u106 106),Z7737,(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1975,(R (R Z5734 u48 48) u106 106),Z1975,Z1975⟩,⟨Z2862,Z6310,Z2862,Z2862⟩⟩,⟨⟨Z406,(R Z4356 u48 48),Z7158,Z406⟩,⟨(R Z1390 u92 92),(R Z5153 u48 48),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2210,(R (R Z5813 u48 48) u126 126),Z2210,Z2210⟩,⟨(R u58 Z3195 58),Z6587,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4550 u126 126),(R Z7278 u82 82),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5503 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2367,(R Z5955 u68 68),Z2367,Z2367⟩,⟨Z3418,(R (R (R Z6757 u68 68) u82 82) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),(R Z4709 u48 48),(R Z7574 u92 92),(R u79 Z757 79)⟩,⟨Z1846,(R Z5604 u48 48),Z1846,Z1846⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6118,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3645,Z6890,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R Z6922 u83 83),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4767 u126 126),(R (R Z7645 u92 92) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,Z5653,Z1913,Z1913⟩,⟨(R u49 Z2719 49),(R Z6176 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z267 22),Z4006,(R Z7051 u82 82),(R u22 Z267 22)⟩,⟨Z1271,(R Z4898 u48 48),Z7774,Z1271⟩,⟨Z2042,Z5762,Z2042,Z2042⟩,⟨(R u113 Z2958 113),(R Z6460 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z478,Z4428,(R Z7196 u82 82),Z478⟩,⟨Z1490,(R Z5179 u48 48),Z1490,Z1490⟩,⟨Z2245,(R (R Z5834 u48 48) u126 126),Z2245,Z2245⟩,⟨(R u127 Z3257 127),Z6656,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,Z4598,(R (R Z7355 u83 83) u104 104),Z703⟩,⟨Z1712,Z5532,Z1712,Z1712⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5999 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3506,(R (R Z6811 u68 68) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z6966,(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),Z4828,(R Z7673 u92 92),(R Z1072 u86 86)⟩,⟨Z1933,(R (R Z5692 u106 106) u126 126),Z1933,Z1933⟩,⟨(R u22 Z2771 22),(R (R Z6208 u82 82) u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u15 Z302 15),Z4044,(R Z7110 u92 92),(R u15 Z302 15)⟩,⟨(R u58 Z1297 58),Z5106,Z7813,(R u58 Z1297 58)⟩,⟨Z2122,Z5781,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6510,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4482,(R (R Z7230 u82 82) u92 92),(R u15 Z525 15)⟩,⟨(R u22 Z1508 22),Z5443,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2289 u106 106),(R Z5850 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3299 127),(R Z6720 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z722,Z4638,(R (R Z7427 u92 92) u104 104),Z722⟩,⟨Z1775,(R Z5555 u48 48),Z1775,Z1775⟩,⟨(R u113 Z2526 113),(R Z6035 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3575,(R Z6834 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,Z6993,(R u65 Z127 65)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4860,Z7710,(R (R u22 Z1102 22) u24 24)⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u63 Z2823 63),(R Z6255 u83 83),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z357,(R Z4175 u48 48),Z7131,Z357⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z5136,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R u58 Z2146 58),(R (R Z5798 u48 48) u106 106),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3124,Z6548,Z3124,Z3124⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4524,(R Z7251 u82 82),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1538,Z5479,Z1538,Z1538⟩,⟨Z2344,Z5866,Z2344,Z2344⟩,⟨Z3353,(R Z6742 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z744 79),Z4676,(R Z7468 u104 104),(R u79 Z744 79)⟩,⟨Z1817,(R Z5577 u48 48),Z1817,Z1817⟩,⟨(R u49 Z2547 49),Z6079,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3617,(R (R Z6863 u68 68) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,(R Z7020 u104 104),(R u65 Z227 65)⟩,⟨(R u88 Z1217 88),Z4880,Z7743,(R u88 Z1217 88)⟩,⟨Z1993,(R Z5739 u48 48),Z1993,Z1993⟩,⟨(R Z2883 u24 24),(R Z6323 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4368 u126 126),(R (R Z7173 u82 82) u83 83),(R u1 Z421 1)⟩,⟨Z1401,(R Z5158 u106 106),Z1401,Z1401⟩,⟨Z2217,(R Z5818 u106 106),Z2217,Z2217⟩,⟨(R u63 Z3233 63),Z6608,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4560,(R Z7285 u82 82),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R Z5507 u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2372 u48 48),(R (R Z5962 u68 68) u82 82),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3452,(R (R Z6762 u68 68) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4714 u48 48),Z7586,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5613 u48 48),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u116 Z2678 116),Z6130,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3661,Z6897,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R (R Z6905 u82 82) u92 92),(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4724,Z7600,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1893,(R Z5628 u48 48),Z1893,Z1893⟩,⟨(R u116 Z2684 116),(R Z6142 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,Z7032,(R u65 Z239 65)⟩,⟨(R u88 Z1228 88),(R (R Z4885 u48 48) u106 106),(R Z7750 u104 104),(R u88 Z1228 88)⟩,⟨(R Z2024 u104 104),Z5750,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u116 Z2896 116),Z6406,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4394 u106 106),(R (R Z7179 u82 82) u83 83),(R u65 Z440 65)⟩,⟨Z1447,(R Z5164 u126 126),Z1447,Z1447⟩,⟨Z2229,Z5823,Z2229,Z2229⟩,⟨(R u63 Z3241 63),Z6624,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,Z4572,(R Z7297 u83 83),Z671⟩,⟨(R u88 Z1647 88),Z5512,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5978 u68 68),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3462,(R Z6782 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z6935,(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z4812 u126 126),(R (R Z7653 u92 92) u104 104),(R Z940 u20 20)⟩,⟨Z1922,Z5666,Z1922,Z1922⟩,⟨(R u113 Z2738 113),(R Z6190 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z284,Z4018,(R Z7070 u92 92),Z284⟩,⟨Z1285,(R Z4903 u126 126),Z7782,Z1285⟩,⟨(R Z2052 u48 48),(R Z5768 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u58 Z2978 58),(R Z6474 u92 92),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨Z484,Z4450,(R Z7216 u82 82),Z484⟩,⟨Z1496,Z5190,Z1496,Z1496⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z5839 u48 48) u106 106),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3264,Z6667,Z3264,Z3264⟩⟩,⟨⟨Z710,(R Z4618 u126 126),(R Z7368 u83 83),Z710⟩,⟨Z1736,(R Z5541 u126 126),Z1736,Z1736⟩,⟨Z2496,(R Z6006 u68 68),Z2496,Z2496⟩,⟨Z3536,(R (R Z6819 u68 68) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R (R Z6975 u92 92) u104 104),(R u1 Z45 1)⟩,⟨(R u22 Z1083 22),Z4839,Z7688,(R u22 Z1083 22)⟩,⟨Z1938,(R Z5703 u48 48),Z1938,Z1938⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6218 u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),Z4142,(R Z7116 u92 92),(R u79 Z328 79)⟩,⟨(R u58 Z1303 58),Z5116,(R Z7825 u104 104),(R u58 Z1303 58)⟩,⟨(R Z2133 u106 106),Z5786,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),Z6520,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4498 u48 48),(R Z7238 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1513,Z5449,Z1513,Z1513⟩,⟨Z2318,Z5855,Z2318,Z2318⟩,⟨Z3319,(R Z6727 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z730 15),(R Z4652 u106 106),Z7436,(R u15 Z730 15)⟩,⟨Z1796,Z5563,Z1796,Z1796⟩,⟨(R u113 Z2531 113),Z6050,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3586,(R Z6842 u68 68),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3847,Z6999,(R Z163 u12 12)⟩,⟨(R Z1153 u24 24),Z4868,Z7719,(R Z1153 u24 24)⟩,⟨Z1968,(R Z5724 u126 126),Z1968,Z1968⟩,⟨(R u127 Z2846 127),(R Z6279 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4186 u126 126),Z7139,(R Z376 u24 24)⟩,⟨Z1355,(R Z5144 u48 48),Z1355,Z1355⟩,⟨(R u58 Z2153 58),(R Z5803 u48 48),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u127 Z3163 127),Z6563,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,Z4536,(R Z7260 u82 82),Z618⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5490 u48 48) u106 106),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2354,(R Z5872 u126 126),Z2354,Z2354⟩,⟨Z3393,(R (R Z6749 u68 68) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),(R Z4694 u48 48),Z7479,(R u79 Z749 79)⟩,⟨Z1823,Z5584,Z1823,Z1823⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6094,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3633,(R Z6870 u68 68),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R (R Z6910 u82 82) u104 104),(R u1 Z11 1)⟩,⟨(R u79 Z794 79),(R Z4732 u126 126),(R Z7616 u104 104),(R u79 Z794 79)⟩,⟨Z1899,(R Z5636 u106 106),Z1899,Z1899⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6151,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩⟩,⟨⟨(R u22 Z255 22),Z3903,(R Z7042 u82 82),(R u22 Z255 22)⟩,⟨Z1257,Z4889,Z7757,Z1257⟩,⟨Z2029,(R Z5754 u106 106),Z2029,Z2029⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6420,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u65 Z449 65),Z4410,(R Z7189 u82 82),(R u65 Z449 65)⟩,⟨Z1471,(R Z5171 u126 126),Z1471,Z1471⟩,⟨Z2236,(R Z5827 u126 126),Z2236,Z2236⟩,⟨(R u127 Z3249 127),(R Z6635 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z692,Z4580,(R (R Z7338 u83 83) u92 92),Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5521,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z5990 u68 68),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3489,(R Z6787 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z6941,(R u65 Z32 65)⟩,⟨(R u22 Z1027 22),Z4818,(R Z7662 u92 92),(R u22 Z1027 22)⟩,⟨Z1926,(R Z5673 u106 106),Z1926,Z1926⟩,⟨(R u113 Z2745 113),(R Z6196 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4030,Z7080,(R Z294 u86 86)⟩,⟨Z1289,(R Z5098 u48 48),Z7792,Z1289⟩,⟨Z2087,(R Z5772 u106 106),Z2087,Z2087⟩,⟨(R u58 Z2987 58),Z6494,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z491,(R Z4466 u126 126),(R (R Z7220 u82 82) u104 104),Z491⟩,⟨Z1501,(R Z5427 u48 48),Z1501,Z1501⟩,⟨Z2276,(R (R Z5843 u48 48) u106 106),Z2276,Z2276⟩,⟨(R u63 Z3269 63),Z6683,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R Z4624 u106 106),(R Z7393 u83 83),Z715⟩,⟨(R Z1760 u106 106),Z5545,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2504 u104 104),(R Z6015 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3542,(R (R Z6825 u68 68) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3773,Z6982,(R (R Z87 u68 68) u82 82)⟩,⟨(R u22 Z1093 22),(R Z4848 u126 126),Z7692,(R u22 Z1093 22)⟩,⟨Z1942,(R Z5707 u126 126),Z1942,Z1942⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6227 u82 82),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z4154,(R Z7121 u104 104),(R u79 Z340 79)⟩,⟨(R u58 Z1307 58),(R Z5123 u48 48),Z7838,(R u58 Z1307 58)⟩,⟨(R u58 Z2139 58),Z5790,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨Z3068,Z6536,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R Z4510 u126 126),(R Z7242 u82 82),(R u79 Z551 79)⟩,⟨(R u22 Z1517 22),(R Z5457 u106 106),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2329,(R (R Z5859 u48 48) u126 126),Z2329,Z2329⟩,⟨Z3324,(R Z6735 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4660 u48 48) u106 106),Z7440,(R u15 Z735 15)⟩,⟨Z1800,(R (R Z5568 u48 48) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2535 113),Z6063,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3594,(R (R Z6849 u68 68) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3860,Z7010,(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 Z1165 88),Z4873,(R Z7734 u104 104),(R u88 Z1165 88)⟩,⟨(R Z1972 u104 104),(R Z5731 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6288 u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4342 u106 106),(R Z7153 u104 104),(R u88 Z382 88)⟩,⟨Z1383,Z5149,Z1383,Z1383⟩,⟨Z2158,(R Z5807 u48 48),Z2158,Z2158⟩,⟨(R Z3175 u126 126),Z6579,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z632 15),Z4544,(R (R Z7273 u82 82) u104 104),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5498 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2358,Z5931,Z2358,Z2358⟩,⟨Z3412,(R (R Z6754 u68 68) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z753 79),Z4704,(R Z7568 u92 92),(R u79 Z753 79)⟩,⟨Z1831,(R Z5597 u126 126),Z1831,Z1831⟩,⟨(R u49 Z2609 49),(R Z6104 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3641,(R Z6884 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z6915 u82 82),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4763,(R Z7638 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1906,(R (R Z5649 u48 48) u126 126),Z1906,Z1906⟩,⟨Z2700,Z6162,Z2700,Z2700⟩⟩,⟨⟨Z262,Z3994,(R Z7047 u82 82),Z262⟩,⟨Z1264,(R Z4894 u48 48),(R Z7769 u104 104),Z1264⟩,⟨Z2036,Z5759,Z2036,Z2036⟩,⟨(R u113 Z2953 113),(R Z6452 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,(R Z4420 u126 126),(R Z7193 u82 82),Z459⟩,⟨Z1481,(R Z5175 u106 106),Z1481,Z1481⟩,⟨Z2241,(R Z5831 u126 126),Z2241,Z2241⟩,⟨(R u127 Z3253 127),(R Z6647 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z696,Z4590,(R Z7349 u83 83),Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5528 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5995 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3498,(R (R Z6806 u68 68) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z6960,(R u1 Z37 1)⟩,⟨Z1065,Z4824,(R (R Z7668 u92 92) u104 104),Z1065⟩,⟨Z1930,(R (R Z5689 u48 48) u106 106),Z1930,Z1930⟩,⟨Z2767,(R Z6204 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R Z298 u86 86),(R Z4036 u48 48),(R Z7100 u104 104),(R Z298 u86 86)⟩,⟨Z1293,Z5103,(R Z7801 u104 104),Z1293⟩,⟨Z2108,Z5777,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R Z6506 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z502,Z4474,(R (R Z7227 u82 82) u92 92),Z502⟩,⟨(R u22 Z1505 22),(R Z5436 u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u76 Z2286 76),(R (R Z5847 u48 48) u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3296 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z719,(R Z4634 u48 48),(R Z7423 u92 92),Z719⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨(R u49 Z2515 49),Z6030,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3560,(R Z6831 u68 68),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,Z6988,(R u1 Z92 1)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4857,Z7700,(R (R u22 Z1097 22) u24 24)⟩,⟨Z1950,Z5712,Z1950,Z1950⟩,⟨(R u63 Z2814 63),(R (R Z6246 u83 83) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4170,Z7128,(R u79 Z346 79)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),Z5129,(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨Z2143,(R Z5795 u126 126),Z2143,Z2143⟩,⟨(R u116 Z3105 116),(R Z6544 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z595 76),Z4518,(R Z7248 u82 82),(R u76 Z595 76)⟩,⟨Z1527,Z5471,Z1527,Z1527⟩,⟨Z2341,(R Z5863 u48 48),Z2341,Z2341⟩,⟨Z3328,(R Z6739 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),(R Z4668 u106 106),Z7451,(R u15 Z741 15)⟩,⟨Z1813,(R Z5573 u48 48),Z1813,Z1813⟩,⟨(R u113 Z2540 113),(R Z6075 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3614,(R (R Z6856 u68 68) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3866,(R Z7016 u104 104),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4877,Z7739,(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z1976 u104 104),(R Z5735 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2880 u52 52),Z6311,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u1 Z408 1),Z4362,Z7159,(R u1 Z408 1)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5154,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2212,Z5814,Z2212,Z2212⟩,⟨(R u58 Z3196 58),Z6588,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4552 u126 126),(R Z7279 u82 82),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5504 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2368,(R Z5956 u68 68),Z2368,Z2368⟩,⟨Z3420,(R (R Z6758 u68 68) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),(R Z4710 u48 48),(R Z7576 u92 92),(R u15 Z760 15)⟩,⟨(R u116 Z1847 116),(R Z5607 u126 126),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6122 u92 92),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3647,Z6891,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R (R Z6925 u83 83) u104 104),(R u65 Z24 65)⟩,⟨(R Z888 u20 20),Z4801,(R Z7646 u92 92),(R Z888 u20 20)⟩,⟨Z1917,Z5654,Z1917,Z1917⟩,⟨(R u113 Z2727 113),(R Z6182 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z269,Z4008,(R Z7057 u83 83),Z269⟩,⟨Z1274,(R Z4899 u48 48),(R Z7776 u104 104),Z1274⟩,⟨Z2043,(R Z5764 u48 48),Z2043,Z2043⟩,⟨(R Z2961 u122 122),(R (R Z6466 u92 92) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z480 u12 12),Z4429,(R Z7197 u82 82),(R Z480 u12 12)⟩,⟨Z1491,(R Z5183 u48 48),Z1491,Z1491⟩,⟨Z2250,Z5835,Z2250,Z2250⟩,⟨(R u127 Z3258 127),Z6658,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,(R Z4606 u48 48),(R Z7356 u83 83),Z704⟩,⟨Z1723,Z5533,Z1723,Z1723⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6000 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3527,(R Z6813 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3742,Z6969,(R u1 Z41 1)⟩,⟨(R Z1074 u86 86),(R Z4831 u106 106),(R Z7674 u92 92),(R Z1074 u86 86)⟩,⟨Z1934,(R Z5694 u48 48),Z1934,Z1934⟩,⟨(R u22 Z2773 22),(R Z6210 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4046 u126 126),(R (R Z7111 u92 92) u104 104),(R u15 Z305 15)⟩,⟨(R u58 Z1298 58),(R Z5108 u106 106),(R Z7818 u104 104),(R u58 Z1298 58)⟩,⟨Z2125,(R Z5782 u126 126),Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z6511,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4484,(R (R (R Z7231 u82 82) u92 92) u104 104),(R u15 Z530 15)⟩,⟨(R u22 Z1509 22),Z5444,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2295,(R (R Z5851 u106 106) u126 126),Z2295,Z2295⟩,⟨(R u127 Z3300 127),(R Z6721 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z723,Z4642,(R Z7429 u92 92),Z723⟩,⟨Z1786,Z5557,Z1786,Z1786⟩,⟨(R u113 Z2527 113),(R Z6036 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3578,(R Z6835 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R Z6994 u104 104),(R u65 Z129 65)⟩,⟨Z1129,(R Z4861 u106 106),(R Z7712 u104 104),Z1129⟩,⟨Z1958,(R Z5716 u126 126),Z1958,Z1958⟩,⟨(R u63 Z2826 63),(R Z6258 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z360,(R Z4176 u48 48),Z7132,Z360⟩,⟨Z1341,(R Z5137 u126 126),Z1341,Z1341⟩,⟨Z2147,(R Z5799 u106 106),Z2147,Z2147⟩,⟨(R u63 Z3127 63),Z6551,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4526 u106 106),(R Z7252 u82 82),(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1547 u86 86),(R Z5481 u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2345,(R Z5867 u126 126),Z2345,Z2345⟩,⟨Z3357,(R Z6743 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R Z4678 u48 48),(R Z7469 u104 104),(R u79 Z745 79)⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u49 Z2548 49),Z6080,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3618,(R (R Z6864 u68 68) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3875,Z7022,(R u65 Z232 65)⟩,⟨(R u88 Z1218 88),Z4881,Z7744,(R u88 Z1218 88)⟩,⟨Z2001,(R Z5743 u48 48),Z2001,Z2001⟩,⟨(R (R Z2884 u24 24) u52 52),Z6328,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z423 1),Z4374,(R (R Z7175 u82 82) u83 83),(R u1 Z423 1)⟩,⟨Z1407,Z5159,Z1407,Z1407⟩,⟨Z2218,(R (R Z5819 u48 48) u106 106),Z2218,Z2218⟩,⟨(R u63 Z3234 63),Z6612,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4562 u106 106),(R Z7288 u82 82),(R u79 Z658 79)⟩,⟨Z1629,(R Z5508 u126 126),Z1629,Z1629⟩,⟨Z2376,(R (R Z5963 u68 68) u82 82),Z2376,Z2376⟩,⟨Z3455,(R (R Z6769 u68 68) u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z786 79),(R Z4716 u48 48),(R Z7590 u104 104),(R u79 Z786 79)⟩,⟨Z1871,Z5614,Z1871,Z1871⟩,⟨(R u116 Z2679 116),Z6131,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3663,Z6899,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36851 ok36851)
