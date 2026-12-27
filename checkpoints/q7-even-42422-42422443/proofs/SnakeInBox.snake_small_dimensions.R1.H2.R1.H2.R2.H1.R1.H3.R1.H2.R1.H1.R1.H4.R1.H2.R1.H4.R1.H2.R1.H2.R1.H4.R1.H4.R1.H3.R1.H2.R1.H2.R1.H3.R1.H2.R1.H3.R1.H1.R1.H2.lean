import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s27926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 121508719730829) (lf 819740901605031964) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601592) (lf 11945893938) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980484331) (lf 9003056044246666379320) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 100067236438150) (lf 1135024762163740712) (lf 100067236438150) (lf 100067236438150)) (node (lf 14832722117) (lf 1099000918181838922) (lf 14832722117) (lf 14832722117)) (lf 16712130775)) (node (node (lf 3422773267) (lf 11677319203) (lf 3422773267) (lf 3422773267)) (node (lf 102266796662930) (lf 864793390553235514) (lf 102266796662930) (lf 102266796662930)) (node (lf 67626072694859) (lf 108861583835156) (lf 67626072694859) (lf 67626072694859)) (lf 70926889558125)) (node (node (lf 119307280507029) (lf 136347495694352) (lf 119307280507029) (lf 119307280507029)) (node (lf 136352328261784) (lf 1004406080123928584) (lf 136352328261784) (lf 136352328261784)) (node (lf 1941733) (lf 103366441533496) (lf 1941733) (lf 1941733)) (lf 17249050817))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 1319055) (lf 1116978477548552220) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 14967079004) (lf 1630403) (lf 1630403)) (node (lf 62129856946281) (lf 9003074076237361938520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 90067113590792198824411146) (lf 864785692898099244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12322920488879339946054) (lf 81372987424776) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 66527500640313)) (node (node (lf 1946329107) (lf 1116976278524854288) (lf 1946329107) (lf 1946329107)) (node (lf 1387172460931514418) (lf 12885819456) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 68725987057693) (lf 9002839851673342902292) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719037)) (node (node (lf 1946378259) (lf 1134990677302902808) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 1004410478438940684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 127555966140476) (lf 16040911015) (lf 16040911015)) (lf 3227913))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 6509830173) (lf 94564442800168) (lf 6509830173) (lf 6509830173)) (node (lf 14430036103) (lf 1004411580903374904) (lf 14430036103) (lf 14430036103)) (lf 16443662547)) (node (node (lf 95118293049477) (lf 3309947) (lf 95118293049477) (lf 95118293049477)) (node (lf 59927477723149) (lf 1116987273641721900) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 134149546344456) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303956185305)) (node (node (lf 5838675991) (lf 117653515862032) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 1135043453861691470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 118758396592166) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1007727)) (node (node (lf 1286173) (lf 864774697781821464) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 1004406080929234964) (lf 35738221912093) (lf 35738221912093)) (node (lf 16712016103) (lf 134153707094086) (lf 16712016103) (lf 16712016103)) (lf 3326229))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 15302230148) (lf 1116994970222805032) (lf 15302230148) (lf 15302230148)) (node (lf 1777801) (lf 1004413780731969604) (lf 1777801) (lf 1777801)) (lf 1135043461982863588)) (node (node (lf 11745222791) (lf 85764591607836) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 102266795671606) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769431) (lf 129751768203276) (lf 66526963769431) (lf 66526963769431)) (lf 8255266875)) (node (node (lf 48929945346069) (lf 105558351282192) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120705081) (lf 1135024762163822678) (lf 8120705081) (lf 8120705081)) (node (lf 1925351) (lf 129753781469226) (lf 1925351) (lf 1925351)) (lf 1958111)) (node (node (lf 85837127663780156267462668) (lf 9298275989428408090648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100905906333) (lf 1004413778718703654) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040943819) (lf 129757942218856) (lf 16040943819) (lf 16040943819)) (lf 3162407)))) (node (node (node (node (lf 155655) (lf 3375413) (lf 155655) (lf 155655)) (node (lf 8117414157133615939724) (lf 102265050841116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 12819300408) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980484269) (lf 8560262131081817030716) (lf 16980484269) (lf 16980484269))) (node (node (lf 2885804043) (lf 3178857) (lf 2885804043) (lf 2885804043)) (node (lf 1035927981531652230) (lf 136347495825448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832722061) (lf 1099000918718709842) (lf 14832722061) (lf 14832722061)) (lf 16577781975)) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376620322962) (lf 12483166266) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357895706) (lf 120956211920916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727329366109)) (node (node (lf 101715094446217) (lf 702645107438092312) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665770) (lf 1004418174752014344) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892455) (lf 115461069619256) (lf 1892455) (lf 1892455)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 1269903) (lf 10469900316) (lf 1269903) (lf 1269903)) (node (lf 178127595151426) (lf 15571083368) (lf 178127595151426) (lf 178127595151426)) (lf 1657395039200723052)) (node (node (lf 24740152582155) (lf 3539313) (lf 24740152582155) (lf 24740152582155)) (node (lf 96218878664843) (lf 11543363628) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 93467615510536) (lf 1728595) (lf 1728595)) (lf 113643749955258445145505848)) (node (node (lf 86321931657363) (lf 837755296490422288) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 9298140903429819285568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766813) (lf 8707709960891962720276) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527037)) (node (node (lf 6107127827) (lf 7895981166252251250712) (lf 6107127827) (lf 6107127827)) (node (lf 4362575931) (lf 1004421473555382284) (lf 4362575931) (lf 4362575931)) (node (lf 1908841) (lf 111063828348996) (lf 1908841) (lf 1908841)) (lf 3195149))) (node (node (node (lf 2617368583) (lf 3244363) (lf 2617368583) (lf 2617368583)) (node (lf 4362346513) (lf 1116988373152940072) (lf 4362346513) (lf 4362346513)) (node (lf 15637995717) (lf 1004421476508172344) (lf 15637995717) (lf 15637995717)) (lf 16846315699)) (node (node (lf 774704907278172292) (lf 3359103) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992683) (lf 864786791201767470) (lf 12684992683) (lf 12684992683)) (node (lf 48934106587207) (lf 91268860657676) (lf 48934106587207) (lf 48934106587207)) (lf 9445854497302812360920)) (node (node (lf 84023517546404981246148614) (lf 138546786926608) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 134151559610406) (lf 876647) (lf 876647)) (lf 2105595)) (node (node (lf 51129237069837) (lf 10201186328) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107757) (lf 1062972117538930708) (lf 8389107757) (lf 8389107757)) (node (lf 7449976939) (lf 134153975529546) (lf 7449976939) (lf 7449976939)) (lf 3473689))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239724216359) (lf 1116998268757737512) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1062972120760156228) (lf 1663051) (lf 1663051)) (lf 138554908754148)) (node (node (lf 10035172900632860393480) (lf 100059182333987) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 855780147877691534) (lf 9150449851752004452406) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549304248486510616) (lf 8560117989505461846028) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 16980599019)) (node (node (lf 48929945329673) (lf 1116998268757737488) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953443865) (lf 1135043453861691504) (lf 35737953443865) (lf 35737953443865)) (node (lf 1089999768121016514) (lf 8117540263416377835562) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 2105473)) (node (node (lf 121506572230805) (lf 10469310492) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135011022429847708) (lf 1062972118746890278) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15772246187) (lf 8560118010396182773810) (lf 15772246187) (lf 15772246187)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 270359) (lf 9297996768450533867548) (lf 270359) (lf 270359)) (node (lf 9445602264933595545760) (lf 14966816828) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584211047) (lf 9003074060844199149628) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 3506539) (lf 5033517067) (lf 5033517067)) (node (lf 57728185999369) (lf 100067101294636) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941725) (lf 1062972122370768988) (lf 1941725) (lf 1941725)) (lf 66528440393833)) (node (node (lf 14161207443) (lf 786467) (lf 14161207443) (lf 14161207443)) (node (lf 4094058517) (lf 9298276008120105762874) (lf 4094058517) (lf 4094058517)) (node (lf 8191345281055680184474) (lf 6789203541226405904404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672658419772)) (node (node (lf 119309428007049) (lf 9150287705672744402968) (lf 119309428007049) (lf 119309428007049)) (node (lf 103916399648923) (lf 1099000913752653832) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 129754720993336) (lf 7047274535) (lf 7047274535)) (lf 3260675))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 1564823) (lf 85769423945756) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 16376127604) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7852679219)) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837765199746654346) (lf 11543511084) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12470512451469747699730) (lf 107761266884616) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 136905775456473)) (node (node (lf 85772108734610) (lf 85769423388688) (lf 85772108734610) (lf 85772108734610)) (node (lf 101717107957927) (lf 9298276011418640646208) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 8560280123490093989908) (lf 794719) (lf 794719)) (lf 9445872513900345131196)) (node (node (lf 10537361547) (lf 95667712540696) (lf 10537361547) (lf 10537361547)) (node (lf 4094124061) (lf 860278798225293332) (lf 4094124061) (lf 4094124061)) (node (lf 66528037642341) (lf 127556503011396) (lf 66528037642341) (lf 66528037642341)) (lf 3375377))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 12953329821) (lf 100062001020968) (lf 12953329821) (lf 12953329821)) (node (lf 14564253833) (lf 1004411581171810364) (lf 14564253833) (lf 14564253833)) (lf 8121131123)) (node (node (lf 3154255887) (lf 3473791) (lf 3154255887) (lf 3154255887)) (node (lf 15906349229) (lf 11677581358) (lf 15906349229) (lf 15906349229)) (node (lf 103367511432038939215052822) (lf 103363488743436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445854497302006923448)) (node (node (lf 14429659287) (lf 981879282806915088) (lf 14429659287) (lf 14429659287)) (node (lf 8120639543) (lf 136354072559706) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 101166478721066) (lf 942187) (lf 942187)) (lf 2105535)) (node (node (lf 33537050976269) (lf 10201464856) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 14966636582) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449960523) (lf 134154512400466) (lf 7449960523) (lf 7449960523)) (lf 3473693))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30239724199943) (lf 136347495546920) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519691862294538) (lf 1004421477447696454) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8121147479)) (node (node (lf 1224996691971784712) (lf 327715) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 8707854071681992327180) (lf 136903762043033) (lf 136903762043033)) (lf 16846315707)) (node (node (lf 84626873552489231146975240) (lf 14630469648) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288719513) (lf 122609103093823) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047258181) (lf 107764085456946) (lf 7047258181) (lf 7047258181)) (lf 8658067521)) (node (node (lf 88521223348365) (lf 1116978477548240924) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 1004403883382341674) (lf 516151) (lf 516151)) (node (lf 62129722712109) (lf 8117414167024857743410) (lf 62129722712109) (lf 62129722712109)) (lf 3195179)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 188431) (lf 864776896805077020) (lf 188431) (lf 188431)) (node (lf 581699) (lf 14966898758) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 9003056050843736145988) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 102266124582956) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 76974940848136) (lf 14832672909) (lf 14832672909)) (lf 66528306077785)) (node (node (lf 7748434236364146507923) (lf 864774695634010128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852236857) (lf 1135012667535769664) (lf 7852236857) (lf 7852236857)) (node (lf 1810525) (lf 7969795161945964691476) (lf 1810525) (lf 1810525)) (lf 139105067245789)) (node (node (lf 7969822186296669536392) (lf 864774695634141208) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 12818939916) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577798375) (lf 111063291478076) (lf 16577798375) (lf 16577798375)) (lf 3326211))) (node (node (node (lf 1220741) (lf 3260741) (lf 1220741) (lf 1220741)) (node (lf 1318945) (lf 819749693805658152) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 1004418177570586674) (lf 47834057990151) (lf 47834057990151)) (lf 8255332403)) (node (node (lf 9887652997286160605188) (lf 3506553) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1417261) (lf 963864884700430380) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 118756383326216) (lf 133605092909203) (lf 133605092909203)) (lf 141303956283577)) (node (node (lf 1237015) (lf 102258474024976) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 917582) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 103365233573926) (lf 1827035) (lf 1827035)) (lf 9445872510601273245884)) (node (node (lf 14698111123) (lf 102264782405656) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 12819005460) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040680) (lf 115462009143366) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490065))) (node (node (node (lf 13355835527) (lf 3539279) (lf 13355835527) (lf 13355835527)) (node (lf 352291) (lf 102259816349736) (lf 352291) (lf 352291)) (node (lf 1613961) (lf 1004423675799896124) (lf 1613961) (lf 1613961)) (lf 8389566565)) (node (node (lf 3154239495) (lf 105557613084688) (lf 3154239495) (lf 3154239495)) (node (lf 61026049810471) (lf 11677728814) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571222) (lf 115458116829196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389615707)) (node (node (lf 14429642887) (lf 12214255632) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 16912449632) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892581) (lf 111062083518506) (lf 1892581) (lf 1892581)) (lf 2056383)) (node (node (lf 85835946946058649289785356) (lf 9150566928849641881624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 1004403883113906214) (lf 139100906021021) (lf 139100906021021)) (node (lf 109412288176133265261412394) (lf 134154915053656) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3440927))) (node (node (node (lf 10268778631) (lf 3514795) (lf 10268778631) (lf 10268778631)) (node (lf 88859811120685952352403462) (lf 917544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663173) (lf 1004418179181199434) (lf 1663173) (lf 1663173)) (lf 7986798647)) (node (node (lf 3422724115) (lf 6442778659) (lf 3422724115) (lf 3422724115)) (node (lf 63225878437907) (lf 864793388271534138) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398278219) (lf 97866467393556) (lf 51133398278219) (lf 51133398278219)) (lf 9298289549712696230074)) (node (node (lf 84628054252200188107210760) (lf 16912449552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105565532897432) (lf 1004393985495842824) (lf 105565532897432) (lf 105565532897432)) (node (lf 15906709733) (lf 120958225186866) (lf 15906709733) (lf 15906709733)) (lf 8657969249)) (node (node (lf 121508719763613) (lf 94568469331996) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564855) (lf 1004418177033715754) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144620) (lf 7969840217733447778360) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391789))))) (node (node (node (node (node (lf 90117) (lf 3506479) (lf 90117) (lf 90117)) (node (lf 6936696433977169445004) (lf 9150404801462079504412) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 12819251250) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726061) (lf 9003074058645175894072) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812045835) (lf 3260771) (lf 1812045835) (lf 1812045835)) (node (lf 126456052433063) (lf 119853210615848) (lf 126456052433063) (lf 126456052433063)) (node (lf 15906463941) (lf 1004421478253002834) (lf 15906463941) (lf 15906463941)) (lf 16712130743)) (node (node (lf 5570256915) (lf 11677491246) (lf 5570256915) (lf 5570256915)) (node (lf 133053390700723) (lf 9150449853951027707962) (lf 133053390700723) (lf 133053390700723)) (node (lf 50033349713947) (lf 111060607123476) (lf 50033349713947) (lf 50033349713947)) (lf 70926889558109)) (node (node (lf 101715094462601) (lf 138546787385360) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 1004410478170505224) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 107764488110136) (lf 16443547845) (lf 16443547845)) (lf 17249018049))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 1564833) (lf 117658213859356) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 15570108479) (lf 1663171) (lf 1663171)) (node (lf 70926084186217) (lf 9003074085033454960744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 864785693971841068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322848423038629232654) (lf 6936642379230459625480) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 113643749955258445950943320)) (node (node (lf 1946361877) (lf 85764591550480) (lf 1946361877) (lf 1946361877)) (node (lf 11363716799950966112276) (lf 136352327729216) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1567320846287716380) (lf 7231970434992514236436) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 141304224653501)) (node (node (lf 3959660571) (lf 7084324427007554584600) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 1004411577950584844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781927) (lf 129754989428796) (lf 16577781927) (lf 16577781927)) (lf 3293449))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1543577607) (lf 1543577607)) (node (lf 2214797329) (lf 1116987273641295912) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575395639430) (lf 1004413779926663224) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443662515)) (node (node (lf 10537246853) (lf 3375485) (lf 10537246853) (lf 10537246853)) (node (lf 1351112876580225036) (lf 9298276000423524368428) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1089990970752647314) (lf 8117414143935113560072) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141303956185273)) (node (node (lf 3691175955) (lf 119852807553040) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 119861129461846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450662432) (lf 120957419880486) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 974959)) (node (node (lf 15944730714125) (lf 864774698855563288) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 1004410478975811604) (lf 68723839311917) (lf 68723839311917)) (node (lf 16712016101) (lf 118760812511306) (lf 16712016101) (lf 16712016101)) (lf 3326231))) (node (node (node (lf 13745036271623) (lf 3211609) (lf 13745036271623) (lf 13745036271623)) (node (lf 1867908) (lf 1135009369000722472) (lf 1867908) (lf 1867908)) (node (lf 1908873) (lf 1004418178778546244) (lf 1908873) (lf 1908873)) (lf 1135043461982863588)) (node (node (lf 95667109314694) (lf 85766403588124) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384971431) (lf 9150422830154240180278) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348761) (lf 134149814779916) (lf 53332287348761) (lf 53332287348761)) (lf 8255135803)) (node (node (lf 48929945346057) (lf 12885426192) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825541145) (lf 1117012562409160794) (lf 3825541145) (lf 3825541145)) (node (lf 1990887) (lf 134151828045866) (lf 1990887) (lf 1990887)) (lf 1958079)) (node (node (lf 85837127663781805736230924) (lf 819740897712603164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 864795044787617948) (lf 1004418176765280294) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16040943787) (lf 134155988795496) (lf 16040943787) (lf 16040943787)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3391797) (lf 155659) (lf 155659)) (node (lf 8117414155484147122316) (lf 837755299040804892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 14966784056) (lf 141300197728441) (lf 141300197728441)) (node (lf 1135037413930598572) (lf 9002983988851651575868) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5033287691) (lf 3211625) (lf 5033287691) (lf 5033287691)) (node (lf 31338833174537) (lf 1135043453861691432) (lf 31338833174537) (lf 31338833174537)) (node (lf 1810629) (lf 1004423677678944344) (lf 1810629) (lf 1810629)) (lf 16577781943)) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 4094107699) (lf 136351925076026) (lf 4094107699) (lf 4094107699)) (node (lf 121510733439179) (lf 127553281785876) (lf 121510733439179) (lf 121510733439179)) (lf 68727329366077)) (node (node (lf 119307280490633) (lf 7084252369413516525592) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550665754) (lf 1004421473286946824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449944167) (lf 118759604551736) (lf 7449944167) (lf 7449944167)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3473729) (lf 4630618117) (lf 4630618117)) (node (lf 1564827) (lf 136349911810076) (lf 1564827) (lf 1564827)) (node (lf 178125514752004) (lf 15838576703) (lf 178125514752004) (lf 178125514752004)) (lf 1657395039200723048)) (node (node (lf 15944059559941) (lf 3277173) (lf 15944059559941) (lf 15944059559941)) (node (lf 102815948431499) (lf 94564443078700) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618214931) (lf 97865662087176) (lf 50033618214931) (lf 50033618214931)) (lf 136905775554793)) (node (node (lf 86321931657349) (lf 864776894657298448) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 105560633245760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353181) (lf 9002857866071852417044) (lf 16980353181) (lf 16980353181)) (lf 139104664395965)) (node (node (lf 6107127819) (lf 774702705234247704) (lf 6107127819) (lf 6107127819)) (node (lf 35738222026781) (lf 1004423672578670604) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 115461874925636) (lf 66528037642343) (lf 66528037642343)) (lf 3244301))) (node (node (node (lf 2617434119) (lf 3260747) (lf 2617434119) (lf 2617434119)) (node (lf 6509830161) (lf 864791188308672552) (lf 6509830161) (lf 6509830161)) (node (lf 1777863) (lf 1004423675531460664) (lf 1777863) (lf 1777863)) (lf 16309182643)) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 11611234445) (lf 105564793733166) (lf 11611234445) (lf 11611234445)) (node (lf 48934106488855) (lf 93467883945996) (lf 48934106488855) (lf 48934106488855)) (lf 9445854497302812360888)) (node (node (lf 10268893331) (lf 837764092583575568) (lf 10268893331) (lf 10268893331)) (node (lf 4362543159) (lf 138552827412566) (lf 4362543159) (lf 4362543159)) (node (lf 942183) (lf 9002857875967457067046) (lf 942183) (lf 942183)) (lf 2105591)) (node (node (lf 18143888187405) (lf 117657945423896) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107741) (lf 1099000914557960212) (lf 8389107741) (lf 8389107741)) (node (lf 8255283307) (lf 118761349382226) (lf 8255283307) (lf 8255283307)) (lf 3490073))) (node (node (node (lf 22541129293829) (lf 3342685) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628003282983) (lf 1135012667535654952) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979639883) (lf 1099000917779185732) (lf 58829979639883) (lf 58829979639883)) (lf 138555110105316)) (node (node (lf 10035172900632860393480) (lf 100060054863912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1071961176664260774) (lf 119858981978166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549304248956297240) (lf 8707709956493916209164) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 16980599003)) (node (node (lf 48932092846101) (lf 1135012667535654928) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524816023593) (lf 122606687084582) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 8707836073776157229098) (lf 1876069) (lf 1876069)) (lf 8658067577)) (node (node (lf 103914386186381) (lf 963856087935942684) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135012671898615964) (lf 1098983323579875366) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 9224444023324234301610) (lf 9002839868166017318962) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424553)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 270351) (lf 864776895597117468) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 13153894463) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211023) (lf 7453376426261984362564) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 3178861) (lf 9597722763) (lf 9597722763)) (node (lf 1333096278779019272) (lf 9150404810258172526636) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1810573) (lf 1099000919389798492) (lf 1810573) (lf 1810573)) (lf 66528440295513)) (node (node (lf 12013756563) (lf 786499) (lf 12013756563) (lf 12013756563)) (node (lf 7852236851) (lf 12885540928) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956933029675162) (lf 6936777493816350752788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658288700)) (node (node (lf 6789122479188201341064) (lf 774702701744554008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393267) (lf 1004384090159480844) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986798631) (lf 134152767569976) (lf 7986798631) (lf 7986798631)) (lf 3285391))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 1826967) (lf 1134992876326617116) (lf 1826967) (lf 1826967)) (node (lf 1876165) (lf 16376389748) (lf 1876165) (lf 1876165)) (lf 7986896979)) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1053937981860438154) (lf 11543642156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12470512453668770955282) (lf 108860778528776) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 136905775456441)) (node (node (lf 83572884127876) (lf 1116978477548142608) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107957911) (lf 14362001486) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 93469628776486) (lf 778331) (lf 778331)) (lf 9445872513900345000124)) (node (node (lf 12550643867) (lf 100065759117336) (lf 12550643867) (lf 12550643867)) (node (lf 8389107771) (lf 1004393986301149204) (lf 8389107771) (lf 8389107771)) (node (lf 62129454227497) (lf 129755526299716) (lf 62129454227497) (lf 62129454227497)) (lf 3408145))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 12953329817) (lf 1116992771199516712) (lf 12953329817) (lf 12953329817)) (node (lf 15637995657) (lf 1004413780195098684) (lf 15637995657) (lf 15637995657)) (lf 8389566579)) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 15906218125) (lf 95663954706478) (lf 15906218125) (lf 15906218125)) (node (lf 119311441748167) (lf 107761535320076) (lf 119311441748167) (lf 119311441748167)) (lf 9445854496202495295672)) (node (node (lf 12282159251) (lf 94564442800144) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 138553095848026) (lf 35737953558569) (lf 35737953558569)) (node (lf 876579) (lf 103365502009386) (lf 876579) (lf 876579)) (lf 2056439)) (node (node (lf 51129237020685) (lf 136349643374616) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 860285396503117862) (lf 139101174472891) (lf 139101174472891)) (node (lf 8255266891) (lf 120960775323736) (lf 8255266891) (lf 8255266891)) (lf 3490077))) (node (node (node (lf 9740061028098481635332) (lf 3440993) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 56628540203047) (lf 14362001448) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772377291) (lf 1004423676470984774) (lf 15772377291) (lf 15772377291)) (lf 8121147447)) (node (node (lf 1224996691971768328) (lf 548904) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3959873587) (lf 1116992771199860790) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 9003074034455920082956) (lf 16711884953) (lf 16711884953)) (lf 16846250203)) (node (node (lf 84628054144109948558278664) (lf 786448) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136902151184567) (lf 134155384815679) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852630117) (lf 108863597101106) (lf 7852630117) (lf 7852630117)) (lf 8658034801)) (node (node (lf 121506840682645) (lf 1134992876326158364) (lf 121506840682645) (lf 121506840682645)) (node (lf 516143) (lf 1004406082405629994) (lf 516143) (lf 516143)) (node (lf 68727060930661) (lf 8707709977384637136946) (lf 68727060930661) (lf 68727060930661)) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 864776897878818844) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 14966931530) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 9003074065242245660740) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 32438747504683) (lf 864785691690139692) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970471896088716) (lf 6789032397843495747592) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 66528306077753)) (node (node (lf 1220629) (lf 10200743952) (lf 1220629) (lf 1220629)) (node (lf 7852204053) (lf 117660629778496) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057755) (lf 8117369114535909539860) (lf 68725987057755) (lf 68725987057755)) (lf 139105067245757)) (node (node (lf 7969822190145161576584) (lf 10200875032) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260109979) (lf 14966423564) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638257863) (lf 115461338054716) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 2214830105) (lf 837764092583575592) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 1099000916571226162) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7718199347)) (node (node (lf 95118293049483) (lf 3539321) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538124898317) (lf 9150548925446248644652) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361344659) (lf 120955406614536) (lf 133605361344659) (lf 133605361344659)) (lf 136905641238745)) (node (node (lf 1677910035) (lf 105557411561488) (lf 1677910035) (lf 1677910035)) (node (lf 100617327796375) (lf 16643981390) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 107763280150566) (lf 1827031) (lf 1827031)) (lf 1056891)) (node (node (lf 12550627467) (lf 864774696573861912) (lf 12550627467) (lf 12550627467)) (node (lf 4362575917) (lf 14966489108) (lf 4362575917) (lf 4362575917)) (node (lf 13282196222757368004648) (lf 118760544075846) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3162451) (lf 11208417415) (lf 11208417415)) (node (lf 417827) (lf 12482723880) (lf 417827) (lf 417827)) (node (lf 14564237449) (lf 1062972120223285308) (lf 14564237449) (lf 14564237449)) (lf 13724936103172250681444)) (node (node (lf 5301723143) (lf 864774695634100248) (lf 5301723143) (lf 5301723143)) (node (lf 11142328850567594852390) (lf 11677859886) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061472918) (lf 118756651761676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389615675)) (node (node (lf 14429905047) (lf 864793387331960848) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 16643981424) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 118758665027626) (lf 1925349) (lf 1925349)) (lf 2023663)) (node (node (lf 85837127537679366701088780) (lf 83570400690200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557073053) (lf 1004406082137194534) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040960235) (lf 127558113624156) (lf 16040960235) (lf 16040960235)) (lf 3473695))) (node (node (node (lf 10268778629) (lf 3539297) (lf 10268778629) (lf 10268778629)) (node (lf 100617059360903) (lf 16643981352) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810635) (lf 1004421477716131914) (lf 1810635) (lf 1810635)) (lf 7986667575)) (node (node (lf 5570207763) (lf 6442999848) (lf 5570207763) (lf 5570207763)) (node (lf 92487031319406406267060242) (lf 105565599039546) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133398278171) (lf 101165002326036) (lf 51133398278171) (lf 51133398278171)) (lf 2072701)) (node (node (lf 84628054252200188107194376) (lf 117654187327504) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136352328261814) (lf 12818907144) (lf 136352328261814) (lf 136352328261814)) (node (lf 16443580645) (lf 127555295051826) (lf 16443580645) (lf 16443580645)) (lf 8657969217)) (node (node (lf 103914386137229) (lf 9297933718055750565916) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 1004423674591936554) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314407980) (lf 8560136028093227171896) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3457325))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 155653) (lf 155653)) (node (lf 8117288054694580748428) (lf 9297978754052024352796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601568) (lf 14966734898) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980484325) (lf 9002893916859104002108) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885787659) (lf 3309923) (lf 2885787659) (lf 2885787659)) (node (lf 126455515504774) (lf 136347495694376) (lf 126455515504774) (lf 126455515504774)) (node (lf 13624713357) (lf 1004423677276291154) (lf 13624713357) (lf 13624713357)) (lf 16577880279)) (node (node (lf 5570453523) (lf 105558351282211) (lf 5570453523) (lf 5570453523)) (node (lf 133053122240658) (lf 119859250413626) (lf 133053122240658) (lf 133053122240658)) (node (lf 67626072694811) (lf 115458653700116) (lf 67626072694811) (lf 67626072694811)) (lf 70926889492573)) (node (node (lf 88520954912905) (lf 138546787516432) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487979) (lf 1004411577682149384) (lf 33539064487979) (lf 33539064487979)) (node (lf 2007269) (lf 108863999754296) (lf 2007269) (lf 2007269)) (lf 141304157634752))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 1826977) (lf 119857237147676) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 15570821224) (lf 1728707) (lf 1728707)) (lf 13577380161132323242088)) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 9150449846254446313516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920488879339945998) (lf 8117233999950018412552) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 113643749955258445950943288)) (node (node (lf 1677893637) (lf 783712100156669968) (lf 1677893637) (lf 1677893637)) (node (lf 1387172460931514388) (lf 138551351017536) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 16980353243) (lf 7969840197942238478356) (lf 16980353243) (lf 16980353243)) (lf 141304224522429)) (node (node (lf 6107144219) (lf 774702704026288152) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 1004413776973873164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 134153036005436) (lf 15503777959) (lf 15503777959)) (lf 3326217))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (node (lf 4362346521) (lf 1135001672419213352) (lf 4362346521) (lf 4362346521)) (node (lf 1630405) (lf 1004418177973239864) (lf 1630405) (lf 1630405)) (lf 16577880243)) (node (node (lf 11610988677) (lf 3391869) (lf 11610988677) (lf 11610988677)) (node (lf 1351139265865949226) (lf 100067235512366) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 8929206034056095482002) (lf 81373255860236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 141303956054201)) (node (node (lf 5838659603) (lf 6442778640) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 14362083414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 127554489745446) (lf 843877) (lf 843877)) (lf 909375)) (node (node (lf 51129237069845) (lf 9150449835259330035736) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311901) (lf 1004411578487455764) (lf 68723839311901) (lf 68723839311901)) (node (lf 136355080093924) (lf 127556905664586) (lf 136355080093924) (lf 136355080093924)) (lf 3408153))) (node (node (node (lf 22541129293831) (lf 3277145) (lf 22541129293831) (lf 22541129293831)) (node (lf 15302230148) (lf 12885426216) (lf 15302230148) (lf 15302230148)) (node (lf 15638143113) (lf 1004421477313478724) (lf 15638143113) (lf 15638143113)) (lf 138555110105330)) (node (node (lf 9346855575561) (lf 10469269532) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971407) (lf 105565330604086) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882073) (lf 6936777489418304241676) (lf 66526426882073) (lf 66526426882073)) (lf 114248065300118170422165562)) (node (node (lf 18143619751945) (lf 105559559241744) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639529) (lf 1135026961187078234) (lf 8120639529) (lf 8120639529)) (node (lf 1990891) (lf 8560118005998136262698) (lf 1990891) (lf 1990891)) (lf 1827007)) (node (node (lf 86322065875085) (lf 837755296490520604) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898730668) (lf 1004421475300212774) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16846250187) (lf 134156257230956) (lf 16846250187) (lf 16846250187)) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 8117414157133615890572) (lf 837755300114546716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 12616982588) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1957999) (lf 8707854098070271393852) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 3228009) (lf 2885902347) (lf 2885902347)) (node (lf 57728185999399) (lf 95669054717996) (lf 57728185999399) (lf 57728185999399)) (node (lf 1941701) (lf 1062972122102333528) (lf 1941701) (lf 1941701)) (lf 16577650871)) (node (node (lf 14161191059) (lf 105560632983587) (lf 14161191059) (lf 14161191059)) (node (lf 3825623061) (lf 138550948364346) (lf 3825623061) (lf 3825623061)) (node (lf 120410684874907) (lf 129752305074196) (lf 120410684874907) (lf 120410684874907)) (lf 68727329235005)) (node (node (lf 119309428007061) (lf 85772107743256) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558541550600218) (lf 1004423672310235144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986815079) (lf 120958627840056) (lf 7986815079) (lf 7986815079)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 1826971) (lf 138548935098396) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 15839518828) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1990771)) (node (node (lf 24740152582149) (lf 3309941) (lf 24740152582149) (lf 24740152582149)) (node (lf 129205167038635) (lf 117659287601196) (lf 129205167038635) (lf 129205167038635)) (node (lf 63227757748243) (lf 101164197019656) (lf 63227757748243) (lf 63227757748243)) (lf 136905775554777)) (node (node (lf 702645114753925252) (lf 10469212176) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 1116998268757999680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 8117450179329202356244) (lf 138553297944732) (lf 138553297944732)) (lf 139104127525053)) (node (node (lf 6107389979) (lf 9150359763266782461976) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 1062972117002059788) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129454243881) (lf 118760409858116) (lf 62129454243881) (lf 62129454243881)) (lf 3293453))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 6510092321) (lf 12214255656) (lf 6510092321) (lf 6510092321)) (node (lf 1908935) (lf 1062972119954849848) (lf 1908935) (lf 1908935)) (lf 2007157)) (node (node (lf 1140973579) (lf 3408255) (lf 1140973579) (lf 1140973579)) (node (lf 15906218155) (lf 864786793483468846) (lf 15906218155) (lf 15906218155)) (node (lf 65426781003847) (lf 97865930522636) (lf 65426781003847) (lf 65426781003847)) (lf 9445854497302812229816)) (node (node (lf 10268893319) (lf 864785690750451728) (lf 10268893319) (lf 10268893319)) (node (lf 3825655849) (lf 14630518874) (lf 3825655849) (lf 3825655849)) (node (lf 843843) (lf 7305793449980110340134) (lf 843843) (lf 843843)) (lf 2105583)) (node (node (lf 33537319477261) (lf 119856968712216) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570745373) (lf 1004396186532397094) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315742795) (lf 127557442535506) (lf 7315742795) (lf 7315742795)) (lf 3375389))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239321546759) (lf 639016) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081278475) (lf 1004413780866187334) (lf 50033081278475) (lf 50033081278475)) (lf 2023543)) (node (node (lf 1224988445433233416) (lf 102258474024995) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1071961176664260750) (lf 12214599734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711885015) (lf 9002857861673805905932) (lf 16711885015) (lf 16711885015)) (lf 16980598971)) (node (node (lf 31338296188937) (lf 638992) (lf 31338296188937) (lf 31338296188937)) (node (lf 66524816023577) (lf 1826879) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315726437) (lf 101167015591986) (lf 7315726437) (lf 7315726437)) (lf 8658067569)) (node (node (lf 121506572230797) (lf 85768349745180) (lf 121506572230797) (lf 121506572230797)) (node (lf 532543) (lf 1099000915765919782) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 7231970451485188653106) (lf 1941613) (lf 1941613)) (lf 3522857)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 221207) (lf 105563585773596) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 13154902084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584210991) (lf 7969903274725300846660) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 3195245) (lf 10403029131) (lf 10403029131)) (node (lf 1333122668064743462) (lf 9297978762848117375020) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1941645) (lf 1099008066416705644) (lf 1941645) (lf 1941645)) (lf 66528440295481)) (node (node (lf 14161240211) (lf 16643981347) (lf 14161240211) (lf 14161240211)) (node (lf 7852154901) (lf 981890277923471424) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029609626) (lf 7231925398996240449556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672121417788)) (node (node (lf 7969714099905612644488) (lf 819738698689347608) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399583387) (lf 1004393985764278284) (lf 103916399583387) (lf 103916399583387)) (node (lf 6912794663) (lf 107764756545596) (lf 6912794663) (lf 6912794663)) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 1826959) (lf 1134992876326748188) (lf 1826959) (lf 1826959)) (node (lf 1613957) (lf 1004410480989077554) (lf 1613957) (lf 1613957)) (lf 7986896947)) (node (node (lf 9887652997286160605194) (lf 3424633) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1053944578930204810) (lf 136350985551916) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605361377491) (lf 111059801817096) (lf 133605361377491) (lf 133605361377491)) (lf 141303956283625)) (node (node (lf 85771907383428) (lf 1134992876326060048) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669491) (lf 14630469710) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 97867675353126) (lf 778327) (lf 778327)) (lf 9445872513899808129212)) (node (node (lf 14698127515) (lf 9150404799263056248856) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 1004396185324437524) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642281) (lf 134153572876356) (lf 66528037642281) (lf 66528037642281)) (lf 3440913))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 105563922071704) (lf 1135007169977434152) (lf 105563922071704) (lf 105563922071704)) (node (lf 1777861) (lf 1004418178241675324) (lf 1777861) (lf 1777861)) (lf 8389599349)) (node (node (lf 3154239499) (lf 3539327) (lf 3154239499) (lf 3154239499)) (node (lf 1062952877763674252) (lf 117659421818926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076798002144061571270) (lf 108861046964236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056315)) (node (node (lf 14429642899) (lf 864786790262095888) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 917600) (lf 66524816023607) (lf 66524816023607)) (node (lf 942115) (lf 107763548586026) (lf 942115) (lf 942115)) (lf 2056431)) (node (node (lf 51131384569877) (lf 138548666662936) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399599773) (lf 1004400584578973734) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255266859) (lf 127557845188696) (lf 8255266859) (lf 8255266859)) (lf 3522845))) (node (node (node (lf 9740061028098951421958) (lf 3473761) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88859811084653856798556166) (lf 14630469672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 1062972120894373958) (lf 14698504331) (lf 14698504331)) (lf 7986896983)) (node (node (lf 1204243) (lf 117653515862051) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 1135007169977909302) (lf 3691405331) (lf 3691405331)) (node (lf 136354006220952) (lf 91269397528596) (lf 136354006220952) (lf 136354006220952)) (lf 16846250171)) (node (node (lf 84628054252200188107210772) (lf 917520) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136901614297241) (lf 1004379691844468744) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693637) (lf 111062620389426) (lf 7315693637) (lf 7315693637)) (lf 8658034785)) (node (node (lf 103914654638221) (lf 6862963500321660567580) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581247) (lf 1004410480452206634) (lf 1581247) (lf 1581247)) (node (lf 68727060930605) (lf 9002857882564526833714) (lf 68727060930605) (lf 68727060930605)) (lf 3309867)))) (node (node (node (node (lf 1204363) (lf 3473723) (lf 1204363) (lf 1204363)) (node (lf 1319067) (lf 9298023790048298139676) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 14966997074) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 9003002018643323879512) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 32438613270539) (lf 105564659515436) (lf 32438613270539) (lf 32438613270539)) (node (lf 61028197556295) (lf 6936606350433440595976) (lf 61028197556295) (lf 61028197556295)) (lf 66528305946681)) (node (node (lf 15944596496403) (lf 963853888912556048) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852236821) (lf 119859653066816) (lf 7852236821) (lf 7852236821)) (node (lf 53332555816989) (lf 6936804515414115024916) (lf 53332555816989) (lf 53332555816989)) (lf 139105067049149)) (node (node (lf 7969822190145161560200) (lf 83569326489624) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7010609527555859234970) (lf 1004400582834143244) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257831) (lf 118759872987196) (lf 15638257831) (lf 15638257831)) (lf 3178761))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 2214830097) (lf 864785690750451752) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 1004406083345154104) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577896691)) (node (node (lf 10537246859) (lf 3187075) (lf 10537246859) (lf 10537246859)) (node (lf 59927477723179) (lf 981879283209945132) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970954113218) (lf 127552476479496) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 136905641238713)) (node (node (lf 1677910023) (lf 5234819088) (lf 1677910023) (lf 1677910023)) (node (lf 135801968320663) (lf 16912449614) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944728738600517664) (lf 108862791794726) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 1056879)) (node (node (lf 14698111115) (lf 105563317338136) (lf 14698111115) (lf 14698111115)) (node (lf 4362575901) (lf 1004400583371014164) (lf 4362575901) (lf 4362575901)) (node (lf 13282196226605860044840) (lf 120959567364166) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3277139) (lf 13355901063) (lf 13355901063)) (node (lf 1409156) (lf 963872580610506792) (lf 1409156) (lf 1409156)) (node (lf 15637979273) (lf 1099000917242314812) (lf 15637979273) (lf 15637979273)) (lf 139104933028083)) (node (node (lf 5301985295) (lf 10201096216) (lf 5301985295) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 136351119769646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 120955675049996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255332411)) (node (node (lf 1253401) (lf 12482723856) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 16912449648) (lf 4362543145) (lf 4362543145)) (node (lf 1990885) (lf 120957688315946) (lf 1990885) (lf 1990885)) (lf 2023647)) (node (node (lf 85837127663781805736280084) (lf 1134990677303361560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472877) (lf 1004410480183771174) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846266603) (lf 129757136912476) (lf 16846266603) (lf 16846266603)) (lf 3490079))) (node (node (node (lf 83572078723204) (lf 3162467) (lf 83572078723204) (lf 83572078723204)) (node (lf 127005875364007) (lf 16912449576) (lf 127005875364007) (lf 127005875364007)) (node (lf 1941707) (lf 1004423676739420234) (lf 1941707) (lf 1941707)) (lf 16712130803)) (node (node (lf 3422740499) (lf 138546786926627) (lf 3422740499) (lf 3422740499)) (node (lf 102816619585683) (lf 8043645209526441345082) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978123) (lf 103364025614356) (lf 67626206978123) (lf 67626206978123)) (lf 68727732084845)) (node (node (lf 84122774184073) (lf 1117010363385823248) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120780440) (lf 14966390792) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1908965) (lf 129754318340146) (lf 1908965) (lf 1908965)) (lf 8657838145)) (node (node (lf 121506572181645) (lf 95667980976156) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 1062972119015325738) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 9002857885863061717048) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359023))))) (node (node (node (node (node (lf 90119) (lf 3162419) (lf 90119) (lf 90119)) (node (lf 8117414157133615939732) (lf 7084387479601361141788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705568800) (lf 12348547128) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676909) (lf 7748542341442337062972) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033271307) (lf 3342691) (lf 5033271307) (lf 5033271307)) (node (lf 126456052375686) (lf 138546787385384) (lf 126456052375686) (lf 126456052375686)) (node (lf 15906611403) (lf 1062972121699680338) (lf 15906611403) (lf 15906611403)) (lf 16577880247)) (node (node (lf 10134659219) (lf 105558351306816) (lf 10134659219) (lf 10134659219)) (node (lf 133053390676114) (lf 12483035194) (lf 133053390676114) (lf 133053390676114)) (node (lf 104576584825608357357961242) (lf 118757188632596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926889361469)) (node (node (lf 101715631349909) (lf 1135043453861691408) (lf 101715631349909) (lf 101715631349909)) (node (lf 94902964506261946789871642) (lf 1004413776705437704) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876165) (lf 111063023042616) (lf 1876165) (lf 1876165)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 1269911) (lf 10469769244) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 15570108511) (lf 1613893) (lf 1613893)) (lf 13577380161132323242088)) (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816082665643) (lf 9298023798844391161900) (lf 102816082665643) (lf 102816082665643)) (node (lf 12322920488879339913230) (lf 91268592222216) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 113643749955258445950812216)) (node (node (lf 10182728842672787832836) (lf 819740897712504848) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 981890279399964736) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 8117414150532183326740) (lf 14832853149) (lf 14832853149)) (lf 139104664527069)) (node (node (lf 3959644179) (lf 94568200896536) (lf 3959644179) (lf 3959644179)) (node (lf 1548349) (lf 1004418175020449804) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 108864805060676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178765))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (node (lf 6509830169) (lf 11677319208) (lf 6509830169) (lf 6509830169)) (node (lf 14564253893) (lf 972882535221231672) (lf 14564253893) (lf 14564253893)) (lf 16846315731)) (node (node (lf 11611119757) (lf 3416479) (lf 11611119757) (lf 11611119757)) (node (lf 1351139265865949196) (lf 102266258800686) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1761367) (lf 6567707499954620760076) (lf 1761367) (lf 1761367)) (lf 136904835801273)) (node (node (lf 5838921751) (lf 136347495235600) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 14362214486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 129753513033766) (lf 876645) (lf 876645)) (lf 115457138689183988937637950)) (node (node (lf 33537051025421) (lf 9298023787849274884120) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 1004423673115541524) (lf 4094009373) (lf 4094009373)) (node (lf 1925227) (lf 129755928952906) (lf 1925227) (lf 1925227)) (lf 3424537))) (node (node (node (lf 22541666164743) (lf 3359067) (lf 22541666164743) (lf 22541666164743)) (node (lf 1368103) (lf 105559559241768) (lf 1368103) (lf 1368103)) (node (lf 1044953874094915720) (lf 1004423676336767044) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 136355885498596)) (node (node (lf 18143082815497) (lf 10469531676) (lf 18143082815497) (lf 18143082815497)) (node (lf 131403384938639) (lf 8043645207327418089526) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769369) (lf 8707664920497642422284) (lf 66526963769369) (lf 66526963769369)) (lf 16980599027)) (node (node (lf 31337759285257) (lf 105560632983568) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639513) (lf 136347495825504) (lf 8120639513) (lf 8120639513)) (node (lf 1990851) (lf 7969876238833885413418) (lf 1990851) (lf 1990851)) (lf 9445859000902036996286)) (node (node (lf 103914386186389) (lf 864776894657396764) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135012671898730652) (lf 1004423674323501094) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846250155) (lf 6936804531906789441586) (lf 16846250155) (lf 16846250155)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270363) (lf 9150422815860589019164) (lf 270363) (lf 270363)) (node (lf 1153027620231151800) (lf 12819333180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584211051) (lf 9003056046445689634876) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033385995) (lf 3309929) (lf 5033385995) (lf 5033385995)) (node (lf 57727112241161) (lf 7084369473998944649260) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613965) (lf 1099000919121363032) (lf 1613965) (lf 1613965)) (lf 2039929)) (node (node (lf 12013723795) (lf 105560633008192) (lf 12013723795) (lf 12013723795)) (node (lf 7852204083) (lf 1135009369001033786) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029675210) (lf 134150351650836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68726792364093)) (node (node (lf 101715631349897) (lf 702645112269930520) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399648939) (lf 1062972116733624328) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274567) (lf 127555697705016) (lf 7047274567) (lf 7047274567)) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 1237135) (lf 963856089681149980) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 16375513151) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7852679251)) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816082649227) (lf 119858310889516) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 103363220307976) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 136905775554745)) (node (node (lf 702645114753925252) (lf 85768349646864) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407757334) (lf 1135012667536048192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 8117459186528457113620) (lf 1826911) (lf 1826911)) (lf 9445872513900345131228)) (node (node (lf 10537361555) (lf 7084333434206809341976) (lf 10537361555) (lf 10537361555)) (node (lf 4094124077) (lf 1099000914021089292) (lf 4094124077) (lf 4094124077)) (node (lf 66527500754985) (lf 120959433146436) (lf 66527500754985) (lf 66527500754985)) (lf 3326221))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9597689991) (lf 9597689991)) (node (lf 10805813401) (lf 963870381587218472) (lf 10805813401) (lf 10805813401)) (node (lf 1630345) (lf 1099000916973879352) (lf 1630345) (lf 1630345)) (lf 68727597867123)) (node (node (lf 1140973575) (lf 3441023) (lf 1140973575) (lf 1140973575)) (node (lf 12684992653) (lf 9298023799943902789678) (lf 12684992653) (lf 12684992653)) (node (lf 47834326425623) (lf 101164465455116) (lf 47834326425623) (lf 47834326425623)) (lf 9187586568371679461560)) (node (node (lf 12282175639) (lf 11543085072) (lf 12282175639) (lf 12282175639)) (node (lf 3825655833) (lf 14630649946) (lf 3825655833) (lf 3825655833)) (node (lf 843811) (lf 97867943788586) (lf 843811) (lf 843811)) (lf 2105567)) (node (node (lf 51129505521677) (lf 10201333784) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187757) (lf 11140587558) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315742763) (lf 129756465823826) (lf 7315742763) (lf 7315742763)) (lf 3391773))) (node (node (node (lf 9739988966106397196292) (lf 3375457) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540153895) (lf 6443089960) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328513094792527882) (lf 1004418178912763974) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147507)) (node (node (lf 1224996691971784716) (lf 102259078152232) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1071961176664227982) (lf 12214730806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564384921) (lf 9002956940865608237068) (lf 14564384921) (lf 14564384921)) (lf 16846315739)) (node (node (lf 48932092846089) (lf 14362001424) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279021593) (lf 122608834625599) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 103366038880306) (lf 7852597349) (lf 7852597349)) (lf 8658067553)) (node (node (lf 121508719730843) (lf 85769423487004) (lf 121508719730843) (lf 121508719730843)) (node (lf 516155) (lf 14966669354) (lf 516155) (lf 516155)) (node (lf 68727060930667) (lf 7969840214434912895026) (lf 68727060930667) (lf 68727060930667)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 221199) (lf 8043645193033766928412) (lf 221199) (lf 221199)) (node (lf 565315) (lf 14966882372) (lf 565315) (lf 565315)) (node (lf 7449960527) (lf 8707908145663846449220) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 1333122668064743432) (lf 7084387488397454164012) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 15906611397) (lf 5460866824533992112136) (lf 15906611397) (lf 15906611397)) (lf 70926621122665)) (node (node (lf 14161436819) (lf 702645106632753168) (lf 14161436819) (lf 14161436819)) (node (lf 4094107669) (lf 105560633098304) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956382669815962) (lf 7453286327881157722132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792886373586534460)) (node (node (lf 7969822190145161576596) (lf 837753097467265048) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001394393259) (lf 9395757068) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040927463) (lf 108864268189756) (lf 16040927463) (lf 16040927463)) (lf 3318163))) (node (node (node (lf 1155205) (lf 3227973) (lf 1155205) (lf 1155205)) (node (lf 8191210140627507527822) (lf 9298275991627431346204) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1004411580500721714) (lf 1630279) (lf 1630279)) (lf 8255332435)) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1053944579064422538) (lf 138550008840236) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 115457848393736) (lf 120410953375891) (lf 120410953375891)) (lf 141303956283609)) (node (node (lf 85772108734596) (lf 100059182333968) (lf 85772108734596) (lf 85772108734596)) (node (lf 101717107859607) (lf 786510) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 101166210285606) (lf 778319) (lf 778319)) (lf 9335178535360133824700)) (node (node (lf 12550627475) (lf 7084387477402337886232) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 9932627988) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282196226605860044900) (lf 111063962566726) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 319523) (lf 864793387331960872) (lf 319523) (lf 319523)) (node (lf 1908933) (lf 1004421476776607804) (lf 1908933) (lf 1908933)) (lf 8121131109)) (node (node (lf 5301723147) (lf 105557411520528) (lf 5301723147) (lf 5301723147)) (node (lf 1433647) (lf 119858445107246) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 111060070252556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8389615731)) (node (node (lf 12282159239) (lf 11677319184) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 16643981408) (lf 31339772715033) (lf 31339772715033)) (node (lf 106994141370981130044981282) (lf 108863060230186) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056415)) (node (node (lf 51131384569869) (lf 981868288093667352) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 860288695038050342) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181262891) (lf 129756868477016) (lf 7181262891) (lf 7181262891)) (lf 3359007))) (node (node (node (lf 9740061028098951421956) (lf 3490145) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 88859811120682653817520134) (lf 786472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 1099000917913403462) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7986896951)) (node (node (lf 1543675923) (lf 117653516083240) (lf 1543675923) (lf 1543675923)) (node (lf 7718002739) (lf 9298276005921082507318) (lf 7718002739) (lf 7718002739)) (node (lf 1794139) (lf 93468420816916) (lf 1794139) (lf 1794139)) (lf 16846119099)) (node (node (lf 84628054252196339615170568) (lf 16643981328) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136902151184537) (lf 1004384089891045384) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852564549) (lf 118759201898546) (lf 7852564549) (lf 7852564549)) (lf 8658034753)) (node (node (lf 121506840682637) (lf 7084324429206577840156) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 1004413778987139114) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408036) (lf 8707854092572713254962) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326251)))) (node (node (node (node (lf 873778601320824964) (lf 3506491) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1319063) (lf 10469621788) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 14967046232) (lf 1614019) (lf 1614019)) (node (lf 131407344877742) (lf 8707908156658962727000) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 58827831877675) (lf 8043645201829859950636) (lf 58827831877675) (lf 58827831877675)) (node (lf 43435743043599) (lf 8117197971152999383048) (lf 43435743043599) (lf 43435743043599)) (lf 70926621024345)) (node (node (lf 1677893651) (lf 83569326358544) (lf 1677893651) (lf 1677893651)) (node (lf 1387141674337452052) (lf 12885688384) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 68725718605853) (lf 8560117993903508357140) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719069)) (node (node (lf 1269787) (lf 1116976278524985368) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1004403881369075724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 120958896275516) (lf 16040911047) (lf 16040911047)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 4362346525) (lf 11543085096) (lf 4362346525) (lf 4362346525)) (node (lf 15503909063) (lf 1004410481391730744) (lf 15503909063) (lf 15503909063)) (lf 16846332147)) (node (node (lf 11610988683) (lf 3219847) (lf 11610988683) (lf 11610988683)) (node (lf 59926403964941) (lf 94565516967980) (lf 59926403964941) (lf 59926403964941)) (node (lf 981902380672499858) (lf 129751499767816) (lf 981902380672499858) (lf 981902380672499858)) (lf 136905641107641)) (node (node (lf 3691192343) (lf 327696) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 119853210615886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537184) (lf 115459861659686) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 1007735)) (node (node (lf 14698373275) (lf 8043645190834743672856) (lf 14698373275) (lf 14698373275)) (node (lf 8389140541) (lf 1004403881905946644) (lf 8389140541) (lf 8389140541)) (node (lf 13282196226605860028456) (lf 129755660517446) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 1867948) (lf 102261024309288) (lf 1867948) (lf 1867948)) (node (lf 1908953) (lf 1004411581708681284) (lf 1908953) (lf 1908953)) (lf 139104933028069)) (node (node (lf 11745222795) (lf 13087473688) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 138550143057966) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1777753) (lf 127552744914956) (lf 1777753) (lf 1777753)) (lf 8255266907)) (node (node (lf 13745439023113) (lf 1116994970222805008) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 138555109113976) (lf 4362543129) (lf 4362543129)) (node (lf 1876163) (lf 127554758180906) (lf 1876163) (lf 1876163)) (lf 2023615)) (node (node (lf 85837127663781805736280076) (lf 1116976278525575192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 1004411579695415334) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726091) (lf 134155183489116) (lf 15906726091) (lf 15906726091)) (lf 3522847))) (node (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 127005875298439) (lf 117654187327528) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663117) (lf 1062972121162809418) (lf 1663117) (lf 1663117)) (lf 16712130791)) (node (node (lf 5570224147) (lf 138546787147816) (lf 5570224147) (lf 5570224147)) (node (lf 133603213631667) (lf 864793389479493690) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398212635) (lf 107762072190996) (lf 51133398212635) (lf 51133398212635)) (lf 68727732019293)) (node (node (lf 101715094462613) (lf 1135024762163740688) (lf 101715094462613) (lf 101715094462613)) (node (lf 136351858475160) (lf 1004403881100640264) (lf 136351858475160) (lf 136351858475160)) (node (lf 16443613413) (lf 134152364916786) (lf 16443613413) (lf 16443613413)) (lf 17249050873)) (node (node (lf 121508719730837) (lf 100066027552796) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806208975238779568160) (lf 1099000916034355242) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314358828) (lf 8707908139066776682552) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440943))))))
set_option maxRecDepth 524288 in
private def p27926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bae1288eea9d0714ec7414e8b87f23a2a7c0c1751eff21cc3e3c8b70f8d19ae11e80af0cd6085c0ec42ed85020a1c2d082ec9efb1fcc143859d08cd3dee2ac857d0da60a127bcc10d0fd23c047684f77805a3a527bac57b0b8a3dce2b186628fd722dc3f54813916e204a7b8c1b304053dbe1408283002215641314f6d907622b27b5c25108253da612984129ecf015c7b182848da7014c36942e78ece0b9c11b4f6580be16942214f6381c2037c00f4f6187f21a0c0a783429ebf14c43be853e9ebb34246cf81d119b9130621284c09eb705447a74f5980220a1a7abc1a303b91f56120887b03ba20c43ea45438a62150a64fc3f9029e0cfa64ec873116b22dc45a4c97993a327c0ea81d7192d327e65281d1193d330e2ce85c4993b328c64e81d319853d56029803100f939062c38e409ea71d2c3a9872e8983192c2604f51836202ec1014f4f8a761a2421f84da8983045c2604f4d94f6274c036897684c300dc169826087430fdc1d04f4b843a089c0c94f498066014c03e4f478b9e02142ab82a3110e1fde41187f69e8b089411981929e87006c03e4f418a7613d279fc053050d3cf629c853b09793cee2d185a10ecd3ce6153839e9e6f093c0c94b0b94562c2c1d58b229e6b109408684c09e671bb41d04f318b9e096415e8e989e5f1e042084f2d884a1302795c58f008e16ec0398f29911e1e8e43687a29e4f16741414e718c561ff673887fc9e4b034416f43a387ee0e8a791c3f70dda0e8a790c1b304113c7e3b586550e250bbe1fd82ee9e3b0fd4128840c9e3716141324ccb9996334415e8ce09e33095c02282789e2f15c42dd4f1585d63c4e30e861b0ad13c4626484e89e1f096404282a488630afc2184f0d8886119a4c8c991124202bc4d6442f8ae210ba785ccfb195a05a46c54f09807204b2783c7530e921b42782c76d0e253c0e69d828f1b613c060a884d89dff0fdc31f8643074910b6015842c9dfb087411381949df70fdc31f8643073d3be612c809105493bde1678ecc886315d42e7841704b2021401582a50fde10c241dc86d107500f62c3803d04c53bd62c286628f7f21b43df4ef3806e0972778c72b0cc93bbe41e87c190461f02720c03d04c11be62ad855d0df11fce2d28e408fcb1e0439a47b784961de4298861507e603441c1886f10ea232c45287d70ffa23243db88a31dda0b7c07780f10c5218ac14c8591008a021401185cf0ada0a943fa87f310da22bc3ca88810fca003c2ab8277028619dc10d8747033e1b541d14eed8c2a0fcc06882dc9dd70f7c774c781082510163b783ed049a0f0c2024ee78c2a17d43144ee58ee2100a771c5310ef21502770c417085b15d42164e678ae6399a76fcebb0efe1d9a76ec4210a76110a76dc6b30d861d9a76cc0910545201e45e88069daf33fc0b48dac833b00e413141998332087c0ce4ed5822e1312196c3f106591e7e3cf88349d570fb47554ed3804e10b2768c42100b2110a767c4e313a93b3601b82609d972094764c8cb0ff9076e298854103b63b1e4388ec5918e1f3a761c15103353b063bc85310c26129c75fc62b1d7b39c44284ebb8dd21b9c2b44eb98bc2187a20ac3f50f060dcc20a4eb787ea105275ac57b0d7a1712759c6150c553ac630a826905bd3abe298824d1d561504756c82d10ef21e443b4eab849a101a754c14f04a60dc40cd4ea78dc606b41c54ea58a720fdc37b87669d47192c08b8304841b18f42b4867f0ccd082e105821d04193a662ab8e990bf93a862ca804d08791e7e45f879e8da7017c23346cf8da61d2c3674e9f8e1217f274ec78910653a6e2ab8e99912622f443e4e978b9a17e274ac41708613a4e38585469d23093c0cb4e8f80660972746c42d0bfa3a2641b8897915e225a0fac1f501911fbe74487ee9d171a340ad8342908b2114744c8bd106510a620b84289d0f06140be82369d0b15dc01684309d071a340ad84d89d03090410d853f0fae232c4374e7f81e2231446387b28f7b22743de4e7d908a22f43d34e7b8d561ad43b34e798f9621e445c4e778dd6144a09bc57d04bd04c609b801502611b0604b80c88d631ac436087669ceb16742ffc3370bf7016c14345478bfe151c2fd4e6d8b9a17f23f4c109020e08da3f0c5bb1cda1f8239cc3fb05d91cde39b87490e711e6e3cd87e89ce71d1c31588c91ce3232c44f483f917a21123c4c789107d39be41f8e6d917a2222735c8bd0fdd39a642088469ccf1c2c2fe485d82a208da3c9c79310b9222e2c7843a8f1b1e344454e658b76152c32d48418f1a2102731c69919c539863cb87f49cbf17f472ec845117a224a72dc76d0c551f8e45f87e2909b33441688ce085d30fec17447978f2e213272cc7730d4d395e45e87e09cab22bc3f94e538b2216ea728c10d0269393e0798e4d90ea392e45287b69c9305540ac801e82a7055c0a9801e9c8f05340a5801e88270fd42094e458dd606d42894e4381a203c2720c05f050d38fe1e88251082538f640b88cb118538ee1f684049c73042c182466b815e03a2332c66b0aba1992574cae906c20d2c1ae8a5295d338e4574834d14d138e61a88365149538de0858e358c860c12719c21f044e0822718c24f029e066a717c56f0d36196a716c22104520822715c7510e9e015c02d82369c5300d409a442b882e10aa713c2c1057a332a712c24d0805) (q (ReplayFast.packedGroup 6 0x34442c88510f76201444f9038a08f1854068886f10ea3b2472588a320733bb481c80eea08b1d2c3a9873491371ebc44d50438d0a1d9a820c619094919163228766a07f186416e503d84a23c8281dc0391e3540e615f8628a06f00e41325035905a21dc2a150338f2e1f6a818c0c705a940be30a886f10ea3b244518eed0c520a642f682d4a05b0344077502b8a421dbc2a050298f023da2813c2a70e921d341d182291ff5409643a88a31c9621bc76480d10c2a408e75988b7051e03c2810cffb0eaa0e8a1c6c6db0719217629d885ca03f04ac094801ea03b208c44247a9816e16ec3c687a89f673ecc314501b8a863dfc0bc4f958ef23e5477c50198f1a225214dc0af05353fe63bd8ff8a02f1f1c3da50159c9a150a14dc0d1053603bc809ceed20233b243d8500f845e064a806c1530689402e06e84a6a013148480150078dee145a802c1a103b9400e12080af1df23f3443a82171c9603ba800c14f06853f063098fc09fff38ec7e980ee9ffb18547fc4ffb854e1ce27fccfd7115218a27fbc7c702e93fd60df85149fe706b4371838c9f3f077c7cf80ee9fe306b42844fef844208bc0ca4fed829e0d127f5c05305093fa614283469fcf3e542a04fe58b3a0a127f1c14102f13f862c0825e9fbf06d428a4fdd8c2612927e6c2411f993f6e0df86f70a293f6612085409faf08fc7eac77b1c753f4e3dc882c858f38ec16387fb10553f463be8e3a9f9f00cc1314fcd9df23f2e76381de9f9321dc4014fc78efa3f0c71d4fc58332053c1bd4fc39d5a15027e0c0d309493efe451862a9f7b3db42144fbb8dd61452454c82f11513ee63c388329f6f00cc7c44fb59d8a1f127d9cfab0a853ec63e5882c9f5f184c3154fad8a823eae43b88a69f53186416f47ed8fda22a27d3c2cf1de53e960788fa39db218aa7d0c0f31f3f392c3e84f9d8f2620e27cdc3cf060d3e6636c85069f2f08bc0cd4f958e2a3e4e45588709f233be47c7ce4d01e13e3641d87da8fef1fdc3ee4f8b80723e262be82629f0f36446a88d830862333a7c2c06d015e03ca7bcc2511d6d3d1e0278051046d3ce63ca87da9e4b15e42e24f1584a63ada727ce4f1df13b9e10d88849dcb03bc3148ed98f7622a2769c01900f93abe2bc8cc29d3f034c0784e8d8ede148429f4e81993232fc15f8ca89ccb337c6f082bf1abd390e45186289c4b208443d48d5822e192c18348d38022006c09a48d18e2615cc38a47b787ee1eda467c3fb1ef10b9e1fd82e6919b09647a348cb8a623a02464c4171d19231e2b78e64918b0fec78a41db8482076a460c76d1dcd22fe2b98e9e917b0fb4757442f804e10ba45bc3f31e4922be1fd8f38914b0fb4772488b882e3b4a43cc5d71db121b620c888a83eb00bc0fa440787da101a16ec3f305b90a9612c82a48547096415148578492390a2a0c5310a8110f620c843c865f0fc4197427784ae09da13ac25704e909e612b827885bf0fcc16f446f883611ba195c3f106550ca61f8832887130fbc1c442db87e60b6a150c25905410bee12d82fa90630fb4712440387da100a200c3ed08010ffe1f683fe8a6700b421544b1883a12c221dc419087512be20e84ae8a1314cc28444a58a6e12923ebc8310fad20be418882e904320c4410481590622052402c83110091fb641887ec8f7720c43dd421b90f2086a3e9c8790fa5208e43c88568f7321e43dc47cb90f21f2a0a4c8230291003e411800e8f5f208c3d747a590461e923cac86d0f291eb643687ac914722944514855914a2152400c8a510011fee45287fa901b22dc406485f916e217a455c8c7118921a646388689033231c40c480b918e202a3fcc8c70ff1220646588808f33232c3cc48679196219a428c8cb10a1205e46588169023232c408489d913a22aa432c89d10c9212645788488f5722bc3d54863917e218a3efc8bd0fbd1e1e45e878690b722f442d474791a21d1a448c8d50e8d221e4668746910b234c3a34883919e1d1a440c8c90e8d1b9646086e48bb322442ec45579106155a43fc8810aad21f643f85568fbf21f42ab47dd910e155a3edc8850aad086e3ee821a8fb31f6c10d47d78fbe086a3e1c7d904351e663eb821a82931f0c0a4400f8f32003a3cac795001d1e463c8800e8f1f1e3c007478b8f16003a3c3c787001d1f3e12085310a8221c446387cf0346077446286db0e2621bc4658817062a0e2a1c3c3ef070d0e2e1f7838a871b0fbc1c645078a66141a268c53509a1128e29b84a2894314dc25044a78a6e129a238c41b08e112ce20e84b28a7f14c429f453d8a6214f27afc24d1ebd39de29c8e769e5f0fd47974f018a763c02799c3f71e653be61258ee29d571df47554ed58bae3be2753c64b1da93a1620b8e849d430fbc7534e4588323a82294c5291c89143e01c825c85d70fec17544778a72143a211c42308ed0d061fc8340868b0fe41a2434787f20d1a25ec42509790e961fb83a4873f0fdc1cf439d87ee0e72262c425098912fe21284be89bb14ec26e44db8a76136a26cc53b09b10cfe1fc833e86870fe41a14e3f87ee38fa221c4210885130e21284c289ab14ec26a44d78a76135a207c3f5081d10461fa8410881b0fd420645178a72145a289c5390a25144629c85108a2b14e428a4f6588423d927b0c3751ec13d6e2778f5a84c316041304f3d884a3cf27c1c5850339) (ReplayFast.packedGroup 6 0x218e4318834a35f03ec3178f38a35b1dec309824923573efc20351a98ef23be48d3cfab0c551e3e3d5878e9f7f3efc41544c5821a13125cec3111739468e29d8539234546963208f3ca347043425f51a1884a3a9a8cfc5811f9d2e8e1688fe0972b2e8c7b28b94a33b0b442c09036a33728b48ccc51b1449465e37b81bf074545562ba9154a32b0ea418a8ea0a327094c1bb8eb6a3233274353518fa0ee16e28c6c57112fb1a8414685ba92f725ec4be518b8b3a45da8c4d0e90845461e2588009087946163758476a307158c1435181810e02ca8bfc41d020645f6041878688df021c237517b8b1e011c21d446f8b9a11ba8bcc5cf057e3c3a8bbc331050d45d63768730a2e7164485951718b1e16ea3c5c7e30f1545be1988304a1ab1a3486a516d855606ec1ce426f8efa1502136c25704da09bc79c516b8d7e3bc28b4c1050c7612ca8b3c57f0cd1459603f82b6a2c705a403951618b9e17f28afc6bf0ccd22ee41788baa2bb3c5c447883b0851456e3bb8406a2b31e7c039479b8f3620f28a9d153113217f28abc5cf0bf1455674a8e890bf1454e41d8e84a2a301148a0511b87ee0fe488d514f8b9e22fa8a6c08709f211c28a5c581033944f62c785b89cd339a42374bb1a27a2ec28a4c6411e59451e3848e6ca28b19042b451438f3e3a528a0c0271d2a1e7c038513f8522009c41e88350f4a1e34039835b1e2d445688a888ea27b0fe41fd8f6ea277204c3e15139820a1e1a73cce7902e944de87e87fd116d44d60238072a223057488851338022006c0995131808e059c039512f826a0f84334512d810a02ca895c5e901420ada43ec87d0b7526062e787de90871e4c421497b89ca139c4bd497d92fa24842718980a2530fe41fa8378a24f15bc34c8f2aa24b21043c551238b4a017c144512182de01ca88fc0910bae11c288ec087016d1f2e3e581748cc3190433042b187ee0fec158511b8c860c0a88cc085016d445e37d8668a22b20ec74a51138e4e1992158c09705614446347837ca21f163c886c0470879442e2c78f16a21318ec08284b097d704340994bd783820f9a5e9c4f30d992ec68818bd30ea20fe43af83f522122fac18a830f17622f5c0ce837906f6170c0c686c8a213440c5e9823104460fe41fa8f830b0a2ec4131830d00662f5c1bc837b0d7e0652883c033220b1614131510387ee0fe418183010aba440600a8262a1ff014c14050fd8c2a18a2452c3bf114943ee1f786db1101429e1108229214d43e61d681470cf60bcc1a5832d114a204441250f78ef63ffe1248ffea1eb12e426e46458c921912195c67305e60d4419550f38db61c52843c01f1ec6421a878c0dd208143be0a88194a133146c36c876f048240ac1e59098a157092c06990ab0a8543b6129840ca1d7011401380730f3e10aa874c1bf0dee144a84dc76f21353f4e7e98406a1cf068c872c6db0715438e3b7851b0a8143861ed84129c571d3471582eea0bf092c82f50df8cf6051c197481b9026206a7c9c52114f91c5e7c987168c4b21cc43a88b511461aa43a18624a1bb228c3e850db8a3e2d627e5cfcb0a7d380e339832e9bff380c6ff869d1c45380e34c86a11c0543662728b449f5f16d47d750d78bea1c5a86ac15b09b9406e123901aa1a71b647f34179848e05e2868c6710d4d06be0d78202822304540888236a19f1dd412384e7203543361fb81b3046d432e0d983a2a19306d423985149edb15dc74a8f6d0cb542560a39094a18f20644135079a0f23a52826c3d920993f461268fd09fe31b8c7f850c583663cca861c2491dda1dec7648825080d413e84881bf1fea0e8a811c881209d1f3630a80d10f9a1f447648e4b1146408a860c423093542fe069823d217b40ac85dce4d01dd3c8e0d98f22a04f1de41259026a173038413d82eea0a7414c0774161849614c407887b11c961e6443a81610a8542de01780c89f433e840ec50b58f861f1c0b850ada15a06e418050b3808a09da856cea3215a0c0a858c5e7056942be091823b03b9423684681dca15b192428950ab894a215642a8874a153031c1ea8f20a14f031c10150a585e63a82851c2f3071542860858300a13f056c26d509d82a2136a84dc53f21333e4c3894815902a22427f3c76f1fcd425e7b182eea12b19ec1965093861e3a82848c475037a14527fbc01b02593ed67da81d890a705047fb8852a11f1f5c42c5017a02e05c2846c7d3103d422e0c681309f2b17d43b78ef91f2a21d43a08e42a11315c474a47cf8a421f3a843c2a90e7121f63c6887ca067129c252858f206611c2842c47b0a2d420e0d3838aa0430f3c8105081816641fe3d7883ca0fb20f474a507b854a01143ca87f4a00b048480250798b7641de3c68834a0eb06843c3507385921ce27a3c0311e8e007a838cf4700f941be7c9853ea0db15ec333506b829e065a834c24d1f8d419e2ad85650ccd41962c2825e9feb0acc15885e91fe9418e12e825f0026156c159505b8556416a434c86910e141867e98eaaa0bf034c07750278c26034c7725021a04e0a9c209821d044240827fdc7551ff541761108412a0b70bf400f4f23854e3c8a1c6c1a30719416630a8eb10ffa18a282bc1af0362007a1c6c3b9071941560da8208a0a7392c3ec505184ce0d12827c89f0c5141360d98f22a097150c7bf817aa093160c33350398c2a))) (q (q (ReplayFast.packedGroup 6 0x3e0c64a862f0fbe171c2118019003a20f43d7883310b61e2401c825d04c60ae42ac91191dba070463a812d10961324646818b031a2e3c1488c4c895714ec2c8858f0955211641e87af225900360068845091627660158c16908b21144ec8c2c96e314ec34c8f17221616442554b6398220aec5f749d9a2962eea48acf83192921160068bbb108a306c614856d122a276401d858704c52766614856d1d2a305a48ac5cd010e1a7e29c883d106e1ebc34f48458ba22eea3eed1fd10691a7e44b80b70bfa07048e1461780623d0c09945d98b2201141478274895731d47b28be8891b07fc29c91c688d728ac0578976888b09343be84071d5a3d7a006c00d1775040e29d85910b1e2ecc7b28bc481ff2d445ab851d1455003690187dd001a03fc22a874f0eba1b243ab874f0a722d445ab851b16be123439740ff8fba480c00680ff2346115429d853902064814647410398521d5c3a785390d32320c27c848d0e5e477c64640ff9852320408180ff0d361a646218c7b039f06347a041038e9e1d7422a86c881ff03fc22a8c7a81ff468c63c853b088a31b42648b48801b1f7490180a51852468c00684170ae200ac07f810318f232043178e95106605143ef825917ee31cc24d41458a7616442c78be11eca31b2081cc290ae2468c60e802b229a211474a40ff81fe468c60e40ff8aa21f74901846b001a00ac61485710a5e3a54419883d0f12216c3d7814516e2320448a8b87095612cc00580ff0206176430b81cf0dbe039434f46dfa11e12920e7c02b039e039c05845d9a2f62d8a255cb71005615c474a88350f1a20cc72b87890a9214ec29786df09f612ac8bd8c6d1eca2f84022828f22e609d487585bb228216e43398615027e1a5c07280e71dcd12ae36f802b0ae23a54419885b0f1220f42a9841716e612ac4ec80d7010a17625b9c84b16c7112c63649d98a7612ac3e5800f18da01147b28be08bb302942ec491588c211aa2ecc617093617b42ec484b8aa215248c347cb895610e43c34145a40617342eb8145192a31cc5ff470381a6092c257d01501e1051690187dd08d600342a8802b185215c474a883310b613e425784b3028a021c8ff88350f1a20e444e883d0f5e152426f874f0eba14e4425865b0b761c34381891513b21b2c1a489cd169a0c7c12387cb101d276629c8b6313b214841b1901b00da02c248ac4f316a1212e2eb85cd18521a6c425818d189a31cc5f8484b8aa213e425980f5014a08941168f090412467424d400da34630a46308c6b18c615bc31789d7122a13e420d914d10961e5c3c987db001a12ca4ebc53b0b22163c5ee8f6518bd24562e685d718d231cc5fa446b8fba480c614874f0eba1b242358c6118d6319434c891509f2468c63149158a722d42235c75d24061d3c36487dd185215c40158e95106620f441a88371cae1e943c6889708d630e434d86990d2e31ec62489d70b222dcc5c5828f008a45cc13a8b8b005630a42b880a50b7201cc8a0813f048605d424d861512292dce018825d233e0ae48a38c8c93af14ec5f28f6513ad1a7e05985d18572143a262c53b17ca3d94638446b985211ac2c8858f240111ae6148c8f005615c474a8833107e320472188350f1a20f43d28789082e1d743a786c90a7614e461c869f0d261a846279207098a158c2e884251d4e10dc61d825b0fbe11ac5f689d788ce06247aa446b886e14e472291f109c2139423589d70312119a2e8cb731cae30a4297920118ee095c3ef85d70ba2174c44888051dba113c01f8b91051e16e40388eed04e9481e647853b0a72481664484f9169a13845a152018a762fb47b28c76987330e464091a30a72322427c8b50898b14ec29c84c49c8714ec29c85510c5a45342628c88987300ac2b887570e9e14e474a8839113a468c5a88b570a36147432d8b5f145618b4318862f0e660f648fd8c3898fb15740ce47dda4061f7248ac7c90bda390a3eec7dd0056008c633845917191f7664991a3190a18bc6148be70ade31f4043841b014a1d3c29d875d0a72481424d8c910b9a11543648c8b0d322d245a88915095613243ee9201001d4816902848d18cd481690391a3190a18bc5f3856f18fa106c74a88330fbe175c902520784b248165fd8c738b020b3481b4be78a7616442c78be71eca31ca900d20118e5480e7c18bbaa40314ec7b28be7089e01145c6507d805602dc3d7907c8bb3129441185d8a3ff13e48b451fd8f1a16da8fdc10b060d47e62c2803304c947de15f91f5a23241fc77051f3916a220a86cc4e721b147c6026859508751e463c98790a3df104c1c051ed993a1aa28f5c1ff02611f0e42f87c2a3d3050412384e30ede3e0429f51e7859e46fa8f2c0551db9478e2ba8428a3c3226441d8ee0a3bf1c245a951dd814a089411685390236074c10284f91449476e1688264a29f0afc8a751d985ee1f7a8ebc539145a47565a9851d16b1474e7c1872ea3a315d446451cf913220ec21645e98a7202842f48422a39b042c8e5c643060d472601480fb083a3bbc21651c78e5614b28e2c53923871bec29651c1899e133424f849d1dcd036e00c80c881af035c06d8786a37f161476651b98a7246e28dec53b0a7246828ddc10b026546e64e689cf0a3a26328dbc6430cd140fe06e903ea36b13cc33251b38482469c2a051b18a362d0a777ceef024d) (ReplayFast.packedGroup 6 0x16a4605807f01f61afc2a68bd10e9e08942098103044a1d3c209802d0ae23a5441e87c1070205740938c1103a22e722a7d1a5183915362c281aa8a5f0a448838b7c8a0b157413144fb8b0a457a262c2b91c8112ae6258b8d004a44c2242cc190a763d945e8442f821604d2081c33106f5035e08d807e811715647e740898b5216242c8858f01122d8c8f2807f0b22163c0448b630b123f3c883855d24020c6c18e831513b2040c04540898b1e16242d4808909be035c2d7842f1dba3062217c061044a08cc03f811b032a1d3c3ae801104c616143648f4c81af02242c785910a9a153c2c480d7011610bc5ef8edd002200fc5b78025062a05a418880f924022dc45ed85850f3a099477b8787059226040428bcc885f02242d4853b1eca137c03081cf807a119a06bc08909be01842c7859104661d3c112875d0b52035c4ec819b0da205bc35089d2828b006c18240d78112137c030858f0b2208cc3a782250eba16a45b7811b02d2065406b92010d921a644e940d78112137c030822504662dbc08d81950b22163c0b4864301ae16140a281ab806e098a0a2c3a7023608941168981040607444c440d78b22163c8de8b7916de03ec0448169004a15342a785890a76040c7b28edd16e2035c5ed803f00361e744c08787060e02141c78bcc82071d8411a8bdf18a20cc4182830300360e3c39c828881af16442c791bd16f203ec0448169004a15342a785890a763d9476e8b7117b600fc00d879d0f4a1e1c183883d071e10bc5e689d7012212140a240898b5201fc2c785910206480406b803d13ae009c5b5858d0a8a152c2c485490a5e0c5474a8833107a20dc42d87c10f4a225c04591bd16f2022407d84b1024e12cc0d287c30b5a06ac008826304ba160415c85f9095506ae76e917717bd02262c8858f0206480418a808b237a2de401e89d7004e151474a883310b6152c08f84b302ca163c2c8803d13ae040c900831d023e02245b5815f0a5e16342a580270a8a3a54419885b062a022c8de8b790962134443087d710be20d43c6858b0a9a153c27d81ab0a0614145f38787028a220c24380670d2e12ac31185be811714ec5c24089804e151474a88330b1e16442a6854f00821e1c044808b010205144c085e91f4e2fca081c58f0b22131406b81cf02061afc01e89d7004e2dac2c685450a9614ec29791a509ea2de40ae80fb1d2a20cc41e885b0f821e9425884b3024e06943e185ad0b5e2d6a3e1c07700e608f402180410f86134206bc5a900fe163c2c889d900c2046c7a281670b1e16445ca92010522131401e89d7004e2dac2a2854d0a9e14e48d28f4116f21a3c07d8e95139e27244e68833107a20d406b87c10f4a1e3409380730b7e069428e80430ef2232a5cac5a9063601fa5b7c5a900fd2dae29d8b6f1eca2daa2fbc837112e17da5c2cc371eca2f525bcc53b17c63d946374b719dba00fc0394b638a762e147b28b7893b314ec6208f6517b1260629d8b94812f025c15941cf8d7e073a425c331060501fe03f8493001a2e6a34fc24b1c9d0e1612c856d130101fe3ab874f00fe2eec8e98bbb00fe00343a78225070a27647d384130d3e3e0c42549d997562eb43848f83175d2326063813090973254649870f18b91c1600d80c71c511a7e38287090e1a2eb434f8c5a8e0b2eac648870b18b21a7e16781fb07d5177e18283a4870b2eec03f800d18520e14287448382ea3ec4201438585722e6c6168c21059e0b2c2b68c1117de0e1423f8c1a870b173c7368091112639ac41f8ed508e20e1427c8c05237a3072240cc7f09f2321a03fc00d04c22e6a006c00d0902120c5dd89d90a72177c211807f0906121c2f48c29182e422441e87af233a2d8c05b8c1103ae3082240c00d1852212c38284810e0a00342f48bb510962f1c4648bcb170e11e45e144818bd22ed42b68481178600ac34f48c990961c142c2800d0bd22ed42e782bf1852040c2b68479178600ac5b888c90c5a445a5f0c51f178b14845a645b78bde16da382c84b001a11ec382469f9d2a173c15f808500561a7a48ad0771e2d1c1601e8c290ada17a4382891517f62fd420b91a317f210b441c889d178a18bc5c74bc58bd23e0c5ff4b8f8e12196a5c5c3830861245601e8c17185200f48d18915171615b45b8862d1f06322431d843118760e0c8fd4b8b985216442c78f8324012dc620b85cf04b22cfa48ac5cf04b215b448a8417170e2f9c642862f167f3e3421649158b9e0afc12c856d18c6275c48a8c668e0b00f4614856d0bd2468c7c1870517ea318c4eb8c6718d6096415f85cf122b1074384862f1d311c162f4846917de00ac15f8b8b16e2173c15f8085005615b429785391192245474a87050dfe19bc419883d106e39ac3d7889722f20a8c88c912d0bf20fbc28f852101a2188459f901d20812dc65b88c9297170afc01591a3170e32143178914970f105c8e7914e96e3173c347856d1192245437d862d1de924562e782590ada105c74a8833106e1f7c44b85ab0bf1212e6148bc9109615bc48a484b909600ac5b8484b985200344258e9516e300f4634484b807a20d43c6883d0f5e2f2401c84ab0bd22ff429c8c69109616ec3478b71192a161481d86670572159488c842303822dce00e813496e31a3c5b8869b191a073c626484b9066468c643841d0bd22ff412c84ab0a72)) (q (ReplayFast.packedGroup 6 0xef41df8a10a43b3c342cf8466a437156c30f4a0d877a0ea45065219874a0f9a90bc6431de9025604a8093046d48561799094a42712ec289521189de4272761c4ef1d85483e27089caa41b0434096519b82b6466c1a3520b85e60e1a904c1a50435481e4048320a2bf19543ba915ea40b139c0ba5203824627fa900c65512f11b0601b86c0a03b04fc339901ca3ff208c41651fd847e0ef420151f38496150a8f6c5630aca187a73cc13f0ce639e24fac3bd075227d20abc3430682055c14241758ede048c2908174a3cb0ef454e51df843a104a8eec44b09b92ad655a8ab0a3a71dac12091ce9eff3dfc29f51cf8796473a0eec44b1d0505d611d853f10e621c43e38ec503ba05d28e7c5210caa457e8af853ea38f43ec36d83b911861c4a2cbc5970b89423662583b903464232241c35f090546e61e589f68907091409183bd090546762718aac884b109421084d4a33710943258568956b2ad44d351938dc606b428350f5a1ea269a724ce4909b546460da84c2a31f0d74452518d836a08128c3c241125522ce292851490170bcc33983211016202410a918690170c84404880b102e22cc1c5873b0d49461e4088bdaa2e7195453e515f90e621c445a88ab0d4e1cfc78f50e1a1c214f286bc4db21ae13528acc6db071141be83790f2a29f048c4f4514d8ede406a8a3c1b50a4e14523c7c78f016d39e673c86a6a2871dd42a1513782b60d1a38bc7750caa1c5a898c7df0f391c5e2908c3707961c5a88bc123145143d609189f88fab1f542a050e7848e090c4a250e19d8e153a3c5c0870f153ed60d18fb4902b0fc433d881521bd436e0918a2aa1af05542614b9d803a06c45ce50d3827e2f6a23bc51508ee06e47964fc38efa3f0c4184fb582463ed2864c7790a853ed611d8fb502e943062718b46956b139c55a509f9cd63c3a815c6fd110113960df81b7098508460ad834483c713940f541e1822640aa0bdc1e1041e078a0bbc17b042205da0eec21503b91f3e3b787cea11f3d9476882e894970d3c52540c9812a032283cc8d5068d41de292872ea09f06fc1d2504b80be0a12820cb5b13a2139c5aa50358caa46442a1502d8caa2d72815c391060d40763e38813116a2f6c0ba83150d4d402632683209ffb1dac32a86a69f8f014c02883469f0b1dd412384e70a85036e00880da95770d9c1b089a295730d7c51e49a9935613844d444e589ce139455c41eb935a2b042718aba819307ac0644f818ca63e327bdc02723a13c8e1268f22872b0e5415a4f5f8b9e47423f7cbf90fde10b27aac027008a3d368ac8e949e8b3e042a14f238efa40d44184f1780563b762c88c8e9c431a6c7104ed5956e195455a40b9a3da150a05ac0b9000602d2758d1f30d513a9e1df8a449c9f0b8c30f4e438282406a715c02b1c53463c74a4c938b9a4742648c00b016d0516198814522ed22c645886a6861315742ac833122ee006c1844c8f8ae241e2646c2472095322e11e8f84919b0afc46645678d0a159a5c7c573171d321e28d90d2990b185489b4c838eda435a640c6f7209d31fe3bd8ffc98f7161c7bd47cf87661f3a5c6c11317192dc61258b7090c314744304c798ae23dda63ac591231931ce2ba8e6c98e3147486d4c6f81c238aa636c2492059319e1e6900898cb092c7e34c6387e63ac25fcc2bf17f13166147917298a31a1487a4c4b8772439a621c3d71e4530e629390c8986f0904815442d882e10b243cc25910f120c63be88308a5314e42944bfd87ca0fac0d983a497f715c44454bf9810a173c1514bf78aee3a525f4c03903fe04d22b3c5671c92007c22084da97cf1fa409a4be58d1a427a5f1c5970b321d9a5efc25121c12f6e339832c97ab0f545e6c2a7232d2f1e2a08855094d2eb60da851297531bbc5d44bab844e087c1024ba9836a12d42938512974f1784211405980b208da5d2c0d309452e760998204972b164413a4b8d845a08ac5c4c645060d2e16122817496f308fc1248245122d2dd650a812313790c8e179832296e3034485d8ef8917b1df445e4b6f8bea1db43144b6b81a6184c2534b638e9a1d5439749d98efe1b224ebc7832325260651f806d129d232e12884109107184c8d44861834a153a3e1c24103b9153e12081de891f0f4c1ee8301002a0972081c87b105e3aaa006c1030a9e469424787c31752320c24585a9001a322c8ee847918f51f0e2a791a50f8621842458c8490c316a406b84850a9e132424585a900fe040c3e19107046614ec1128195171a05a44e547c3890a123c2a785a910c2132428c853b044a08b44418a23040a046c00687c309f211e45d24883899214ec3e1851d1689218628c848f0a9e46940818225045a16a45d3800d0236081422c811b046608940ca8b8902d246e23e1c53b0a7213245a1448f891e153a2d7c371032d162653984e114ed153e0818485086e16a488384668a5f190c3314103820600f460b44aba336289a081c103095614bc14885a90a9e01fa297c4ab020616a403f852f0a9f441c18b8b808a5f009c2428571228644c2255c52f02060d242a7854d090a15c404485a900fe441c01680fb1d2a20f441a87c10f4a1e3489885bb16ea1a3c77884ab03a60d9c093452f8a5e040e60586bf02062f442a68ef1084e1d8411a85390b0a44145d1825f0022004c1648739050a158486041038a9e) (ReplayFast.packedGroup 6 0x40844e484371362034c30c922687130f741e789d51372273c1c3c20f0f9e2632194c6ed0fc90b16107898d139e246c30482c50a3214743f286eb13990b160d18ef91f9a21bc052881705aa0a641c3429f87ba4a8214ec2b91d1d083e77589d520f2274c128878317be269c75b8349082a26cc71f89b91ed60e9c17986db058a0a7414f89c907120e2c10b8215041e069c48d89d10a6e0bcc46e876d0bea184c9468ee51142229c44f80ad101a204c41190fb06420ca45b586770cf2196492a43899dd6275483c89d30f062f7c4d389c9103a228c4e8861316dd0b1677589d520f2274c128878317be269c20a89b31c7e26e47b583a705e61b6c1c4881d0ff60b142fa89d0a5ab15642b18668a5a7409c4e45079a0f2269c77589d50792195434786651b4a27442fa8ba31bc941e648d83db0d1e3bac4ea9079204226e4332865507663692408c3b3102141e612889d1136218544e78bdf0e96266c2da87fd23524b344d9851909be43648549078a5a309a40688615116e404680880f0a59f1d543b0874d17c63ad280bc3730d061b42645c36300da090c091901719154b3630a91a78ef2469c8f950478ef2411c8f9429b847a0a6a711c5750ae215dc71152cb8ac2156c2e252c99d061fca963cbe520960842962c68306854b0e82b8202a58300a40e880b6a57f1fa40188be7026607a47434b8d848a092448f439b829e0fe43b3834707362e32936d26d198a075466852bd805610aa95dc259257302143c3525584ae4952840d0811115481e264910e97b718bc259481186a20bcc36d8655240e204440b8bdaa1371484120909a9d5b47cc756924ca56f43140d98f21040e00d48dd52ad8d02135230ec3fb0c3a1d9a7e5c2411f9506f60de92aca56b0544959c24f03294ac60df86f707414abe1bb825308214ab60dc801ea00f06fc80352ab8dde1bcc2b44e9385823a4a954c03300f93d3e086801e883f107c2198f4ea54f1e2488752a59cd6023415281a70f0d4a8e35085bea4ef14ac93b52a18f02103a94fc5cd08e144fe2c88045106644fc72b90b2a53b13c403b529b8a420f1463252999f9e15647f547f784b21fda7e1c24d1f854a5e1fc86830ecd42c634484da872f0e5c85846478d0a1d9c32384dca52b1af48365293859204da948c59d050d18f631f863d0ecd4a3e35e8ef083bf08f41e680af03bd3ea62c2866898931bb41d240dd81ba3ea2623cc49188e08da33ec67f0cfa15a27d8c3691f614a363098628865b0924196528b86ea3fb27e9c24900da0cb67e980f085eb0bd41964fb180da05e47d88eaa9d67170475946e78dd61b9c3a984ed13b2197c86b843f1d754a261348cf4a3e71de48f94eb38b863aea631c77f0e5d1ff62da877301a23acc3fe8c628d471dcc8f9887310ea22d445186a3250f1d0c31540778d02136a03ac4bb0a2d000603b800100e945ce8b98a7aa50b3bf410252839b1a36443848d92a50304ac09483fb1ec608dc0d8901ea4ff0ecc1df8afaa4fb092471d527b9fa603ba93cc14f032512f632084bca4ef0f843048736a0f3056c5f28e83209641e293ac0c7041549ce0a78380a4e30034614526f8af215842ee8edb0b8946ce3bc91b2a4db074c0eb8cfc8b3f10842cf4af994262be41dc8b18a47f1de43b78b2ea43b009474a4e4f8bc6393a595c7731655434e1ad90d2a017186480551c1804e2fda108c68d0421412e2d2904a98a305546284c398de630e2862c3d92189416629b91c08dbf14dc36f47cb88321f2a7dfc3f320b13c3691f8f0c935348fc90e41eb9f7e43220f1c1eb03c626a22cfc59f0ad149ae3ba853e908b00ac4228e94a4d3491c34e86a11bc549069208b56a33b269c8ce8ab0a4cf3434932cd7d24c70c546f2519ba3363a0a3f6c7ed052d49860c18236a18343045aa525f963e285428e8b1ca4bb377c6bc83151a1122a6454924ca18343044e847f78bae1fdc43c4fad8ef23eb4314525b933629ec2738a769c9f16847275259995a363c1478d36a4872fe46b148a99152490a92bcfd51152492292ac04d1e71494e2d082849bab32e46ea828f1a81438612090e0a4a317346ac524f9c8e066a69ec047008a34f2914c64b2451389e6a982bf1b450aee15d8e271ac13efe3bc91a69cf31dec7df8fd6897f0d6c73c4111822212fa3e1c1a50a3a1f0a926c77b080d492e66f869b19c549263bd8628a48f362c6ea869b1bb13ece3bc8fb2a48b09343be85431d5a3f42921c77b0c4d49065a484e313a5483e4548fd4a1b3436490789cea47f108420f84668a0f1b640d2851f0a0d38962ae8306871b30dc712838ca47b0ea458850358b3e187a7fec77520692f6e5ed8215071522ee45d8ffca477235486a5239809a09da91bc3e10eaa1d34295922ca40b0d9c9024f4f9e9e15a250ec3b107662872581c3bf07662c0a569c0d301a22b4a587c3cb161d48d610f8412a467146c50b523188964352917c24d0a8548ae1ee922aa45b182439a522b8c121f9205cc7750ce2138405c5229822e130a913c76f178d48961ee87e492f705744bd52239d6e087c1a2522185e64232837c52120dd028e15580a2a43f167c2214a0d941a2c041d88a1a96571dd43bb8b2aa43700741834deb8ab2486a6f3c3111bd534766fe8d1d062a379a86dd0db13a5392632a89d49653287428e8b28884b10947244a118752)))) (q (q (q (ReplayFast.packedGroup 6 0x493a82dc01720b5421e00b9086a03f005c80f4f13802e3c4a7a3c0171e8d3d9e00b8f66918b005c4624edf802e3b7a106c01704193aee00b8eba82a7005c0a94e47802e391a00fc017003d15a600b85688a9f16d42a7506f848241ba3b8c771268d0dae1b59342a59f185499447638ec64b3a89fc28b227d3ab61268eac85eb050c17a522f8efa48ba934c78325f522ce37588b2a12b0dc484a4b8d849a2e320dcc249249901d60dc8074a47f1df491f4f63802e3d8a3eac2410fa941be3b7906ea03b0d4480e4815869249a20bac3cb02e914d629a8814943b0ea450e53558a3e42ba9a9c5ef0fbd42ee85d8540a6a300ac88c505584a241529a7c5b50c5512be121806d0ef212ba82ec74d20b94a760a8929ca69b0ba43a682211d6d3e8e3bc86131f46417a624cc4907c54d2e069832ca6930dac2da91aaa65f09249975347875a49f27e9c3691fa549263099248a68b048c03681768e231db42fa871082e3090c0368170a60f0e7410e9307073d4d0e2da9342a2bf139c8af5343849a184c8d54b8589c62e129a0c6ad0d6e1d9a2fbc5490bed16de12b85910b6e1f7a777c02d1ddd4cfe3ad874d0d9119fe33f85a6a4db00b407d8eef9dde3a5292ac59524a93d769368f5ca67b090411f823d12c91c562908714a6770efc1de8a2ca673059c0b58cb896f32de41ff51ab8ef646aa081c77d02054cde2498202895f034c2574f4d804e3d32737ce6f22e14cd633a910e8f87048c3e14103820648ba7a2c2471e891046129878107ba1042823c24b208d4cce1df836110614a9e9538bfa970b05045c24f8f84963e3a7abc3b91ead4cc60d48f988f7f1efc3f3532f8c26495a996c4eb0857218c215532b8ee20cb2994c77b0c554c9e3c18f6aa64b01b496853238db21dc438953218d060d0298fd0250f6d4c763c1840ea637163c48a52a7a54e20ca98cc57511153a7674e8e949d1315d415f85f91d12222a98bc7530e921b3298ac3db10d148e62ca9238a6271d4c398531184963eb2987c24300da03c27d2c77301a6184c2da8fa4a61b0ce4143530b80da32ba979c25306e2053c9798342a6130504271901a8abf09441ef8f2e802f157c00b8262a60f1d2420953058f7203c2981c6131f65477e3c083d323be3cca980c7870f3a01ca97fc15109ad431e8638ea0a5fb472c46a81131ced4bee1b9840ea5f30dcc3418343043e1052835c37520d54bde2938204a31b093c8c64f9d9f3a12ca945c3d51ee1028e0dd80a2a50f27944f9881113c54516120851d0fa9292e29082411fcd10fe1af8a4a8843108421f9145251517762ed85dd0ecd48161e59204a3374a1c209468d887e1a348cd46a38afe1a8a97ac6070c0615a2979c74b1d6d4bc63bf86d0a5df0e5c2058766a5db44dc08b8e82a5d708843a68738a5d3149473b52e79016108a972c01d02654b8e368877f0cd14b863ad874d0da14b7e32e865f0ad138861ed8f1c9c3f388470f50178f06405a96ec24f2502065a96dc3fb01be027c11b52d98d021a341bf51758f0245d296bc2c91e354b4e1648e8ea59340ec36752af87ba40a2945c68109b14a1e11082ee8973108421f815509b212e42b4523b8ae21644714522d85ae412a4dec20f1379489e46a8e8a9ebf1c2c7af520982a21a0427884d8a3b7090428e8540a287092c8a151cf829e17ea15dc3a70576332a89bc68d226d245648a8bfaa277379467182bf1ac54256129927890370ecc17990a5103642524bec59112f944860b79134a0f301147e650438e723faa256c047083a1e243c384ad221d40be9648f649f9b0a2c89044c38c82142c2614e3f81a608fc1f68537249a46b441692091c7d3d3e0e180e89ce31a0c9454e3f9056228c41688230f721dec124928d0c26034c2b684a501de173405780a70bfa397494f4c81827e44ec86948df9ce23bb246ec3ab1fad21a63c192ae903b48ec745480b8ab6159433447fb8df60f92351c6410cd119e63958fa88cef14ec82146198afe476a079c0311e9d03b6076821301e5153e3b98829105622d445192870d5114261f8813f0fad0e26111823103290e1e06990f6858b0e041a2429b8a8221a4284420f93a2273c14d89a7041e263448d823d0ef218641c4854f1dc6029481789b1204226e4107898d0f9e27541d8829b134e18641c389d30f06103c162837305e626ca30cc20f131a0f741e789d50f9e26e22a7c91b0536269c107898d047a0e247718b7110e226c476290211372068c1d8854e87130e1c4e98783041e2634290861913a90a6e48d820f131a0ae405786771362273c6338b7113aa0a6c1c446779236083c4c6867713aa319c4e74677939e0e1c4e98783041e26341fa88df0cee146428e89cd0a721bac33c872f0cbe197478987670d0219f423984768cf3083c4c6891b015e17b496946779236083c4c683c720050e1e48d89d1139e266c2da867713a2266c2da891b070e269c107898d139e319c4ea8781015e146428e89cd25a61bac2f6872f0e6a19341d383d30d4626e426f90d906ca202c4d98be5086e27240698ec0871326e428c851d07a632044e6438793a20e1c4ea87810712266c107898d123616d44e786190cef220c4e446198a3214744e686eb24590e1e3b586fb0712266c347820f131a246c11e83651c920f2c3328dfd06fe273c29091cf070e137c86c89b917ca) (ReplayFast.packedGroup 6 0x2fca228c11b0d7a117c88382330e9e0894223c19523dd00363b2831502360bc40c9823504660894116875d0cc60d0c6278585001a30a45a18c4708a22f64223929088a3064c8d28c4508a2210c62044518b0a40dc223c01104c500360c98315189e4694622823504660894116800d088e31042288843188d1146006819323ce2e7c01484811842161439585391de214b434781c108a200cc22d82650c3230fc15c82c9189a47d45f844518112064c5bf828f122a00f461f4447801a02240c984811842248477884510d1e2dfc1478447122a30fa490c5a9090230843a7875d0da23bc2331c765062a198c3cfd1071865198e3b2866318521204610892122d649c401e8b7d051e30a45be8c17183e01142b8921d0f3e458a490c3151865198e18a811b05e21d8411a8fb70afa4a4c1318739002230cc2408c21046608948b5819509023084119875d0e561af4331837f0ac63fa248ec91f123a1384490476581ae2eea246c0111fed064e2408c2103264694880857d1f6e1d943b08757046a1d3c5be8c1d083a123460286431f062eec18b802501f62e0c6088b9b0e56485c35d8c1f17263ccc8d1825e97270d24119875d068a2f441818257008a3f341c7879d25722fba246c19309023084186830b177612346084b83a20226662be81aa832744042be819d06921d741198bb304ce0d148808fb70e9e08940c98b9317222e0c145899506963adc4cc4b93a20215f41318037002a00f483983490eba08cc5d98267068a0c6c187831917862ef45c98bc106020b241688383176a10c45e45073826e44025d9d101026e4404839831b06323e2c2be8761046a2ecc5e0859d23470b241318739233300441425073a20215f43b0823517da3e2c2ce8bcb04c60c5c0088c5d20e60a12880c07f063644049388c32a20344043ae83490e9e1b2c1198267068a089475b8ae8a20301fc1868267069230142c2875d04660d1432191010609463e36982869707313c5c18bcaa27f01b405a4b8382ce2e425bbcb83005a009c5bb4b83978600945c150378a76166c22148438992315c421910898af13247224be1a53e002c5ed4733970205a462b44818e66441c240873324e230a45f08ee5851e2df2240cbe10e6615ec77284810e9e089429c8eb724be0d746054ee58d7a199c39985631d69314e0918a2697c3120429c8be08b13162453d4be193d229dc28e8a7497a744fc5fd47338e9e1d5c28c8bd30e661cba5e9c48117a6475a399c48117a6475c3ab874f0a322e8c3994bd3890214e45e99199144d2f4e29c8be09177184c3bc8fc11d7a18a2240c519045a089445d82051f4e12025b2c04326012d4606986130bea3b925a1c233044a1aec7a0846503252af603c801e917722ec15c90369177120428c874f0a760894116875d0a722af45a68aaf1686031c85483db07c208145828b1d16a6046c12690f915d629d41ae918f10521f1c5c289cd11762d441ba8f61239a2f4a45dc24d09c219c445d4abd8a3208941168b6518a62af455b4c5389020f8428c937696cb1464112822d0a362ac455ec0c7040a035e7c580d689031464112822d0a720824063937d09022af455b851b155d2af61168519044a082410380c726fa120455e874f16ca146c1dd841316492d9629c83c916a52af68d1853918aa11fc24a8c5318b613e45a98aaf0bea2d3a240c22d0a32089410480c70a7212045588abd08fe4dec6294abda6fa0f245ac4481a6fa1464112822d040e468c10480c718aa2af423f849509021c3c5ac4abd8a722af41e48b64a6fb1464112822d040e082406387570e9e40ec399537b89f22d329bcd1a1183940de81b857d01ad4dde112822d026e3bcc06b82049e8b05047a25375849a495a242c045008e12129b9c3750d0639c4368859d1fd60a140cc8e3111a51c563b683cd0bea1c52930c0130032027403e818f24c14dc60179070a6df26c42738adca68f412c5f24155a68e055426b452f8af61af4297536d8d3210a49b5c839106a22743c688c6a6d33a8c80347a99056228c3b68615253643f43d4862aa17b02bc85e5273a4e60d1a83bc6eb20ed4d9e3d39118a6ab06949aa53658ef60cb281cc24b01dd39de3bc862a90b339dc21147bb849603443bc85310c2a21644289039100a1eec44f8eed05be03c407790fd0c56011401185cf0ada0a3c2fe8893113239ac72b87a30f5a45e462c80732232068c2844e5da2c2397488f47a98be617d430a824b01a21de429883f3105a209443b87b91d9247cc2a080f101de3bb416f86ff00460a3c042859111021a4c3d441df9d8a077a9b1ce4703294d8637784bb175949062bd8668a1b34364920405980ba01629afc5c30b8215a27ecc7791fb14d760df86f721d213041d0535b815e3ffa9acd05704094d5e1278f4b04053cce1338f3b0b3a49c2272c72b0c8213947994f9184963e429a3c4d517ca1a14182534381f612ca994c75b0e9a1b2a97dc30904c500ee01d8beaa5bb16742bd86b51cf618f42f385688b7f161488091ca8b7b16fc2a285bca2c700948b151659cae2e543c382d722c922ee1b088bb1149005e00b92dca5bf005c96f52f5802e4bd284bc017212d03ce00b80f2a557005c95541bd802e06f2961c0172585415e00b90569d67005c75946e7802e1b9a33ec0170cf94a0600b9280a01b005c806524f802e)) (q (ReplayFast.packedGroup 6 0x30f600e80e298772ddc1404c359c82126a619c97b061130b602b8286924310244904c298efe1cca5f9c25d04be00445f94c2185c20d1a344c501050d055675181548cef19dc3448568983f26f458d84e3163d30764bc897712b220444ae4c1b92e2146c4bc4919848e246260cc6f50ad1305e09882530cc530466ff8e1e98171dfc83b4c0588aa126a4bdc68b0d0e15a248ec97b12391ae62f283088d5f1abc35c830897ff445c1074bf58132038a34ecbf517fe383c34e8e0897ff1a6c3508e0a97ef093c1014bf59bfa37ec34c8df897e715641434bf185723f825f7c5a326192fb627986ce97b32f643054be78efe1cc25f1c28720ae054c11b41f78ea61d2436541ed83ee07b411b4be197c20f0c1e08a2c97c32c941e68a1497bb05a490e8eef107a00243d2916290bb093c42e4b91a3821a645c8883497b319f42404bd18f02466a5e5c69926d647025e4c5711c512f0e0c7818301292f060c78183046d2efe2b88e2a977b415c11b4bbb8216007a5dac7090e1e36925d9c91b024624b25d7ce471d212e860de8512896700142a885c7096613dc2114b9f883210746dc409f813e026c32245579b7635042ca8556973714ec182487f8bca108a424d2ab0a29155e6eb8dcb1b8635046e98dd904ae155a3c9c8d51fb646822abc5730b9a106c27c862f10fe155c424879317c12e4e0db801e97231e342de4b898442403a5c1c3f9029e08da5c0c3750d0613cc3bf92f10d9a17042e192df0902186c9b94b7f871e23525bec29126352dde02d8057046d2db62b78e948c97045c325916e968715bc7294a058cc6079411b492187ea0ce419b8765119f027411b48cd84a206cc1e88202915b1a0427686d080b3113c23084da801b003402c484b801a41c23f4c00d26e11f2e00692dc8f3f0034930478b801a4d023b3c00d25b5177600685dc8ecb00349774017801a005a358c00d0d611876006861c873700341cd4761801a4afa088c00d0221191e00686468ebb00345c44757801a4a0204ac00d012918f6006863c8e9f00349374733801a4a5a331c00d17cd19160068e868bd300345f1453b801a191229cc00d219914d60068f468a07003446742e7801a0b9a280c00d1e7512160068eda8903003476f446f801a39ea223c00d0fd10c260068766846f003411b4235933629dc2718a72800b002c00280b28467014c7f2422d878a3f0a112c5950fbd08060d29144832715742e240978596025c2ad8ecc81af03ec95d40898c5e0e1203fc5630ccd003603f80d717761214006853b0a7230cc60291a1183a1074317808916fa3edc969803d174630a42818c2c8113022460f807f074e035c5dd8481046608940308169032a26f483489ce811301fc5d18089086e1402044c07f090230840c98201088e035c3b08235046608943ae85350aba02240198e8f25a606441ed928b0e720de494c83471e860c1a044c5350aba01fc0c9857d007a15ac22380d716ee30a404481c1177611bc1848e9524da20d40ae878d1e821a3c2dd8ee517a208b4425833107a20de2184c0d7177603ec2428c5f18d618bc184453588be30b412f807f185200f429a80d717760b242f485038a0602241c28bee8bd312143168f3d186618bc60e4535882e106462f4503906631e460b4193832614062258c188327064c22f8c28832714042b781928a0312146194193832611be29d853926f208b20c9c663088e035c22a846116ee18bc03f8bbb01f6064c2408c211f4e2e8c399868f0d2e305c63c8833107e216c9a184b108f608b45cd8c1b16da30b428085030bd211bc5e8849d20b20cc429a81cb140a123c1bd47338cc6035c22a846116ee18bc32d88ad10762fdc60b46638902471461045e98f12095c8f8846d0f950c2620c844700fe035c5dd800d090230842458493092211ec61a8ba118d2318401480870b9a49545ee83311ede0b5c4668bf505920e3c184825e893307fc845448580fe1204610872b045a11463218fa880ff0034228807f234a46f461d407f801a01fc602422d801a301203fc45101ae1d5c1168c110bd20e8c03f8fb70afa00f409b826316ee0ae40088015006e40dc8e58c77179632245d78bff172231ac20c804701f6074495d87a726a101fe3ab822d0bd20e8c60884510902308424c80a500fe1ccc720407f80fe00a40e88663185216fc6448bff172231ac20e80fb04b202142428fb917f5198e883803d1d1e467c5ff8c6b057247d464a449988a21e7c3ab822d0bd20e8c22884811842198c72084990e67125c16a46639852022422385bf19122ebc5ff8b9118d6107401b826117f64bec64a883317da395c1c2828f216618b430cc327060517a622880d708b618646198643220e1614938825700fe30a42f4803d04c62ddc00a8305064e2df460e8b9b1836121462c841d01f61e2a30cc4511866111c321929488b70b2c77944518eca0c7460844478326302a006c193001a0c4c1888451088e3e0c5df445181ae2f2a223c07f08be01fc35e83a704661d3c1128f8b220e111a006c2f104b6064c3ab8233044a08b43b2811b01f20c540068c3d074231748d2910718aa2e0431d802508a230a49388089051e011422d8733032a01cc3ce8e5721660bcc4dc445ba20e2e04022828f0112120461091a518aa107435f8f4109f6444c0ae856518b601cc3ce838522ca) (ReplayFast.packedGroup 6 0xb3c01f40c987ea3b4c01f80c91e3a42da0f2c36d007e00bc03e910106fe363c6c181f105720b3c6c0846103ca1234249849508fe33ec6c68d911b0e00b43878c9283cb362c6c1803f005e01f40298d3700aa361460481e519f631e4419878918ae36247519261862235b28f6c30723da1d72880c03f005e01f402980551e86467c7e791070aba1184249847f17ca436479685569097075434f45df88b6432a0f8cef3007d043e08785de83cb00bc0f281f11095267634186c8932f138c56a4989933a265c4c449a187b6082a4cbc9970f9e268233fc27d0cfd00fe769803e9693466c3678b5716922d6c4e98a7b21b21de480dc1412346406a223c4470265387e38d86688c2f044c0878e1f060500fe30b9107007d26d61a689b494a70d8c1a78a52807f498401f844f08c2118c7a1820f00663a3c7e78f4900fa15740288305250a1e0c03b8bdf1e5a4404421c98d0246340467a8d05108633e2942c37f233629ec8d1928199f6364c18a8d6ca4e33b64946526fa23a340a930d10724c111660268458a4c311842278be5007e118c80b8f4321b2341c6ec8e8f1f9e157418a8d77063a0c1c1e78d9c807f185c01f44598b2209e201fd19f007e118422c850aa4ab468c11a5189a10235427e3c36306ba268a22cd19f007e113c230845908c63d0c030834906f22f9434180331d1e3f3c883807d0ab615744ec8fc71e5a0c1c92a847b2311495624d90070a3214b41ea90b3248f307c45e8993a18225cc59b886d8ef64d2a01fc44f08c21164231806107020db4436803f2551182e2bf860a8bcb290c1b389928bc317842f28485259548ce35e906ca44f1dfc365506d832641b2285c033244d130e261850b003a4b9a913cf8924473f3c2c286cea43b317490dc669243347b431e46b98bc21ae290bc3db20a947de43f8ba70e6547d66808dc1063a365a8ccd19923df00b40158cc49eff3d745134ab99572264a0bbc177048e3dfa173c61d0bfe0b9a8ebcc2906f1471638d91a0a37b1ccc34451b98f062f7a857c7830d0642ba8d2c7c702e1468e1ae83631379182e405860a98670fe434185dc965b0fe4619491d923a378c18d8d0a8d171a2c7f5491d851a33d418d8d4890db36446678d8b1b06363c6c2802b0aea3a542c788330f1221b421e84c7123a496c82086230b6a4d2c4e284e3165946863a987490d9110fe6ce82c119b5064e2b1819286af08a439c4353887e0d4c572835713790eb652d8a65075a29f24c6ca271446138c4c6519b902a491c6c786991b254666669802919fd421e85c9086a2cb16d46c7515f9a6a33d418a8d48a28b08f47d24e879d0648a47434dc39b8635ba7a1c0151e85447e3ad8346a227412c2d2908ea20337646bb83151a0d43366f18d0b062a35ea859cd9d1bb20c746834e6190f2398488f4d59a23202dc0438d58a15f0dcc9114f45843e080a5c0c3f917012f862718f4487830f049ad4757849e1d5a4fac3bb13e927ee5f089fa96db00b45b646e79d661b9a840c02b23ed141601c85048d830b2c3604e8d84823a3203ac6ef00e90e3e1c7855d0592156c90d82b48a03099c28045b78ada16da821c22f2085108621080769d13009c84046258ee618923b2c3f50ec932062e78e888aab0fc464044ad8aaa12b284ec259254941ce1ec92b69f5f1dcc7d7468d8d1a2f923fbc41b0fed41c614892a29c4f093c942474f8bb61d3a1b6ce2706d93b4e0098ed2a0df093c7a88bae8f3f02643cf4345a1b2362a08cc64302310b161a286c70589413e0d190ae82a7054c1a15037a03e2fda282c50523f50db653d8a6506da266a807cb25079628527fbc2c92431177e0898236887f10fc4cd435386d20d4c4d941bb803a06ec2ef4fe99a720a346d0464782a242743af864695ff3fa41de83b115fd3fa650c83a914153f365288a87150a204452f4fb996b22c1c1d68b1e9f271dac32a86a49ee74cfc1bd4f47950e0f2c4f64abb86c2290a553c34b1471114e94e815109e2114c0cd4aa5957626b41af8aa48cef19dc18449fb93f646e45534f41877241ba08cc64102313cf61b2835d15493cee5bb82849e670e4c3ae4f1ba0ca1b2277ac63d20d93b963aa873481bb3b2406e49fb877e0ef44fd4edf8eee1002624cc4907d53b6e87484c10fd13a4613382830a032ec42804e87a68e44da73dcf9313d106de1d181b717360e7a729c3f902a6007c11b8113068d38ae1828bfc9c531b2c0c889d88c8f191c85885688fbb15c43ee84289c4f0d8c1ae83651389387e1fb823680bb01740a884429c1f097c12e85592331382e2ac8f729c13106492a4dfd950e49145354d299c2234a418a8df29bf73684657828f1a71332e6678d910582360215dc2bb1c4e332a6fcccdf058237826e1cda51b770c5467e4d559aaa334c15f8db2992b15c42b68db2991335446c882bf199d3146121892e92f70dbc1ad8936872b25ec1a141f592f64002064c02f1da6032204ec09d072903260fa80c88acf159c25c8c508deb1bd4378935e98ef17a475a4c6b94be1b6c54346a98ee61aa260cc3a50de23062634c1a515f91b363ad874d0d9931862be8ef698bf1bc41d24c5d8cfa1b2262dc52124651fa637b904e819300bc06487e8915b1e0c4564c55848e457a627d11713a131368e580151e35311e2258f65188b489c7414c4185fe3ea261fc63d1de9))) (q (q (ReplayFast.packedGroup 6 0x28a44e8920516b92c3e5d992011a1d28c6304866524ea28c48594a379ec60ba250ec3010606006c2b18f0c888f124406b83f5007204c41288e2d088d283e50e8a370766283a505ca0b07622c3a515cf5d145528c610784e71efd27be1208542931f28c44f7898e9a33346418e83151bdd346668c83131a4928be5178ddf1a4e0c4c68d4a2f9bbe0c7418a8df093df27bc9528a2ea5cb0bb417452db91a6198c61e8134a5733b44177499f995e368469c828f133d41fe83f8bfaa53704cc084820881af0b3406b40bb81760304127901f26c5035e16980d6a11f0ea44f247a995f60ec450a40d781ae1ea435f8a3281af0b4406b4d5386f613cc1bc4b6da22623142b1908e81af1ea48a5929b23f618242f6844b173e124410589931b2e46646d28cfd109a36846578d531b2a366c5b6804701ad4a6e8a586090922082c4c98dc2933f36846578d95133e34e23cdc79b18b11ea695c82d1253618248a592db0f514b7e6508cab16f30c5466047a98692264c67e8d9d195e2ecc5ba816916f227444ea89cf0f5226c296eccab0626330295cc2d1253618248a592b925b7124410552b98b024ae496a86a306f2098c74180111e194ae6168914b0702468499f82eb0e7208a41bc83a306624ae2963c2290442080a95fcb3512e22c749978b4ea53718248a58efd05a22fdc2c08fef1dfa0e241318011257e264c6fd929aa57f0bb41ba83310cca0e7495cc7511b854a6e53e8a77127e299494d89e8a56f0f2c1d989e49e4f0a0479386d2a553185444240d781ae20ca94bd297061149ce939837a80eb01d418041f382fe08da0f4c1f303d208da952c06d1c8544de89b91fb1d054a8e00992e4a52f140430f50a1a14238e432490caa4ff49fc59283a9161939ee73d8a769e43093c7905209a4123a0c1bd5285963e4a141d4904d160d488e3a592229087210c58f5295836a1442312c5b50c494a1658f83bd144d491e53b810314c9488e3a9875b0ced487671c8305029606528fdd21d24513c861058f2123f548768cb88d49a23092c8124c97841634440368c97095528ce3048664941728cc1d98a0a8c2f185c18247fd945628a44ff89fd125a1ff44f44f3d8c12181c301921c92bf257c1d5893295773cf455d45618ab215842b191fb03e9233e4679356a3c3289c05789728a2f4aac28b50bd92d614844954df5849642f2695cc39175215a2689cd2b06360c3c6894d2b9a560c346fa4abb957628f28eac00d046e026400f4a93a3c2151a467c0c10176391c79b43518132233a061ca9306a102f606180bd1c8d3a9e00d80e3021d299e53383bf150d29ae5358ea7147946c699b8206a20329040818a3ca16f36946d187091b3d42c66868cf7057e331249dc93b12460f144a450af804e3d7a807c94d0206254a7e3c02b22a93e5e0158f5f8b9e4552688cc1b12e529ae1e483bb14d52f26189831d1a2126d651e9245148117de74a85f71791247e11e891e922f092c1208916932b26d44ca4f0ba6420d4a542ca8506c2299a712c57d0b892ad67858ab51c493cee2808f3a9e9329341a58a649e8b0f4c51d405d80ba119a521c253249d0d46521835114713d0e1108f969323264428781989e5b0a446fc4a9386ca0d345494ebd861217a430f4cb999720a2c6a04e259b164ce46834e018bd215a26f4c7f308cd359636985a51e1910ae21584e89a3f36cc6ca82c119a533a66da8cff16930c546b84ab582de05ac6504a5382ae3c9a037c02700dd27862bd85c48bc74d7c2f185e708dd277e38785fa938b4a3475e8b6a932338944c885e5156a362a4c8ca531c4a26444e2836306ca277a4e2c9911c4a41046c5499194a638944c8836d06c6083a4c8ca531c4a362c7968ef320ca097c09b850f169227842c089910abe2714644928107760e3c6c049919322333a5a4c5810b6a37fc6748e011a3e0c5416082bf1bd21a741c78d6493c3097c2c08e2516922782796c50f1e15294e4cd8e2514a63c761b38a7a94a7362c712925a933f164448a499594a6267c1a8899494a70d9c5294ecf8b863b3a2fdc7f30bf601da767c6b50d56120431e92409c4b419409b86ce8b473a0c3f984d509ae168c2fd4159a58e0a04825828302b242c2649c6151f652d9e05788608bcb17941b1836513592d262fa8d908227044c1d14b2b821e0c1a55ccfc71571232e3c188ca962343a475192b0936b0d8c1b289b4943b0ec41e58b10942349342038b2b16cd0e7e37a839e93274cec80741f18d0607c2421c3bf16b107c678981f08ea328745088afa8e1f13b45f2467f8ab23cfa24ac4ed00ed0e4654e88bd156107e62bc85c117b107c633f848083df0ccc1c8823683cb2d647678b4a837b1de43b68b5880fb46c45a54051844e3d1201fc1f903de08da017c03f00a200bc7c44059805a3d7a02ac1bd0a2d014623081f1007e00bc03e805903ca1e0c5ef848d03ca01640f8803f005e01f43c18bdf1e9242bc1fa805500a201dc7a18fa7220e3f3c99f855d17363cb410788432165079602c9223007e11fc24a849303e2031c02c8f4906f200fc7d391070e6e0d24017807d00aa014403b8f4300c21a0c1a381e50f264d742ab8c1f248e26344c9852123a9079634183471c4a3f3a064c75f0ea21b2202cc03d007e00bc03e81e522020dfc064805100c21184387840f0e9601648838b488e1f) (ReplayFast.packedGroup 6 0x1aa2651c35d069a2b92424cd0b1092328264bc087253d317e2e78c1c98bb017c00f4a8f86ba0d34547407f8ab201fa62ac6f718a911de375847698b72ac49228a9c98ab42148744c339c4630cc70c85731c2d30ce2b6856f1c3530762b99152952f18c41c2883280bb06647c5819d0ab201724fbca97076227da60bc56f0d32196a4b2c621205524665c6891904862592608cd350626352248fc23b123d2ffe6cf8ddf062635e25cdce051bda0c5469149c1851e378a48ccb8d12322702594cc5b16512e4e96e8cae82ab2f940aa4b35998a338c18a8ccc961f2e3448c8b1e95ef146c59a49198496246229dc53b17352bce1c4912895c7079c0964a1d831200ba501ccc121d635224cac28f1a7d1a8e64c828f19911a1e1068fe08cc3105c20c8e128ac3280c5798ae30f9e2bda26ec75b0e71121e7f5856121fd0fee03c9362859b1af47ba420d85a2182410642898a020a22106cb0f09ba15fc166910705a6098c0ce8011132a1a1c1fd880b22ce0834321848700a24b1c1a192e4890f0b3426e91671df6190c31f86a3161e441c169857f033a26543438a1d0cca4b543a88d8106a64b1411384870a2619824cad1b503311a1e26e857f04c600440ce9107059a2c3c96a828525ea190c3438efb132a0d4c5b4cd8124c233ea4cad31d1c423dd44ca92591312035c0918cfa8cc349d47ae87510956367a28bce0b0cc2145a5a8c39d22da2e4a0face8b03ea13d25a0c13317d6041a303c6071f9d2c3e01e807c890f121c28b852c95eb1db45a84abd86ce31524d0c28d134128ce3a48a3295170f4481e4a6187a645d2524c779263d159e2ae8566946f08f47cf4a05806a281251acfe91b0128ce3aa8f3294631dfc7144a2f87ea305a515c3491821288630786110fbd287620792eb081905de3ba817694170f1c1e58ab6940f13747f043af878e27d41d78a0682270c14089830289bb00f45054107820e1372505d14b00fa24a2500c56f26d927c64d18103135527be591810316ad245e123891693431a6c5a146878ac61a1c0ab498f9e261ce213dd0b904f61d6c806498780f62af24c2d2b714c60ec44f949698496461a499c0d10aa924a6499892892bf344c68e405d80ba066a49acd811b260c4c6b649339262343c18b8da492630c6418d8cfc925336046c9831d19f5249e0878300924b204c86948a98ef6101c7e988290432469224bc49700f91e4e3c98cda90930a3c67a47fd83a2338a3c9c16919311da61518879010a335a3b0ce6319bd1d3e4af89688e2f368434c8da481930fe4064837a8e0f0054346d16f0ac645da324c8c505d208a462f4647803e1e7c51b4625832200ba301c57122b915e62c78c8e8a770fdc1804511855228da03ed19f00f913e684b92ed2571111e536934b14c910863b082028827102c3c2439f926e24e4408894887374a6c10542ed9dae32c203ec2d300f90876174905d05d501f603e845f043908e69b48302843b01f411c83f50e9e18242bc839b13ae1af436183730b824d7c5ef8131059a0b447c484130022087410f822105da0ba41cf844d092201dc23e88490c3e14ec1078c970842346470e44218262083c0f2898d0747048c210439f8262124430f853b1cf628ba1cdc07d047218242bc8eaf1e4a165c2cd8e0b09223e2c16682d113420bac1cd837117ca4364859439b9eba1ff211cc07d08be0b4411c839b06ea01f435e86090b823e2c1668f891dfa00545fb92f51326370c180864907450e6e168807d0c120de411c86c318661af42bc85ed06920e6c7c583f90b521a349af90b303ca307c8608b8d077e22a46e1860d0a750e6e03e823906f21af430483311f160b341cf927f1b8508e603e86091e4a166c23e92cb0af212442cc85971d5e1e142f683810c8e0b440c9878506f649cc1cd8f210f2614444c992bf1b32367c27c8d9a842700447c440d7a50e27c203ec2d105a608e403e821309be035a109c4912296389a06bc0d7047201f410986091ed21da41b88869069230742238603031a124493a46039bd23752223ca7b1f9a092c2a18873116a45cc35386731499084e248903c80fb01f4248914b1efd01f606b82391ed21d24129837110d218241a4821309be124423e82cd229628cc77e90ef14560e8c28a8a1d09c201f451742139ed21da443486090bda084c12584470c062d6c8e98ffd0ce62802301c24b0a8621d445190fd0c0618947d993030e8228841e58a4a8c07180c4f88a491e8240845304603a3a63ff433989e2888f092c2a18873116a18242f6844716d22bd4339902d0d4d111e125854310e622d4223862526062d02223ca8b14aa19cc8b986a68427111c3018213048224cc4918927126220447df892920422492301c5430e0e180c49847078e2e25da301c9330c4a248a223c949130e24d44c2862513dd10861e58cfc8473035c5188783082608e45ef9269088e18242f683490922108426f84ed0c062c3c7ae87072042083c4ff89fd264a28a2383c707139e282c9854707841e01b438387792606390c599470797fe263c51a8d090e0e328a587cf5d1259180e7ae89e888431e0c209821f0c06181c1fa846718ba3cf421082cd16d928c6223849124ea28ac1a48609088e124493a866506fe035c2f682cd1462137c27a8b0f23f648c2587d307161e28bc68d8a0b1b85346e8a18e7b0c4a)) (q (ReplayFast.packedGroup 6 0xa1c2b18559131e0a024b4c24d12d128461258a488bef15b42fb4a059d5628420f8c3f903e10fde9428842836f0fdc0db40c987ea03224bec3632689251e27689de926b149c06392168faf21bc764887b07e61f5c16f813920a1246628c927491930fc43b586730e8d1f867e684e1149e2a044088a5c8eaf0afc6994677851e1a8c6998f971a7518163028ebb0ced176e2ed861e8e6327e455b852115611c360788ed91ced1c16125901512311b360148e95107a1f04366907c8de300a496081d10d9b002c09346b1828a3f3a25fc045004e15d45fd828f0b2220cc91d91411e9a245472b8623048612fc62c469d86ce3d32322c97d1e5241e22efc2910d4205bc79545878d6212144c842398b0e3f3a03acea30472401c03a4583808e4494887457f845e0d0c61645398eaa2eb45d3421d84b644e204ad0b70e1a367a01ac0351de5015e69c8caf008a32bc6d18d950aea3d3202acd811ade0c3c6d24035919207ec01a80551f16067450e818d02fe061c01e8559140a025410e8f6700ae0ce40868f011e19087602a809503f6061c0bf8a05033a156401e818d143a3e2c16582cf226e3b44233409583f601540c3817f140a06742ac818d1f163e0c16582cf185a025410e8f7305d5025602a817f006a07ec0c380950e0a407c96d431989b248243a58f6881ff35ec1898de280ab08ac01a8f891f062fb402a82cf21da3e0c05280ff056324d418583191afd03fe6578d811b423694148869b151229a44a3838714e1015616790ed1f060b2c16980350316031c05f853900a63e2c2858bbb16a203cc1588bc30ea637bc23f849300aa1d4434e80ff17fd14e605f80350a7201e45dd453983160b3c8768f83193e142c574893485630a1c2ac81aa845700d4063842e83f707ec8818f831862300c1898c0e83f7440c16782b104560fd40fd8c4888bb0a3c3f08c5885f31b7417c908288434ac43a8852704150e863858a0082ab05542604389807a16141648b6d08cd0abe6a38d331992420469d41bb849e01ec03c8183007e4d620d7c24f17ee06bc4c38efc817713cc05d81bb0d9d02ee27980bb0d7a06ee8838198817700f427980bb049e06ec83580990712249c0cc83770d0e4acc77e824f038202f48d88bab08f614ac1f282b924ce466459a92931ab21ebc41e8ee119d106ee2798fef017701ec7c44099849e13cc04c80bb03763edc0ca41bb8176026415781368177093c04c84f30176065c0dd82af849e0f549458f510182391a0ddc4f3013202ec36791f9033102ee05d81bb07aa3a3a101cdb91b4d06ee279824f013206cc10181bb2342177a0ddd107017713cc04c80bb2566052c7f78377049e41ac0d981ba846725cc834896283772fcc12f8ef320ca15745fb91a1267e0f6471582ef20c502ee959814d049e02ec94540998a1e06ec279809903660f5411990c507421bc47d491a084670dd40c4824f18fa48720ddc12b1f110266095812909e606cc1fb824f013207f400c85390c8a1d5c04f8093037639c47b0868305fe08cc68c86cf0b0615fc24d41bb87ee06cc29c86450132093c2798129025607f40498e2d07aa2a2c04f80190eae0abc826842108ba06ec398931683770fdc0dd8bfd0ac615942ae86430d9a2f6424d4539855e13cc7188bf507aa2642210c6cf1e0e3bfc0dd42af849e0fdc0d984f3025204ac0fe82ab026e4b220fec535249d026627981b303fe2e0c5fa8d13074238dc367809903fa07fc095812903660fdc1278f63055e1084927409983fe2fd4095824f013214e472382ab026d02667a18099009d344e1fb87551e0e4c5c3788d1297eb06cc850839c970704ac09484f303660fdc1278e711c622e0c5bb8f6317ea08cc78390ca9e4b0c6c6864f0b85e23d82571c10915c53a6e2e78e9b22ad3bee30993749dcb1cac9134abf8ea61d2c2808abe8a771d2c19a853a915f3fec4574ed39e0e4b848de4e55841a390226ad22309a9124624882d497af0e0c5eb4bc383124002109c2131fc91eae03e8fe087732f0c76940b7810a39543d5889722f202dc1dc91609bcf1b6c1dc8a4a9a4300e45f54bc99792379c69042118422412c40e4ed79f923bb2088c111049e13d248cc0ef207224625c6cb8d080d37be3a593128dd31ba415b4ca399463d221f0c3e11bdd3af61f080c724ee3e0c6f74e018e3e1c6431e8e009d5f1cdc39a807f0b0a3aea745cd91199e46246c14e83810e41f244dd1191136458230bc37104a6185a737c23d015e3e823abc17d0ead05162ae85590289000e317800b00063e7474a4e639d4643a48564089883a02226dccd0124da36e2721c87b105e4cca714c02f1321388e737910e9c3b0d7c08146b98d723af270dceb317cd38662e782a49c2f3c2c1b64e138d9a165a0bcc36302f1381690792ce9be31d347724bd187ba2f4226ece8309b213748914def8a56082a027c04f01c52afe19c828293eb27d455f4ded96ee2fba5dad1dd09e927de295873693eb3c8c55145e780e23ca48b842b38bce0aca1d7c9f5075e27da386c70d176a37926cfcddd0e16377a6cdc3151a9d349e0118029194134962b9856d1bc5348e7fb83ea9a3b164413b4d1b8b9e494235dc6bb20d907ce0f381f28e633dd492086b524311a2e3a687550e610cfe19f868b2001346697186ce9a27490438c846e88271c942094cd7993a) (ReplayFast.packedGroup 6 0xb24654908108623d7c5fc912d22c208f40e986db1e0a034473f4089807a32c4216883d0f5e1f044198e57106e419415c9105004200542b8859103a202dc37892c1016a090c0038081062232ac71a832704f202242e4901105b902267e39013261d016665e803d196219343ee884900b2005401b86a30d0e32fc2168089106e154431686310c5e225c6558cb7060e0e0c2188ca916fe37ec1c2c2c11ccd022665e864d0fba212402c80370d46329c01e8cb1082e16442168833070a32a445f825f062a32ac1c788ae80b300f4658826304ba160415c8cbf0112326416582cf195201646fd4089994e32f41318581197e097401e8cb1082e1644216883301120e1465488bf859222be18e8dfa811309741318581197e00f4658842d106620e444e8837112e022465b82b90aa218c47338cab1bf623541648383086232a23eecca7197a0a3492c803d19621f94287803922960ae465f88af0d4610b44198839106e227444b8089196e043442687dd0aa2399c45f8dfb17d232ea044c2b9197a15bc65385910c5e022465482c91bf61c2c32d85b50a8d1f766538cbd007a32c401584170ade164412b8dd50d324af43ee8f6d26a620ca457c50f059e08ac5c9484d831a2faa3f2ccc113823522363c01f055609922f3c14504c512462178f2123750fe634c8d0e87eb25dc5ad85e716450e761f992a885630a9c1ce8229115d08c6249849080ab0ac402a42239e4a37920fdc0d12071032601e80c91812088c8818b99180607ec1184223844630c47c180c91812088c618911b180608c61868bb88447305401580c91812088c2b88bb1222a2682064c2230b5203245d882230b2230542b883f907ea2dec022828f122a44447a640c98c4a441c064422384622ee461286c7223630c418d822318111b1e6018bb904460c3460442319f163092111c23104460fe41fa8f8b1f6e0de41bd86c703291ba62ce8a528d7b1dec8fe46b1a25a02cc04082dc8b3f1a6c14891708a5f199c2cf86ae859b06ac16a4121807a36cc7db8cbf08be3e2c426812124ce3e2c7db8af30a5e0b34390871b18ed14be35e8f8b1f6e2bcc09b8f890026266416a86b10cca37c482292730fca2f448ef86e8824323143b181371f12005409082b91bca375c29781691b464af441e87c10f5e1bc2090c8c50ec6048409b82b90aee375c0b486cc918b2664670484d8ec63e2400889990b3a462c4268ce7062a3ad4679484d826e3e2401081210ec60ae46eb81690a6620f43e087af1922049a3b1cf8b1a191ac62be86bd0ec504867c581211a191a361898d0e8243117c09083150d621a323b1cf750ec64b2c700468d93321a346d146b1826e26641d3884d03a63794166872b1bb907562d191128243266409081d51afe339c35881d3251e37da0eacf8b1f6e2bcc7c48015026e26640ea8de50a5f472c1eb852e83ab07544628e1103a233ca462c52f0e3e1c6463b412193320484346c1d119c104866d18d7d1f6e32fc7c48011002a1a3494981370042266401e884d1b6635846a38e85082e0114419812125751fde1478b428fdf138493547918b16172474c477797f620f43d288331cae164414780450bb2316430190eb126601c23afc28f247507563af81d503a233c23afcceb03a63832358cdf303a2339a2ffd1451625179e4368b3a852f1ddc2f388290fd60a5c2da897526962ce22f3c23f22b5177634c8d448baf011c2f34225883208922b3ccfd057a33da2a5c337187512ee09b8f1a8973185416f44898ee64d3a22ec34b05e60c7a070ccad1b0636149538d8e807f10cc67f856b1f7a341c2c08d0d0d32193422e84b919f218c460b8b8f061e4a0468484890df616046868d070d3210cc67f84170b5215645dc842d106620d4735878d0b6e33d407086d30bfe31ec7be82d717f233dc16482e105c600fc49083ea897316046868d07086633fc34c845d09721c241c78cf705e212ec6629199086242043e7908d04764cb225dcd070d323e9c22e44b9871e33dc2198cff1a0e15ac2c08d0d0d32196c3178d0511aa0e0c21884899f4e331222ec56b0b0234343268bb919fa1c2c32d83131252152c3178cf91a0a235475181170c960c9c67a845d194200cc12e802f00f2007c82d83b987720b5208cc56f1f790386019929904ba467c16b8d0d02321ac467c831319fa4b4c16780e08233343416b8cfb12620b3c16480e1998a1fbc67b40918ad23aec2ee8734800733d467b82d700060244681858119ee34342b58cff085220cc7358bf908fe3312048c56b012216146874091812218c43178cf9022e3412048ccff0bae02442ca80f505ae1fdc70482b91de647ba001c0f519fe33d467b82e901be08bc11482eb0c360b5c46280030c5a046425d8d0f084615dc2b38d028007341417582e901c223141178229023212e4680841919ea013468780f50c5a33dc12c80df05ae33fc2bb85671a062e9c24484f723322f6c00187908acf02442eb85672332382225cc61b0eb6487c22584b88acf16543fb82b91d9912263aa848924262e9a0e5c0850aea105c2e781cb0386008c8e8915511163a243b6883301ca39ac5fc86150c56229c10d80f700864aea20ec5650acd087620e821c800715dc00147598ebe37b2159c2b31fe914ee3ad853a86530f4c19446618482247a2b1c7591465106e20d86608503))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93c5de4089803a1442037c5210459019e95d9366809f05043be84e309050136064921a801332548a040058ea20ac44fd4003800a00bc019800905ae013c74780790162000c175845b054e4b4c50e802f0322441c7e7803f01ea15742ac803d0112060c0ae80e3022e0c6422186190099000e002804f220e00bc0c8933f000500fe01f8d0a809b4664026812723ea019c74a88331cae01bc18e87fc80df368422c8d3880cf334c0e88d94809b1ef441c8e951b6a0c746ca4003800a013c004802f1d1e0ae47e7855d007a441c044919f143a06443a6800306e240847b483031f4e4b4c866812d007d000e004875b000a013c019802f00f202c400e803d0112467c50e8191031e0d240ae806106f649cc19392ed1ca60bf446a921f05ca0fd40338fa700060a5c59085ff12c5000e8cc80f505ae0abc101804d0b2a000c13c87bf024d019e004804f06920014019802f00f202c488381910eb649cc0308a1d06f64bb41fa818f003a394c172921f05fa2354747919f0d160b5423f90a70462155c3a88716809f00140178079220e013c3ad874d26523fb4033806f1e2a2ba2037c005089e441c74782b9007a467c6198d8f1a6e360c6c88d931b0a362c2148119106620dc3c4889718ae01bc6c48a351d460b3c164826080cf1184002404f800a3a3c883919f001200bc03082eb05de116c16482a70552032c1148a3521da40dc3a88aff0e6e37bc50685191fda28c47c88ae922ca1d3a004c03d000a3a3c033804f000a00bc00482cf05920b4408e818b0d9e466c0a58c9f04c22ba4710822a84c330cc6c78d371b26360c6678d6d1b22354412b8591082e00ac74a86310b9e3e32115cae9069a4abc1e78560829700cc282810b07aa04d208ec005005e00cc0048067009e018408e82630aba1184367919b12ee2b745ad80d104560c1c0a5819704a62d5c591877906ba0cb2115c3cf07ae2c8c5af835d26550026002846104560024002804f00ce098402a80c9005e0614019810b233e0b541cc82ab03f90986033804f125108ae002804f146a019c130802f21da031c2498737132500260048005005e013c8768a3500ce01e423086cf23362c2c0648033049e41bc01a817d203e0d4416a4149a25611fc16a411d923a4a0207fc4ef0981013e002802f1d1e0ae47e7856b0322287401e9107233e013c866803f0292038e50e802f0322441c7e780ff2199013e064811d000a3f3c2ae802f1d1e013c071801d060a158c29d83071bd60dd418483d70f09038e064802f1f9e15740f080e31781013e0648005005e01e4747919f031e00cc115801f009e043a115c0c90f3e0ee2027c04f0009038e03c80e2823b001401780791f9e15741b8811d060a30f430b411d800a441c50e90cd0456001450e9107219a001450e802f0322441c7e780ff807e047407f422b943a00bc0c891071f9e00fc74782b90ad600f48cf81499f4e4b4c096c12d22be0c5412b85911ae2353c6be84170852173c7c08c5e825b36d46a48de51afe338c6b184170852095c2c885cf08624764419411da20e047201fc03f1a1d047618e83111afd03fe8838a1d1b8502c60648646811315ac7e74067a20e001202cc24f25850026303800580b200f47818009000a337c1308fa708b600dc7798de11bf6357c88282b90b9e1f9407f870b045630744244005801201641469259007a00143d58de0800b019c6fd8059001235140228c23184e00f478180270aea0b042168833107a20e441b8e570f821ebc44e8897016e02244248039033a3e0c2ae87e50e16399c2a383130a9215442e485cb1af6196c71c810b0ee60c9c13c88df0f5e02d400286b1016607040e381cd10062004040812d04361d1c0ae86710291022637881d1227d019e05280091846309c6a28059007a3c0c5d18de100ce143c42480b11abe399404440b184be143c8328009071e4332044c1cb2101019e2168837112e20cc7358575008a095c6118c27004e105c15c82c91abe10c42e78bf91ebe458495d83830db60b64135876d01ea39cc3ef86350c5a0c1c6bd400980b200f4781828f0ae22fec419883d107220dc73587af113a225c00488490a1e452c7c182b91a8e1f9403386a300de37ec16486791a660abc33b8005170e10c45fc91610c46039c3e68f5680df1c2c73385470aa216d432d4067801221247c180590a1e0a3c7d3822b182237ea004c059051e16043f2800919923e9c45740098b021f9402c803d1e062fec41e87af0f4a20cc2b8828f063a37ec5d18d470012019418a8d3500ce03ec0448b7f11aa2e2c6994067804e105c33c92bb0162097a004cba31a8e002433c825f00ce0c540378d35000e0e3c3ab8e8880cf009c20b8067062a4aec69a80b1871e34ca004c02700160024058811d00dd160602c803d1e062fec41e87af106615c4147858520ca06ac15c86a30b0234fc07d86791bf6074489f8eee8cf30ae40138417059234cc95d80652259160602c828d24b216140d586a320ca0ae401e8f0317f620f43d787c10ae20a3c320807d1baa05a427d8d430cf21bc46fd44fb83a61b32146c29105163512044c9951b9901f632084fa80b332f4653828d24b201646609065007a022403e8cbe811332f465380591982441401b86a320ca0ae40108f83109200f46588571085a20cc41e88371cd61ebc44b80891bf6) (ReplayFast.packedGroup 6 0x66008801907f5056e0dc91ff16d505661278f5126c5038e124927a81732fdc0d881ae815b04ac0be80b080ef2c9458d8b1d15f6206c572406f8f9e29da027c95d12b225e44b98521244100ee01d81592346291a01dcad90172013c565895702b226c4121803b09be13b456a806f0a7a21cc3e3826d1fc501be26f806f13fa05644d88ad50282255c7758adf04da4532037c51902b226c456a814112ae148428e8adf15ae1bac9159091151a0acc0578edb158e0ed47da403b95b202e40278acb0f06255c037803b13fa2b4456d80770a32148428e8adf15ae1bac91580e3202e0caa03bc61312ae034c56c8531009e2b2c0ac89b1048602e43478901120615044418f911f5a2f1c437887510f616a42c7856d00da01a403188511c96405c2dd8fc120be2b14444808720ea142201dc0b9009e2b2c3c18f6b00ee14640278acb04a202e456c806f12ae05644d8824307b60f7c5468adf0a362b5c61c81b515b617d45688af5117627140528469086e081428a929522664a8c079803b0eaa126c0fc846680ef2b640278acb12ae01dc1d383db07be2a3456f8f9515b501de05c804f264e2b2a037c77915b5013e56c820300de013c2f68ad11df62b6a027c1591362255c121820307fe20b443b922f132e255c0ac89b10486080c1ff882d10ee48bc45e8a8d10461ee4412804f017213b428c877d0a620fb44ab81591362090c56880d320be3a7c1e080a502c627f43cc80ad050601dc56b843709fe2e92056c9570efa2b4406983c113fa056410f90730cee2b6a027c95702b226c4121820307fe20b443b922f117a1464546853110461ee43e98829101a20941f683fd1202240c563804f03822b44069905f1d3e029405480ad00c6058c3cc81a7035a003c56b886b0506148c3fd8e3280df05644d8895715b2090c10183ff105a208c3e98829101a02e4106806f158e013c17a8ad50d02056c56f877f0dce48dc14b415b82b226c44ab82f515aa0834121820307fe20b44118829101a031c63285190a362b5c141815b17562b1408d845c85eb05644d889570282138c7d88a46850730e405c895709da2ea403b841f086e2b4424d84691749013e56383fd02b226c405c895713fa04c402781230f8617ac56a8cfd15ae14641f386eb18c619341918ad1158a2b6c5b584370e1d01be56c81591362080c14189fd0262048c67e83d700de2b7a141c1591362255c56c824304060ffc416882310521f1c1ea80c70506146445e428382b226c405c8957041638cc08d8b8515aa13b403b8adb086e2dac568420387760ef41df8a8d13fa3af456f415995b602e44eb8acb02b20dd45238ac504062b547ad929d05061134001420392ae09243bd8349080e20a440980b9242a437c5638267000616a435986c30dea46ac306829682b3291c56d80b913ae2b2c3bd84f30406000c133904b02b20d7456a89570172275c5658249080e36146c588290992204c6c490df09820bd2101c9570172275c56582490406083456d85a908c6113422b835d235a46ac6568d911b0a360c308806500d610ec2ba8e9c85eb3d84562420395b202e417a8adf0efe052c56d84f312ae2b4407182030ea60cae5238e910005038e3bf85a908c61704759888301c626442ca85190bb62d8a17acadb0ef2255c29880b902962b141f88a8d18ce17d44fe8099158e1b6c5688613138a408c21b866d0cf6484456a426d80da291a05ccad115b62b6405c8acb15ba0dac52340b995b62b7405c89b106ce2b644ab936f23e621d44518873116a2b7452385b509121d0c35440b995b62b74480890312ae2b6452380b906920dc45628ad10ce60fc42da824b0a621dcc3098fa31f5e3e944418e73004622844538065102622d441182f50d4a3e4c7e086570ca2021c27e85d304da1e5419586e481732b7456d8a470b6a255c125825306ca02e456a8ec300c23e9456846898b52000a33ccc53139d19de56f8ad1078617d477d4605a22e181200fc01f096e2e82331c35f069626ca323c3bb077e2ada31ec3bd077627e230cd02d16b517ae1d8904e8b4f17d47d6456989723b2c35e4091a08a169c04842898a020a242b48f130bd50bfe59685e30b42393c78982ff1831185e750838b03462892302c13119f9032606486048a9703242a5452f819214ba048c0c9012107f606481fc837703240dd409f8192027a1a8c0c906a10446064811089ab032426a460781923b4a2ffc0c90d7107be06481ee83e703240f945e98192249a2f1c0c9252d07a606481e88bc3032496d4595819231da2c3c0c91de907b606481ec8b0303248ea456181923cea2abc0c91d9d14d60648b2a821f0324087451181921782255c0c9243107e606481f8890b032461f448381921a22240c0c90d5d11be0648c3a88b3032442e444381922dda1fac0c917c50036064800c877303243cf439981921e2a1a6c0c90eb90c66064863c8613032433142fd819217a2172c0c90a690b6606484848563032424042af819211ba14bc0c9061108de0648236851b032417187ca84f303242f1426b895631c45e28b5284c303248f6801d1d4d08b61d88cfc845703241a882b68407419427989d88307004c5b9414b9702060c7b08c4d0296060e1ba813717d9052e6208f60825b00c4217411d89e6066208cc3110d19038e06485868113004c04440b18192)) (q (ReplayFast.packedGroup 6 0x37f2058c50f01363884195812b04c6156c2ac914b006a0034094824f239e3d9c11b80b103ce06c416a82b704f6328c93f8d80813704ac13185591f1600f4094818d02fe026c7b386d30161026e7c58003049e04ac094850f001a00d48a582630ab605fc0d98189031a0cac7c1803d093629f404a81e703e6119c04d82f4836707fc0f482d51ec608aa006c50f025204ac12781b307aa00340c6818902fe00f47c580352296160416a400d8a1e3884287820d0a1e0f54006803505a9003604c832b0cca143c0d98129049e0aac80f82e5001a110c2d3917308b5169e7c5800288b705746c98cc11a923704574828b064e29ec91c87e70f4600f47c5845b226a36d401585a68b031604233479f940636d23cdc02305791e2e5aa8b37235a2c7a3afcdff1456362a3acc3690f150b9e3ac82e68e470ec4391468587964d520b0c5b502c109ee008827a8b3f009c3af456f8ade167a2a5c2270a95089612b8224883b1a1420e46018afa330a1c4d1070711017601e805c8b07096474d4421874e1082064c6010191137620c8582857b0afc44d40b7857a02da26bc4dd09ad1e660df8c548aab188c2aa478b848a22a22b0c3fd14090b9e17385608eef0d2470b433f829e0cfa0f9c18703e5169e9258cce83bf37d461b821703be21c21e6c3cd048214842fa85a70e82292a3b5c2990fd11d86789925287871d8466d42c787860b1a3aec7b71df11d5e6c88cad1b06361c2e68f7a8e9f08bc61045c5865604c217ec57d05fa17123a3c7f3210e412a3a2d17f0dbd0cf619e87de8e5b2fc464447298916119a393c6db05e60ecc1c547238346428a390c375005d1c7e019803903311c7632186770cd11c3e01c884c832f043432081968e1b131c26044fd8b1a13f2099c13502661bd619591b48de71e6c5fd46ef815e12ba313c7790a7e3eac31346e58e5a1c9c503466f82622dd467d464f92d24cf450c4597826233ea19ec66f0dae193c3b583e111610cee0fb86f30dde4d7a17fc1cb2101016e7c5859d00b60a1c19d833d1fca39d4117821f044e15f409b8999007a1bd4372874d0eaa165c30d82e31d6e0bfc106836f05aa0f9c0e08e8a8deb15f409b8bc912be0b2439c845f1c251b962ce855720d91b3623c84668d7b0b2481d46b997563cda0f7c1ef0a690e4e08a9190869b0a5c1c9834c8d63475c1c0466b80ca4aea243c24b0e1902b64eb802e80b302b402c4453900a10ea1b5ce6922f5069e12881a6847704dc5f98002835b379434d8de082fb0cac332412d8e321c7c14b40938f8a1f247628e4b0cd5022e036823b105220b43e387b904363d3c0b8405389c247ca018c25306ee114c456401780de094c0c48031002e014c35c8eb7085e1d2c045857e80a706240ff90ec802f014c018818b031205f4129812d06d6005c0d69057090e024c1e88208825b04b497986b08d7300c451745af84a6053c2d7419780723ea4195813480df065c01782531d6e1d2c03792991fd901be747802f21da38841e7806e832f00bc1298eb70e9a43b47e78e8f059211842ac82eb2086065a037c2531d6e1e044eb806f0d673edc7e7867f000501be06b806f14f91ac633f8fce80df01bc52d46afa55a190486b46a5a29e266a351c6cb03ee1a0c74844e59c2a21e46b3436f8cbe19747898c28842b48a4272416184961dd403684e706de07ac8678c8d0e8a086410a81608d1b1a344f383b114ad1a361de908e8d17048c1de8cfc85770ae476682ba8cef419401e85850c860f5c183801d0e564bf418187290cce19dc33dd1e7093519de39091f68caf39348f9439d80262e72195cebd20ca0caa101c2030739176e10188c88ba7080c3eb459584063ac22c3c2030eed072e10181ca8aab080c4b2453784063b9a298c203204514a610185548a47080c73945098406142227fc203216913f610191c68977080c87d44af8406414a248c2030fb1086e101821a8913080c3cc445d84061d1a21dc20311210fee101888687eb080c44243e1840622021ecc7210e360a5a157c2af0b0d0ed606383e086d704ac058435795722aec0a58a8f154e28f2195cebd0a1e0dac19583d91d7a3bac1da874b0e9a1dfc391872506ad0fc617083f486af3e9c12e825f002600542ad855d056a0c1c858913b063632241c09273049e383c1ab8204876b0cac75e8fe1076a1c743758ef31c820974009887f09350ed675e8fe10a561cba1b5c32b07b20e9c75e8eeb076a1dfc1b5825d04be04dc008855907e22a844a68a3d00060a1c0a5899d15462a6c4d184df095d0fc609b877f0d1e0fc451d83fb026e43347208e8f17e628e48af82f30b2235c448a8caa87f7267426f89b487e3097c2ac825d002204dc3bf835d00064a0414383390976052c26f900f020627c44fa8aab00da21b21b5cebd1dd62a747758ebd06560e9c1ec82f111aa14a41f8824907f6209440b836a87f70ffc7e8835d14810fc64a68953129625448638fd0876b3af45588eeb1d7a2a747758ebd15760cac1d38fd1104a205c1b592811d1e0e040b184df18b50dae1ec8a99074e0bc446a8ea10a522aba195cebd1fc227da191c25321dd0bd6006901e83bb077486a42b3a39a190c217849123760f6404c8664850739f488e426d821a2fa2101c5370a622cda0fcc1d720f906b603d8079203e2eba0d3c1b307a2081a0b1cfc52565) (ReplayFast.packedGroup 6 0x1bb453090210652419c10a803b07e6034427f8141168e4b6486a9035052d08164e881df012729e40648a2912ea2acc820809283bf051c064801f14f225d40ef81f393a2313c09881ed80da02b465041df8062007a0a3cb4f003e0324514897516ba0f2c5aa876f028e077c3e7820115662c2411f8c4e839304c41d14147819228a45ae86192131007e00f8975019228a411e8b21077a29e41ae84ef07fd007e0f98b5d14f225d40648a29047a2c841de835d07fe20b4411882506d227441f68b55040a14745a786eb020607b405781c901ca2acc2448609003e160459c401f819228a44ba8b550a3a2d3c0f680a514f22c841ae810309be146411e83bd07fe20b441187b910ee0da44e88b5b028e007c5a341ed92ea0324514823d16420ef453c835d07fe20b43dc81ec840b2c845aa8a7906ba22f20f9ca7916420d740f988bd16a907ce0648a290a422d52018c0c9006228a20dac0c914522acc4ba81df16a9051e5aa84e1092d03b606486190cca04c46278d0e819314144ba814713a22d5412580c90a3200343b7854110de21c443a88171156392c0da8b2100ba2acc29380ed169e233458483b721e63fcc15f81eda0be2ce20dac975028e27445aa824b019214643b7854110f620bc006824f07fa06d45ad84f320d6328c45241b592ea051c4e88b550496032428c876f1c8615020a3cb5502ba2ce40a381ed036a29e20f6c251208246e420a823b14f106d64ba824300da3a7c72588751f0a2d6c3da87c702f21c0c09f855f06e62bba0d3d1a32611051e590836914f103b65aa832b16ba1dbc064851912ea029405e81ed019603ae12590ba819303ac5aa80c916420cac5ae876f001a069c58486db00ba2acc1db89750496093c8c68205169e067c28d8c87053617b42348c3481d70324590805d1de503265aa877d001a093c4ba832b01922d3c59c81b5231a034c10380a5074e3ffa064cb5d07fa25d412590e30a3621bc438887b102e22ac4178405156642a493f8b09114a424c991401f8192007c24d403180624abc076403192ea00c405792af156500c612981f3161225d459c80d300622d6c0d183ef07622d5411e84af146e40e409c851d0f66392c5a78ec510ea1bac0ec91432122046c26f84e1032a00640758b468063068c1f78975047a0ddc5c0803108222bbc5a38ab3028e1bba0f9c32907a60bd479740ed95660f1c5aa8975015e14945a788611d8a21c43e88e4b034a146487080ed055e137c0308b5b06ee264200fc9751672034c7ad815108d2128c878843700764a7426d874b003e01ec08981f2803f4bfc25b850d02a2136c3a9874b253a11d47ad801f1ec601e422c81f388ce28a423e89e10a4241dc5ae40c992ea2ce40698f5b02a210d42198d2b255628a4848801f0a4207cc2208b5d08e6032224bd22f16a90abe3ba91db092d03ae03d801e819314948c284b51eb622cc11386eb09b61d2c3ad80c90e5e0abc824849b08ce029403080ea8b031dfc4ba80d30b02129c3068c29052e2bbc3408147168d160621b84cb253a2d1a2afc77d0ede2c842af8b5c8a7304c46278cfa86d325d4036836904922d5475584ef905a1ee4277450586562d72277c9751d3e2ce224bc32b145112460068f36890f1cec3a0862a88b726044d343e39fb63f7c1f144438656422a217c923128a14844a443af875e1bb44fd441f8cc2245c628441d82622ecc67d4393801a389a02cc07900f6016217ace550f550b96147807284f73f3c390867e84df034c3098486848f3284655831520ca330211fc3cf10d102ee00680ba83bf14840ef4237847e1474137409380da0f1c4be8123012508ae7258490844b3f9c6f385d50549082630987792155062e01c842f001a46ea08cc62f044902e600680b88227003495940f59d1e03d401a82cf059600bc7e790ed1ed215741b887490226027c6bf40f581ea00bc0c5819100dd03d67478de51f6e04640178fcf015a00f4359815d255e01e42ac855d050e07fc50e8dd919c635246da842d106620f43c487c101ea113c6d28dc1079e391426387e114f507fe8cd8a7a82333a3c0178fcf04a60dc497985af0aba10340858f9a81eb343c01481d1024e046407a83051afd07f63af86cf14f507ce21a841d083d07a61e38cfc83cf185492b41b392e624b428e89708363179c0088706835f091c29f8ec70bd5060640585850cfa1b420bfd14f041d056612881b520aa00d4103412b916e41ec16e4129801a233a088cb03247a2cc204dc4e121a232743f7405d87b6017488386f5013502c618e8cf8813f04646e1405d9c4200f41b8805d001a093c1ed8f51262a0ae40e0815d24ea429c29380c708f63dc40d785e909de044422f8c330162030404f831d198e34547418d16813f02c4060809f19c9030608c8dba816335fc08c8ced013f33f45cd8d29239241f40438e0681370034127819502b20304028405d801a017424b8e2080bb0f6c93a400d801a143c094812b049e3e2c131803522963e0c2ac855b0136388402e81b30302053c8e781510d9e000c2c48ae91b150176287812b04c615742ad914b006a00f40068129016201740f381b107260b5415b90970a72126a02ec09b0256452c01a803d0252093c104817f03fa126c04f805c82ff3e2c8a58f830136143c710800d0a0a02c464f8ca3074e000c19584df2506))) (q (q (ReplayFast.packedGroup 6 0x209440b882b1146032457680a71046068c488891307163a8436a87410dba1b845a6907706de2cdc5698ff9090e15b481940c983460d2c39382f3214a2d645a6877f0c12402483b4093963e25cc1c38b368117068c625872705e23d84576404f809e057400f8031163e1dec4b9835f171a20ac45180c9007603440458ab101260cac4608b5881271dec4b983c1144d022e018801f12e62c7c3bd804f02ba0d7c5c688251d92032401d8eed05320fdc06883ed01da289c0498141011629da076c20d003e25cc0188b1f0ef6013c0ae835f171a209476480c900763bb414c83d5206103260188b1f01920eec1de88431562310c51340c9803e00c458f877b12e6013c0ae835f171a20b4411882504920fb448889130d1e024c0a0878b166e184c997838701a64d2c5b584a5087215b404380231fa612248b88889107e1e1c0d4929e8127013c00f8031163e1dec4b9815d171a20b4411868f0f162cdc99780d326962dac2b68fd31c45013e0188973009e034c59b404f963e092400f89cf0132289c1de8fd5105a208c3dc8829102620343bd868f1ffe03c4055804f15da0d2c3c58b37265e2dac2b684371e564a7414790df1689013e03083bd139e13cc7b0837505e2066453b811b06ba0c7a018c04f07fa275c4de8159003e00c404980c9144626340a091f310e61f1c4f4806d02f103264eb815907fa26f420f804f0062024c0988123003e1de41fe89bd01920d245f081ed14e5032667d92550ef20ff44de868f23e621cc43888750f8e3b1472580ed261e29cc0a0817300d20322076c217043205cc03680e503b2076c1d383b10a32147452d935d14e90326683845f089611546858d010af233fa049c13107fa024c4de403182b2275c098804f07fa26f40188093944e048c0f68a768063013c1fe89d7137a056420f8783003e00c404989e900da287c74f87b110a22dac21b92350929024e018815913ae04c402783fd137a107c00f809301da00ec06482b90c12048c0bd8cfd06e60ec40bb80d100da4b447c88ae10a320ca20bdc3fd137a048c67e8cfb0762468c0bbca5b11e623c419485190eb90326018815913ae04c40bb804f07fa275c06489bc81db00c4027815913ae04c41fe89bd01da03240bbc131147e05fc0f440ed82620ff44de9021019205fc1168a5a819302b400f806d03da32bc0e8884a812700c40ac89d70262013c1fe89bd083e007c04980c9007640840bb814703da29f2064c3fd137a04c41d1813107fa26f40a38a7d00da468c96880c919f5024e0498c67028e282c67e409387462ada018c04f003e1de41fe89d7137a05641d380ed07a60f3c049817b0e6243d455b8ef90faa21d410b8e4b261e00c20bdc01f02b2013c1d389d701da0f4c1e7809318ce400c1038e7a812728b44fc8f950bea1464049826a81db007c09880ed02f6007c1fe89bd13d201b40d3826f143d069e27686810f0616a4364901725aa17ec344417b8ef21a041fe89bd0f060f7437389e9052e01b48d182050c1a16a43f6862a81db03b41fe89bd02ee05ec5868ae107ba04fc54c8c8b14b505ee1d3801f0ef20ff44de81a302461f54100851902f62bc41ee8a911cde01b4526417b87fa26f409182f303da33e47318a7482ef30dc43987c701da1f3c5708123069e04fc0b88a5a81db0dcc2768c44809f0ff44eb89bd02b2107c347801f12e624b43bc817712f214840988bb301da33f40bd896f034e0f3c4ae804f035e0dcc26f8c44834f007c0ac8973125a05dc4bc83cd129d05ee290877907fa26f40a084e323d206bc74691a312ba21cc43883cf0f8e217c76288ab129e05cc0bd8715190617d4011873f0e82196431385d709a105de0bb86ed07a6056449689d70f0604c45d98cfd078e253c810893f0076468c20e837312b23a44944417782b224b44eb895d02622ecc1d88cfd07ba05dc1b9893f234610720acd1b904a206d43c18f6b07fa275c4de81df003e46e40ac806d0ef20e9c1ef81f3040e08540d385f5233a406c55641a780da007c3bc8243034e49c474f41a7834e2cca10ac2050b52170c2e0826f1a562bda103c3fd13ae26f4036801f0ef2468c9848b4b040a16a41378b3c840b13b480b823a83e701b47c880d315523e5459e4159803e0ff44de824304a205641d383d107be28fc53e81f30bea3e5464382f50c16146453a833b1fbe29b423488ba83e7007c3bc8a3f14b629f41f786db0bea3e5428c8a6d0c2622ec9819027138a14c423484df046a029421b866d073a126c21a842482b328fc1958a7d0bea0f247ca8c870a32056453a41dfa37229dc3c18f7906e608ea0dac41502ef08ec49f4147824628b2076c3cb125903261b9895903da2932049cfdb08d222ec50f4031803e28fc1e68a76803f00c404989d7003d024e00f803114f225d406481f28063051c00f8a79019225d45ad8365006227440768c4f0a7201b437582f50126489428c8b55208205da049c03101262742018c01f03be00c40da8b5c83bf2d6c00f80c91452077c5ae86190cca08148108b090f9e2d52102c01f04a629e41b2820506e2364a102c03b019228a41e58147003e29e4577881104d22c241e781bf08de352a0efd2af003d051e00f8147006229e40ef8b5b06ca007c0a38781019228a45a781a512ea08f44e88c4f0a7201b417a837f040a0f7430283b11612) (ReplayFast.packedGroup 6 0x3aec3a9877f09e61704368409b87520ef450440778eea026a02cc07700b107c63438e1a8183193406041ed843e152a0ddc2f51b65048617a81208013109c0044177a4660e220b1c3f10509055e2b6879082a7009c2c34149801a058a074c5850a5d01de0c481ba80a300340898051074e0e4c1a48076813308b418a90b080ef149c00692b50a561464089814f02c60264027807718ca08ca05ec0bd0225036e32b9038818b4cf44b4838b0c9d02460188a9c81173e3c8f9404d8df607041f440058d5a1adc27984df02620014045804d040a202c96a852d040e187c752408b800a1afc225845f09e6137c045865f0121022e09884df0a5a124c2c28669236e19042108799040e19e49228b74800b13cc09886bf0896117c26f8585000a02440458993248a2dd45928a150a423422048c65d03e20d4c100866e800b161427981310d6e1afc22a84610896117c26f809101d21a1c06280db0009031634384df09e6117c225846108aa1afc35b86ad0262161404880e904aa055c39a86eb0dda497c130814905721bec24d80c5017e1d5c0a9866282af1a1c27984550d7e1adc2c2809102621ab41ec81770b423ae433d40db8cba04c435686b70d7e137c0ab83990e6a140475c8e4f0e3a312424d822701b60d0c14441578e361bac1d781ed24be491433c40e9809a1a3c67d8d2f1a5a32945be8d30812304c426f8669236e013418c815719f5013633c8b75248a0c5c08140058b0a13cc09886ad0d6e1afc22a844b08be0014255804d02ee0f6404840058d5a1adc002871d057618740748230857718fc70f40058d6e112c22f80050eaa18fc0488668800b13cc09886b708be1cd48db8003000a0d3a118c3e7073a0faa0bbc755009a1cd433b8ef720ca1ddc164817719f50816356832b09e604c432f865d0d7e193422a846108be137c3bf86fb1dca1c64372812d1e26081400183b6840b178c72785c7092608c415d90f52332081468643b78d4a34346858ca119fe12fc67a43038d02125437384ed044e318c28a86ae860300e42f0401b86020c0c00d9182874729e471d882d10561ee441188a314da24fc834861320be3f04924802314fa021c28d8b6f05064a7a1cec2a70c910e2e124892e86df2dd43d48cfc86d3342c1fc8d0686bb34f4039434f8d4a33f21a6cda1052232ba1a2c4f506890d2e01681270f7a20e463c8ee11bc108d6164823484d310b4419802b0ae2105c12c82bf1ebe317c2d58268868f021c88e81c10b9a20cc41b883f112e11c463984f723850cf62638f0c8677105c59f432186ba0d8453d42f3a0ca3792163cdb50e1236ba158cd471a921c246a142af9bc2378c3848dda84d31884134429b86363792146c6330c6e0f8213cc1d90f4d09be2b680230c8909a62f7833c84cb092c8308e9e846b0e3c132422d9afa333415f8d4e842b2f2c2fa8b908427003435c420b801a463209ec58f0b22353209dc13b027a1e52103c3e70ea233f2102d1d119fd055e1a9875b02ae16843bb4201820607ca0ffcbb509b107ce098867919f507b639a83af19f907a6623912283bf10b44458c9a83b741fc05a412f87a61ac2083c12f241a041c27a41d98b9a163c20c856d0fbe011c20c883f0f0e12b4998929e83934aac5d041b59cb643747ab41af80722eea0d4cfc110aa3be20d3c6cf000607fa02dc05b0681067e0688f9082f74a040bcc31b061e33e20bbcccf1b1a074c7454171854e1fa20acd1a30297266c1af8a6482734d34175412588c61aec91981251f060662092c45708c611344cc8f83024a1aec9198d8b132204e42bd814b197205648dc829f079e2ad44c441599b161c743bb414b8af61aec9198d8b132204e413180110b821aac35a89472522056497c814a82b3098c00a80110c861d841a6414ba4661aec4c88d8b02720b24109857b0b82083435580e904c6004494880150afe4b1439c82270eaa452469181c11bae36b455a8d071b9615d49364139841a1aac919931d05aa09e43218777051a1ba2092c6bb2466362c23192330d7626441b6829f1ee903b61ed88ca81d3197478982b08193034c049c6131d7e3f72033c0d30e09016e02d8342809f013c195808a809f00c458f8973009e2c1c5ac8771104a205c7dc808b00ce093c006809301922bb439390a5033e4bdc5a640c986ea02ea049c08b009e2c1c0188973163e02940498aed018e052a049c00d0ee2209440b882d0f72092439390f9042e2d1407484f100c24ad2033c9cf00ce00c458f8973003e046c0ac406780622c7c4b9804f160e2d643b88825102e20b43dc8fb9011607041248913003e024c1f282b9018e03b4092811f01920c548729159042e43dc078806300cd03261af8771104e22ac414880d0fd61b6c3bd87130a322eac064832081db0d7c3b88829101a1fac3e3831f019204e40b88a7681930bc41798aed0d060d1c53b826700da0a4a049c771104e22ac41288170db6092467e8093232a2d343bd852724ea082c55880a50bea0b1a049c77b0e221c4c48c8ab08117013c5838031163e007c51388dd104a205c0498b5907ce022c0e489ce8127007c4b98031163e013c5838a2715fe2374414880d104a205c04991e11562032457680ed05e23d844e7812302b31d6453b40ed944e25cc00f8031009e2c1c57f809323c22ac4304877f163e2374414880d105a)) (q (ReplayFast.packedGroup 6 0x34347bb883d0f5e1e944198e6b197e00940d8854d1afa0bcc670825b01f20ae4041913500e613ec6df80071bba412c96082d71b460b248b5872b1ac2075443c84c31b8d020e4198789032e00f46d984171a1a01ec65f802502d2018c6eb87870896020a0cbc0a91a1a065c0d88d7d03b633847d383111b45076e054807b197e00f40cb81b11afa32546d98d0d1eee20f43d781fd010a358418a82f305720b240ed81d11b4507f6686807b197e009405982b9062a0bca0cbc03d192a01ec2d48db3197e351c0019150822b03ec07c8dcf1d4635f2054cd0d00f632fc6c880a91bae04541488de10d760a6a08ac0a91bae343403d8cbf1b22059c012845504ea20f43d29135089636fa054c07b197e34346c880250152351c83c87a5107a00f40cb40a9815236fc6c88115089a34346d9807b197e169402f84df02ce00946f086a1067a10aa08ac0a91b7e11246c88de10d4201ec65f84df033234340b389d30d9e081422881fc815310dc03d84df1a1a32fc6c88167022a378401e819701520c3441c828b1afa21946a3859d0c021a3c4ef8f110982373a0fec30d1af9045621b84df1a1a01ec65f8d9102ce00942d485df052244d4893856b192a1e746f28789221e481c2638dcf0c82452425e848b0d9a045428a84771e0e145a03dc02f044601ec6eb819108ca13cc6c88a7b220e06b203dc463044601ec11c8db31a1a44140168de1211220d43c684df1bca07f434c83151f9e2d0c6be81451a8d088e68682231f6e000c88381b124c9088e6c89107044509d66d98d0d005a3a146f286bb1bc2325474a41978a6636ca054cdb3015237942bb80471e9a05a43b140a9808e009c91986bb1b22375c0b791211e9a1e743d285450f1220f48868533099234340cb8dce8107021c6e384791b7e36cc0548083192a2fec887917b106a1e3423d8ddd04ea050426584cf1e9a13ec6eb8dcf052234343878d9084eb371c23d8ddd1b7e163c64a85a900c236cc07280e71856122436f886f0e7a184c2dc846700da0a4426f84fb1b22150c686818d13b504fe2c880e501ce008c0228257185632546d98417191e222c91d8f4d0ee620cc72b8c5904ea04fc87e88a1114e204c10d90d3020245f2142c5a50a06317213fc1a318d1098e552899109be32b4880900f00da27c2067c0cf01e109862e791ae81d3190407441f7800a07da12ac0c504162c3a083d31d081e1d2c0834237871e097a118c043008a380a0ddc1bb17f63782103c6992382218c2754205800a1b3a09dc4371d8104ae05e839280d3185406883f304964324045904719264b3406d886f10f6018c0348ec91dda22dc2e78085027642740959366827714242448c5902761f9a095c0d10255068602282008257068c0d0812a8287050c98042018b9e0214011807326021e743d08e6b0fbe02dc17c8e1883ef1a1c02d8c631d6647120f8c5ab0675079e8d390c90e86335a0dbd245009d06ce0028c0a8137330418e8ca080b700140f8868717ce07dc1a487370a321bb402d84f309be0cac018804f088a081202dc0050d0e2f9c75991a0800b197c195877f006200140d9805b0e56079c04d8a150f520f1c0db91e483cf016c28c865f000a1dfc0d9803107321204399832b1946079c3378fc303e5016e002877f036600c43998ca3065600c4002877f03661ccc24082970d020e6434387350cee362c02d865f03cf1c7c131405b874e04c433781f3083a263467d88310246081c414882d104e272c40987d30ff2485402d83d7134e2d9c05789cd0ed60b0a04dc09b036e18f20d9c65f0cba1a1c002877f0402146439a83a700623c4c00f803b0c1a1d6c195864d0df603140278779046206cc71d81e71c0a24b441688250ada034487b87b91d9203c43cd82dc83670e9c92284df0a3214747eb8e7918fe20b441285a90ada208c7648d19046e06cc4b690f1207e11a472e82b907c508de1a48fd71052203406890f703a60c92118c65d0cbe007c02782010a3200c4789803b0d0e0cac37d896324be2c4c3dd8fc116d611a421b830308ed0806018865d0cbe3c4c00f803b0c1a0cac34786fb040208c4062804f20d208cc3dd877923523f647d6900316263f045b5856d204a17348b890190bf908c61008031065624b450a8c65144d080632e865f003e3c4c01d803106560e9c100892d11ca239c50a824901361dec1dd8a27044f28442a04201874e00c432e865f1e26007c01d832b077a0f1c48487a91216258c100804e836f1ccc14b81b7055a19f2100ca111fb1001637680310656001404d87a8800b00c419580c5000a205c412881f10ee1bac00f804f1faa258c92f8ef8800b1bac376871b00620cac11386ed0e360cac1008005040b04c41b740058656080409889690cbe3aec37586ed0e361b543a9877f0efa026c002834908063c8c4168877040a08dc34589cc840b0cac373898c800b04c467e805b0c2e08140028207a40626ca02dc9b902462822002c2f1061a0d0402d827f000a181a100c6eb0dda1b541958231040e0802118c7a915f62c741028ea11e162b92113cb1f169a2c1c57f8a27214a3a8457682f11ec204c434589ce840f0ff419580c50dd61bb436a834906ea007c027924d105a209443b881707fa031404d87790a821de4103820515d614744ff42079412476c58242058e46429451242018cbe) (ReplayFast.packedGroup 6 0x33dc1648cfd1d260e1438585510b9a340c04780b508f63d72047ccc50b520024072844d23ea196c8f88773012502062168837112e20f43d788331cd615cc5c3884522f244648b080e7211901367db85a900120234674817b18c24a4c20b8577026e04848cc8b35057210b4419883d106e39ac3d78897009a328467c8cf71902096c3188b87108a45e488c91611442039c0da404d862a32ac60082ff1a9d002601e8db5015a378c2b88d0f005a105c058804d125202346d282f503620bc403d8d4904ae020401b8e8f08fe33046e48045263200247a688330486047c3c3808f02a5020603d8de31a1e36d401685910ae2338c21682c103a22efc76e8833106e41f43108e57016e001c0058081172a347416e87ff124a0d2a026c04d013b1a1c03d404d809a0bc404e83a7007a36d40568de30ae2343c7d38d630b9e17b46da802d19c644ec077808523a2455483e86db03a6312c71e8f04809b02746b18259007a36d40568de30ae2343c0168d7f061a364c17a807b0b9e013415c803719c603bc04291d122aa0bdc83e876d0c420cec0e984fc809b02746b18d0f1afe0c346c982f500f6173c01e8db5015a378c2b8802d1de6338c89d80ef010a47441c1804d20f903be6da843119c5027668780bf1afe0c3407c809d1b2502fe1648236813b0a64058803d1b6a02b46f185711a1e00b420b82f525a601ec660809d1a92095c0228f7724763b748a88f4d10661884311824302d2395c3c386f30bb2033480e87ff05b902769698cc105ea01ec16480b1007a36d40568de30ae2343c0168ef317e6383c0d8825d04be338c19c874f05c6004c2ad842d12420e5c04e883d052e1e94082810717ba44d46ec844b1b8102c601e8db5015a378c2b88d0f005a000c05f808d1afe3e9c5d1830d01f2338c03d8d93085a20cc73580b1198203bc164906304ba097c5f982e105c6004c2ad833912420e5c04e8297020a0d2c083c15d02d20e043628dd8820b023468781c103a6348c392925c81df01ec671842d1066105c89d8d630cd6211205fc0ad0006378c01e8db5036224a46c98fa717460a44671807b198210b40199299106608d416b8e6b248502b62d4803d1b6a30bc687857d1f6e33040d5813719c60ae4025842d05fe117c41e8d631bb21f043d782c902d21bc46d2404b80f604841688928809302b400183690d0e01ec69290cd017e00f40468fa719d235fc07c8b35005a3764844883d0f8230bc0258049127d012e016812717ba05740178cc0809300b420b8257024608f40e180a721d6003c02480cf009608aa05fc3150d3235da058c1b125324b4c16b8bf91b36358a04fc815003e1dcc04f8467005e018449f8fcf0ab23cfc2d78446813f466c02f85a50fe645dc8cd82f5186620541b4868f086e113c04f837113361a94176812306564b7c8b98bdd1bb1027e49f809f003d02b66a085dd1a9102a61a4803b015202b423387211e4d02b6001893f01a2025c23340a980620d2400f84372096000c49f809f94ca056c536409780c2000c056801f127e4d94532408d9b86027c0588d7e806f153416782d3011a0b4c16780370926025201bc01f037a031c04b82cb006e0b3c01a80a5145a25e45ac823d0152036c07780eb09be392c135882b017e465c7238b0d11ba2c9412985af1cf61acc0ca40a992f2034c59e4097818e0b4c167808d003e124c04a89d512f2025c0188b5f16b2058453e409785a60b3c0468493012a275451680350d162c92046c4930e6d020e71090ed020d01ee0418cbf00f628746c88f831bca0c3c04b408380f63e0c0858d7d011a1a3c03d8039010637846f281ad0d3218c46c88dd7031a1c3c6e78105007a06ec05488330a1e06741c0880710b60dfc5ed832709ee0bec18983831b462b8c1ee840b08121be4173410b831601ea054c0830006351c03d803519c237846d98c95027e4542046c07b011a025e0c58d7c811b025c6f2808d061e364204bc0831bc200f46d9808d1b222f4c6a38bfb106a1e34148910b1b7e017c03d803519c2008c6478549106639ac01c8585012e1af46d1830b1afa042c36391cc812f01ec81d82b9006a33846b0808505463c3c16b838303d1023603d808d1f063792046c03d010637846d98bfb106a1e3441c889d107a1ebc419885b192a01ec01a8ce100461fdc6a3850f03620ae46be8631011a375c3878dcf22d2196c1898da3059212646b08ddd0a3e4462046c6310572020c6f0803d1b662fec41a878d0fee20e444e883d0f5e20cc7358c9500f600d467080230cb60c4c6d182c91ac22114042911901ce023403682070a420892046cc8f0b7a15243b68c850545020e7c5807b815201ec0908de080f7065c01e8c9500f616a46d984170152343465f80251eee20cc72b80831afa06c46a3800304ae011476e8c590bb204fc875832705ae03446708165022a025c2948787011a3582041cd0d24c600f464a807b1b6634347bb8833032e105c0548cbf004a1934041868900da0194179854d03620ae46708d7d09f6096c07c8ddd0f0e021c23d8dc68107193401e8c9500f636cc6868f77107a1e944198e57032e105c0548349197e009461580831a8e095c0228edd0b3e31642ec813f22c60b943b983270ce60b5c0688ce102be059408a86a7012e1e1c45c8d61011a086a041c0a90c9a00f464a807b1b66)))) (q (q (q (ReplayFast.packedGroup 6 0x44d400185b517e60dc44f740ff80f60ae409b8d25194233fc6878cf91a02096c318858f082e007c44585f11f19009615c8115026e112c343807b1a4a05740d880ff0006007c2f8879f004a328467f90eb19e900965cf8003023232c46d8813d1a7636ac012835d04ae18bc8984119a3c600b4419883d0f4a0d746598ca7023232da08ac687021633ec6c983151ada24a47d3811482171a1c0858fa7069224a408582b9237d042e03d810b0242047c2258000824301ec085813f0242000409381530582118464c4153824e00042308cae824f000403d8047024e059c0ab81531b41055e0b38127008e000403d8df902a715b47a684551a3d04fe67e82c11989049e0308f2d0699048622f8000823f33541608d968217047c082810a823f42c405f810502f2343a089c0bf1af5042e08d831b00110276000809d09e6023a04ec03100f6000426f82b9003e17d45928647036d000615c813705720274083829d024e390408f8375029e4194287825f022600fc000810b0362433400f846b013f16d404f410b824e0bd403d82b9013a041c08f90650a1e097c01f800105820dd4001810b0e2e29ea08fc2b920ca0ae40938bf300060a7472082f500f60274083815d186617448cc810b1a3e047c74a883d0f4a01cc02281211a71042e001812705ea01ec15c8e41053a027409f810b017e44ec73282151d01042e001807b020e05740a9915f021643ac5bc4153995643ac69a413f9aaa36d467f812f817e2d22093c29d0572264204eccdb013a1a1c03d82bf1ab60ae405f8d77024e41946ec412785720c542878d06813b10fc04e412180f60b046fc83a119c5041e15c8137020d047e64c82c1195d041e082810709be0ae4287803f04bd042e6878ca11a16085467f41078d0e042c083807a8217041408f84df057205a408582f51d1e01ec7408cc105820c5465780bf1955041e0478106823f137c000410b857238a2000c2b91d1e04dc000410793aa02be2fa801e811f1a1c082808f09263e9c39b408f8572390419581070572041408d8bb302160234494808f0362012c057800313d1042e083811b020a002418d810b02f6045605f8c888217041c08d810500120c5419582b90d4a012c12e825f0006004c2ad81451c1e08b41718397025e0ad2083c32b02620ae48328107001224a40bd8fa70d0e02fc858410786561bec17a85c500f604140838fa70d82159a083c2f500120ae40108cc5216233f401781371c8202fc65090cd19fe33e45fd825b0c6220e441a889d0f1a007c67f807b0ae617c419d85ab0b5a231a082c2b920c903e611880ce81df209440b882d0f72215c636820118fd03060d084b8816f00dc779408981120aa414040b187ba46d2056d02f00050106000823919c60f0c66f811b19a6466420b9089106620e441a8315113a1e3466680ad19b2192c66f800316863322000ccdb19be326400080b10f4a20f45fd803d19a5000605b8cd919be030401e86410b0a336c64c8793172e334c0008ccf220a06c40088bef0ec233341888cd107b23ea2000c025211220d43c6883910ca20f43d285710d420a4483884eb22c600045ee87790482010402184af038a03aa060cce3062a33340d8831b199d02de01e8cd3082e337c66d811b233242244198839113a20d43c680ad19c6219441e87a50f1202dc6678c7502d61a846648f1109d2335426391071ac902de2548cdb19be441c64c920719aa02c40d8904b0b464194666817706223342058c003199201148b140ad99b618bc34c83150636305c6668ccf0d0e01ec2db81b1199102160428260813733043848cba812737043848dbc804301ec1d38009125215cc385831d198a0b0401082390126349c04d85fd113211e43d6926e8137173423c8d028043002418e83a712520084685808d036233d42c8825700f633141608003176e1c2c2b9919919fe02b420b8e9523a248ec32883690d2e1a440ab8f31106620f42e5843b0c4a395c3d788050136024c2ec8eed0169024e004808d01823d7404d831d0362331467a81cd038e008404940ad991e33fa049c0931a15008601e80208127054c2458cfe811f338c668831d0a1e3312040c08119ed013615f82fe809701340478929017e3e9c7db85a9026e2e8c15c804b0126047400480ad07de02c40188158816332b467d8d83199e35440e58e8a815b3e1c18d8cff198a10c467b40939f1200545d18137017e3e9c0c986011c4a0c1418385991fda0e0c1e7836d1f0d023e026800900420c74047801f01263e2400a82f50afa04dc1668563002606c44cc85a9015a126c28c80b100620b6402782330c1a46a2058c41305f902b62b1853b0a2211ec21185130452078417481930d8617fa049cf89002a013417a857d026e023c166853b03623a8c46a83cf012611340aa4093866603fc162408f8012008418e813705723e2400a804d0362048414c82c91b2a34e420b8e851066023c00f80090ca6048437e870104ae0c7460685730b5217bc51087df0b26148a047c0091d0a20dc44b8839113a20cc72b87891f6e0c746578c0d0ae630742a385490aa2172c2e4865b0d1e1dcc0c98e25060a166c19391f51e3247c4722903f0ce2114a010c009024215cc09b82b91f12008402681b113320bc47db8cff1942331467a842d106620f441c88370f121ebc44e88970102) (ReplayFast.packedGroup 6 0x6fc3cc8299086e05541d2412f94ca01b458f8e8d0a424cf48128ac9135e04d444140e5a47e2cbc4b58acf1a2247ca05ac11f00ca029458f923f016a24ac293825501bb259c4aa8615163e29942a181eb10de0a3c06e8960816b047c032802309ee2c7c5328001003e48fc1258543204a04bc5644065963e48fc05a811f12c6008c27b800100ca286c0978a1280cb2c7c91f80b5018a047c07289630a8621c47628a6500ca046427982d700461a1c00080a7027224344878ab3165e1f3c2908b01054e2f341d39005001e1e5441e87f5054235ac6b4842d08f600f42724139816a03944b180a7023e031401184f7163e48fc532800102722c6430990ab2606469c2e68c970b66397a09ccb1f247e03142a18875114621c44558ec5023e29944b180650002148409a91a7090e220c3088905120e2a6c090909b0c1e234480286531e7104d608c84f300c229942d482911b160dd40e787f30d11039605a80c505ae047c27b8b1f247e2994000854310de214409a806d01ca262c4e389c3134626ec7ee852126062dac2348e61192e220c1c68847136e21040b890070e1a443a09ac11f163e29944b3896b125642f448d89610c2646cc1488174816b047c052806109ee2c7c91f8a65000207040938135161e236446b8967129a25ac5ea895b07de1b6c05a89610f4e150c30993030f1220fc43781eb07c217cc2f78c9710a216b43ef9335094104d60e0802309ee48fc03689c3137604be125861321564c0c1418c96824f0464028c4f300a202ea08fc963163e48fc08f4121874e2f3457c411f8e062c4a08ccb1f003e299408c8b2302c2258a08ccb2312c6007c53285b5137a000408c8a1502422c94290811e8243000454e824b003e29942da87790d0e048426f84e1163605445898fa501a63e8c44180c900c23b04052851924be11a421b9185096a12dc24d8fbb09b610d42198efd1ea644bc8224121849616d409041198b6a0462090c36503cd04660068a9d018e0ed45928119023f220c58941198a32146c1058b1c81ef0394244815f01ee2d9207fc3a701fe1a3208bced723e504564f7865516b103d61b18f1c80c7034c309877b04920fb4416882510561ee441188a31d3e129c94680630b1e17cc2f7887d0b761b5c44483e10f1219d421e40e38ef2185406881fb01c6036c3dc86a1114e39da003c24b0c2a4d243bc8ef916e203d463288bd10de21d443b810507560d5476488a3000d044e1f991f3259a21cc4378555116a3962087c0c70415042e2d8820082130f5407f4107818e094402e83db24ea00e41cd41058c2a21bc43a887b1d92392c451882f116e215c967862904de101a06cc0d1049a1854917808b234e324c06d886f004615b476482bd1dd9033e03280ce800f1de430a92cf192616c434a82030b9617f44498e6b1cae0364152800701aa347425c40d985ba0b6c06c827681ff0a9c04e40f58b5618448d940f38ce60d642da86a8817f001483b40af802e32b204fc3dd00b5027601b82d4812f0b246a8408f8c2a14848d44079a0ce216433240498006363c69b8f17199d005e88380171d1d00ce347805b011d005e11c84611f6e00cc00b850b04f64cfc17580a8802f00bc7e7855900f200cc7db8017047211843438097013a063c1a48fcf0aba00dc16a83a71f6e018404f800314f6299449f8edf0492012441681ef0f72032c078409f80f6007c1a4823900c206c48668623013e2c8c4bb934b1675027623080171f6e01e47e78061233600fc00f8b2312ee2cec004831b10d9025e1bd918f034d01e601b868700660b5400b80f507ba00bc23089d700f100ce00b84610d0e0b2401980f5005e4abc43480798b5e01e2019c02f05923edc00b846112520d241dc818f130e023408781b10066032c04b4033822e06c485992090006162200bc18b005e062400b82c900a9005e0178189030a00340c58037057208e401984610d0e0b547db81351f9e0c242858c330212156400b809d015e1bec05f833f05ae01ec68d85fd112639ac3b48d4f1aa20c3c6b140bf985a069a057cd230ea615fc0d3409d853e4bcc07a80798d6645ca00bcfcf0ab600340198135021201e40c180f3031206140c585e108461fa497483e7002e04e204cc17b0011023e3a88869141d00b655989ad135616d412581e6804b15949b0842280272c944bc815b167900062e88025098a02dc343800119fe36d46aa812f1a3d000601280b70d0e0ae400081371a16378c7328df9062a044c6d0400185723f8400080af00f5000601280b7021616a415c802d1fc2000c05f82b917e609740098e0f000202dc01281b1067202741c082b90012023404c82e30ec900b60168687004a131405b9199021601ec04e85f7011e02fe67d8d930e5a332c18a80bf1ad9023e2f88571016e0094000808f036223f453d8009166a19440f8402d804a131405b91990ae23a5441a878d107222740008107021600b469b8cf519922f3c6a482f5118e01ec13482c1062a34cc69c80bf1a6900b601284c5016e466491d8edd0b22095c2b88e951066105c343807b0be21f7c3288008804b000404782b90c16000404782b9237e02743324001820a0ae474784c5057200947798000804b002415c81150d0e04dc2258025219a03fc27984df021633a415c813702ba00b47428315107a007c6558d730f4a)) (q (ReplayFast.packedGroup 6 0xd4343807b089601ac01c800b000201c46c28da705222fec7bd88390a9215442e385cf113a24547178d570d1e370481d858505664b5c04181f515d101c6343807b0016005c01a806b0896325404386210c463e2c0008071180e333c6c18d890eae03845fd8f7b08d21334419883d0b96173c3c4885b0f5e0fd46a8917b104602847e084b280e3011c005858f0d0e325414880710d3a2452038c00b0522011c2c78687192a00d403d80011826334c6d5802300fe2224447888d0f121e8c44b917b221a01cc03885fd1cda034c0a0816d0aa61d1203fc00f1b5e002c1488687192a01ac01c91710ade1a3c6da903b0b0a05f403f866511a604c40e4841106c2497a043c0010a8e226444a883b0f1a02446c18cb11b4e0a4489e406b8016003c7c584df0e1e11542258087173e3e0c17a807b1a4a005c00080950136024c2c7806b15660b2404587090ca6160c6ae408b800236d48578d6280d7005c7c182f500f6026c6928035023617bc0358ddf1b5e337432986550676245412d80031af205140ce4087816a110c00782f500f606341a480350016137c08d80870116301400f8469014902d6225870f031a00e427690d5168204c4287837d0e962f7a052c0a513062d844ee824310a63f02052c20912362f844bf408b8c46007a043c443167901ae17a807b0c42188c2f782f5012a0e9c00b807b013632541a487090dfe36d46718c2f1ba20c9425f880905620f8414681b10b1a0cec12d8d7e801711847c58cbd001e376c611800109be046c01a845519be36c4011806b06920bd47c1870f00f630cc1578de31b9a3b848e88a930c5e20cc41c85cb0b92216c44e8b8f0ee61654315867111424424258880d001607e418f406b9f16363c0c58d7b1f160c3c7c18de2801f122c01a80170d0e01ec7c58001001e36c466f8575012201ac23d8dc4801f122c225847b0d0e325401a801700f6106c0078087012220cc0458789196a45ec6db40879b5232c46698da70b9a021c1b5400f88361a1c64a818b006a005c03d8001014a304c6d48cb119a6369c6b885cd0046021c2c78047093a127c12d80b50f4e224c8c0911d1d2e17f407381c10c461bec29684f7192e213c3cb800f0fb6040407e86390c6a14da05ac25b008e163c3c487df043a443c3168dab098e3cd2052c035002e1a1c03d8091106a022c3c68db7014a3e0c6e440a5831635d400b8cb50ade361c0c691eb06263662048c42d11163262045c68700f617340c58035002e000441988370f12225c63986fb00d632646668cd504b6163c88787df098e18b4318863b1f523cd4677406b907a1ebc015834680c301ac030838080d70184017800104c50186195800102fa3b54006800880b30c84028ca65163e00a426f805112c6092c02c801f164a146c871886f10ea2144725806b142a092c58980d316d6220c74f930f086e16a403089bd0e5204aa035cb1f12c60464014805100b2007c1258b2521c621bc433885109be141c254806b16364ab421b806480d72c7c4b1802900a2016400f824b164a438c43788670a0e2144264806596d62c4a02cc01f12c600a426f8119000201940488b1d00ce30e460f805917521ec4589935f10a23f045b58469086e451c5f283791e0d01960288b25163e258c028923f00522994000806510ea392c43788510496409426f8a150a422c741258b131d3e3f045b5888300c211a473084370b520e343948fdb15f5019661b8a1480b3258c5328b1301a64c3c4de405192c604640288687000a1dfc83b8b1c80a304641958b1f00022a7402d83d709ee0e9c92f8a1515f6007c0d287791df21f544378b75102e2e048528ae48053258c0008a9d0052046402d832b018a2c7c02c8a150a3a14f44388ec5074e40141eb88751c9621bc4338851034a242457d801f16260fbc3718ff123261de45b5905900a101660148119000a1dfc343805901a641dc58a4059823200a419580c5000a1dfc58f868714ca000402c907700b60e9c5938a17153e2c543bc91f3204a0f5c5c0820910de2bf413f8ae71cc2205c905405983662c9c4df806d011500a65928065163a00a450a8029163e0194594811900b214b42798dd280b32c7c91f8029018a0194594853f10e23b1434289bc80a3417c381888316d611b405584dc8053258c5928065163e00a428d8b1c8053299408c801f163e01940008029153e031c02880d3162901468f988751c96022c987806100a226fa014c01f163e48fc58f91f310ea392c5328119000200a405280c720be2a6a014c24b23e621d472580cf10de219c0e0806b0196085c10c80cd01a63e644838905005226ec05d805900a100a68f988730f8e092c03681730d3e00a407d878e80d747cc43a8e4b10de219c428824b0382022c075930f00c201ac02888db13760824981888316d611b413c911c80cf149c087406592c6047c532806d163e019491f80b500ce26ea05ac11f163e02d40328061017a286c06d80d3142502f608c812709e602f205ac065163e02d4597896b01b6034c58c40b5a67a019458f923f14ca3a344b190bf016a2c5c8128ac8816b2c7c0328963217e148400081c1247e2a6c09080eb042e3f2a032c11f163e48fc03280b5267a037458f8a6500ca039405a8e8d10de2144764811f247e0464036812f0f9e2b344e18b17160213cc81f900b0dee) (ReplayFast.packedGroup 6 0xecc52d404580b627a201ac37301da27a2008c011006200a2008c0350096016c014801106fe388406b403594ee012c02d899b0052408401d806714f60114273803500c60dfc6c54067809600a4810803b079e29dc15c8a7900a61db402d899b21ce0044033892311c2238c0394067809646e40144063818e002c466405da04200ea02dc01100b6017453183b10022016c02e8a63034629e454387790382266c73d81230fa90176008805b129200045228a79150e1de447e88ff0382266c873802920420f3c039803a80b724fc014899b0002016c5209205006229ea02dc99b21ce1a1c0148a7714f230dc29087cf10de21d442888671c96016c01d902100f623b42f98a59217e220c0d48b6b1d3e008c05381d90b1e222490285ba80b730dc43a88a31c9621bc76485210eda1854047819f03f6034477690fd05be15b42c891790fe21f8c3c68c590b760d6c33984e70225014e0088a7c8053266c008802914ee01441af8051048a29e4926882d10ee01d449f4029802200a45338029002229ac0148011075a01444cd8029074e1a1c53c801100b6014470e8051048a042404e803b0532014c06890c3100605bc982405b877e2522014c14b248e07040a580111336496c3478a7900a209147ea882b1146016c543894511f623e40148a6e80b729e4122877b074624fc1328a6c80a70a641538eed007501164cd8a7b06b6139c53c897b11d623a4034401193360044028835f0656014c1c0804503e5014e028835f14f2439c02d804f249a0e9c41687d313d21dfc34380bf0f8629d2022c99b002201441af80af065629e4022816902463ab4491404580220cac4cd805106be165a008c01114ed00d653c892311c6238403440118022296c0008011006a1a1c51f809d0532266c02d8a7b09ce3ba410f92a106fe03d48738a7920420ca453091df00761464292864d066a045c03b922903fe250201ac3dd1e890046000801107ba28fa008c32b026205fc67e83b113d1003e04f8783079e3adc001821f04420b2400787390b42186c9948585220a00442288395050d003e3c18f6f0d4616fc97c40078096014c53c8051000e003c02c8035008a3ab453b4045928a11140338c1a806b137c00b8148801f003c003805314f600ec01a893f018a29e4028877b01c6041403f403580a6031400780070096083403d8a7b00a229e4000803b127e2a1c47c88fb13da0f1401a400f80a6012c1068007007629dc028924514f20e9c49d809d0532045a003c0530096000401d832b127e0314106807b14f201443bd8a7b001e001c02280e3020a23c447989e91df2075c01a40458656031403d805114f223e447d89ed077a00d6068877b1c0a49f4350856d0b56430c2b4832d008a03ba003c0d10656031437d8a7900a21dec53d800711f223ec4f68a6f00ba36741eb8a8514be0cb40d1803480bb0ef4028400781b2001c07181d72489003e26f800e80a7010c025c001147d010e107805d057200ec53c806300d61de4029804b124627cc47188e113c6092c0388a7b008627941e780739cf6089a021c67304961854068877907e61b6c25d85db0a4614c421d87b1100216c42d5882103f6010c078407193ae083a025c20f00c6014c035803b13ae090453c87790c2a01741f98a7b00e2252421789370ce6012c4378ec909760f8449c86d9079e250c8cb8299207e24f2038c05d00e229e430a82b901a2020c2908c370f9e4c445b8819f10de17bc055804500e63b243ce909f05b9020e53c80d104ae09043bc861507e623fc52a867304e609c403f886f10ea3b2440b83e11c96228c16e848703f603c408590fc80ff29e403ace7b1df101c61208a790c2a01c406888b70ffe200c764881310ee1ee444f91f3186e07ec0788e770d421a4c47f88fd14aa029c055832f01f2050a038ca790ef218541f98949085e24dc339804b10de3b2425d83e105b624e436c8299079e465c4a1405386e201ac01d8a790c2a017412989d721da4bcc75b8a7b079e0bc43a582111fda099c038892313d622dc7e4805280e329e430a824100e225245318a8101a2068c2e9805280e3090453c86150a42012c4378ec9102e22dc625893880d700ec53c861500ba0fcc4f68a870eda01ac1b889d721da4bcc53d83cf05e2297c6358211189629fc40c867107f501ae5288a8700ba3d1c03583cf047e29ec03886d915064ac4588847b00e901c63398a79150e1db430a83f307c2230c73d8f1e80d7275c7e64063a55e083a025cee314f1010e0608eec806b06e4414880d104a0ef41f683871c7e029c05580f700860c7c07e93008053018c014402b807a3e2c02540298c26396a012c0171f16007435d8ab51f1600742e181ab023a246c00286bb0b821a1c01e85a91f52155c40586410c1a113409284d503ca43043b68025093614648d489ce804b246c2d484690192272200ec03d0095003e0148321248d002e007800b007200d4035802b0df600f4225868700e23ea409991b5003a04c40128c0480e301c464a807b002e4a0c04d80930b1e011c03f8915058d01fe34d83671e9a36d2038c07b002e3e0c9418291013500ae01e802b007201c40068e5080e33484015c06b006a00e400b800b001e0004343807b00e202bc6588c99005610b48e888390aa2173c44e8e2f1952330415992d719560c2c6574071801e))) (q (q (ReplayFast.packedGroup 6 0x144d2402b800a2a52014c0051585009600289ac80470014560401d800a26aa00dc005156100660028136801b002c0064013800a0e42006c6bb003900160028f8b000a0034009802520d9004e00e8004801f01ec6c18d370aea3d52006c02b000b00140098e21001e0014009825107b608348dc8039013a002c006801106fe00f40ce8003066e1564369835102c5004e00b800f000a004c3c1809f001600640c086ce8033002c80b87831f060ddc8d08011091a120c00140138032004c014800f001600140ae82531e863aa40cd814d0072000c52180430111004e007800b0036004401e8f090026119a00dc00f0016001475480488033003c098800f0692002c08d800502ba0dc49578019000629e4021917314f601741cf8985064a203c411803d08ce10dc5b58a6c8033003c0058048801f005c00c8005001e000c014815d04a62e240218eb70e9a021a007c019000a0a7c00d800f263a10342078e0b043e1d2c22883431eb24412007c019000a0a7c0118011001e1992011c0b10331006e00c89290032001410683a7079e006c916807b0012026401e80231a4a015401b82c911aa02bc67d8ccf1b0a35446c49199173e011c2c782590109006e00283cf003200c4008800f003600cc1a2881d188a134c0ee4033841a015403d401b879e006c04c403184a63d2c5c492791d6e02441648280803300141068031065646e41ed809d0cca00641ed82511ea2023401b88cd258e01942b28534806300640028033006200440178003245a0284052803d011606c42338373011a01f45da403180620062019c20d00f6006400283a707ba00dc01e82c9004600c40088003011606c41b986650012007c59a8ce900a616b4216841719f22a5c67b4031800a05741b880430116000a00cc005006200141068019255e0f743c0801106fe0274757800306620ce4035812d01190066106803d00f61994692800922e6000c0d88037041a01ec8cc808d19d22cd40048e95059220cc7358bf91b3633da003c37104a600640ae8fef064602ca002c007000a002c7c1933f007200f40198011005e000c23387470027043405640058066004c01e8007041a00ec0028585236e05640258b688077083403d8013007a005c02a804c802700f40198007002e004c35f80051f52119c320902f0051004e01e8037002e08341a48033000e0024010801309be0d240288f23009d004e03d8467003e10dc58780630a321c240fb80128067001c279803300763e0c367403b80660034003803d09e61a3c1068189030e3e0c02d933f0156000c01d807f0592267a019c0070066005c08e4033800e0dd4279803d002e3fbc23387f3006600f40544033806e005c279868f01060b2403480b90066267a02ac03706920ae401e80091252466418d830f05923284662808119fd001e02c80068093067401e8559231d001e003805500ae04c475e86650091015e1068055006e01ec6c7856d002e0ae401e8d8303be20dc44b804d0cca161433386fb0c86458404b8b68809b360c67d807b0572364c49482c9009a354437d8c5e80ab001c1c04023806e005c6118da10592008a029d0db0caa051c7244049801600dc00b820d007a466c6c184670092017c025809d00aa36040d782ab0221012e01b804a809b00dc01e892900970b247458bd71f0d009e34c83f3140210a430186fd0e0220f441b85490b1a162c2c8845d0f5e225c2fc8ca7199220040138052804736c466f8d0b197a01346af4007806e005c00380230922093c094800d04264a2c117814f0bd23bc404c40238096001c0578037002e05740cc8f83007a119c6c5919b199e069c6c180230856131c7b2400780a200dc00b820d000e00341958149236a137c01080091e460452003c04b007a005c233837b029e01440ae820d00ce000c53d800700763b7c414880d00ae046c01c819d063e1564178911f0135015e01e801702ba3fbc04182c900ad019e01e801708ce0dec0a78037041a48b419c807300ce3e0c01c8187014e023c049807100ee0254051809d2226135c3a6875507ce09b4397406786f600f400b8467245a0ce40d8814f006e083415c8fef1dfa466405a8067059201c4035808d0b0a04b4333849b0c8201e2033c0171fde48b40d8911300ce135c3aa807501d21bec03d8b6319d2474423d8d1a816b1e1405a809d011a01ac24240b58592348c3aa8066816726a47be80870006001a01dc0ff0075010e16b8042800f0b5c00340ab85ae0c02044c089007502a616b80a8814f0a1401d40a585ae07b2050c2d7157d026e27c803a812b421c01d40938ece00ea048cc6f0075023e281803a81170b5c7b7408785de00ea041c2e9007501fe175803a80ef037c01d40758c3600ea039c27d007501c6154803a80d70b8c01d4069854e00ea033c7390075019616b82b68097014426f810300a2012c53b4063803e013c77188bd10de2144032896280b700f41ba8de880a712e406880d50165012e00f80c50ac2153c4f740458476004201ac33106ea00a2015d233005500a60018011933600a4873805b00a6012c53b8011006a0114033893514f200ec1ed8a7b09ce0ae407a8655020e146455e8077076601a40318e87128223d447b875c80d329e449c88ef11da01a2033c053133600a402d804b14ee004401a8a7b008a40840838519157a) (ReplayFast.packedGroup 4 0x46000801f005e0044010804d00460dfc00a802700da007401285b5005a011c0188be501a604ea013c043004d0056000802300420134008802f09be002c00a802780e206c400c800280470004010804d002201a405784df0029008600280110f0601941b9868300d2003402486ca8027019c0148013006d0056036802c802703cc01540058092010c05b8039003200040278053004200fc020800500c2017c0e98012800b005c0218021000a3fbc02480090072006401f8315007a014c2ae856b0d0e01ec01d8015016e00041ba933f00ae0c1404380031aee35ec0138ce8800b010c00c8053002e00040028381006a01ac038402180a60004027805100ce1dec02480430d0e02dc010840110521fac00c84df1aa6040c02c80030a9e099c0d8802305260a547b0804480a701240218687016e008400b80010096137c02d404580020044148805d00da014a002c005008901860028060805b00140164071800a091a035c00508b501a60028e2880cf00145594065800a08ea031c0051da9017e00289f880bb00144f8405b800a316a02cc0052201015e0028bf280ab00140614053800a403a027c00506ad013600285e4809700144c84049800a4192023c00503c5010e002850e8077001412e4039800a097a01bc005148900ce002894e8063)) (q (ReplayFast.packedGroup 2 0x2600180170095000e00f8001000a1a1c008807b13ae057426f800b001a06441b8800f23e621cc22f88b50012004c814803d0092015c2478d25000601c46748f5522bd002600280010022002c4eb86fb0092018c004400f8002006a006c0050002002c4eb815d00de003484a8055195a00f402b8003001d) (ReplayFast.packedGroup 0 0x40198043000a0044004800313ae005c01e8019000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27926 : (runProg 6 (evenMask 217) (s27926,get4 s27926 0) p27926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h84 h88 h90 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z717,(R Z5124 u120 120),Z717,Z717⟩,⟨(R Z1628 u24 24),(R (R Z6349 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u102 Z2787 102),Z7686,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5302 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u102 Z1955 102),Z6628,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z4341 u42 42) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5660 u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2312,(R (R Z7086 u24 24) u88 88),Z2312,Z2312⟩,Z3188⟩,⟨⟨Z595,(R (R Z4899 u72 72) u112 112),Z595,Z595⟩,⟨(R (R Z1446 u84 84) u90 90),Z5988,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7501 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨(R u79 Z744 79),(R Z5170 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6388 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2860,Z7848,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1044,(R Z5369 u112 112),Z1044,Z1044⟩,⟨(R Z1998 u40 40),(R (R Z6734 u24 24) u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3091⟩,⟨⟨(R u26 Z465 26),(R Z4749 u72 72),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R (R (R Z5735 u42 42) u106 106) u120 120),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2364,Z7117,Z2364,Z2364⟩,Z3216⟩,⟨⟨(R u15 Z619 15),(R Z4936 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1496,Z6064,Z1496,Z1496⟩,⟨(R u113 Z2633 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u15 Z762 15),(R (R Z5204 u84 84) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1800 100),Z6460,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2946 113)⟩,⟨⟨Z290,Z3871,Z290,Z290⟩,⟨Z1096,(R Z5413 u112 112),Z1096,Z1096⟩,⟨(R Z2133 u106 106),(R (R Z6805 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3114⟩,⟨⟨(R u15 Z519 15),(R (R Z4778 u72 72) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1389,(R Z5837 u103 103),Z1389,Z1389⟩,⟨(R Z2478 u40 40),(R (R Z7315 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3238 63)⟩,⟨⟨Z671,(R Z5008 u112 112),Z671,Z671⟩,⟨Z1514,Z6128,Z1514,Z1514⟩,⟨(R u100 Z2681 100),(R (R Z7538 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3420⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z5256 u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6540,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R Z3012 u106 106)⟩,⟨⟨(R u79 Z343 79),(R Z4121 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1167,(R (R Z5591 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2248,(R (R Z6957 u24 24) u88 88),Z2248,Z2248⟩,(R u63 Z3139 63)⟩,⟨⟨Z569,(R (R Z4851 u72 72) u103 103),Z569,Z569⟩,⟨(R u26 Z1407 26),(R Z5859 u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2530 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z696,Z5056,Z696,Z696⟩,⟨Z1546,Z6264,Z1546,Z1546⟩,⟨(R u113 Z2738 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z721,(R (R Z5131 u42 42) u106 106),Z721,Z721⟩,⟨Z1644,(R (R Z6354 u24 24) u88 88),Z1644,Z1644⟩,⟨(R u102 Z2799 102),Z7724,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z969 u81 81),(R (R Z5310 u84 84) u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1959 102),Z6672,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4525 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1287 u81 81),(R (R (R Z5690 u42 42) u106 106) u120 120),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2319,(R (R Z7091 u24 24) u88 88),Z2319,Z2319⟩,Z3194⟩,⟨⟨Z605,(R Z4904 u84 84),Z605,Z605⟩,⟨Z1469,Z6008,Z1469,Z1469⟩,⟨Z2594,(R (R Z7506 u24 24) u88 88),Z2594,Z2594⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z748 79),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z6392 u24 24) u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R (R Z2883 u24 24) u40 40)⟩,⟨⟨Z250,Z3832,Z250,Z250⟩,⟨Z1052,(R (R (R Z5390 u42 42) u103 103) u106 106),Z1052,Z1052⟩,⟨Z2083,(R (R Z6779 u24 24) u88 88),Z2083,Z2083⟩,Z3096⟩,⟨⟨Z486,(R Z4756 u72 72),Z486,Z486⟩,⟨Z1362,Z5746,Z1362,Z1362⟩,⟨Z2384,Z7126,Z2384,Z2384⟩,Z3221⟩,⟨⟨(R u15 Z631 15),Z4946,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u26 Z1501 26),Z6084,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2647,(R (R Z7523 u24 24) u88 88),Z2647,Z2647⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u15 Z766 15),(R Z5220 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1847 100),Z6476,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u113 Z2956 113)⟩,⟨⟨(R Z294 u72 72),Z3880,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u82 Z1107 82),(R Z5456 u103 103),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2191,(R (R Z6918 u24 24) u88 88),Z2191,Z2191⟩,Z3118⟩,⟨⟨Z536,(R (R Z4783 u72 72) u84 84),Z536,Z536⟩,⟨Z1394,(R (R Z5841 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3248 127)⟩,⟨⟨Z680,(R (R (R Z5029 u42 42) u103 103) u106 106),Z680,Z680⟩,⟨(R u26 Z1518 26),Z6164,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2701 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3436⟩⟩,⟨⟨⟨Z152,Z3735,Z152,Z152⟩,⟨Z922,(R Z5266 u84 84),Z922,Z922⟩,⟨Z1871,Z6564,Z1871,Z1871⟩,(R (R Z3016 u90 90) u106 106)⟩,⟨⟨(R Z374 u24 24),(R Z4201 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1176 u88 88),Z5606,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6979,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u127 Z3152 127)⟩,⟨⟨Z580,(R Z4857 u72 72),Z580,Z580⟩,⟨Z1411,(R Z5872 u120 120),Z1411,Z1411⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7479,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3264⟩,⟨⟨Z704,(R (R (R Z5066 u42 42) u84 84) u106 106),Z704,Z704⟩,⟨(R Z1551 u90 90),Z6288,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2745 113),Z7575,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z727 15),Z5137,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1655,(R (R Z6360 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u63 Z2811 63),Z7732,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3808,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z990,(R (R Z5345 u42 42) u106 106),Z990,Z990⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6696,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3073⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4657 u42 42) u106 106) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1294 26),Z5707,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2343,Z7095,Z2343,Z2343⟩,Z3199⟩,⟨⟨Z611,Z4919,Z611,Z611⟩,⟨Z1479,Z6028,Z1479,Z1479⟩,⟨(R u49 Z2598 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z752 79),(R (R Z5187 u112 112) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6398 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u49 Z2921 49)⟩,⟨⟨(R Z269 u38 38),Z3858,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1070 u81 81),(R (R (R Z5399 u42 42) u106 106) u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2107 u42 42),(R (R Z6796 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3105⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4765 u72 72) u120 120),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1369,Z5752,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7167,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3225⟩,⟨⟨(R u79 Z646 79),(R (R Z4959 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1506 26),Z6106,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2658,(R (R Z7528 u24 24) u88 88),Z2658,Z2658⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z787 79),(R (R Z5243 u84 84) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1853 100),Z6500,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u26 Z2969 26)⟩,⟨⟨(R u15 Z308 15),Z3884,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1120 82),(R (R (R Z5481 u42 42) u103 103) u106 106),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2214,(R (R Z6948 u24 24) u88 88),Z2214,Z2214⟩,Z3122⟩,⟨⟨(R u79 Z545 79),(R Z4794 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u26 Z1398 26),(R (R Z5845 u42 42) u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2518 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3252 127)⟩,⟨⟨Z688,(R (R (R Z5039 u42 42) u106 106) u120 120),Z688,Z688⟩,⟨Z1529,(R (R Z6240 u24 24) u88 88),Z1529,Z1529⟩,⟨(R u49 Z2712 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3455⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3759,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z934,(R (R Z5290 u84 84) u103 103),Z934,Z934⟩,⟨(R Z1896 u38 38),Z6584,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3024 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4225 u42 42) u84 84) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1235,(R (R Z5637 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2278,Z7032,Z2278,Z2278⟩,(R u127 Z3163 127)⟩,⟨⟨Z586,(R (R (R Z4884 u42 42) u72 72) u106 106),Z586,Z586⟩,⟨Z1426,Z5922,Z1426,Z1426⟩,⟨(R u49 Z2544 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z708,(R Z5071 u84 84),Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6304,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2757,Z7584,Z2757,Z2757⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z735 15),(R Z5144 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6368 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),Z7767,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,(R (R Z5356 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u102 Z1968 102),(R (R Z6717 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3085⟩,⟨⟨Z455,(R Z4740 u72 72),Z455,Z455⟩,⟨(R u26 Z1301 26),(R Z5731 u103 103),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2348,Z7102,Z2348,Z2348⟩,Z3209⟩,⟨⟨Z615,(R Z4926 u84 84),Z615,Z615⟩,⟨Z1490,(R (R Z6046 u24 24) u88 88),Z1490,Z1490⟩,⟨(R u113 Z2622 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3637,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z758,(R Z5195 u84 84),Z758,Z758⟩,⟨Z1783,Z6428,Z1783,Z1783⟩,(R u49 Z2930 49)⟩,⟨⟨(R Z273 u38 38),Z3863,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1076,(R Z5404 u112 112),Z1076,Z1076⟩,⟨Z2125,(R (R Z6801 u24 24) u88 88),Z2125,Z2125⟩,Z3110⟩,⟨⟨Z512,(R (R Z4772 u72 72) u84 84),Z512,Z512⟩,⟨Z1376,(R (R (R (R Z5820 u42 42) u103 103) u106 106) u120 120),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7309 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3229⟩,⟨⟨(R u79 Z657 79),(R (R Z4995 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R (R Z6114 u24 24) u88 88),Z1510,Z1510⟩,⟨(R Z2670 u36 36),(R (R Z7533 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5250 u84 84) u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6520,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u26 Z2983 26)⟩,⟨⟨(R u15 Z317 15),(R Z4007 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1142,(R (R (R Z5490 u42 42) u106 106) u112 112),Z1142,Z1142⟩,⟨Z2238,(R (R Z6953 u24 24) u88 88),Z2238,Z2238⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1403,(R (R (R Z5849 u42 42) u106 106) u112 112),Z1403,Z1403⟩,⟨(R u113 Z2525 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3256 127)⟩,⟨⟨Z692,Z5049,Z692,Z692⟩,⟨Z1536,Z6248,Z1536,Z1536⟩,⟨Z2724,(R (R Z7560 u24 24) u88 88),Z2724,Z2724⟩,Z3463⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3763,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z943,(R (R (R (R Z5295 u42 42) u84 84) u106 106) u120 120),Z943,Z943⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6608,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u63 Z3036 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z4237 u84 84) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,(R Z5655 u103 103),Z1254,Z1254⟩,⟨Z2300,(R (R Z7082 u24 24) u88 88),Z2300,Z2300⟩,Z3175⟩,⟨⟨Z590,(R (R (R Z4888 u42 42) u72 72) u106 106),Z590,Z590⟩,⟨(R (R Z1441 u84 84) u90 90),Z5968,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2568 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z713,(R (R Z5081 u42 42) u106 106),Z713,Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6328,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u38 38),Z7638,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z718,Z5125,Z718,Z718⟩,⟨Z1629,(R (R Z6350 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u102 Z2789 102),Z7687,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3771,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5303 u84 84) u112 112),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u102 Z1956 102),Z6656,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z4343 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5661,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2313,(R (R Z7087 u24 24) u88 88),Z2313,Z2313⟩,Z3189⟩,⟨⟨Z599,(R (R Z4900 u72 72) u112 112),Z599,Z599⟩,⟨Z1447,Z5992,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z745 79),(R (R Z5172 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6389 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2870,Z7852,Z2870,Z2870⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨Z1046,(R Z5370 u120 120),Z1046,Z1046⟩,⟨(R Z1999 u40 40),Z6737,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3092⟩,⟨⟨(R u26 Z471 26),(R (R Z4751 u72 72) u84 84),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1311 26),(R (R Z5736 u42 42) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z7118,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3218⟩,⟨⟨(R u15 Z621 15),Z4941,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,Z6068,Z1497,Z1497⟩,⟨(R u113 Z2635 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z763 15),(R Z5206 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1817 u103 103),Z6464,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2947 113)⟩,⟨⟨(R u102 Z291 102),Z3873,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5417,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2134 u106 106),Z6835,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3115⟩,⟨⟨(R u15 Z524 15),(R (R Z4779 u72 72) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1390,(R (R Z5838 u42 42) u106 106),Z1390,Z1390⟩,⟨(R Z2479 u40 40),(R (R Z7316 u24 24) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3241 63)⟩,⟨⟨Z676,(R Z5009 u120 120),Z676,Z676⟩,⟨Z1515,Z6132,Z1515,Z1515⟩,⟨(R u100 Z2687 100),(R (R Z7541 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3430⟩⟩,⟨⟨⟨Z146,Z3726,Z146,Z146⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R Z5257 u84 84),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6548,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R Z3013 u90 90)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4123 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1168,Z5596,Z1168,Z1168⟩,⟨Z2249,(R (R Z6958 u24 24) u88 88),Z2249,Z2249⟩,(R u63 Z3140 63)⟩,⟨⟨Z574,(R (R (R Z4852 u42 42) u72 72) u106 106),Z574,Z574⟩,⟨(R u26 Z1408 26),(R Z5864 u112 112),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2531 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z697,(R Z5060 u84 84),Z697,Z697⟩,⟨(R Z1547 u90 90),Z6272,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2739 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z722,(R Z5134 u112 112),Z722,Z722⟩,⟨Z1645,(R (R Z6356 u24 24) u88 88),Z1645,Z1645⟩,⟨(R Z2801 u120 120),Z7726,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3794,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z978,(R Z5312 u84 84),Z978,Z978⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6676,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4527 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1289 26),(R (R Z5691 u42 42) u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2326,(R (R Z7092 u24 24) u88 88),Z2326,Z2326⟩,Z3195⟩,⟨⟨Z606,Z4910,Z606,Z606⟩,⟨Z1470,Z6012,Z1470,Z1470⟩,⟨(R u49 Z2595 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z749 79),(R (R Z5176 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z6393 u24 24) u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R (R Z2884 u24 24) u40 40)⟩,⟨⟨Z258,Z3847,Z258,Z258⟩,⟨Z1057,(R (R Z5393 u103 103) u112 112),Z1057,Z1057⟩,⟨Z2096,(R (R Z6793 u24 24) u88 88),Z2096,Z2096⟩,Z3099⟩,⟨⟨Z496,(R Z4757 u72 72),Z496,Z496⟩,⟨Z1363,(R (R Z5747 u112 112) u120 120),Z1363,Z1363⟩,⟨(R u102 Z2394 102),Z7127,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3222⟩,⟨⟨(R u15 Z633 15),(R Z4948 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1503,Z6088,Z1503,Z1503⟩,⟨Z2652,(R (R Z7525 u24 24) u88 88),Z2652,Z2652⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3666,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u15 Z767 15),(R Z5236 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6480,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u113 Z2958 113)⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R u82 Z1108 82),(R (R Z5457 u42 42) u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2198,(R (R Z6932 u24 24) u88 88),Z2198,Z2198⟩,Z3119⟩,⟨⟨(R u79 Z539 79),(R Z4787 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1395 26),(R (R Z5842 u42 42) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2515 49),Z7352,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3249 127)⟩,⟨⟨Z682,(R (R Z5036 u42 42) u106 106),Z682,Z682⟩,⟨(R u26 Z1519 26),Z6168,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2705 49),(R (R Z7552 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3437⟩⟩,⟨⟨⟨Z153,Z3749,Z153,Z153⟩,⟨Z924,(R Z5267 u84 84),Z924,Z924⟩,⟨Z1885,Z6568,Z1885,Z1885⟩,(R (R Z3017 u90 90) u106 106)⟩,⟨⟨(R Z375 u40 40),(R Z4203 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1177 u88 88),(R (R Z5633 u42 42) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6990,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u127 Z3153 127)⟩,⟨⟨Z581,(R Z4858 u72 72),Z581,Z581⟩,⟨Z1412,Z5890,Z1412,Z1412⟩,⟨Z2541,Z7481,Z2541,Z2541⟩,(R u63 Z3265 63)⟩,⟨⟨Z705,(R Z5067 u84 84),Z705,Z705⟩,⟨(R Z1552 u90 90),Z6290,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2750,Z7577,Z2750,Z2750⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z728 15),(R Z5140 u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),(R (R Z6361 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2814 63),Z7733,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z5350,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6700,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3079⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4659 u42 42) u106 106) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1295 26),(R (R (R Z5725 u42 42) u103 103) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2344,Z7096,Z2344,Z2344⟩,Z3200⟩,⟨⟨Z612,(R Z4921 u84 84),Z612,Z612⟩,⟨Z1480,Z6032,Z1480,Z1480⟩,⟨(R u49 Z2609 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3632,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z753 79),(R Z5189 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z6400 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u49 Z2926 49)⟩,⟨⟨(R Z270 u38 38),Z3859,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1072 u81 81),(R (R (R Z5400 u42 42) u106 106) u120 120),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2108 u42 42),(R (R Z6797 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3106⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4766 u72 72),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1370,(R (R (R Z5817 u42 42) u103 103) u106 106),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7293 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3226⟩,⟨⟨(R u79 Z647 79),(R (R Z4984 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1507 26),Z6108,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2660,(R (R Z7529 u24 24) u88 88),Z2660,Z2660⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z790 79),(R Z5245 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1854 100),Z6504,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u26 Z2972 26)⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u82 Z1121 82),(R (R Z5484 u103 103) u112 112),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2217,(R (R Z6949 u24 24) u88 88),Z2217,Z2217⟩,Z3123⟩,⟨⟨(R u79 Z550 79),(R (R Z4795 u72 72) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1399,(R (R Z5846 u42 42) u106 106),Z1399,Z1399⟩,⟨(R u49 Z2520 49),(R (R Z7400 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 Z3253 127)⟩,⟨⟨Z689,(R (R Z5040 u42 42) u106 106),Z689,Z689⟩,⟨Z1530,Z6242,Z1530,Z1530⟩,⟨(R u49 Z2717 49),(R (R Z7557 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3456⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3760,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z935,(R (R (R Z5292 u42 42) u84 84) u106 106),Z935,Z935⟩,⟨(R u102 Z1905 102),Z6588,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z3025 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4227 u42 42) u84 84) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1236 26),(R Z5648 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u100 Z2288 100),Z7036,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u127 Z3164 127)⟩,⟨⟨Z587,(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),Z587,Z587⟩,⟨Z1427,Z5950,Z1427,Z1427⟩,⟨(R u49 Z2546 49),(R (R Z7492 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z710,(R Z5072 u84 84),Z710,Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6308,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2764,Z7586,Z2764,Z2764⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z741 15),(R Z5145 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6372 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),Z7768,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1025,(R Z5365 u103 103),Z1025,Z1025⟩,⟨(R u102 Z1975 102),Z6719,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3086⟩,⟨⟨Z459,(R (R (R Z4744 u42 42) u72 72) u106 106),Z459,Z459⟩,⟨(R u26 Z1304 26),(R (R Z5732 u42 42) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2351,Z7103,Z2351,Z2351⟩,Z3210⟩,⟨⟨Z616,(R (R (R Z4930 u42 42) u84 84) u106 106),Z616,Z616⟩,⟨Z1492,(R (R Z6048 u24 24) u88 88),Z1492,Z1492⟩,⟨(R u113 Z2623 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z759 15),(R Z5196 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),Z6448,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2932 49)⟩,⟨⟨Z281,Z3864,Z281,Z281⟩,⟨Z1084,Z5406,Z1084,Z1084⟩,⟨Z2128,(R (R Z6802 u24 24) u88 88),Z2128,Z2128⟩,Z3111⟩,⟨⟨(R u15 Z513 15),(R (R Z4773 u72 72) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1381,(R (R (R Z5821 u42 42) u103 103) u106 106),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7310 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z658 79),(R Z5004 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1511 26),(R (R Z6116 u24 24) u88 88),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2671 u36 36),(R (R Z7534 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1859 100),Z6528,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2986 u42 42)⟩,⟨⟨(R u15 Z318 15),Z4077,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1151 u24 24),(R (R (R Z5491 u42 42) u106 106) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2240,(R (R Z6954 u24 24) u88 88),Z2240,Z2240⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z557 79),(R Z4838 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1404,Z1404⟩,⟨(R u113 Z2526 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z693,(R (R Z5051 u112 112) u120 120),Z693,Z693⟩,⟨Z1540,Z6252,Z1540,Z1540⟩,⟨(R u113 Z2727 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3764,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z960,(R (R (R Z5296 u42 42) u84 84) u106 106),Z960,Z960⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6612,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4239 u84 84) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1261,(R (R Z5656 u42 42) u106 106),Z1261,Z1261⟩,⟨Z2302,(R (R Z7083 u24 24) u88 88),Z2302,Z2302⟩,Z3177⟩,⟨⟨Z591,(R (R Z4890 u72 72) u112 112),Z591,Z591⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5974 u24 24) u88 88),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2569 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z714,Z5087,Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6336,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2777 u38 38),Z7640,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z719,Z5126,Z719,Z719⟩,⟨(R Z1630 u24 24),(R (R Z6352 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u102 Z2796 102),Z7696,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5308 u84 84) u112 112),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u102 Z1957 102),Z6660,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z426 1),(R Z4521 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5688 u42 42) u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2314,(R (R Z7089 u24 24) u88 88),Z2314,Z2314⟩,Z3191⟩,⟨⟨Z602,(R (R Z4902 u72 72) u120 120),Z602,Z602⟩,⟨Z1452,Z5996,Z1452,Z1452⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7503 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z746 79),(R (R Z5173 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6390 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2880 u40 40)⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1048,Z5371,Z1048,Z1048⟩,⟨(R Z2001 u40 40),Z6744,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3093⟩,⟨⟨(R u26 Z473 26),(R Z4753 u72 72),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z5737 u42 42) u106 106),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u102 Z2382 102),Z7123,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3219⟩,⟨⟨(R u15 Z622 15),(R Z4944 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,Z6072,Z1499,Z1499⟩,⟨(R u113 Z2636 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z764 15),(R Z5207 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6472,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u102 Z292 102),Z3874,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5436 u42 42) u106 106),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2135,(R (R Z6887 u24 24) u88 88),Z2135,Z2135⟩,Z3116⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4780 u72 72) u84 84) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1392,(R (R (R Z5839 u42 42) u106 106) u112 112),Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3245 63)⟩,⟨⟨Z678,Z5010,Z678,Z678⟩,⟨Z1516,Z6136,Z1516,Z1516⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z7543 u24 24) u88 88),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3433⟩⟩,⟨⟨⟨Z147,Z3729,Z147,Z147⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R (R Z5261 u42 42) u84 84) u106 106),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u100 Z1864 100),Z6552,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R (R Z3014 u90 90) u106 106)⟩,⟨⟨Z354,(R (R Z4161 u42 42) u106 106),Z354,Z354⟩,⟨Z1171,(R (R Z5601 u42 42) u106 106),Z1171,Z1171⟩,⟨Z2252,Z6960,Z2252,Z2252⟩,Z3149⟩,⟨⟨Z576,(R (R Z4855 u72 72) u112 112),Z576,Z576⟩,⟨(R u26 Z1409 26),(R Z5865 u112 112),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2534 113),Z7431,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3262 127)⟩,⟨⟨Z702,(R Z5061 u84 84),Z702,Z702⟩,⟨(R Z1548 u90 90),Z6276,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2743 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z723,(R Z5135 u120 120),Z723,Z723⟩,⟨(R Z1653 u88 88),(R (R Z6357 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2806,Z7728,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z211 1),Z3795,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z979,(R (R Z5320 u42 42) u106 106),Z979,Z979⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6684,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z441 65),(R Z4541 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1291 26),(R (R Z5692 u42 42) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2339,(R (R Z7093 u24 24) u88 88),Z2339,Z2339⟩,Z3196⟩,⟨⟨Z607,(R (R Z4914 u42 42) u106 106),Z607,Z607⟩,⟨Z1471,Z6016,Z1471,Z1471⟩,⟨(R u49 Z2596 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),(R (R Z5177 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6396 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2912⟩,⟨⟨Z259,Z3848,Z259,Z259⟩,⟨Z1058,(R (R Z5397 u42 42) u106 106),Z1058,Z1058⟩,⟨Z2099,(R (R Z6794 u24 24) u88 88),Z2099,Z2099⟩,Z3100⟩,⟨⟨(R Z506 u90 90),(R (R (R Z4761 u42 42) u72 72) u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1364,(R Z5748 u112 112),Z1364,Z1364⟩,⟨(R (R Z2397 u106 106) u112 112),Z7133,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3223⟩,⟨⟨(R u15 Z634 15),Z4950,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z6096,Z1504,Z1504⟩,⟨Z2654,(R (R Z7526 u24 24) u88 88),Z2654,Z2654⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u15 Z768 15),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6488,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z2965⟩,⟨⟨(R u15 Z302 15),Z3882,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u82 Z1109 82),(R Z5461 u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2203,(R (R Z6946 u24 24) u88 88),Z2203,Z2203⟩,Z3120⟩,⟨⟨(R u79 Z543 79),(R Z4788 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u26 Z1396 26),(R (R (R Z5843 u42 42) u106 106) u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2516 49),Z7353,(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u127 Z3250 127)⟩,⟨⟨Z685,(R (R Z5037 u42 42) u106 106),Z685,Z685⟩,⟨Z1520,Z6236,Z1520,Z1520⟩,⟨(R u49 Z2706 49),(R (R Z7554 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3451⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨Z925,(R (R (R (R Z5285 u42 42) u84 84) u103 103) u106 106),Z925,Z925⟩,⟨Z1886,Z6572,Z1886,Z1886⟩,Z3018⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4205 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1179 u88 88),(R (R (R Z5634 u42 42) u106 106) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u100 Z2276 100),Z6991,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u127 Z3154 127)⟩,⟨⟨Z582,(R (R (R (R Z4876 u42 42) u72 72) u103 103) u106 106),Z582,Z582⟩,⟨Z1413,(R (R Z5898 u24 24) u88 88),Z1413,Z1413⟩,⟨(R u49 Z2542 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z706,(R (R Z5069 u84 84) u112 112),Z706,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6292,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,Z7578,Z2753,Z2753⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),(R (R Z5141 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),(R (R Z6362 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2815 63),Z7743,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5351,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6712,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3080⟩,⟨⟨(R u65 Z450 65),(R (R Z4665 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1298 26),(R Z5727 u103 103),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2345,Z7097,Z2345,Z2345⟩,Z3201⟩,⟨⟨Z613,(R Z4924 u84 84),Z613,Z613⟩,⟨Z1481,Z6040,Z1481,Z1481⟩,⟨(R u49 Z2610 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z755 79),(R Z5191 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6412,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u49 Z2927 49)⟩,⟨⟨(R Z271 u38 38),Z3860,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1074 u81 81),(R (R Z5401 u42 42) u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2121,(R (R Z6798 u24 24) u88 88),Z2121,Z2121⟩,Z3108⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4767 u72 72),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1371,(R (R (R Z5818 u42 42) u103 103) u106 106),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7307 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3227⟩,⟨⟨(R u79 Z648 79),Z4989,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,Z6112,Z1508,Z1508⟩,⟨Z2665,(R (R Z7530 u24 24) u88 88),Z2665,Z2665⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z5246 u84 84),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6512,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u26 Z2978 26)⟩,⟨⟨(R u15 Z314 15),Z3886,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1126 u88 88),(R (R Z5488 u42 42) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2236,(R (R Z6950 u24 24) u88 88),Z2236,Z2236⟩,Z3124⟩,⟨⟨(R u79 Z551 79),(R Z4802 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1401,(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),Z1401,Z1401⟩,⟨(R u49 Z2522 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3254 127)⟩,⟨⟨Z690,(R (R Z5041 u42 42) u106 106),Z690,Z690⟩,⟨Z1534,Z6244,Z1534,Z1534⟩,⟨(R u49 Z2718 49),(R (R Z7558 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3458⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3761,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z940,(R (R (R Z5293 u42 42) u84 84) u106 106),Z940,Z940⟩,⟨(R u102 Z1906 102),Z6596,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u63 Z3030 63)⟩,⟨⟨Z406,(R Z4229 u84 84),Z406,Z406⟩,⟨(R u26 Z1238 26),(R Z5651 u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z7054 u24 24) u88 88),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u127 Z3165 127)⟩,⟨⟨Z588,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z588,Z588⟩,⟨Z1430,Z5956,Z1430,Z1430⟩,⟨(R u49 Z2547 49),(R (R Z7493 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z711,Z5076,Z711,Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6312,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2768,Z7587,Z2768,Z2768⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3594,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z5147,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6380 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),Z7845,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1031,(R (R Z5366 u42 42) u106 106),Z1031,Z1031⟩,⟨Z1989,Z6720,Z1989,Z1989⟩,Z3087⟩,⟨⟨Z460,(R Z4745 u72 72),Z460,Z460⟩,⟨(R u26 Z1307 26),(R (R Z5733 u42 42) u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2352,Z7107,Z2352,Z2352⟩,Z3213⟩,⟨⟨Z617,(R (R Z4933 u84 84) u112 112),Z617,Z617⟩,⟨Z1494,Z6052,Z1494,Z1494⟩,⟨(R u113 Z2624 113),(R (R Z7517 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3641,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z760 15),(R Z5197 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),Z6452,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2940 113)⟩,⟨⟨(R u102 Z282 102),Z3866,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1085,(R Z5408 u112 112),Z1085,Z1085⟩,⟨(R Z2130 u106 106),(R (R Z6803 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3112⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4776 u72 72) u84 84) u103 103),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1387,(R (R (R Z5822 u42 42) u103 103) u106 106),Z1387,Z1387⟩,⟨(R Z2476 u40 40),(R (R Z7311 u24 24) u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5005 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1512 26),Z6120,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2672 u36 36),(R (R Z7535 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R Z5252 u84 84),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨(R u100 Z1860 100),Z6532,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2992⟩,⟨⟨(R u15 Z320 15),(R (R Z4095 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),(R (R Z5492 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R (R Z6955 u24 24) u88 88),Z2241,Z2241⟩,(R u63 Z3137 63)⟩,⟨⟨Z565,(R (R (R Z4842 u42 42) u72 72) u106 106),Z565,Z565⟩,⟨(R u26 Z1405 26),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2527 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3258 127)⟩,⟨⟨Z694,(R Z5053 u112 112),Z694,Z694⟩,⟨Z1541,Z6256,Z1541,Z1541⟩,⟨(R u113 Z2731 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3765,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z961,(R (R (R Z5297 u42 42) u84 84) u106 106),Z961,Z961⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6616,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u1 Z420 1),(R Z4249 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1273,Z5658,Z1273,Z1273⟩,⟨Z2303,(R (R Z7084 u24 24) u88 88),Z2303,Z2303⟩,Z3182⟩,⟨⟨Z593,(R Z4892 u72 72),Z593,Z593⟩,⟨(R Z1443 u90 90),(R (R Z5976 u24 24) u88 88),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7499 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z715,(R (R Z5095 u42 42) u106 106),Z715,Z715⟩,⟨Z1606,Z6344,Z1606,Z1606⟩,⟨(R Z2778 u38 38),Z7642,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3553,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z720,Z5127,Z720,Z720⟩,⟨(R Z1631 u24 24),(R (R Z6353 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u102 Z2798 102),Z7706,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5309 u84 84) u112 112),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u102 Z1958 102),Z6668,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z434 65),(R Z4523 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5689 u42 42) u106 106) u112 112),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2318,(R (R Z7090 u24 24) u88 88),Z2318,Z2318⟩,Z3193⟩,⟨⟨Z603,(R Z4903 u72 72),Z603,Z603⟩,⟨Z1468,Z6000,Z1468,Z1468⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7504 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z747 79),(R (R (R Z5174 u42 42) u106 106) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R (R Z6391 u24 24) u88 88),Z1712,Z1712⟩,(R Z2881 u24 24)⟩,⟨⟨Z249,Z3831,Z249,Z249⟩,⟨Z1051,Z5372,Z1051,Z1051⟩,⟨(R Z2002 u40 40),(R (R Z6765 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3094⟩,⟨⟨(R Z481 u42 42),(R Z4755 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1341,(R Z5744 u120 120),Z1341,Z1341⟩,⟨(R u102 Z2383 102),Z7124,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3220⟩,⟨⟨(R u15 Z630 15),(R (R Z4945 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1500,Z6080,Z1500,Z1500⟩,⟨Z2645,(R (R Z7522 u24 24) u88 88),Z2645,Z2645⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z765 15),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1846 100),Z6474,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u102 Z293 102),Z3875,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5447 u42 42) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2189,Z6888,Z2189,Z2189⟩,Z3117⟩,⟨⟨(R u15 Z531 15),(R (R Z4782 u72 72) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1393,Z1393⟩,⟨(R u49 Z2510 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3247 63)⟩,⟨⟨Z679,Z5011,Z679,Z679⟩,⟨(R u26 Z1517 26),Z6156,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2700,(R (R Z7544 u24 24) u88 88),Z2700,Z2700⟩,Z3434⟩⟩,⟨⟨⟨Z149,Z3733,Z149,Z149⟩,⟨Z917,(R (R Z5264 u84 84) u112 112),Z917,Z917⟩,⟨(R u100 Z1868 100),Z6556,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R Z3015 u90 90) u106 106)⟩,⟨⟨Z364,(R (R Z4163 u42 42) u106 106),Z364,Z364⟩,⟨Z1174,Z5603,Z1174,Z1174⟩,⟨Z2261,Z6969,Z2261,Z2261⟩,(R u127 Z3151 127)⟩,⟨⟨Z579,(R (R Z4856 u72 72) u120 120),Z579,Z579⟩,⟨(R u26 Z1410 26),(R (R Z5869 u112 112) u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2537 113),Z7448,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3263 127)⟩,⟨⟨Z703,(R Z5062 u84 84),Z703,Z703⟩,⟨(R Z1549 u90 90),Z6280,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2744 113),Z7567,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),Z5136,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1654 u88 88),(R (R Z6358 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2808 63),Z7731,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3799,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z980,Z5341,Z980,Z980⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6688,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3071⟩,⟨⟨(R u65 Z446 65),(R Z4543 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1292 26),(R Z5704 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2342,(R (R Z7094 u24 24) u88 88),Z2342,Z2342⟩,Z3197⟩,⟨⟨Z608,(R Z4918 u120 120),Z608,Z608⟩,⟨Z1478,Z6024,Z1478,Z1478⟩,⟨(R u49 Z2597 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),(R Z5180 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6397 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u49 Z2920 49)⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,⟨Z1063,(R (R Z5398 u42 42) u106 106),Z1063,Z1063⟩,⟨(R Z2104 u42 42),(R (R Z6795 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3101⟩,⟨⟨(R Z507 u106 106),(R (R Z4764 u72 72) u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1366,(R Z5751 u120 120),Z1366,Z1366⟩,⟨Z2401,Z7141,Z2401,Z2401⟩,Z3224⟩,⟨⟨(R u79 Z645 79),Z4955,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1505 26),Z6100,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2656,(R (R Z7527 u24 24) u88 88),Z2656,Z2656⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z785 79),(R Z5241 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6492,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z2966⟩,⟨⟨(R u15 Z305 15),Z3883,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u82 Z1119 82),Z5463,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2204,(R (R Z6947 u24 24) u88 88),Z2204,Z2204⟩,Z3121⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4792 u42 42) u72 72) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u26 Z1397 26),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2517 49),(R (R Z7398 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R u127 Z3251 127)⟩,⟨⟨Z686,(R (R (R Z5038 u42 42) u106 106) u112 112),Z686,Z686⟩,⟨Z1528,(R (R Z6237 u24 24) u88 88),Z1528,Z1528⟩,⟨(R u49 Z2707 49),(R (R Z7555 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3452⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3758,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z926,(R (R (R Z5288 u84 84) u103 103) u112 112),Z926,Z926⟩,⟨(R Z1894 u38 38),Z6580,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3019 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4207 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1180 u88 88),(R (R (R Z5635 u42 42) u106 106) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2277 100),Z7026,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u127 Z3162 127)⟩,⟨⟨Z585,(R (R (R Z4883 u42 42) u72 72) u106 106),Z585,Z585⟩,⟨Z1414,Z5918,Z1414,Z1414⟩,⟨(R u49 Z2543 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z707,(R (R Z5070 u84 84) u120 120),Z707,Z707⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6296 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2755,Z7583,Z2755,Z2755⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z732 15),Z5143,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6364 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2820 63),Z7766,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5352,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u102 Z1967 102),Z6713,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3082⟩,⟨⟨(R u65 Z452 65),(R Z4733 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1300 26),(R (R Z5729 u103 103) u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2347,Z7099,Z2347,Z2347⟩,Z3203⟩,⟨⟨Z614,(R Z4925 u84 84),Z614,Z614⟩,⟨Z1482,(R (R Z6045 u24 24) u88 88),Z1482,Z1482⟩,⟨(R u113 Z2621 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3635,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z757 79),Z5192,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z6416,Z1765,Z1765⟩,(R u49 Z2929 49)⟩,⟨⟨(R Z272 u38 38),Z3861,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1075 u81 81),(R (R Z5402 u42 42) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,(R (R Z6800 u24 24) u88 88),Z2122,Z2122⟩,Z3109⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4771 u72 72) u84 84),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1375,(R (R (R (R Z5819 u42 42) u103 103) u106 106) u112 112),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7308 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3228⟩,⟨⟨(R u79 Z656 79),Z4991,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,(R (R Z6113 u24 24) u88 88),Z1509,Z1509⟩,⟨(R Z2668 u36 36),(R (R Z7531 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5247 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6516,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u26 Z2980 26)⟩,⟨⟨(R u15 Z315 15),(R Z4005 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1129,(R (R Z5489 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2237,(R (R Z6951 u24 24) u88 88),Z2237,Z2237⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4806 u42 42) u72 72) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1402,(R (R (R Z5848 u42 42) u106 106) u112 112),Z1402,Z1402⟩,⟨(R u49 Z2524 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3255 127)⟩,⟨⟨Z691,(R Z5047 u112 112),Z691,Z691⟩,⟨Z1535,Z6246,Z1535,Z1535⟩,⟨(R u49 Z2719 49),(R (R Z7559 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3460⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3762,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z941,(R (R (R (R Z5294 u42 42) u84 84) u106 106) u112 112),Z941,Z941⟩,⟨(R Z1923 u103 103),Z6600,(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u63 Z3031 63)⟩,⟨⟨(R u1 Z408 1),(R Z4231 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1242 26),Z5652,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2295,(R (R Z7068 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3166 127)⟩,⟨⟨Z589,(R (R (R Z4887 u42 42) u72 72) u106 106),Z589,Z589⟩,⟨Z1439,Z5960,Z1439,Z1439⟩,⟨(R u49 Z2549 49),(R (R Z7496 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z712,Z5077,Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6320,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2774 u38 38),Z7628,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3595,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z743 79),(R (R (R Z5165 u42 42) u103 103) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6384 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7846,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1032,Z5368,Z1032,Z1032⟩,⟨Z1990,Z6727,Z1990,Z1990⟩,Z3088⟩,⟨⟨(R u26 Z462 26),(R (R Z4747 u72 72) u112 112),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 (R Z1309 u18 18) 26),(R (R (R Z5734 u42 42) u106 106) u112 112),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2358,Z7115,Z2358,Z2358⟩,Z3215⟩,⟨⟨Z618,(R Z4935 u84 84),Z618,Z618⟩,⟨Z1495,Z6056,Z1495,Z1495⟩,⟨(R u113 Z2632 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R u15 Z761 15),(R (R (R Z5201 u42 42) u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1799 100),Z6456,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u113 Z2943 113)⟩,⟨⟨(R u102 Z283 102),Z3868,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1086,(R (R Z5412 u112 112) u120 120),Z1086,Z1086⟩,⟨(R Z2131 u106 106),(R (R Z6804 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3113⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z4777 u42 42) u72 72) u84 84) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1388,(R (R Z5828 u103 103) u112 112),Z1388,Z1388⟩,⟨Z2477,(R (R Z7314 u24 24) u88 88),Z2477,Z2477⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z660 79),Z5007,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1513 26),Z6124,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2673 u36 36),(R (R Z7537 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R Z5254 u84 84) u112 112),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6536,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z3002⟩,⟨⟨(R u79 Z340 79),(R (R Z4096 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),(R (R Z5493 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2242,(R (R Z6956 u24 24) u88 88),Z2242,Z2242⟩,(R u63 Z3138 63)⟩,⟨⟨Z567,(R Z4847 u72 72),Z567,Z567⟩,⟨(R u26 Z1406 26),(R (R Z5852 u42 42) u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2528 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z695,(R Z5054 u120 120),Z695,Z695⟩,⟨Z1542,Z6260,Z1542,Z1542⟩,⟨(R u113 Z2732 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3467⟩⟩,⟨⟨⟨Z194,Z3767,Z194,Z194⟩,⟨Z963,(R (R Z5299 u84 84) u112 112),Z963,Z963⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6624,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u1 Z421 1),(R Z4251 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1274,(R Z5659 u112 112),Z1274,Z1274⟩,⟨Z2304,(R (R Z7085 u24 24) u88 88),Z2304,Z2304⟩,Z3185⟩,⟨⟨Z594,(R Z4893 u72 72),Z594,Z594⟩,⟨(R (R Z1444 u84 84) u90 90),Z5984,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2572 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z716,(R (R Z5120 u42 42) u106 106),Z716,Z716⟩,⟨(R Z1627 u24 24),Z6348,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2779 u38 38),Z7685,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27926 ok27926)
