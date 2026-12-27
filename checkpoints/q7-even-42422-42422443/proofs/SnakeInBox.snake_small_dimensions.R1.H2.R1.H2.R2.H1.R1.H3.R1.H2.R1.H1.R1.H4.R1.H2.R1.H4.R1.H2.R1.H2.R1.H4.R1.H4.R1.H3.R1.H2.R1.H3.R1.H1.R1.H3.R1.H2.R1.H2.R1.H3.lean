import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s28150 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 1071961176664227982) (lf 6641611578635998052380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 134153237331980) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389300) (lf 882806686598234124) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 900799099506311300) (lf 123156242038880) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617327796375) (lf 117655797940264) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 134155384815658) (lf 123159866687688) (lf 123159866687688)) (node (lf 974943) (lf 9002893894868871446548) (lf 974943) (lf 974943))) (node (node (lf 7748434236364146507923) (lf 8265123208911926280208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441222253865320480) (lf 981894677983346760) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106390194929471084095471648) (lf 115455096930384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375389) (lf 972888576092618794) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 109963645616186) (lf 1269903) (lf 1269903)) (node (lf 14564270279) (lf 105012488036360) (lf 14564270279) (lf 14564270279)) (node (lf 7449976939) (lf 74772159741960) (lf 7449976939) (lf 7449976939)) (node (lf 3539279) (lf 107759387934788) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1204363) (lf 1008895936393117712) (lf 1204363) (lf 1204363)) (node (lf 11289920813158069854226) (lf 8043708243428550230044) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327672045651) (lf 105013293219860) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 1098987168514752524) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 138548129792016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524279119913) (lf 9298059832039456702516) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 1004410481391730744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 9002983966861419020308) (lf 1958079) (lf 1958079))) (node (node (lf 5838659591) (lf 117658213859356) (lf 5838659591) (lf 5838659591)) (node (lf 11953940565910847266882) (lf 981902380201885782) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13060808272824844976194) (lf 1004423677276291154) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3309863) (lf 891810588123512882) (lf 3309863) (lf 3309863))) (node (node (lf 10805813393) (lf 138551351017536) (lf 10805813393) (lf 10805813393)) (node (lf 113813212455051) (lf 882780298319224840) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 7305793433487435923464) (lf 7584210991) (lf 7584210991)) (node (lf 3211609) (lf 111057922818122) (lf 3211609) (lf 3211609)))) (node (node (node (lf 565253) (lf 15033720928) (lf 565253) (lf 565253)) (node (lf 3557187605) (lf 900818886352863272) (lf 3557187605) (lf 3557187605)) (node (lf 48934106587207) (lf 860288695038050342) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 747678907372978196) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 7379562399781945344016) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957843482) (lf 1135007169977679926) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12839492374438441861204) (lf 945863686705791044) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17248821441) (lf 7969822193439333613606) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550627467) (lf 15033172008) (lf 12550627467) (lf 12550627467)) (node (lf 56630687883271) (lf 9298122896727891165262) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693637) (lf 1099000919389798492) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 882806689282687032) (lf 3440955) (lf 3440955))) (node (node (lf 56628540203047) (lf 16913105020) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 74774039224328) (lf 1695823) (lf 1695823)) (node (lf 70926084186193) (lf 972852292208951304) (lf 70926084186193) (lf 70926084186193)) (node (lf 3490145) (lf 1098997064119713880) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 1008916278633300040) (lf 11208351879) (lf 11208351879)) (node (lf 1098979476296319124) (lf 1008916274136809512) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 1098969576328912934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619420) (lf 801722104780570644) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1812111379) (lf 1008918476381487120) (lf 1812111379) (lf 1812111379)) (node (lf 16980025501) (lf 981896882375311432) (lf 16980025501) (lf 16980025501)) (node (lf 1135030266232520860) (lf 122608834707526) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326217) (lf 1098969576329019430) (lf 3326217) (lf 3326217))) (node (node (lf 14832345237) (lf 12080283700) (lf 14832345237) (lf 14832345237)) (node (lf 8486466154191170060422) (lf 1080987063388209236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892551) (lf 7453151213295266594824) (lf 1892551) (lf 1892551)) (node (lf 3342661) (lf 8117513249515194957880) (lf 3342661) (lf 3342661))) (node (node (lf 3825541129) (lf 131955757547606) (lf 3825541129) (lf 3825541129)) (node (lf 62128917192783) (lf 108864469516300) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 945837291111350284) (lf 16443662515) (lf 16443662515)) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 12953444497) (lf 819740899725983772) (lf 12953444497) (lf 12953444497)) (node (lf 133605361377491) (lf 1004393986301149204) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187076642734132) (lf 945857082320945164) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 109960827576452) (lf 98965710602256) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651925142) (lf 6715425586424339398702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034163400) (lf 882803389875388466) (lf 15034163400) (lf 15034163400)) (node (lf 2105591) (lf 9002902902068126203924) (lf 2105591) (lf 2105591))) (node (node (lf 10182836931262867980292) (lf 1008885489422041104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2105537) (lf 9298167929425630068808) (lf 2105537) (lf 2105537)) (node (lf 141302345474209) (lf 120959097602128) (lf 141302345474209) (lf 141302345474209)) (node (lf 3359007) (lf 134148203872298) (lf 3359007) (lf 3359007))) (node (node (lf 1564823) (lf 119859250413626) (lf 1564823) (lf 1564823)) (node (lf 119310502109321) (lf 115461539487826) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 7231925392399170682888) (lf 16040943819) (lf 16040943819)) (node (lf 3260753) (lf 8117540277710028996676) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (node (lf 133602945179827) (lf 981870486714220572) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158293) (lf 1004418175557320724) (lf 64327135158293) (lf 64327135158293)) (node (lf 1112522164304265398) (lf 115454224498700) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1206980094371930116) (lf 8043483056850111528976) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11511308769138242404404) (lf 981883680853753908) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9224371956382669815962) (lf 1004418177973239864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 828753594659717158) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 10469965852) (lf 12282159239) (lf 12282159239)) (node (lf 11953940565910645915652) (lf 1008926176989413466) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 1099000918718709842) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 97863783284786) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453062800) (lf 119860189937736) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314800843) (lf 909832137216704520) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 7969876220142187741192) (lf 16175194347) (lf 16175194347)) (node (lf 3440987) (lf 1098993765584617552) (lf 3440987) (lf 3440987)))) (node (node (node (lf 107762072748165) (lf 819744752848519196) (lf 107762072748165) (lf 107762072748165)) (node (lf 7852204085) (lf 1008905279020367912) (lf 7852204085) (lf 7852204085)) (node (lf 119311441748167) (lf 882796792805621798) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 9002758786880050085908) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 918844284810625040) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078618) (lf 900825484228100160) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890977997) (lf 1004421477313478724) (lf 123709890977997) (lf 123709890977997)) (node (lf 3219847) (lf 882796791798988838) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 98967723868206) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 8855446074954330406990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827461) (lf 666607512983797768) (lf 827461) (lf 827461)) (node (lf 3375425) (lf 7969885253729721565240) (lf 3375425) (lf 3375425))) (node (node (lf 10847144912193109426215) (lf 123159127523406) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 131405532717255) (lf 1099000913752653832) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200706640) (lf 7969939270536971042824) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3228003))) (node (node (node (lf 13356032135) (lf 123158993854560) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508531) (lf 113263388508200) (lf 65424767508531) (lf 65424767508531)) (node (lf 66526426882133) (lf 107764957872170) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719069) (lf 7453313349478921994260) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422773267) (lf 8043708236831480463376) (lf 3422773267) (lf 3422773267)) (node (lf 532543) (lf 8043708267617806041160) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 990900776048754758) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1098976173398310954) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 131953475846196) (lf 221199) (lf 221199)) (node (lf 48933166964805) (lf 8265123247394833252438) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 8117233999950018412552) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 972878681830260792) (lf 3260743) (lf 3260743))) (node (node (lf 1342104577880973322) (lf 14630715482) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 53331750363153) (lf 6375997452) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 828753594659684364) (lf 16846315699) (lf 16846315699)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 131954281660560) (lf 8043681221830785957916) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089988771729391762) (lf 1004400583371014164) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 134706416615604) (lf 1098979471933243404) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 2885902347) (lf 13691387920) (lf 2885902347) (lf 2885902347)) (node (lf 35737953558581) (lf 900815588623450158) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 972882534818578482) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 990873288056635412) (lf 2056439) (lf 2056439))) (node (node (lf 810733704834072708) (lf 95667980976156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 614467) (lf 1008919579919646798) (lf 614467) (lf 614467)) (node (lf 1153045214564909216) (lf 12818677840) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178789) (lf 7305739413381651562546) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 13691781184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 134153237332063) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 7305739390291907379208) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195219) (lf 1098986069003436100) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409359877) (lf 12885450816) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273753084066) (lf 8265105201110486532124) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610181) (lf 990873288258060308) (lf 64327403610181) (lf 64327403610181)) (node (lf 13872528070710259515448) (lf 134148203872268) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154239495) (lf 900799095143464976) (lf 3154239495) (lf 3154239495)) (node (lf 105565532897460) (lf 8265123228703135580212) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332555816989) (lf 122607895412792) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 6789203551122010554406) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 12482723880) (lf 6107144219) (lf 6107144219)) (node (lf 918844288368394372) (lf 963883575726997582) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892515) (lf 118760074477656) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 9002983983354093436978) (lf 3506479) (lf 3506479))) (node (node (lf 160535408967720) (lf 138551887888456) (lf 160535408967720) (lf 160535408967720)) (node (lf 8634004080183119200394) (lf 122604673957896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 891787498379329544) (lf 16040943823) (lf 16040943823)) (node (lf 3244381) (lf 120953527566416) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4764803079) (lf 819754099167117364) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 1008908577555300392) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 105014501179430) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 81369229508628) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361882121) (lf 8043681215233716191248) (lf 44531361882121) (lf 44531361882121)) (node (lf 1532061) (lf 8265069192104676802624) (lf 1532061) (lf 1532061)) (node (lf 121510733389981) (lf 107759388057668) (lf 121510733389981) (lf 121510733389981)) (node (lf 3318163) (lf 9002893904764476096550) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 123156980039726) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 113812943986823) (lf 1135020364117508174) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 891787497707765768) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 909828287046959160) (lf 3506497) (lf 3506497))) (node (node (lf 819750800901554310) (lf 14362001492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998051014) (lf 105014500835340) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986913395) (lf 972852293551194120) (lf 7986913395) (lf 7986913395)) (lf 3506535))) (node (node (node (lf 40134926016521) (lf 113260637388878) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407855654) (lf 1008919572671741992) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 12818448426) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153060609606975708) (lf 8117396136133673811988) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10403094675) (lf 9298086833846011674640) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 9298086864632337252424) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 1098987168514957382) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 972878680487821354) (lf 3490065) (lf 3490065))) (node (node (lf 778255) (lf 13691699254) (lf 778255) (lf 778255)) (node (lf 48933166964745) (lf 9298167937122211463254) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175112393) (lf 6789149491433807593480) (lf 16175112393) (lf 16175112393)) (node (lf 3195211) (lf 891820483728162884) (lf 3195211) (lf 3195211))) (node (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 118760074313740) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 66528306159701) (lf 1098969576328445964) (lf 66528306159701) (lf 66528306159701)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (node (lf 63225878454323) (lf 981896879422521372) (lf 63225878454323) (lf 63225878454323)) (node (lf 48933972369477) (lf 882786897200971796) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 972885277557686284) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 119856431841296) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023607) (lf 918839889179967540) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 1098983324385181746) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 8117513229723985657876) (lf 2023663) (lf 2023663))) (node (node (lf 810733704834072708) (lf 109961632350236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1663171) (lf 119860458373204) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 972892981051457618) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 828760195219259442) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 119859653066816) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 860278797419986952) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441600868452) (lf 7969822176946659196936) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342675) (lf 7969939304621831503942) (lf 3342675) (lf 3342675)))) (node (node (node (lf 106501) (lf 13825761358) (lf 106501) (lf 106501)) (node (lf 1482805) (lf 810743593928343592) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 1098959680724262932) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710125068344) (lf 1098997064119549964) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 11745239183) (lf 1008885487810969616) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 9298023804341949300790) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 891820484734795844) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 7231952430489609371686) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361547) (lf 13825065000) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 113257751412814) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1098997064119607384) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 882806687403638840) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 14631403610) (lf 1368103) (lf 1368103)) (node (lf 120960038027460) (lf 1004421473286946824) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040714415) (lf 909801896888844296) (lf 16040714415) (lf 16040714415)) (node (lf 3375457) (lf 9002984000946279481426) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597689991) (lf 1135007172595253302) (lf 9597689991) (lf 9597689991)) (node (lf 12416622741) (lf 963875879145439272) (lf 12416622741) (lf 12416622741)) (node (lf 9076798002144061571270) (lf 990896932522786854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084845) (lf 7231925398996240449556) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805715081) (lf 9298059812248247402512) (lf 10805715081) (lf 10805715081)) (node (lf 1581213) (lf 9298140903429819285568) (lf 1581213) (lf 1581213)) (node (lf 139103322218653) (lf 1099000917779185732) (lf 139103322218653) (lf 139103322218653)) (node (lf 3457287) (lf 1098969576328790054) (lf 3457287) (lf 3457287))) (node (node (lf 14832345243) (lf 105565196386356) (lf 14832345243) (lf 14832345243)) (node (lf 118211393151111) (lf 1008926169741606996) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 6567707497755597504520) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 990893079265935416) (lf 3195205) (lf 3195205))) (node (node (lf 8486322024707295297670) (lf 983124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 122607894986764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 747678904554258444) (lf 7718199347) (lf 7718199347)) (lf 3309933))) (node (node (node (lf 9740205152083120300036) (lf 1008923975214694486) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 135802102669491) (lf 131948912214056) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792317210438565960) (lf 120959097602090) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007735) (lf 7748515297854340235284) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 1080943082922999824) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 1135017065582329928) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 972888576562495562) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 972885277557686314) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 119858981978166) (lf 1319055) (lf 1319055)) (node (lf 48933703852041) (lf 9298239996915272777818) (lf 48933703852041) (lf 48933703852041)) (node (lf 15436906696) (lf 747672312182259720) (lf 15436906696) (lf 15436906696)) (node (lf 3342667) (lf 7969903274725300846660) (lf 3342667) (lf 3342667))) (node (node (lf 11142328850567594819598) (lf 927827290380107804) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 120952655151116) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306045013) (lf 828760191729549324) (lf 66528306045013) (lf 66528306045013)) (lf 3506553))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 1581231) (lf 7379508363183486566428) (lf 1581231) (lf 1581231)) (node (lf 102158438002440724053245970) (lf 134148203995148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582258228) (lf 891813885987192844) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 900799099506311300) (lf 1135030262339436640) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135801968418983) (lf 123153356161064) (lf 135801968418983) (lf 135801968418983)) (node (lf 15034163414) (lf 860288695843356722) (lf 15034163414) (lf 15034163414)) (node (lf 909407) (lf 891794095449096212) (lf 909407) (lf 909407))) (node (node (lf 1220629) (lf 981863891657768976) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 9298140907827865796680) (lf 1581241) (lf 1581241)) (node (lf 106390194929471083827036192) (lf 122609640030288) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3391773) (lf 118753162035242) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 13691732026) (lf 1564827) (lf 1564827)) (node (lf 119310502125705) (lf 12818571276) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742795) (lf 972852292208640008) (lf 7315742795) (lf 7315742795)) (node (lf 3178833) (lf 1098986069003206724) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (node (lf 11289920815357093109778) (lf 8265069172313467502620) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 51132995624981) (lf 81370236452884) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 111056043720716) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206973497100812292) (lf 6641530507245635469328) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 66524816023593) (lf 112162266316852) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 891817741928415288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 9003001981259928535060) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 119857237147676) (lf 5838921751) (lf 5838921751)) (node (lf 11953868501719538221060) (lf 1008923977966157910) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892581) (lf 115455969452114) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 9002902918560800620594) (lf 3326247) (lf 3326247))) (node (node (lf 15100813469) (lf 13691846728) (lf 15100813469) (lf 15100813469)) (node (lf 129207314784459) (lf 882780300131205128) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960495) (lf 7453367386077380771848) (lf 7449960495) (lf 7449960495)) (node (lf 3277145) (lf 972888577434910794) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 1335416) (lf 10000343173) (lf 10000343173)) (node (lf 7852171315) (lf 927840484519739432) (lf 7852171315) (lf 7852171315)) (node (lf 48934106587159) (lf 1004403883113906214) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599027) (lf 7748380189865518874644) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 7600923328666862616592) (lf 13892706439) (lf 13892706439)) (node (lf 12550824091) (lf 927843783457488954) (lf 12550824091) (lf 12550824091)) (node (lf 12839366271999406669852) (lf 945863680263340100) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1157563658807279808) (lf 8117396146029278461990) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 14698111115) (lf 16107044904) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 8265123242996786741326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 893029) (lf 134153237332076) (lf 893029) (lf 893029)) (node (lf 3506491) (lf 9002893914660080746552) (lf 3506491) (lf 3506491))) (node (node (lf 56628003266567) (lf 13825114190) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535523139655) (lf 1098953083654234120) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200723052) (lf 990866690986868744) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 13691543636) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 1080973869248479272) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 105015306240042) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 9002812830075578630164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3422724115) (lf 1080976070419546128) (lf 3422724115) (lf 3422724115)) (node (lf 2072733) (lf 1008918480139583560) (lf 2072733) (lf 2072733)) (node (lf 9298167940976811278492) (lf 945864779774967878) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3440907) (lf 828760191729549354) (lf 3440907) (lf 3440907))) (node (node (lf 990879889489084564) (lf 117659824472116) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 123153356161108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892519) (lf 666607517010395144) (lf 1892519) (lf 1892519)) (node (lf 3162439) (lf 945857084065988664) (lf 3162439) (lf 3162439))) (node (node (lf 1333096278779019272) (lf 14362280022) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 53331750412305) (lf 108858027065356) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 972858889278226444) (lf 16577880275) (lf 16577880275)) (lf 3457393)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 1581201) (lf 864776895999770652) (lf 1581201) (lf 1581201)) (node (lf 133605361344659) (lf 105013292908564) (lf 133605361344659) (lf 133605361344659)) (node (lf 138554908754148) (lf 972878680487821324) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1138699) (lf 100065222246416) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 810743596075876398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1004410480989077554) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 909808493958610964) (lf 2105583) (lf 2105583))) (node (node (lf 10182981059645083369476) (lf 9298167898639304491024) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526433) (lf 1135017065582624840) (lf 12953526433) (lf 12953526433)) (node (lf 1153045214564942040) (lf 120952655151184) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473695) (lf 118754504278058) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 123157785346106) (lf 1826967) (lf 1826967)) (node (lf 13490495625) (lf 118760074371160) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 801715505831755784) (lf 16846250187) (lf 16846250187)) (node (lf 3293521) (lf 972885278900027460) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7158066364012550996100) (lf 12215148598) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 1008892084881096732) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076869) (lf 972882532805312532) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528440393785) (lf 118753162035212) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1140973579) (lf 8264843985735028801552) (lf 1140973579) (lf 1140973579)) (node (lf 11511308765289750364200) (lf 1008905279020630068) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810525) (lf 972882535221231672) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 882796790993469478) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642887) (lf 138548935098396) (lf 14429642887) (lf 14429642887)) (node (lf 125907840344261) (lf 1080983771027472474) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 990910678095855704) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 1098976173398556722) (lf 3309867) (lf 3309867))) (node (node (lf 1368227) (lf 123158724870216) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 909801897895477256) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 8117450172732132589576) (lf 16175194343) (lf 16175194343)) (node (lf 3490139) (lf 990910671452045392) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 1008895937198424092) (lf 1105927) (lf 1105927)) (node (lf 7852171285) (lf 1135006070465789992) (lf 7852171285) (lf 7852171285)) (node (lf 135804250415315) (lf 1004410480183771174) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 801722100888190996) (lf 16846315739) (lf 16846315739))) (node (node (lf 9346855575561) (lf 7600959357463881646096) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581243) (lf 8265042170506912530496) (lf 1581243) (lf 1581243)) (node (lf 139103322218715) (lf 990899676537126980) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227907) (lf 7748515307749944885286) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 13691633710) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 1008919574282502222) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007269) (lf 747672307484426248) (lf 2007269) (lf 2007269)) (node (lf 3408193) (lf 891813888537444408) (lf 3408193) (lf 3408193))) (node (node (lf 10847144907794660253702) (lf 131955220676686) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 113813078204559) (lf 105013292728332) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974511) (lf 8117513223126915891208) (lf 1974511) (lf 1974511)) (lf 3309923))) (node (node (node (lf 1122313) (lf 131955086876784) (lf 1122313) (lf 1122313)) (node (lf 65424767508503) (lf 13690896424) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 107758515421226) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050869) (lf 828743700665794580) (lf 17249050869) (lf 17249050869))) (node (node (lf 5570453523) (lf 8265069165716397735952) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 8265069196502723313736) (lf 516155) (lf 516155)) (node (lf 794719) (lf 1004423676470984774) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 882806686598234154) (lf 3293453) (lf 3293453))) (node (node (lf 778267) (lf 12080578612) (lf 778267) (lf 778267)) (node (lf 40136939708425) (lf 9298140915524447191126) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 666607518889443336) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 9002983986652628320312) (lf 3293511) (lf 3293511))) (node (node (lf 1342130966965370923) (lf 138553095848026) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 62127843385361) (lf 115461539381260) (lf 62127843385361) (lf 62127843385361)) (node (lf 16309182643) (lf 882796790993436684) (lf 16309182643) (lf 16309182643)) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 8265042150715703230492) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 860288693830090772) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135041812513980596) (lf 891820483057057804) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5033517067) (lf 113259361976336) (lf 5033517067) (lf 5033517067)) (node (lf 31339772813353) (lf 6863008549512073887796) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139091) (lf 972875382422962226) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 81371108868116) (lf 2056431) (lf 2056431))) (node (node (lf 85771907383428) (lf 98966515908636) (lf 85771907383428) (lf 85771907383428)) (node (lf 680003) (lf 113263388852302) (lf 680003) (lf 680003)) (node (lf 843877) (lf 7248535632) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 828760193340211250) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 113262583201856) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 105012487356424) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639371844329750628) (lf 7453313342881852227592) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227987) (lf 972886377069412422) (lf 3227987) (lf 3227987)))) (node (node (node (lf 73733) (lf 1671331) (lf 73733) (lf 73733)) (node (lf 8929043885775664726162) (lf 8265123215508996046876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 1004423673115541524) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950812216) (lf 972892974139195404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 112159850037264) (lf 5301985295) (lf 5301985295)) (node (lf 105565532897460) (lf 9298239976024551850036) (lf 105565532897460) (lf 105565532897460)) (node (lf 68725718605909) (lf 1098979471933300792) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 801731998506172454) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644179) (lf 12885426216) (lf 3959644179) (lf 3959644179)) (node (lf 8412634141899923931268) (lf 981897974504915022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 118754504335448) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 9003001997752602951730) (lf 3162419) (lf 3162419))) (node (node (lf 160535408869380) (lf 13826097230) (lf 160535408869380) (lf 160535408869380)) (node (lf 8634058123378647646346) (lf 945830694914506760) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 7969885227341442498568) (lf 16040943791) (lf 16040943791)) (node (lf 3277149) (lf 1098999263142838352) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2617434119) (lf 837769597188259894) (lf 2617434119) (lf 2617434119)) (node (lf 12148170901) (lf 112163071459368) (lf 12148170901) (lf 12148170901)) (node (lf 135804116164807) (lf 945860936248999974) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 972858889278406676) (lf 16846119099) (lf 16846119099))) (node (node (lf 44532435656717) (lf 8265042144118633463824) (lf 44532435656717) (lf 44532435656717)) (node (lf 2072763) (lf 963875879145603136) (lf 2072763) (lf 2072763)) (node (lf 139103053766813) (lf 122608700719172) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326211) (lf 891803991053746214) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875817996) (lf 11677925422) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127008023060679) (lf 981902372551442516) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 74772159496200) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 9002920936257845018680) (lf 3522881) (lf 3522881))) (node (node (lf 1035927981531652258) (lf 14630469716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 999912930287337614) (lf 12818137100) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 9002983960264349253640) (lf 7852679251) (lf 7852679251)) (lf 3178861))) (node (node (node (lf 9740061023700435124228) (lf 119857706909780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407855638) (lf 1135020364117164072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 6375997482) (lf 66526963769429) (lf 66526963769429)) (node (lf 1056887) (lf 828743702544842772) (lf 1056887) (lf 1056887))) (node (node (lf 12013707411) (lf 963849490866536464) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 981894675970031688) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 1099000917913403462) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 101162317971498) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614215221262) (lf 113261912113206) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933703852101) (lf 1008926171352268890) (lf 48933703852101) (lf 48933703852101)) (node (lf 131956832239816) (lf 7231871349203642138632) (lf 131956832239816) (lf 131956832239816)) (node (lf 3244363) (lf 7969885260326791331908) (lf 3244363) (lf 3244363))) (node (node (lf 25841409253391) (lf 16107110512) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716465226540187664) (lf 118753631862796) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 68727329415221) (lf 101158828195852) (lf 68727329415221) (lf 68727329415221)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 734172510832263184) (lf 1204359) (lf 1204359)) (node (lf 32439284424723) (lf 1008918477186793500) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610195) (lf 1004410478975811604) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147447) (lf 107759387836428) (lf 8121147447) (lf 8121147447))) (node (node (lf 111061010333835) (lf 123154966773776) (lf 111061010333835) (lf 111061010333835)) (node (lf 66524279136297) (lf 918844287226544180) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855819) (lf 1099000916571226162) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 9002956945263654748180) (lf 2023647) (lf 2023647))) (node (node (lf 98966516703364) (lf 13691486236) (lf 98966516703364) (lf 98966516703364)) (node (lf 1728707) (lf 123158993305684) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 972892974609006674) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 9002839868166017318962) (lf 3326245) (lf 3326245))) (node (node (lf 4362346513) (lf 123158187999296) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 105012487602184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 8117396129536604045320) (lf 7584211051) (lf 7584211051)) (node (lf 3359063) (lf 9002956972751445442630) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 14362632278) (lf 4630618117) (lf 4630618117)) (node (lf 3825639475) (lf 927837185984806952) (lf 3825639475) (lf 3825639475)) (node (lf 64327672045589) (lf 1099000914557960212) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 747678904822841364) (lf 2056315) (lf 2056315))) (node (node (lf 13892722831) (lf 1080943082922639376) (lf 13892722831) (lf 13892722831)) (node (lf 32439015923739) (lf 918844287360761910) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 1004411581708681284) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050865) (lf 7305739406784581795878) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 688168) (lf 14698127515) (lf 14698127515)) (node (lf 47834058006599) (lf 1135020364117213262) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 1099000919121363032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277113) (lf 7748515317645549535288) (lf 3277113) (lf 3277113))) (node (node (lf 30239724216359) (lf 15034056800) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758972100) (lf 990866691188293640) (lf 13758972100) (lf 13758972100)) (node (lf 8855513644349823500462) (lf 7969903241739952013320) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408225) (lf 9003002015344788996178) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134560903) (lf 105564055994432) (lf 10134560903) (lf 10134560903)) (node (lf 16443187381) (lf 112163608395816) (lf 16443187381) (lf 16443187381)) (node (lf 8191327264458147414166) (lf 1004423674323501094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889558125) (lf 7305712375291212873748) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 87970662170760) (lf 927853683088670736) (lf 87970662170760) (lf 87970662170760)) (node (lf 2072769) (lf 9298167925027583557696) (lf 2072769) (lf 2072769)) (node (lf 139103053652125) (lf 909835989198389318) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178761) (lf 9002956955159259398182) (lf 3178761) (lf 3178761))) (node (node (lf 10805813397) (lf 109963242962996) (lf 10805813397) (lf 10805813397)) (node (lf 8486466157489772093634) (lf 1080983764853276756) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13208400242012120989734) (lf 6789068426640514777096) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227973) (lf 101162318168120) (lf 3227973) (lf 3227973))) (node (node (lf 3825541159) (lf 16912449620) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412361) (lf 107764957872140) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 828743699054886924) (lf 16577896691) (lf 16577896691)) (lf 3342701))) (node (node (node (lf 110510650499207) (lf 1008923977362178134) (lf 110510650499207) (lf 110510650499207)) (node (lf 101717107859607) (lf 8053751848) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 122610311200810) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1007727) (lf 7969876226739257507860) (lf 1007727) (lf 1007727))) (node (node (lf 12013756563) (lf 79172890951696) (lf 12013756563) (lf 12013756563)) (node (lf 1441187619047669792) (lf 8043744296414825070664) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1843297) (lf 1004421477716131914) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 107759387836458) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 123157516910646) (lf 1564833) (lf 1564833)) (node (lf 119310502125765) (lf 1080987063925211232) (lf 119310502125765) (lf 119310502125765)) (node (lf 16108011720) (lf 9002758780282980319240) (lf 16108011720) (lf 16108011720)) (node (lf 3359055) (lf 945863679390908484) (lf 3359055) (lf 3359055))) (node (node (lf 11745419407) (lf 85767544438812) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 122610311200780) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528305913909) (lf 882803388063301644) (lf 66528305913909) (lf 66528305913909)) (lf 3539321))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 1433745) (lf 9297969746852769595420) (lf 1433745) (lf 1433745)) (node (lf 102158438020455122562727954) (lf 134155384815628) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 909828284765110284) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 109960357789828) (lf 85771570872336) (lf 109960357789828) (lf 109960357789828)) (node (lf 7010591510958326464662) (lf 1135030259721961512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564376776) (lf 1004403883919212594) (lf 14564376776) (lf 14564376776)) (node (lf 115457138689183988937637950) (lf 7748524305053594992660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 29139004465171) (lf 9298140877041540218896) (lf 29139004465171) (lf 29139004465171)) (node (lf 17248559289) (lf 8855446071655795523656) (lf 17248559289) (lf 17248559289)) (node (lf 141302345474265) (lf 118753631862864) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473693) (lf 120952453726250) (lf 3473693) (lf 3473693))) (node (node (lf 1826971) (lf 113262180548666) (lf 1826971) (lf 1826971)) (node (lf 13490512009) (lf 105013293342740) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 1098953083654062088) (lf 7315742763) (lf 7315742763)) (node (lf 3211601) (lf 7969939303522319876164) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 1335336) (lf 1597579) (lf 1597579)) (node (lf 102816619602099) (lf 927827293198991388) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158341) (lf 122605479264276) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 945866977925742604) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206980094371930122) (lf 7379400270195359711248) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11511056563710617616424) (lf 1135019268364009524) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9224371956933029675162) (lf 1004411580903374904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 1098959680724369428) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 123155772080156) (lf 12282159251) (lf 12282159251)) (node (lf 11953940559313576148996) (lf 117661435363414) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 122609640243282) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 9002920932959310135346) (lf 3424553) (lf 3424553))) (node (node (lf 15100813457) (lf 13422461000) (lf 15100813457) (lf 15100813457)) (node (lf 120410282221707) (lf 1004410478170505224) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449927727) (lf 882780299124572168) (lf 7449927727) (lf 7449927727)) (node (lf 3359067) (lf 972892974139195472) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 16912769148) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412501) (lf 98961684070440) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 882796790993641510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 7969741118750436147220) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 864770298930003984) (lf 13892968591) (lf 13892968591)) (node (lf 16845856947) (lf 1008908577555513402) (lf 16845856947) (lf 16845856947)) (node (lf 12839492374438441861148) (lf 1004418178778546244) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162371) (lf 828753598149492774) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 983080) (lf 14698373275) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 981897976518230094) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 134148204101727) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 891813886658396216) (lf 3522875) (lf 3522875))) (node (node (lf 56628540137479) (lf 117661569302606) (lf 56628540137479) (lf 56628540137479)) (node (lf 100949364644900102929465358) (lf 1098983321566609416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792662171728) (lf 74774039101448) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 13691805780) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 109959216431144) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 105015708942378) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599029) (lf 7231952420594004721684) (lf 16980599029) (lf 16980599029))) (node (node (lf 5570207763) (lf 927820693713305616) (lf 5570207763) (lf 5570207763)) (node (lf 1135012671697354908) (lf 927851480038883400) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1135028616763637916) (lf 972886377539240006) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3178765) (lf 882803388063301674) (lf 3178765) (lf 3178765))) (node (node (lf 778273) (lf 119858847760436) (lf 778273) (lf 778273)) (node (lf 1646665) (lf 1135030259721961556) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 7748299118475156291592) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 9002956965054864048184) (lf 3211591) (lf 3211591))) (node (node (lf 32438747488267) (lf 138552827412566) (lf 32438747488267) (lf 32438747488267)) (node (lf 62127843434513) (lf 111063492804620) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 1098959680723648524) (lf 16577880243) (lf 16577880243)) (lf 3482023)))) (node (node (node (node (lf 9518817189505810874372) (lf 3359103) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1974465) (lf 7600959364060951412764) (lf 1974465) (lf 1974465)) (node (lf 1089990970954113218) (lf 81370236141588) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135041812513980596) (lf 990893079265738764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2885787659) (lf 102264245534736) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 819750795330633774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 97862910869554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 945837291111841812) (lf 2105567) (lf 2105567))) (node (node (lf 83418980840616371454885892) (lf 1080943083460100112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 565315) (lf 113263388557390) (lf 565315) (lf 565315)) (node (lf 1013431976714764448) (lf 122610311200848) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490079) (lf 1098997064119549994) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 12483231802) (lf 1564815) (lf 1564815)) (node (lf 14564270217) (lf 122610311200831) (lf 14564270217) (lf 14564270217)) (node (lf 137454927306954) (lf 9002812823478508863496) (lf 137454927306954) (lf 137454927306954)) (node (lf 3342673) (lf 9002983993249698086980) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 12483584058) (lf 1089541) (lf 1089541)) (node (lf 133603213631667) (lf 85769960718364) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672078421) (lf 972858889748545556) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305946681) (lf 120952453726220) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154255887) (lf 810727101253877776) (lf 3154255887) (lf 3154255887)) (node (lf 106115288719541) (lf 1080962874132299828) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555817045) (lf 1004421476508172344) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067521) (lf 91264834158630) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 12080021544) (lf 14429905047) (lf 14429905047)) (node (lf 112713432342661) (lf 1080987069562355808) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 990910671653404760) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 9002956961756329164850) (lf 3359023) (lf 3359023))) (node (node (lf 1466531) (lf 131954818023496) (lf 1466531) (lf 1466531)) (node (lf 8634058124478226456770) (lf 105012487913480) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194319) (lf 882780301003620360) (lf 16175194319) (lf 16175194319)) (node (lf 3539291) (lf 118754504278096) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1543577607) (lf 105557613084712) (lf 1543577607) (lf 1543577607)) (node (lf 12416622771) (lf 864791188308672552) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748119) (lf 891817740720455718) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 828743699055067156) (lf 16846315707) (lf 16846315707))) (node (node (lf 44531361898509) (lf 900799095949033488) (lf 44531361898509) (lf 44531361898509)) (node (lf 1532085) (lf 112163071623232) (lf 1532085) (lf 1532085)) (node (lf 123709890977949) (lf 1004423676336767044) (lf 123709890977949) (lf 123709890977949)) (node (lf 3285391) (lf 7969876236634862157862) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 11677630510) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393167559) (lf 9298167932724164952142) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876165) (lf 828737101985054728) (lf 1876165) (lf 1876165)) (node (lf 3440961) (lf 9002902921859335503928) (lf 3440961) (lf 3440961))) (node (node (lf 10847144912192706764806) (lf 13825409102) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131405532717199) (lf 81370235961356) (lf 131405532717199) (lf 131405532717199)) (node (lf 2105585) (lf 945830695786921992) (lf 2105585) (lf 2105585)) (lf 3342691))) (node (node (node (lf 22541129293831) (lf 113260637093966) (lf 22541129293831) (lf 22541129293831)) (node (lf 30239992635415) (lf 123158993305640) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 122608700391466) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249050845) (lf 7748461254658811691028) (lf 17249050845) (lf 17249050845))) (node (node (lf 82814444134824463330082835) (lf 8855364976076177129488) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516151) (lf 8855365006862502707272) (lf 516151) (lf 516151)) (node (lf 778331) (lf 108864469827654) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 909828284765110314) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 138550545711156) (lf 188431) (lf 188431)) (node (lf 48933703852103) (lf 8855446079352376918102) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 9002677715489687502856) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 9003002001051137835064) (lf 3342663) (lf 3342663))) (node (node (lf 1342130966160039946) (lf 131956428636256) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62128917192721) (lf 115455096930316) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 891803990382395404) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342709)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 32439284441139) (lf 112160655704092) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1004403881905946644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908639412) (lf 107757508788236) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 80396297311661228071944203) (lf 9664364560) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 66524279136309) (lf 819754093865517108) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 1004421476105519154) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 1098959680724140052) (lf 2056415) (lf 2056415))) (node (node (lf 98966516703378) (lf 102265050841116) (lf 98966516703378) (lf 98966516703378)) (node (lf 1614019) (lf 1135020369486250062) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 134148203995216) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 7969822200036403380274) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 12885590080) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 860268901815189512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868458) (lf 828737103596027912) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277139) (lf 108858899562566) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630585349) (lf 1671235) (lf 4630585349) (lf 4630585349)) (node (lf 8929061900174174208146) (lf 9298140883638609985564) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610133) (lf 105013293449236) (lf 64327403610133) (lf 64327403610133)) (node (lf 13872496543863466033208) (lf 1098993765584617484) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9731956875) (lf 927820693310341136) (lf 9731956875) (lf 9731956875)) (node (lf 12886417590) (lf 837769591886659638) (lf 12886417590) (lf 12886417590)) (node (lf 51133398294557) (lf 1098983324787834936) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 801732000385220646) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107389979) (lf 13422362664) (lf 6107389979) (lf 6107389979)) (node (lf 1026930679425286276) (lf 1008919572671791182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925283) (lf 122610042896472) (lf 1925283) (lf 1925283)) (node (lf 3326259) (lf 1098976173398786098) (lf 3326259) (lf 3326259))) (node (node (lf 1315106070263562244) (lf 1671252) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8634058124478159274122) (lf 1004418174752014344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 891787500258377736) (lf 16040911055) (lf 16040911055)) (node (lf 3293533) (lf 134148204101712) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4765048839) (lf 864791194952532022) (lf 4765048839) (lf 4765048839)) (node (lf 16443154611) (lf 927847081589604392) (lf 16443154611) (lf 16443154611)) (node (lf 118211661586583) (lf 972882534013272102) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 1098959680723828756) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035389081661512728584) (lf 8855337954478412857360) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16980074653) (lf 981890277923520576) (lf 16980074653) (lf 16980074653)) (node (lf 139103322218701) (lf 1098986074036666436) (lf 139103322218701) (lf 139103322218701)) (node (lf 3350935) (lf 972868784883367974) (lf 3350935) (lf 3350935))) (node (node (lf 10537361557) (lf 100067638165556) (lf 10537361557) (lf 10537361557)) (node (lf 118210990497927) (lf 1008923970718318676) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 972852292208394248) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 945857082321141816) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583015338118) (lf 15033172052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998050958) (lf 105015306240012) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 9003001974662858768392) (lf 7852679219) (lf 7852679219)) (lf 3244397))) (node (node (node (lf 79791760605864921497911300) (lf 123156241842260) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93696104730989123407757334) (lf 117653516222504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426865737) (lf 115461539381290) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056879) (lf 9002839851673342902292) (lf 1056879) (lf 1056879))) (node (node (lf 14161191059) (lf 981863889644453904) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 1008916274136907848) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 111063492853834) (lf 1827035) (lf 1827035)) (node (lf 3424531) (lf 1098979471933243434) (lf 3424531) (lf 3424531))) (node (node (lf 1319067) (lf 12214501430) (lf 1319067) (lf 1319067)) (node (lf 44535120437257) (lf 9298167939321234718810) (lf 44535120437257) (lf 44535120437257)) (node (lf 16108011748) (lf 747672310303211528) (lf 16108011748) (lf 16108011748)) (node (lf 3260747) (lf 9002902928456405270596) (lf 3260747) (lf 3260747))) (node (node (lf 61026049810471) (lf 16912449656) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078771728) (lf 122610042732556) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 68727597867093) (lf 107756703268876) (lf 68727597867093) (lf 68727597867093)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 819744752043212816) (lf 1335431) (lf 1335431)) (node (lf 11289668611578937106450) (lf 927827290783072284) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 48933972369429) (lf 891794096455729172) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 1098986069003108364) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 131951059927056) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737953542185) (lf 900818887158333492) (lf 35737953542185) (lf 35737953542185)) (node (lf 120410684874907) (lf 882810542673657912) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 8117540251321749930004) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 113260167282716) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 13691191380) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1004421478253002834) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 882803388868755506) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 131954281152576) (lf 6509830161) (lf 6509830161)) (node (lf 120410416455883) (lf 860288693024784392) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211047) (lf 828737105475076104) (lf 7584211047) (lf 7584211047)) (node (lf 3424599) (lf 972886378411655238) (lf 3424599) (lf 3424599)))) (node (node (node (lf 172037) (lf 14362894422) (lf 172037) (lf 172037)) (node (lf 31339638579221) (lf 95663149137960) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 105014500868134) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 6789149498030877360148) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 810727103401459728) (lf 11745222795) (lf 11745222795)) (node (lf 67623924949035) (lf 900819986669961270) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 107758515519556) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 828753596270444582) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627475) (lf 14362001448) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 8265105228598277226574) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 122610311331932) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7969876246530466807864) (lf 3359035) (lf 3359035))) (node (node (lf 56628003282983) (lf 16107798640) (lf 56628003282983) (lf 56628003282983)) (node (lf 14765629642) (lf 1004423672310235144) (lf 14765629642) (lf 14765629642)) (node (lf 1974385) (lf 9002920909869565952008) (lf 1974385) (lf 1974385)) (node (lf 3440993) (lf 990910672525819992) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208302727) (lf 112163609141320) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025301) (lf 927851479636181032) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 105014501408806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 801722102901522452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 112159850397712) (lf 1204243) (lf 1204243)) (node (lf 1482909) (lf 927853686846767176) (lf 1482909) (lf 1482909)) (node (lf 1135030266232520908) (lf 909835982755938374) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211529) (lf 972868786225610790) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 13691682868) (lf 121506840682645) (lf 121506840682645)) (node (lf 7896134315035445444742) (lf 119854821228628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958119) (lf 7231790284410349322248) (lf 1958119) (lf 1958119)) (node (lf 3260741) (lf 1098979471933440056) (lf 3260741) (lf 3260741))) (node (node (lf 2751782921) (lf 119861129461846) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434569) (lf 107758515421196) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846332147) (lf 882786895388639244) (lf 16846332147) (lf 16846332147)) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 1008926174237950042) (lf 110510650499205) (lf 110510650499205)) (node (lf 135802102669479) (lf 138546787287080) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 12818677802) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007711) (lf 8117450179329202356244) (lf 1007711) (lf 1007711))) (node (node (lf 14161240211) (lf 1134986279256752144) (lf 14161240211) (lf 14161240211)) (node (lf 1441222253865320504) (lf 8265105225299742343240) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 53332555800657) (lf 111063493083210) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293461) (lf 1098986069003108394) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 12214796342) (lf 1826977) (lf 1826977)) (node (lf 13490512069) (lf 1135030259722158176) (lf 13490512069) (lf 13490512069)) (node (lf 16107995336) (lf 828737101985300488) (lf 16107995336) (lf 16107995336)) (node (lf 3457359) (lf 972885277557784644) (lf 3457359) (lf 3457359))) (node (node (lf 16040452263) (lf 1008892084880736284) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 12818677772) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329169461) (lf 97861903990796) (lf 68727329169461) (lf 68727329169461)) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 1974447) (lf 7084369465202851627036) (lf 1974447) (lf 1974447)) (node (lf 102158438020456222074355730) (lf 860278798225293332) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676543674628493180980) (lf 101160438923276) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 109960827576454) (lf 9664004112) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653869361651925158) (lf 138546787581992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687688) (lf 882810542271004722) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105595) (lf 7969885233938512265236) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 8855446040869469945872) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581217) (lf 1008916275747618888) (lf 1581217) (lf 1581217)) (node (lf 123709890961569) (lf 122610042732624) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490077) (lf 7248412714) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 12482936890) (lf 1237135) (lf 1237135)) (node (lf 14564270277) (lf 107764958093380) (lf 14564270277) (lf 14564270277)) (node (lf 7181262891) (lf 6789203534629336137736) (lf 7181262891) (lf 7181262891)) (node (lf 3244369) (lf 9002956971651933814852) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 11678277678) (lf 1335443) (lf 1335443)) (node (lf 100617462112403) (lf 963856087936303132) (lf 100617462112403) (lf 100617462112403)) (node (lf 46734814781461) (lf 945837291984273428) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 1098989367538040844) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206980094170578948) (lf 702640712344371216) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 94300641436780481776877608) (lf 963869282075836468) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9224371956933029609626) (lf 105015709139000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 801731996492840998) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 131951865233436) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115941660810297348) (lf 1135024767532761174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1098993765584724050) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 972875381953134642) (lf 3162411) (lf 3162411))) (node (node (lf 15101075617) (lf 117661166649416) (lf 15101075617) (lf 15101075617)) (node (lf 129206375243915) (lf 891787499385962504) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449731119) (lf 7748515291257270468616) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 990907372917112912) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 85766403588124) (lf 13221666949) (lf 13221666949)) (node (lf 3825639445) (lf 963869282075574312) (lf 3825639445) (lf 3825639445)) (node (lf 103367511432038939215052822) (lf 882810541465698342) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 747678909252026388) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600842263877932630150) (lf 8265006115321614434320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16845856923) (lf 7600959383852160712768) (lf 16845856923) (lf 16845856923)) (node (lf 12839492372788973043740) (lf 972885278027612228) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3187075) (lf 9002839861568947552294) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 16912449576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 9298140911126400680014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958565) (lf 134155384815724) (lf 958565) (lf 958565)) (node (lf 3350935) (lf 7748524324844804292664) (lf 3350935) (lf 3350935))) (node (node (lf 10846928735012546469894) (lf 119860592590926) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 100949364644900102929432590) (lf 1098953083654496264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200723024) (lf 1098953083654373384) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 119860458971226) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796951) (lf 1135017065582231592) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603593) (lf 122607894986794) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599005) (lf 7305739396888977145876) (lf 16980599005) (lf 16980599005))) (node (node (lf 3422740499) (lf 7896134284241535614992) (lf 3422740499) (lf 3422740499)) (node (lf 1564735) (lf 7896134315027861192776) (lf 1564735) (lf 1564735)) (node (lf 1135030266232406172) (lf 1004421477447696454) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3195149) (lf 97861903990826) (lf 3195149) (lf 3195149))) (node (node (lf 221207) (lf 123157382692916) (lf 221207) (lf 221207)) (node (lf 44535120453701) (lf 138546787582036) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 7969660047360073564168) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 8117540271112959230008) (lf 3227975) (lf 3227975))) (node (node (lf 58827831894059) (lf 123159932829786) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 12818448396) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315731) (lf 801731996492808204) (lf 16846315731) (lf 16846315731)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 1974417) (lf 900805693018800156) (lf 1974417) (lf 1974417)) (node (lf 981902380672499858) (lf 801722103908155412) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908754100) (lf 101162317971468) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5033271307) (lf 105562780467216) (lf 5033271307) (lf 5033271307)) (node (lf 1515577) (lf 918844286823890990) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 122607492530226) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 972858889278717972) (lf 2105535) (lf 2105535))) (node (node (lf 99516339626117) (lf 10469310492) (lf 99516339626117) (lf 99516339626117)) (node (lf 581699) (lf 981897982155374670) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 7248412735) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522847) (lf 7231952437086679138354) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 109964048269376) (lf 1826959) (lf 1826959)) (node (lf 972888033719779464) (lf 120959097626716) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930667) (lf 7231952413996934955016) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162451) (lf 9003002007648207601732) (lf 3162451) (lf 3162451)))) (node (node (node (lf 872488965) (lf 12886237248) (lf 872488965) (lf 872488965)) (node (lf 6863008549520194945170) (lf 1134992876326518812) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076821) (lf 1004421474092253204) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872528070710259515480) (lf 7248412684) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 5301739535) (lf 864770297587630096) (lf 5301739535) (lf 5301739535)) (node (lf 105565532897460) (lf 1135006070466052148) (lf 105565532897460) (lf 105565532897460)) (node (lf 68725987057755) (lf 105015709368376) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 1098969576328478758) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 12214255656) (lf 3959660571) (lf 3959660571)) (node (lf 1026932878649893058) (lf 138552156323960) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990887) (lf 1004423677678944344) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 972875383295377458) (lf 3440943) (lf 3440943))) (node (node (lf 160532187643908) (lf 13422755912) (lf 160532187643908) (lf 160532187643908)) (node (lf 8043708269824413548682) (lf 74773166686216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 9002893888271801679880) (lf 16175194287) (lf 16175194287)) (node (lf 3178845) (lf 1098997064119550032) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2617319431) (lf 138546787147816) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 1008906378532012072) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 909832139229970470) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 882786895388819476) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143082815497) (lf 7896107262643771342864) (lf 18143082815497) (lf 18143082815497)) (node (lf 16980074677) (lf 927847081992372288) (lf 16980074677) (lf 16980074677)) (node (lf 139103053766861) (lf 107764958199876) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293443) (lf 882796793678037030) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 117659421818926) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 1080977168320561230) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 882780298318807048) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 7969903268128231079992) (lf 3473729) (lf 3473729))) (node (node (lf 100617059360903) (lf 138552290541646) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 122605478772748) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 9002956938666584981512) (lf 1990771) (lf 1990771)) (lf 3424615))) (node (node (node (lf 22541129293829) (lf 1008919577168183374) (lf 22541129293829) (lf 22541129293829)) (node (lf 65424633258023) (lf 113255335444520) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882121) (lf 111063492804650) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549853) (lf 7969822183543728963604) (lf 16980549853) (lf 16980549853))) (node (node (lf 10134659219) (lf 927820696129224720) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 927851482454802504) (lf 516143) (lf 516143)) (node (lf 778327) (lf 108858899685446) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 101160438923306) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 105565330604086) (lf 778263) (lf 778263)) (node (lf 44535120453641) (lf 1008923972329013334) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175128777) (lf 747672307753074696) (lf 16175128777) (lf 16175128777)) (node (lf 3162443) (lf 1098979471933669432) (lf 3162443) (lf 3162443))) (node (node (lf 1342130966965346314) (lf 15033368672) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12396716473473078771784) (lf 122609640030220) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007157) (lf 91264834125836) (lf 2007157) (lf 2007157)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 32439150206995) (lf 963882480913006620) (lf 32439150206995) (lf 32439150206995)) (node (lf 51133264076883) (lf 882810540257738772) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 945863679390810124) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 117657408552976) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558569) (lf 837768492375031860) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 1004423675128807474) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 7969939277134040809492) (lf 2056383) (lf 2056383))) (node (node (lf 98966046916740) (lf 105563585773596) (lf 98966046916740) (lf 98966046916740)) (node (lf 1630403) (lf 117661435084884) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 134155384815696) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 8117396152626348228658) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 117660629778496) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 666607518017028104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441399517284) (lf 7748461248061741924360) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293523) (lf 1098987168514834502) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1409392645) (lf 1671363) (lf 1409392645) (lf 1409392645)) (node (lf 8929061901273685835922) (lf 9298167905236374257692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 81371108990996) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259286072) (lf 118754504278028) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9731956871) (lf 79170474672144) (lf 9731956871) (lf 9731956871)) (node (lf 12886417588) (lf 864791189650931766) (lf 12886417588) (lf 12886417588)) (node (lf 68725718605853) (lf 1099000916973879352) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 9002812839971183280166) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 1671208) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878448541828) (lf 1080977167783460942) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 1098997069152944216) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 7305793459875714990136) (lf 3359031) (lf 3359031))) (node (node (lf 160535408967684) (lf 14362968150) (lf 160535408967684) (lf 160535408967684)) (node (lf 121509793849541) (lf 972852292678778888) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 9002902895471056437256) (lf 16040911023) (lf 16040911023)) (node (lf 3318163) (lf 8117540285406610391122) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 100066497855542) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 134702322573461) (lf 105558753935400) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 1004421475300212774) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 6789203541226405904404) (lf 2072701) (lf 2072701))) (node (node (lf 9731956873) (lf 900799098364952592) (lf 9731956873) (lf 9731956873)) (node (lf 1581237) (lf 1008911876090396736) (lf 1581237) (lf 1581237)) (node (lf 123709890863261) (lf 1098986069003329604) (lf 123709890863261) (lf 123709890863261)) (node (lf 3408135) (lf 91266713518118) (lf 3408135) (lf 3408135))) (node (node (lf 121506572230805) (lf 102266661453876) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 1135024762163740756) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798631) (lf 666607514460258312) (lf 7986798631) (lf 7986798631)) (node (lf 3178821) (lf 972878680488017976) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981061849222) (lf 16107044948) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998018190) (lf 105015708942348) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 1098953083654602760) (lf 7986896947) (lf 7986896947)) (lf 3260781))) (node (node (node (lf 9740205152082650513412) (lf 123158389325908) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107957927) (lf 123151745450024) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 118760074313770) (lf 66526963769417) (lf 66526963769417)) (node (lf 1056863) (lf 882786896194338836) (lf 1056863) (lf 1056863))) (node (node (lf 12013723795) (lf 1008885487811330064) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 109959216529480) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 111057050402890) (lf 1827031) (lf 1827031)) (node (lf 3490067) (lf 107757508788266) (lf 3490067) (lf 3490067))) (node (node (lf 1319063) (lf 117659958689846) (lf 1319063) (lf 1319063)) (node (lf 48933166948361) (lf 1080983765390327898) (lf 48933166948361) (lf 48933166948361)) (node (lf 131956832239816) (lf 7969741112153366380552) (lf 131956832239816) (lf 131956832239816)) (node (lf 3293515) (lf 909834882237677636) (lf 3293515) (lf 3293515))) (node (node (lf 11142112669538808283150) (lf 864776894657396764) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 120959097602060) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 5369053196) (lf 68727597867061) (lf 68727597867061)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 112161125957648) (lf 1597575) (lf 1597575)) (node (lf 11289920815357227335731) (lf 7896134290838605381660) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 51132995625029) (lf 1004411578487455764) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 108857020432396) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559941) (lf 9664659472) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524816023605) (lf 8043681235024925491252) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407855771) (lf 882806688410271800) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 972858890620960788) (lf 1958111) (lf 1958111))) (node (node (lf 5838659603) (lf 10469670940) (lf 5838659603) (lf 5838659603)) (node (lf 46734143692805) (lf 138552156323924) (lf 46734143692805) (lf 46734143692805)) (node (lf 942147) (lf 990907373118521426) (lf 942147) (lf 942147)) (node (lf 3211559) (lf 9002893911361545863218) (lf 3211559) (lf 3211559))) (node (node (lf 6510092321) (lf 12885884992) (lf 6510092321) (lf 6510092321)) (node (lf 129206509478091) (lf 1004403881100640264) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 9002839845076273135624) (lf 7584211023) (lf 7584211023)) (node (lf 3178841) (lf 9002983994349209714758) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630683653) (lf 14630469699) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 864790088797028392) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 860285396503117862) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7231871355800711905300) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 9297969740255699828752) (lf 13892706443) (lf 13892706443)) (node (lf 11585104751532957909018) (lf 1008906378532257846) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 122608700489796) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 7748461264554416341030) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111123) (lf 14630469672) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 963883578008715342) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 1098999263142862940) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 8117450199120411656248) (lf 3391803) (lf 3391803))) (node (node (lf 30239724199943) (lf 1671288) (lf 30239724199943) (lf 30239724199943)) (node (lf 14765629636) (lf 105012488142856) (lf 14765629636) (lf 14765629636)) (node (lf 62129856946257) (lf 945830694042075144) (lf 62129856946257) (lf 62129856946257)) (node (lf 3473761) (lf 9003002018643323879512) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355786375) (lf 981894680869027912) (lf 13355786375) (lf 13355786375)) (node (lf 16443154581) (lf 109956800512040) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061472918) (lf 1098983323579875366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419804) (lf 7969795161945964691476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1543675923) (lf 981896878617214992) (lf 1543675923) (lf 1543675923)) (node (lf 2072757) (lf 112163608494152) (lf 2072757) (lf 2072757)) (node (lf 1008927827197264028) (lf 108858027147334) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293449) (lf 9002983976757023670310) (lf 3293449) (lf 3293449))) (node (node (lf 14832378013) (lf 113261777895476) (lf 14832378013) (lf 14832378013)) (node (lf 8486430125394151096454) (lf 1135026961187029076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023655) (lf 7305577260705321746440) (lf 2023655) (lf 2023655)) (node (lf 3293509) (lf 7969939296925250109496) (lf 3293509) (lf 3293509))) (node (node (lf 31338833174537) (lf 123159664394326) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523123217) (lf 122608700391436) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 81369229328396) (lf 16443662547) (lf 16443662547)) (lf 3375473))) (node (node (node (lf 79174032212100) (lf 1080987066810892384) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669463) (lf 1008923970718318632) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687688) (lf 134153237332010) (lf 123159866687688) (lf 123159866687688)) (node (lf 974959) (lf 882786898073387028) (lf 974959) (lf 974959))) (node (node (lf 14161436819) (lf 8265105194513416765456) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705568800) (lf 8265123239698251857992) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106390194929471084095537184) (lf 1098989367538212938) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326229) (lf 111056043720746) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 105565599039546) (lf 1269911) (lf 1269911)) (node (lf 110514274869385) (lf 1135039055815180400) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 882780298319052808) (lf 1925227) (lf 1925227)) (node (lf 3490127) (lf 990899676335702084) (lf 3490127) (lf 3490127))) (node (node (lf 131403384938639) (lf 1134992876326158364) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222141603906) (lf 7248535564) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 1098976173398310924) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p28150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75a0e9c1ab03a507660d581d8845f06b41174233835a08ca20ac31b0829103e18d840e83a306ac0e84361862e0d82230c4f708c1117e27b845e88bb13dc22e428585ea0a12144c2f5051108de0d68236846306b41184235835a08d21b1c31706c50d7e18b835e86b70c5c1ad435d862e0d721d8c31907610ece18c83b288270c6c209445989ee116222dc4f708b512a627a84a8894b13d425244a389ea128a253c4f5094d3f2e18c8fca8a1b13cc286450b89e6142a287c4f30a1d030618b80c0a12b0c6c84a500789ee401a817c1ad205d404617a90108b3306ac2cc50bf808e3f6285ec0432136044276fc161011107562b681d49c8b39147248edf08663b42306c54b0aea14bc30647258fee1c9239cc7f70e713b6e07186fe9c87390c76d41ff8d4607fc0c840c180d215b41b140bd818202f40154327861a0c9a765c4eb0d7213fa73ccecb083610d42188e789d973b2c21484251cf53b2e74b843d1f09104618d84109c8b3b2c766843d1c893b2e21a84311c7d390e85e8e43087a3b2a85ec429084a38fa85dc4bb214542e60cb90b7825e0542851c19f214542d609a864107f21232281c4eb0a0542ce239846914fd0cd60228334a163158c2bc45ab88e611a44ef45a98b5616a429d50af8f7a1fd63fb87f4a15b42b44998299125d42b614d82a312dd42ae2b18574a153010c03f4f879d023e3420e8f86a14f1a2434886708dff0c3401f810b0dfe0c9a208c5eb0821429627b862306a6117a76dce491db6109c768441181fe1042851c4eb0d7213fc81b8300866f0edc19b50a192fa251414b899ea13f03d4209509d8086044c84dc01b00fd426627b84f30905425e02e81d6a12b13d427b840ca12715ac2b386a2a1230c6c07a8410a11f0c6c20846df8f6e1b7a713c043010938867108e27078638c23efc1ab0ac6074a396c5c70fbe1cb2846c0ad03f1422e2ab85d704de14840e686d50f99422635385f70cc116de84190868b6716dc2d9853a86470c341915087811a07ba288c6bf0a213f7e0468fdea10b1614046906103de420e7f586e485230a444b5895505322562840c6a90cc13f7e18885871fbe41f283fc03b20f541f604981eea0f7150419450798a821614186808d007607bc36883288ebf1edc3af507781ca00f41258429201241d637d810a8dfb1edc37e50738b9a172c35150718cde183a37fc7610e8e1bfa6e5cdcb0876108c6e74dcb9b9610a46ea506f8a5a14bc32a506d8a4a149c32a46158ada18521eac4f301760f52835c6c10a1d41a635682fea0cf13ac35a83ed0a01419618685410649418e06888e0a0c3023480d505f8a861614046901303da41767f58710a0af1b0482b505b886a042a82cc09303d91cce3fe8732a0af13cc0d38510a0ab02ec06d505383c2077475c50518a8e150c7c8504fa09e3e042a28fb4a09f14fc2a08f82a09b03fc20a427385da09ca825c6dd0eb13f0e1748fc2a09300d419241d5835601a40fe81d4a08f09dc30a504587da0f8446d50438e924106407872ca07f05ec0c680da82db186c0b6477b8b8e1f7c3bd46458c8a190c29d503d8356075230ac1ab0c2940ee098848ea07316842e34ff989f203147fc50378ea21f063e187c082db0bb40dd85a103f205b413a50358c8204d415f503385e619442d486a2a06313d417986530d4540be2f580ff0465405e29090170b2d40b62ac8055069140ae0ee90298366409e03a90258e261b763ff86dc8d8f153479e854b1ed21b1c70550238d7619c2810c7270e29407e3238670a03b19742cb501b805e034405150198ec61d5a80bc7d30ffa1f1a80ac65d0876181a809c039036d40362c185929ecf16142c947d5864a165c3b7c75b0e4f1fbc3ea46d1a01a1c9a366c6cd0fd6181a363c0391ed614f42958527061a1b448099009036e3c54737823901e608d415c8ef1011a16140f787270d8e1d5c3e983290bfa165a368c30d0a7a14a429387110e321b1c368876f0ebe0ca48058437084a39bc7b38f5f01ea104c24584911e9e023c2c18398a02714f42a58f6b048606da808c627025a0a22807c76f201b1ff43ab500b8a8a00fc21e8328a013151c12581b6a00f189c096845ca00b043437dc7170fba1bea801c76f0ffa1b92800c14f0151046e1c68086822b191c25240898236004c08a40878112003c0434fff89e614422ccc56304f601940eb45958b3214542ca4ffd81de04427fdc315070e0cd2077c0f101de06427fcc5b907a90cc618a83309fef1754110472389f20f5236ac6d50e451dae3db876a9feb164c7f9c5bd0aed1f7e40787de9fe31ff43b74fef862a0cda3b1c6c70ec53fb607981169fb30c547ec4feb8ffa1c9a7f4c2591fc93f9e36487709fcb0c0c15b4fe18b0a3f823cac58503d91d9636687948d931b243b24fe3862a0cd27f0c7d30b2d3f7e1cb87770e553f762cb876f0ffa1f4a7edc6a90b8d1c7e3ff871e9fb3153c19b4fd781e604623bbc6d10eed1ca638f87ff0e511c763fe871c9fab03d408c45ff8bfe11e431b46ef8fca1bba7e9c1a102c53f46093812b00553f3e09481250055185603481d686030ba4180460f8c2a149c307429185223f3c14a896e9f9f267c148c29f052225f27e6c47308ca278a7e5c13902760eca7e4c437083e3d927e3c27705653f16186843306453526019803d007235227e1c19f05fd) (q (ReplayFast.packedGroup 6 0xaa886c6bd22191f8e097863f057d069e0d387e2a29f1894146461d8d5612bc1a44275834a3ffa091c61d024609d28a6c7390e81452e25e8a7ca2931f3c3825147896e12d45b25143826226225a7c9ef135611bc4ef4471969e276423889aea28345048a15145825a1182495c4af1255450e4d3846d135d450623b846b13c544fe30c863281f303f407c819096f7270425e891a969f11dc23989a4921b18f42599080921304ec1d184a691f72ce41f188fa91df23bc5bd890d07c62d3a477c8ef07da0f945a548ef92120f84477513d8b7203141eb512d824644b2872c73f0e95430e0cf90c2960f190487248d791ae24245a583df160d235e89e88ef07b6235a89ec3e907c62bba2bdc57b0a4615f289dc6a907da12e48335139809e0732894d12902a144de0928284878b0f143bec77d0f7d44d610a9034a26703cc1175131825a117a897c31b0632128a896c61d04e544ae1ce86870d16129c377c1810e45035606a86ef02a144a638387428e0712f4381512785d61cf436c82bf023a084c144512582621232891c181094d448639281e2a23f028c88ec6ed0ec143d60d190f4a237017c71351198086045a88bd00100fd0cc60228330a19f191c86744438e8e04c431e81730886123288ac043222703bc08b51118a4a14cc308510f8a961842886c4d50a1d442e0d184d721e944263838750a20f16f410844d9a1da0c9a09cc6bd09b104de09b8139005544162ef90908de701c437951038b2e43de37687daa0cf43dc83351018c3e1a8a87fc5a7078917962f286a2a1fb1d443e085028eef1ddc37b50fb80be020287cc12f02a543de3df87cf20710b06097863f058143d635f850ea1e71f343a550b5833e42d2878c391078943be35e84d5211943b638d8760a1d73f3c14543c781660f1a874c197097a439a223c61d0246111a873c3ed2169439609a848ea1c7158c870c05d2079437e2b1903ca1bb1ab418050db8276129a86cc59f0789435e03880d4a1ab060406d50d3826212dc31e848ea1a31d1c40450cf873a129a866c5432197404c864d0210b2d19d60d184d70a1d17261a683d70d32117a2e2c5c90cea1712863c197218b1adc180507b899a143a26cc4d920f5430e35c8300a16b1ae41809037069142b62a58578a1431f3c2e350978ea61fa2846c1a50a1d41ee0d1850ea0d704c431e83f9091941a63e087e6a0b7169c0fc50598ac6425a824c5610af11bce06a86f30b8d1bbe3778704a0771d943ae502b8c7a123280ec1a31ffd40563af86f6a0130efc1dd839d09c1400602c805b03213f1636786f69f0f05cc3e346f38de61fa240bc5ad07ad20561a6845e902718f43d5481181fe17ac11a480f801e006c08c41ff85ee07fa3eac30d0fa905b614d816c901b00cc81548059cf23e1a401c03120b51ffe01b90008ffb14fc80a47f78a7e40723f7c4ed21690cde18c83368fd70bbc84647e5a15a42823f1c4f320d51f7617490688fa30c3483d47c3861a41223dbc58720b11eae276903a8a0300f4804439b86220e6a1a4c4eb0a010d0e187834285db0c3c1a4427585da09d20fcc2ef03f107de17781f6872f0c441cb427185da09c217fc2e905fd0bf617482fc85f70ba417d4325861a0c923aac03f1f890c86186832086530c3419444038626100a1a2c30f06890d1e187834686970c3c1a543ff86260ffa203c313080d10061898400891f13b424743c589e20f12371c7550dc51d4e3aa87528e8b1d543a246f38eaa1bca0b9c7c302e503b63e180ec8e0f1f0c383477f8f861dfa3a3c7c30f551bc63e186f0801b1d1c006471b8e8e1c6a376c7470dd91b863a386e08e6b1d1c39a46cf8f6e1b3a3dac7b70f691e2e3db878a8dd71edc37547978f6e1e5a369c7e50da51f3e3f287e28efb1f943be455b8fee156a36bc7f70dad1e763fb879c8f9b201440147a7900a1e9a39fc8050e7d1c3e407870e8db3203c36c47a5901e1e923cdc80f0f351cf6407873c8e6f203c39b47cb8fba1faa3d9c7dd0f651e8e3ee87a28e771f7439d47b18fde1ec23c3c7ef0f0d1dce3f787728dd31fbc37447a18ffe1e823c2c7ff0f091c2e3fe870a8d8b1ff4362478f8ffa1e3a342c8170d091f2640886848f8f205434247b990261a12387c80d0d09156e3e7855a8e1b1f442ad45218f921482385c7c70a411c263e685208def1f2c29041738e1a05ca37ac70b02e51b8e38781728db31c240b940ed8dee03b236bc6f501d90256371809480af1b5c02b46d38db2015a006c6d300191b3e367800c8d971b2c00646c58d8a0032381c19909d614043dd88050e0604bc0a888030c7e19843dc880f0e7a091415f50c1808e3fba15fc2eb057d0b0617582c0891b13b4246444589de1112223c4ef088d0f1e27883c6872b0c441ca439986220e621c9c31107251016189840489ff13ac27f4ecb833e3b2a19ac3150669045627a81148a2313cc28850978356425a84fc31b213d411e2b69046a0cf06748334fc38d723f0a83ec58720f941362f5904ca0170c3480550138a86404a81ac2eb206940b6187902c9ff715347fd420185ee08021ecc4f907b10cce18a8332894313d4250432f862a0cba1dac31907690ebe18c83ae875b0c641d643d389f20f4a1e8c4f907a10f5e27c83d6850f0bd4143428b85ea0a2a146c2f50519103618d840c85930bcc16441d78356) (ReplayFast.packedGroup 6 0x10744da51e1885226d28efd03d1af5477604780a2a3b7090c72e519d811e160c1cb514584ee075a83ac239048e08cc13b8d9e9fbb100c21f848498a341d480947978f2e14025e9c36906492f2e3139144952f023c2c18fdd072d2a5601c80331a9d086e5ea821b047208ec5828bd684372f2c5fb825f0a9201040f38bd318a22fac2ef821b08562fc4582917717ae2f8413281db0ab201540da871f839a0e6e38f871284370bcc17a8a95152e086c1cd4c51883e03ac1cd4bcb84be0bcc178816123b52e0e248909e95831c643af8ab780822ad62a48328951b152402081b6839307245ed4a8b8442282639987108393042c5ea8bcb17a6038c1208b830a92010418681c9073628245eb825b233a3002504c1e705e60b9c17a82f705e209940ed8ab5151a2adc0da82bb03e6079416e82df0e321b3c5048ac100a6065c86e86d90e910e6e0f382f305ea0bdc54a8a9718a22a2a0e4c0e3048215240208427087210cc21e8beb17ee2fc460085df03922f5c10ec25b20e107260f3826503b606d4388871d0e663fc4110821d0a3a146c0e481cd03ca012c027805517262f841c1844906ba10341e0848b09220e6c5f2519d8a9201048ce850098a307942a48041061a06ec0df8c50a3b303ac8ec51db8cde0b928ecc5d908090aae13282aaa3af08e4623c5490082311a8eac5850b2d1cd63a987fa8447088c39a8708a3a71acc17f46d58daa1d828e8c71d0395042e08585490a86333a8e7c52f0a4e15e28e6c365010d0946194876f0b25042e8e38bcb04a22f6c0f3804103b6091c0da87190dfa464c5f580e5084e042a128cbdb238e2f2c020919317d62f5c1288c012397092c8e5850084a30bcc17a85e104a208c28e5c42901ca41d28e4c04f00e5471e17982f504a644ca8e2c1b3233b467438c51c385ee0bc410847f78b0a1fda610cc21230547060d891bfa042164a396c08d0e221c6438a8feb0dd61c9c0f680a32036164c2cb85a10d521cb43f551bd8fb21bac6844fe79fce0e5a8ddc00f1fc546e617b82f1207e08428dbc5df211d46d60468c688def1dac37b51b38da20c928d8c5bd0b2546be07586c4a35b12442064edb887a3b6a8d3c041234d46ae14882b3193946a6007801b022d469e0da91a18e321d7c192516f80a201da8b5c231045e14bc00d81d8a2cf046417186129a1302340514c5fa2ce0c9262ec2af0ff9313e62789b683cf0e240f34c598b0e0e5a628c6c50e2206d2627c9bf08da26ea610cd09029e3082626c7650ed130f62a382430369301e81281b297a3222c14c888e8f2f1e5c38c4b998d9e1c62473c4410786239a1c4c2f505ee1f7a0f3cc5d17a230f45cc8c590712301c0f3823920261c5439387f7189d311e194916b0ec12e661c48c0703ce08e46288c4d1732311a627c25f18bd31361c48c0722c231440f38239189a311c1db8c5d189e2f442a18c3d0072404c047916d8e221c6438a8ff10dd61c9c1cb80a307ca164a626cc510712301c0f382391733152402081b70e321d7c192836506ce0dd4626911b173145862a690c098ab023c620c7190dd6029a61fc4d9036d0e268d0838918be10f4623843b18b245bc38c86eb22d90e268d08c3f007a079c11c8c4118b210e42178c4718aa153c1c491610e321bf4084814f17a131060f3854b04b631028bec44918a7017c1b04c41988246848be8c470cde314a8d2c0930b0e0e628bed1a522de1c6437586df007a0e248be8bd0a34b079c01e916f0e321bac36f91a118aa10cc623854f17a2096c62091a522fb2e640f0917d065e0edc6278c51011e406a8d2c38b0669468e04780a6a34330fc01e81e7047241d48b7c03d03ce08e48b781b6a2c32e640f3823905ea0bc48b081e1056a31028cfc3870af546763af8328a3370e1c1974c538a96109c62991998bbe182a8b6c435233231541db8bd1070e3144627916d011e406c5cc4c3f81ca038c6299193187d466621a843d18aa311c8cbc387232b1534197519385e60bd48c8c0ff0bd608da8c7c38b008a0cca7fdc0471ff530f62c28c3ca31b1c9c2c8518b835e462638c86eb0145461e80987150e4e150c2c951858dfa042a8c1c08d014d46062c29086a2ff1ba438a517d86ca01e40688c50a2f7153c19a5179807a042c37d81b4a2ef1124848517588920e048b9c56106c145c62ec80eb08052bb60218a9381ea045a544c54f07130e2419a41e785e60bd40f38c3f046240bc89985e118a6301c83b8c5e8c0b1814157c7cb0e2d079e17a82f115da0bd415782f715120bcc549916f17a2317461e80392026079c0f287190e2a1bac39382f305e2165c053865702920b928b7c54318b923561c5916c855f0bd417882af11a91fb630287ed22d71c6c0db51078192441a46ac8d505e245ac620516d8a9a0cd28b5c92d052e2562582c2f505e20aba46ac8d5187e0bd41788aed84760abc62048d585e60bd411891330bc2301c1258c5e91a70bac31f870e919723544658aeb07ca234a465c3ed07c2232a46ac8d515da0f8c582516980820c848b3d0ed036545968b283e907b6239a8b2c8ff07be2cf22f2c5e90bc9458e735824b1eb9458601e81aea2bf16841f585c6a2bb0694288515b82fe12a287fc0b321fd456604b83ba878b067405783c50a05455e01981e10a8e09248aac077204a06d28a9c1450ca612928a8c0b5016e))) (q (q (ReplayFast.packedGroup 6 0x40b292cc27b03ad42be0cf90ae81530664054525781e608ca857c6b921fa3f0a054c477215e140a052c61b0c6d000605480010149494e01a9252a4ab0e1402f9074a4a701d4928d04b0f851f863fa87e0a49f017c1af46d58daa0c92926c10d0012029a91ec0e31fed48be1f5922ea383150c8e04c51807231423eac5410fa9410e30f923c8437066c821410b8216086a8e4c1df23912f4e01d8bd2a483097c04443c587c60f127e6c431248116ae2d58fcca49700e40d9425d84ba2c12924c03b0651439e0ce90e6a0d712d483552458a92491254ac041152941ee0d1907a9213134448450dd832e4372867c4cf219d41fe186907ea48f02ec40b524580820c92534ca6907c629b2921c08d0f2949062a28377064d48fe24883b2a47b14e429b8fd100560d5422f523b874202fc1e9518f80be0e0c71351318c4e44c25a4c55d0abe1a8a155c1db04760aaa574c54d231d09ce30d827291d3133487a48e191d22bfc46883e315d1232e47088ca965b04ec252490783461432474c8e907d20f7c5a148e992020f6c47448eb8c9623aa476c8ed06ea0dbc7b948ed9b660d9c6d448eb8276102426884a491c3238447583df07d62d22475c8e111d60f7448348e187d20f9c1ed88ec91b7236c47083df1621236e1f483db11b5238e59683e907ce238a596c8e107d62cb2568cad107be2b2a821c2fb20861faa91cc1a1016e0642396c5850e5948de6c08d5320be37128edd1db0482092c79551dba3b63a5272dce5b048609047444e5b9cb6092c791421b84362f6a91ac5e5046920f627c80bb032120ee41d883d0a7548ce0cb819b11091e4e3d8879296df13ac2778b6ea463245c4ca810712b13f367e689eea45f167c3a7522d8b6214ea895c4c9073a44ac287817502f2129c3498722a4571a2c3498670a453068482a521f883a10d4219921f19b118760ce83e30c3943e60cb90f8a44f0a644f75225895e27025a9c41716a5488e2209170a443038c12086fea43f35646624a7994de29dc1f08a78a0bb096c7f248f9966e2d841f188f88f6f140482e87b6a43b10bc2118d1ca43700c48b7521980420ed290bc941127a119449d521586ca3f8a157c2af0369329613b82b2988713dc27c8ca50182310a909c24f1fd9301e60380768db71c7436d5211966612e45a35155809e4552907c4b7097a2d62906c30d086e1fdc3b7907ea4170324684480d809e2032904c7610dda3422903c303042148161e191e4a407447405340d5832a0352900c0432136045a8ffc16123fb096404451c5829247128fdd0f72035472e0b084f309ea472a765c19f0d720bfc81b8ecaa3f313cc27b8480a3ef0ff419f86c4a12b13dc27c9094a3eb0b4408851f39aae33128f8c4f709f2315c0608ce6a3df03cc11a51ed98b6030467551eb8bc203cc12b8234a3d3460c88e87d0a3cf18bc3fa87b8a34346840db51e580aa15641a351e38ee64672857d0af0c6d47861f08b5a96bf14cc20a4a2f89e613d45178b5f09622d928efc5e10469472e33784e0a38b195c27051b187c226f28b2c4f309ea45928b6c4f709ea2f0a8a3c04123891016202914713ce12f44f551478962451a8b2c9d313aa12c448f51458bc2184a86ac17d030a058a850c28b046142561c1835ca0d306647fa83488f4311e43d0875895cf13cc27c84f722ca233c57e83e315cd413635b859f03360f94802c74f05fd3fd683485c69fbf1adc17e474fa1421d3a6e5d0f30cc101e660380789b0b10645f78d5789ee13d46ab4d598bbe42526abc0f5081d2f0e18d904c9453092c0da42b386060aca1aec05f06b924ae2578a2884a315041284405924624ac492434182ea4352090c055039502c62b1914480af1c2c0468feb210e07b4189878f0d8a101420181210162070c1a090350e7e015a369c7c90e7e0afa2bec24304963562290c54d008a00b41fb91e1065a14846ab86d31b960edc6e38dd71b7a150c2c1808f0dea404c08380a70dda15f43ed91b08deb023c2c1916c8da701146ab852101ca478401680130da6173c2ec8d8d0dea36f41db8dd71baa053c8028ff50dca08e47f5823505722f0a37ac08f1aae011401686d30a2e17646c685cf0a3a47841968013001e371c6eb8d850dea08e411a82b91fbe0f041e18db720eb15841af4bc3a3023612369c0451aae1b4c6c246f5a2da404a369c0451aae472c6de8bc3178e148407291e1065a00b4009800f0626375c369824120ea3632369c5430b0e023c072831320263fd482f8711029a052c3c786c50e16477c201812101620d0436986f4a0eb091c6cf8dc71bae41d42a18587011e477c37287d30146164c1f589a4a3bf161c7f586c50e16070c3db51cb808a355c29091e1005a003c18983b71bae37542a190050dca1bac7f58719036636142c2808d03da1c2c0f881bd0aa2477a802c14f230636127fad00520251be63c786f89aaf148401691ca8a434784196854d008a011c00783131ada151c2e98d57076e358c6b58d610b0614847fa919d07820f0c1af8d5e9feb3fc43e98ff48a43160c2a885610a42357c3b983c32339355e02380451ada174c8f0832d0a9a0c4c6b48d6b1aae19742a390170aa215e28f0c045008e47848f18d6c9aaf16146ab51e3808e01142a6832f070e359c20d89b4a0eb35ec13b90750a5e075a8f0c54d065e01141c391e11ba6) (ReplayFast.packedGroup 6 0xc028bfd17f230543fe8108f668e631abc2e346fb8b4e43fc39881f8821300f40da86fb02114d5e0cd92eea6ab066c966535380e222fa031c36100c61c8a9a8c59f07ba171a9a7c56f0ae21912933c12d2262401c8fb9266a69b0adc80850fd8d66067c7e1847721f91cc63bf8730a69715841c28576973307740278b99035d41a635a90688acb0c5c2b25349887a13628e4c03123912f4e2a08bd295b71ac456d528b8c8e4a2a246c62109190f1e2d383c69f9b00d47e652858a86492a269c64709a5498e3139284a3ef15b493149098c9e2422221c4ed0885461618791f6a2cf03948c250b384be459a379c3eb0de511be23790b2a68f0a8c4ec534583b63b322b2c5650a754d0e49b89bf054626429a0c76f064130fe2128c3ea4134824192533f8862136299ec013003602122d5c5ab2582276299dc84326732104236883aa66f078c99ac7250e994cce1f089c2a6630d348984e9b900a39e421984191d354cbe02e9316a65b13043d8875aa657026424e8146a34f15248d353298852385a61fc041187d4c9e1b983791b1d4c9615189eea647069482a532188e627322b3c56703a54c7e98f92d29ddb160c2c28eec9af34c840f081db1af14c866ce81dd1d893b5e76b81dd1b893b766e881dd1db9420e830908324854c7e84b85c2817302e406d49f7833e06644fb4c59812631627ddc41d085e3eea74cc435085a106c74c531d886a357298dc1e103ba3b1a26cca8d0a92010426c53199cca39d42128e6c8dff039421386fea1db2a348769244a62f159c81e53158ace07f481e531388aa12a2757ceaf087a109c7b24eaf9e8610a479d4dcfa47a3aba6b2cdcf1aba35942128d6c9b9f4c4c21e84271b9d4c4e6d784291b4d4c462ea8606a61f1f2c986c5d30c0d0e5e8078396a04f0774813530b9b3207747604a8190d20f9c4354a7f9b82077476a446f950211bc23b8a7ea16729948598a5ea60f4c2c0f09306a6173af40ee8d94a6130ad41269294a60f076c6ba5305853225ca813c04f0a8600cc81381b48d3f06b434f4ded80a2013c6f652e58bd64b928c5c08d23154bce01e8d5ca4d3152493851038b0a023488180a2934f1504828446788ce269a863d2f324d11d3e35b874f218d12c62588b18a5f34be44cf5269a4d2266a977c6b325de0bfa981c0f9081d4c0630c92cca5ff150c4065227a44e25ea238c4711356275423a89eea5fb152462f52f9a5f2266a97dc29912e14be62398994a5ef16ac4ca5037833e1ae428190372185170e35b85c2a5834b044ea52f582ee061c06d52f3a4d2065c492427384e6059c15f52f189aa0efa563c3e3158d4bbe39a8634a5db20445e552eb80aa0732974c04301e2044a973d0a50a752b6e3598ada8d3f1a7c01552e581fe104a971cd9f06d63d0a970c889111e0a7c44f52df84924b767c18f9706d6371a96dc8db11914a4e1669292a4fb49f47ff4bd197a2227a054c6b107b602a296cc1750a1d2b46817846091e30f6c47848c795a2231a96bc5850fa94b560bb828aa53b1a4c34c929ca51300e46f14adb8d4e2b6a34fc6a10d3e03dc94452d38d6e0bfa968c0f5022527864f989ed08da2782967c0bb07a54b363599260a59748e408852c9805e00c46f15029806640a2934c19f0332245a4d3c9a5134e11a44d74467a4d2276423389e2a58f23b46e08f7d06d63e4a962c54b254945062b2835a969f45045a74673a53e19ca534ca6911654b0e0078011018d22e60078118916b22e41ed88b495032a0c2358a80a58311b44e852bf8a72104a95ec925020e259a95dc02102251f863f086348efb102426784a486770f6c19d85030efa0f1a95cc19d07c6140a95bc1970fba1cd495145bb8a5e14cc2dd52b591a61d22959c289050e04a481e52b18e860afa957c6a7033212f23ddc1ab035a0a1a25ec4bd0bee1eec27f52ad91a618fc955c8010cc11e9e277906b0c7a1e9c3e452a98aba15d2953c4bf22531f8c0979128a54b15742b9522d8b6a48b2951c6a70bea18ca950c4d721194a7e18d831708b14a360d6831b0bd614ea246c2290511029614c80a4826b190409a848c8ce73f4422f46398bbe184231ac6390ce618d289fc5f5227d2cbe2fa8660961717ec2fb8a7c8f771ef43dd87f50f9a18cc33c908895f3117c946845895432c2c57c85fb15412a9659785fb15494a76254817f08c14a6e2fa85f712c14a662fe896aa1b717dc2fa8a4489a7134c86d529788fa144294ac12d051929a627d8a68a52708dc130476b8ed60482948c17509494a3e25e8ecaa51b049c20947f38f9a1fca945c4cb094d3e567ca8dc480f300cc03c528981f60642943c0e317314a16096828aa50701040da51d1a3a21c42940c01b010149fe23a85f50c71317e0208c5ea31b463438a4f959f020dac7ca41218ab2048293ec17708bd49ee0bb8ffea4f33ce46ca836b1e890b0e07d82c2a4ef065c3ee52758f4e1d2a938c03924e23422939c039000249c68bf81b28afb15f46b682411b1949be01e81b2a4db092c21e8c468e071aac381526b80ca075a934c46f08ea2742933c811051949962678670a4bf497c4f94145828a0b22931c069207949660329258a4a7013c929526185fe1cd431b525f93da11cc4eb42c3858608d292ec6930d161354338525b80220064042472980ba016c14641cb8e52072a3b5c7210ed6)) (q (ReplayFast.packedGroup 6 0x21bc27884ef084a49143ab8763068a2bb4671479790de1e5c606875720ca00b403f4c0d8f1e303421283fe981b1e5c85480fe980710c421b8d2d1a362e0c67c4bc789da13ac55a40ff90de1e5c29392450ec21c6c5e380ff17212f1e2808c26972349143b0871b0a022f3207fd0130a0208e41218c0f023603fc11a8c2d057210c483c8c0c90df1e5c92287570ec21c6c3b1886f2152140461b486f89e213bc025805f068a33ba3c9c4250f251e5e064853d09e213ac020937906491e4e193903b07ff13b427785d307fd0b0e27884eb07e24d94190406780ce33441b2853d0f2e32e41b6836f198e2e8c16187190e2a1bac3938bdd00721e841f58f6718d50b0e6688b870a4e13a45ee85012026306411c82430086389c644933d0236016c16192ca898313b427785d3084213043c983fe898313b4275865d084213023cbc06710de330c5c88c1908521e5c2004b9180ce21bc6618cd106ca446c5d18bdd0066174c27684ef01a22e4438887190f1e1bac203800901452e4680992850492090c0ee8c9f1912411c624486f80ce0d942948cc706f22e8c02f886f1c4e3062437c50100ce00f4125836519a214a4663843506f22e8c38c86eb17ba314400480a30192021a3d0cd0918d514a629385231721019e1b2852b0a52149c29e852309d20dd41b983670f4221bc5db8ce51716495402f80410f3e346c0338bc70652402c21b8c2d213e34b402180f5092a00ac05f819102ba4b425e3c52300ce017c5c5852b0a5213b427484eb0eae1d847f8871b0d9233e41e58501185a010c07a802b01320e841d5819116520694040486f8a4e148c4378ba700821e7c5d98b9188920d8457dc01b211d1e7e27684ef0f3d21be27684ef10de01045768ce30f3f10942e9879f0fa12bb602085270a7a2f8c5768a8d188e1bd421b843d19ba33a45c18c1c95db08e41258aed18392ad632e84c090df148c629844910de2ad421e918f184d2ad6020852318a6112402f87d10ec21c6c2808e27184d21be29e84ed09de10942e983ff0eca1d7402083288f4314f429184ed09de33bc5e08d3318a601042248d23084a174c194879fa0760ffa3c8c4ef09d6107423c84010f1e1e7a364c4f109da160c1c941338f222f1c36484f109d604cc3b3878726f904ce3c88bc70266335c36484f109de48540998cd70a9a1b2427790b10af231842b0902d19e11e4609988d519ad04ce3648133187213bc27587910f4234e23c8c6c9248a1e4436484f109de1d5c3b18381071a4e023c8c133187200fc36484f109d621bc69c87910a7a0c943ac878507de16f42bd486f8d9204cc61c84ef09d61e8621987a10ea91e460998c390d9200fc27684eb0f2234fc21c83230eba1ecc261814f18051e460998c390d921e446938b9109e213b427784eb10de1d5c3ac87630f0a0fbc2de8ab519fe33c42248afd09922bea67fc4f109de0d0c2a88576956b13b427484eb15c22b8c2498505150d0e56047839490df04cc61c86c9007e41946a24791807e109c191903b08011b260998c3906ca1b2466b803f06ea0dcc1b38bc71a7233c42b08c530892349c21384010eca1d7455a46c986ca04cc61c84f111aa2f1c1b78379006233c469c854d0ac23f8c0078361180611240688d270d92100421191951a7e0edc6a2900319fd1b262a684f109d61e443c28ff307e9100627684ef01ca1002099cd450266335c2a6886f19fe011c27884ed09de160c1c987710d92410c46a93831fc548561be937ea08704cc66b854d008e4852437c13319ae21bc1db916090df04cc66b804710de2d4e2a68fee90df34fc0998cd7008e0c5427884ef09d62d4c1d283a3073a410c4378b35167a3f449c38d39082e349c2048b0b062a0cac97350438266335c0238ffb0a16241c286868725a24a425a9cd3f0266335c02384ed09de410c9c38d390a16241c286868925a205dc693845d16a54e1e0998ffb19ad410e69f813319ae13c427684ef09d62da45a18b5907423fec0238d39082e349c07a909f0a4e410c7f153858d7e142a9c1c37d27032f1c9bfccf126f701441a2537789e213ac9bd4133a6ee2f1c09984f109d649143ac878526fb0fc40688c02a6ef4ddc02184f109d649143ab87590ec61e141f880c900fe13c4277804b00be0d14678537ba48a4de69b283f0a6ef0dcc1b38d39231e33c29bac1dd25f904ce1ba837919ae3fec69c40919fd602440f781330d8917662ec8220a5b700bc03a46fb86fa0edc96743498d6a0d22059c0b30df52b7696d8ae307c62b729b8c06926e14dce35f85ad0a1e05e41eb4e598496090c72c53718ada0d7a9b7c62308bd4db629685250af14dae2f2823095432a8494c8a9d0bee2bda3f6c5470fd94a662fa92988bc7179c2f186a2a6d3187c35185e708c12a8e58f8aa30bee2c729b3c56303ad4d963c3875aa1af17742ed86a28cbf18f4259865ea0b7066c1ef90d6995b02cc82d4cab995a32ac0c853639ebe3dac2128f3ca6c30d3440a935f830e0f5a801d1dd20064672281c6b50a054d761a6913ca5c71abc1f685030f7a1efc3fa87cf0c5e19fc2e34503833a0fb42814f159e2a090c7b5406788aa019c1b051418b4202b43794b0b8a9a3f8a2b4c35b228215a43514a87969215ca3f0cb0b0fc129ee9718f4c8fc325ac53d85fd150d1cc63f08730a6b7135c48353598336) (ReplayFast.packedGroup 6 0xd141d683b30022025c1f88333170e1cbc1eb84510a0e2ca2397c4e90d161a4c2d68a8687e313b4275886e868b1e4c27884ef09d60edc5ee890106ca0e041c68cb91746034402883f10e5e0d12480c57b0f260edc20387b100ce04cc2768b0309aa2c042bc856119720dbc5d1925b010e491c1da483d8f26101c3d88067030202641d983b5076e20f448085ad07ae0d5c2bc4901a54a15cc2b083d6907b2f7427684eb08fa0e345d1834112011e4e20387b100ce20f43c9818101320ed458a847d15da13b40998407162a11f43d8883d0f2602641d984d516020dd426b8449151a10f42128c2725d22eca58ac407160713b427589e695631a641e48460907b101c09984ed09d6141c5ac8b730bea17ec5ba82df15611e4e20387b1026613c427684e909d61e4c226883d076a2d0c1d68b330022025c26b843d25a22e140c8483d8f26112441e818d0d420f5a41ec4070f2611343d8813309da13a42758191107a025c1e680c3247e279c22484ed09d211f428284d50bc6104c009808116020d9c1ba8ba696032bcc58185f516011e4e20387b1026613b43c983ad162a109458c4b1589da13a42758b8908a2338c594836708fa2b823c9c793080e1ec418c8067026613c427684e909d62a342128b8917da2c5443e8b4315fe0e8422884611fa2010c97a8bb3120303444804b15863211f426b8b13172e0ed457f845108c2061c576c3d715bf16b4952445188a20f2c0c84a8d89da274a3c9c1330a8a1e4c21283ff0eca1d74805832900762f323c9c4070266019c27684eb184e10f45ac847d15e60d9c8248ce2880f1ec40998491092e101c5d58a8d07562bb423e8505099a0c64033813309d22b7c5cb8aff0bda00b40218793150e16b435147938a8a2e245c083750f2517b65cb8aff1fa2044c23080f30ac217b256fc31900ce04cc2748b15087a402c56f88630eae0d9c57f878f07fe2e2467183c90d452c562748c27170a109454388630b5a2bfc3514aed951a0eac09980670f62101c5d5849709222bb421e8425184e0c64275886915fe2e24274907317da0c64275886915fe2eec5c8834d071a2c525c8c4eb10d22e44571804306ea2eca5ddc4eb11c6418c571838d17652bb60998bab15d92a360998a8d175713c42758baa8bdb17b429d4407826613c4275840717571324267839d166a2d342fa8b4a952f2d2429d4407892e12443d8831900ce04cc2748a9723362e1c66184291832101c23e8505099a2a1c58983b10b5a1a8c57f8b97802a009c0894b1380224aea203c133151a2c4c033849123361ec418c840709112a06540886097230c6457f8fd108c22d162b08572880f0d341b28067026613c427684ef198632e41c685d3174601441a287690eca101c0758c89035a2bfc230818725520f5a58ad2f508c12c4e3d88067026612245468491063213ac1a68817030e118430f8623108214ea54bca9715d92bfe2af861f0a752bb62758b1a952f125c03384e908fa14141978b87169215e23d8c1330f620e8c1d48a8d89e213ac58884cb161a290658a85f5162521be23e8b288ff32d142fa8b468f6313c427684eb0f622d0c1cf8b288f6311f49b647a1840a47da3cbc65d0b291e2e02392d08f131ecc2614787986210d46964771885a10ec616472f8f0e1d9a386c38322f91b2635e827480cf153403345ff8d7a142a2f9c35b249e2edc2248bb28b1f1e143b8455b8036044a1cac04506fe43ea0f5c0471fad025627684eb09a2135c57f4067812a33440f5813317ba019c29184f109de13ac1ca8c190a02092c38887190ec61e2c1f883ef019203442de8ba318d6417c0f890e10422312416b8303205a327c65c81db070a29021cac067072a03240688ba30a53058484e4395807213c427583f10f1a1bb43d04343802201fa190ca970bfa404a0f5c095026613b42758ccb19a219745ee81eb0fb21f6c3da871b098a404c28081490472022460c41eb99a2019c32e84c1198614f427884ef09d6165c28c832107e21e0c3c487630f660d0c5e38cb9085a07ac663432189e213bc06480d11746021c1c68385198e32e42168343178e1ec43b342c38b0a43220f5c3810a5105be2778b1682d711f482b40ff82722ca2076c4f109da0e5204ac13300ce149c07f87970eae1d841618ff10e3602545e086c900821e7c5d58bb30922427c2808b96812b1d643c284f109d60c841f883ef01a214f404a806d18bd02563b0871b0a021d5c01a875d0f461f2c3b086e10ab6455c03b81dd0e3602541218a8c812b1cbc0b8868303f21d04277876309e20d1438d8ff10d9214f43c98feb061a19f40b5816f057e163c076800d012a16140f5458f8d061a043fc870d0b1d156e3fa84ef0ec613c41a280350e361b84341868122ae01dc0ee855b0b1f3fc4364853d0f260c342938a8d172217cc385858f0bfe300c5f6917717c517fe340867709de13ac2ff45f38a3a17cc3ea421f8baa090c10f47978a7a1f0c5e0804120c90b0e3ae87b305862f045dd8437178d0b0e3ab87630a4e14f427884ef006a1e4c1618431086e10f46968d1f186245dc9bd8ce885871d743d9853d06422f1c16180d117f10c869bb80d117fd03fe099806710de149c29e84f109de1e5c025805f15da0c843ab875d0ec63fc43c787b3068a1b241ff8bc719c633746748b8301fd2bb63cb805f0096)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc1af800f08aa2d2c27584f115d62cd47f184751a361094663445586be003c927809700ce0fdc7f188670be60dd4663440787aa025c03384eb0bda0c6c203840908aa218491687f906ae192c29d83a90b191fe691683d107ae0ea40c3936f0a7511562f683d5080e102418d809700ce1154377832f1fc60e7400a922d07a11bbe3778cc706ce3392377c36d06e632e222ac455080f0f5404b84ef09d62bf4203839d0dde1fe42b08c5310f51fe627784eb15fa0f54203839d0ff21bbe27784eb0ddd1fe6033856123760d822f6c3d509de13ac2f687f9073a2c8a43dc867198e0dd45db486786f20dcc5d147f987aa019c3fc84a903022cf23fcc3d509de13ac2f6887910f6019c349864b0ac20f421e4c6930792456c22e472f89d626ea2f6c09708a211561ab80670af10f2e0c083cb0951114622d8459030e1a641eb43d596060fc422883d5012e019c099886708aa0c5c3fc834d06ae2d6c2b985110d7e16b40bb81a30a161c8c22e84e5073e0e841db869115fe1cbc00a85ec90cf219c04b83d508ba05dc7ff86bf08b21144033813315ea0d345b64867812e13c427686890d323ffc0bc88670e462cca433c09707aa1a247ff817708b60c5c285901d0c46187c228806710ce04ca439d10905fd219e2768af509ca21cc43f4451812e0f5403381330d7a142c7ff84d502ee114422a845d0c462ce41a6857887ab0fc404b8b0307aa04cc27884ed08aa0d344e3445589e213b422a817702f2117c34c83d7138d11567ff86890d161af422f935f15e90f565818b5b012e04cc2768a8d07aa240c80e845509ca142a22ac4ed151a04cc04b8b0316b60f5422a89031ffe05ec033886709e213b45874867863613b427485ad0bc60f5c206845306ae219c58a48df89da26a222acae111be0fac59543d589d209d40d2868b0d1e1af428680f915ea1394207841307aa0f5c29984551f960642546cb0316b6025c03384e9151a09d48ae81a50d1e03e4209852f0ae52a365818097026613b45a8850b12071afc35e8b0112062a341f58b26951b2a345794b519606025c5bb8fff02f613545ad8067026613b42748b0115ea240c1f58b810b5a2d425c0c31b0bc60f5c391840d08260d5c1cf80270a752dde58184d516b6019c09984e90d161a3c28486bf15ea03e41eb840f16db0d5c2b94b5b812e04cc27681791ffe1afc35e8b0115ea02ec48183eb16a32d6c593cb770bea2de257ac4f109da1fe4599490391ea240c2fa890490ff0e7c29d472f8e5e330c21e8c268e5f109443f4097812e1cbc581487787a20f4c34c8481830e118204bc09715ea120443b838107a20f4c3498881830212a243bcaf5012e22041e8809715ea2204251831b0e5e019c2758877099e20842048869245922061c08480904313bc2758821094521de57a88770e5e019c09984eb11022c66275888389de277a440c31b081248b444085f5110521fe2148c189043133c59144818e5e120404b882100ce1cbc57a84eb152e0c5c43f884115dd21fe39784eb1356019c3978af5012e208454b8693163212a42d683eb10fe05d49a59054963316b427589ec90ff13ac44d482180ce025c3978af509d60c6c240844908120f4496785ad245a218441083eb10fd1bbe1e892cf0b5a23fc1f58b6c89470f441e986932245128625084a30d261bba58bc6f520252bd63978a8789d613c44e449eb89da13ac5ac48778e5e13b42758b590e5e13c42758b3500ce025c39789eb09d621dc1e8831710ea2bba43bc5ad0d26019c04b872f13d62a1c275887515ea21dc5b0922d07d6102458d88f7095205d482a833507752a1e27884ed09d62cd443a8b5910ee0d34577929d081248b24f5c72f120313bc2758b54907b2d048958b268e5f20f427684ef13ba20f404b813309de2404397912b10dd1cbe27884ef0e5d240635e8b1890df2c9459385f5162d20f623e857b02662a1c033809708fa20f44808b5113d62e043fc84f10d7e143c0ba912f094e193c43789cc97031c8c1e8817906ae143c5b9c6bf0ae527ae033809708fa2a1c41e8901099227ac27689e896a3019c23e8b5093d704cc27685f513d51fe627884ed0ff12d462e592a492031354886817912022ce459ecadf0e452ce62788b2189da271a58cc4cb25b24a2a58ac6450d452bbe1e8872308920d5c0c0864b09512bb657785f515e12a5e94e83d0951b23d41f58b5a8c97192c327853a950f2a3427889b52256270a512c5ad0e45025e04b883d826626d42fdc9bf0bea17ec4e082df12b9025e41e839d012e21c627784f11389025e41e839d012e04cc2788a87162a240459c8b51253221c425f82dd144921c654384f1107a0e7458a887108fa2ce41d1809700ce04cc2748b8f15da347c54b86bf0af52c56543883d073a13c42758b4a95db10942148ccb1ff630c254bc3190936102454b4a87907a0e7427884eb139220f41ce83a3063213c44e1886f80ce04cc2fa886e92031af480f486f89e213a44e78839221a1af43238aff02f64974351483d812e019c27884ed07e22c0c23e89c70af615e42b093728f6302ec1eb4793808e3f8a1f8c4ed09de277204bc4ed09de025c1f889dd09e213bc27584c9073a2cf2397cb31167e17d45a0445189da13bc590440789de13ac59143f1812e0d1627789b6812f019c27684e909d61ec42038793107a) (ReplayFast.packedGroup 6 0x1a2418b834d07961c8c1d5839d063611747e88b7300ce0d7c33484e7029200b42ef85e10b9e13bc30784710472043c6498d1b198e30b4071842708061be4086431b8a0a04ca18bc48107ad04ce1a684888103019c040840b0cfa04cc29385dd0bbe0c5c43b834d13d60f2c59e43178816020427684eb09422d62099c67d0816020427586fb062e0c6c43a8357245a2bbc1d4839d0a76188c09983b886af13ac20580810df60d5c1ce8b1a86af019c2a784eb07762c6a18dc0670a9619f437d83170816020427484eb10ea0d5a18bc31b06320c5c54b4357a45a101c3fc864b0a760ea4391818d06ae1a8a37dc40b010227aa250c39d094119f620580811201176e325853b0752129a2dac34d08a1128604089b48817020427689d3225626d21e7c299256d025e2ee85df1659020604b84eb0102220a180c80b0ea60c0204bc097225602041a241158ac2314a04bc3f10103025c581808102f2019c7ff847d0a1e04541e7854f06be0edc26a919910ed0f3e08a808102f23ffc23e80970176237c1e7840b06ce021c5d3440b810e2e8a1e7c37506de32e208ac08102f23ffc287818d00ce13a41e7844f21ae1a8c33183c8812f02040c6817900ce13a404b90d7022a143c26583c887ab1cd43184115822a1cba1abc69108a60f2a099c18d030e13a43518133062e0d5c03384eb10d2152c32543cd91c62b8a099c46109360f4208ac09701020604867818d0815025e34c8081030e0f3c23080670bbe0f340c08097219e182c2a783ba812f1a640408187079e019c22f85ad0e5e11f4962408189d6025c08a8081069a0f4c1ce89ba8103020424481158102019c08a83d5012e44ac23185ef0d0219f433b81330e460f4c2d68449094212ac4e089bd21021fcc3174133810204541ea8097225611f483d84630d0213a409983d7089e16d44e0891b13224adc97d82f5081516d617881a7092e1a8a2b2c2552021045604b808108fa132c2878175022a112409983d687ab0f5404b440b80ce13a486b83c887ab44ac4df435f8a9e0cba04bc08109da13ac04b835e8793152c30543b98b6a0d5c1eb435f82660f5c1ab835e826704cc03342c7858e19521afd0ad00cd04ce2d692c4812f11f44f3408180ce13b4275809702661a6404085df08ba05dc7ff89e681031a6494f85b100ce2be41a683590102153c7f180150ac9020603380810a9648b2099c06707ae0d341ab90ac810313b4275801510be21f443d82750101025e099872307ae0e741a68335065e0f5c1ac8357069a1c8c1d4839d0632019c27484eb06be025c29d87710bb6062422e409789d6005404b886910ba4574040887a86bf0c642ef84910a76142c43443358a96019a099c0670a96019c19a85df0d324a7c2d885b5026614ea19ac69907921142099c69309d604cc0bf81771ffe21a41ce931307a504ce2d6869909d62054099809682df12541dc413389d644ac420409790d221ac42e827507d6207a033c13300ce025c1ea833502de0d7c7ff81790df61e1c205872307a60d3456f47878df60cd404b835f1ffe05ec0bc817707aa142c264816f00ce13a44328863080e1dc434c922d081211723b8c64b0d461c8c30f83a90a751bee19a809706be0f5428586ef899211522f9c37d065d115627889b286bf05bc19a83d5012e019c09984f10d121a1c94f84550be61bbc286817502ee129c25290a508be102437d837d06bd1bee436853b07462c32377c3d5066a115427884c9161a0f5419a84c908aa1af409984f1148117ce04b83d5066a115435e813309e217cc37d84c9161a2bb4377925510f51bee2f9809707aa0cd422a86bf0d0e04cc278850d02ea0694253835f15ca2cdc1f588e48be7025c1ea833502de1a2422a8067065e3f8c264800f0a1a05dc83a845e88ab025c0b784550bdb1a2c344936088ab019c04b83d502de1a2494f840716e60cd2203c52f0a620d5c3fc416f866a0f5427884ef02de2cfc8958b2482df0cd41ea809700ce04cc27884ef080e05bc2fa84550a163ffc26581791682102c3914455826605bc2fa833507aa13c427786bd1079102e2f6835e82df13c42778b3107aa0cd4895816e880f0cd41ea8097026613bc345850b0992132c4374335866a2a1c203834d1631101e5438133012e0f54203840b06be0cd427784eb07a20f4c34c8187102a20845b885f516dd102e543833509de13ac20585f3150e025c27784eb08a917ce54383d5012e019c27784eb06361bec543833509de13ac2054407950e0cd41ea809700ce13bc27584070be6102c18a84ef09d61bee5aa840910ea1fe22f9c4ef09d6025c5438335080e0df422ac45116a9102e1a68b54880f0cd4205838b080d102e0998067012e0f5454385ed066a0df41e883d30d32061c05f80c3102a2a1c18a833507aa019c27784eb10f248b4205802b065a2c8a203c13300ce025c1ea8a870bda0cd427784eb08aa128486084070df6106c2f98bb28df72a1c19a809709de13ac5db85f386fa1bec068845111fd17b61ce8fef008e1dc43c3849108ab115421a84291a351156616841b184d101e5f6841b17e504fe09f802a86bf0d7c218842d0836332c2488cc286bf331c21284371a3612446964335812e019c27884eb080e2bac1af86ef066a11541b68379174d1156672836f176d0d7e2b084eb09e2101c575809700ce)) (q (ReplayFast.packedGroup 6 0x241c26b81a31ffe1a2411382a50662457409c80c90292102c0db87190dd60002205c53d0a924144305852f0ae90dfe09687e486630cc47f7837f0a4e2be21cbc03b20c90a961528385072d101e79e8f5f084e39ba1f8c2a313390e5e48384d70772068c7ff890709ae0c6c8ae82a50272415c113934307e20e5c0e686c6872f4d0c34587b107560eb41b280c902923fbc2ba852f081a182c4d38397056e08e42038e191c6630fc71c44078002100e375871920250fc69a181cd1ed10f3601c8b168797276c23489e4877326d44df8469136d0eae29685250ae90e5e7058f691eae3cf47a48f4f011e160c1e1839686af14c429585748687035c0c842a5a2ba15ea137c2dd0c1d089e8ae807d0af5073616e82b6837f44c48fb92628213089c14240538a9a15841be8578800f00e40d787111fd6490c0f985850a861c5439387330e3a1c6c9388f67032a1aa408481cd000e014c1a187088213146c2ab82210f8e039c0b9405785e20bd417381e7170e0eac11c82dd05be31a45ed8ccf236a00e42c2901320be1c4438c81f51fd61ccc0f7810919aa015c1528c9d04b2305c0718ff704de06fc0dd86cf108e2134427814d05f6196c95a42a58b0a404c3888feb03de1c5439387170e761c64375873320be07cc0fa85430072076c1524057821233545ed83ab0472333c80987110a8631a42c28039236a079c17982f5190e464412983571982305c18985d308522e6402b42a58b0a0aec15e85d504ca0884005800501ce422c1dc83cb032e0a921e5c0a10336281a084cc69199e16145ed91b5075608e480987111fd607bc38a87270e2e1cec39981e720be07cc0fa854300720b7c5c382e705ea0bc412a825f04b6321c60b8c9d05760af407181db04ca088428f85d70d8a014c1dc814d02110ee60b987510f8e0ee455c90c50b210ee635686a7054d0eae17a82f123550d5e06e82f305ea464411782531982039460b43438bae3e1a16ac543237e4a12139c19b1135047e87b918281230234362408387862972022cbfb007202445de8083008a33342a482d506ca0c9c3b086ed023e1d6c393827318f50cd600c834284e7032468684f309f234f41df8f67208a0f94588408397f600e40228ccd01222ef416a808301922fec69e907f0ec21bb408fcd0918f5020e66684f309f234341d583bf15b901160488bbd15d20ef40488bbd17f600e41c5804509f24954675830f09e613d41c88c7b1a7a343404685430b0a0cd480983570b7a3d9c3e987d91fd61bac0f780a3014e03240978ae70106238402586410d8a123c1398217023e0ff436b87a886af02445de854d071613e427a85770a5a496c1da4335811a13cc27c87190e2a1bac39380a31ece03242de88ca85ab13cc16a8d411ab2348420c8d2f071a122216ac43d084a0d5c619409197f60b546a08547012231ec1e59270812331ec04683350a8e0ee401c8b8d09ee13a427c81dd18b60304675830f07960f340518d3d1a1a1b942c291030e5a421484180910e16196c32c9013042e16942aa86d2879f447c3e142d585aa0ee627b84f9009e01448f642d597f631ec04683b9199a153c6ac8d2106260f3406e827301d630cc64b804723d6178412b811905aa184a1e6c0390d961ba41e643b9807215241dc87c30ec21bb41e6c0a30797034468643b986ca13dc27c836b068a33aa1d5c4f91a1a0d9c1ba8ceb24aa2ef21cbc39724890d6e1c390b086af355c69042af8a8e0abc986427381ca038c13943358baa174c139cc9722da34820e5c54906ee317a0bac08d02ea145428981cb03d905d60d981750e2214647f581ec82eb47440d94081852a085430d863f0d4e17dc04087f10c61025e0d1851081031cdc39e827280cf12d4892402d89e20d5c04083b90992069c01684f1132602041dc84c900ce05d409c80970c16153c1df417586b600b42788175139a00b4278891d066a118c016806709e2270c307868109e2273c95b83cf051e15944b9417581020d6c1dc80670c8e44340ba877d05be443a1adc02d10e10d162b0835a866b0204033834507560cd409fc1430a9e14340ba9199027d0ee60168454868b0d141d5c4f106af00b45904345805a13c41a283bf13650d160408335805a1bba18dc4cd120d050e35e84cb0a1504fe25286870a1504360a1813e81032a1c016c335021a020434483ab253e17b418d8345005a1a2c275840707720d5c540853b07521c8c05d83cc86af0204016835700cd0ee60408345005a1a2c033839d0e460d5c05d84eb0636043404083ab0bda26ac4f683eb11350eae18d8b1886af1aec305410d86360d14040868b0d0e0d5c1ce83d1021a1124241435789d60c6c4dd434589da13ac4f3831b81021af40168067066a182a087c1a50a1900b6016810f07e104ce33090f323a5043e040810f0d7e019c2ef85270a5e1a2c3448317069a15ca087cb03005b043c04086870d16019c2ef810d073a00b4252817f03020f5c34484ef09d62c8c099845c821f0204343868b00ce177c086839d005a2cb425281750d7e1af4360850d1236019c1a285e1021e404414789bf08c6019c2f7868102ca19dc31987fb0ea626f49698990821f26444e08971137e118c34083cf136900b604080670d0e1a2c2ef810d073a00b2086c3d107961c8a016c3450102019c2ef85390a6e149c297868b0d0e) (ReplayFast.packedGroup 6 0x3b7a139c5e708a9070606181c081d31514074419f833e09ca2f9c54d0be504260928108805b00b46114a97805a32f2546c02d175d2a1e0168d0a950300b45f44a7d805a344a525c02d19ed29160168d00948300b468a4a07805a337a4f5c02d1a0902f600b81f1104e02f2235c03923150cee235833a93971a9c93f49c7886a3eea052c6b3014926ae1df84d1076926a675681dd1b01265605d872292e7083415a4927805a31ca40dc02d19191c3e356935921ba206a0fac1f50e1d240e01d91829203176424148ff835a06ac2ec85390a5614d4298933a8b87170c84b8fde8053066c35b802891c71764242431585460c52413c827040e0d5a470c4c90769237e6f481dd1a9922f60c38200844f008c013801d002a089a441c3e921f908ae11582c88dab0dac2a2803504ca1b5441b4821833e0f842cf8314900b2aac1f688bc863339e44028319104121fe3568dcb05f921ee963883d90f620f41b983691b6121f612187ec90f720f46d0836d1b4920f61b8837906ee3dc23bbc4b5097e12ec5ba463394ee27ec52b928f14f90e4e91982fa862b1adc8024029a45e4b4a012c7770725007e01a883c802f00a400f8025002e0c54113444587f2059e222816720550a6630d82990c650ff670a8e29084a38c219ec33d07fa3f1243cc5a120d121d672582431ca90cee2d3833a90e30a8c94746f98df210c420c8f6490df1adc2e3444385d2110c3a890dc90db065c098815090d718f4356866090d306548944867a1ca1f8a432c45b0d1249ea431c1850d4521862a4928290bf4c3c3eb485d8a92451a0bac03902e9213e0198543237e06ca426c03b2366490a309c66f0c25211e2a085930ede1f0a41ed25100ed20de2ac92ea90433a842138fb88633118c74d4315862a0c641dd481f84fa075a40ac5ad07a1202e31e906b0d4e17d43d292aa8ff73d0c1238e808ff31a8c24d82bc8fe74d941f947e1844a0ada0a0c14101351f1e7be8faf087a3a3a3d4ce95084e3ea23c3c54922d11dfe2ef86128efb3a841218e5e8ee329242398a448e6b11cc49d4731924e041c4b4472f89221382396c3ed0e051bee093845c8df33cec20d8f428ddf3a042168e7c8dd31ba474f84311d491ba6219843d1f811b5e01d83248da741fc01d911e89c7124427146cb807e0c92340c6bd09aa142a33ec4bd1329190620e91668c6b0f8c4e545f78d8e15d22ecc6272529175e24892e488eb11d41f587308aa70d343d843598ca20b2210ac215226a453489642e78b16125c1d942bd8bc6104a12ec24b18a1087e2ef82198922104a0f9c2390fc1070e2348636838316b41ac83d681d74bb4808400797e231dc04680eb00723104698800703ce06240c6817b03060bd4178928503b60ac465540eb9a622fc42a1869701d6001c17882f302920b943478671038634ac32b8189031a05ec0c182f5029e432c6159133038232420e1c58518ed03ae0a48bf1000e0bc417982e50cde34dc698853f0cae31dc0758585219503ae00382f305ea175a003c007192206240c6817b03060bd4178824d0385001e0f3817b030606240c681f304b232ac0ed826504be34dc2a3800700ae011c11c82dd03621c443998ff701d64b4468c41f397e230ac01e823905ee0bc469890130a861c6438a86eb0e4e31dc0468f67220e028a0e1c7e51955001e0038d3081d310dc924400785e60bd40748d37000e32448c991eb0bc234646158231084e475a0e0c23b04ba32aa003cc770b0a150418681e717e200ec04680070292460c37286eb1fd61c648c09243038606da003cc7717e2023401d858501d234dc2a0830d1716079c0c482f3031a0b9c0bd818305e207047f5918124860aec15e81f303ea070c80990cb0e321c5432b86eb0ebe1c9c17280a701460c942c9825b032a1aa43798cab04ca001a0e1c219042e1c2c0e186c483830bcc17887110fa606dc8ea82390cae0b92074cc77008217642128d192326324412185d50a820c340f38b8b05ce16140db87110e321c547f587330e161bac393855303823fdc10f800901d20af40f681bd17e2460c00385968383079c0e0924317e1071639985d501c61c2c36281c51fed177629984128bb30bcc17a8c470472175e1258243185644cc64845918ea21dfc1f2859f015e43c41de457389ee44022b2c1fb2079155605d92f50b9114de4dd851fa36226ca274c62105160a3411482b6897b276449d82db05ae0b2c4ed8961130e4a6c150863f097a275415084e92112201c3fa863508c6415a274c4ab034d12f604089750d4e0b6448f820b112a065427d84bd0e0613a423192c107c6189c0968815138514561a692ce89d327644ea8471255d132e1518fc289431ad428183ed1fe91156249840c879b150c1e6440b9d5e4c621a1c52d0a6608d49594331a1b6292a18dcaa325322a92152d2e51795089e41b8833005504de4df829f12b9021607585d880bf0c6c48384d703463ffc3448227054a0cc43479057027213cc042805f025a0b7415887e50c1e380470584551c21017e94f845d08be017c1a180fd257e04da042c9070272068c20582390c1e0c6c26b8fff0d12089c15283310d1e13cc26584a102b240040648149010a0d94000911d2489132e06b9114894308e424092e508ba401c093848f85a208ba240ce591e3e0904740445588622a8a205c0390636))) (q (q (ReplayFast.packedGroup 6 0x198610980c108ca011430e8c15043a286230ec465008a173e11c8ede8413109483c40c195e6426457188a915ea22a46ac82090b9e076c12384f709f223fc0608c290882307a104c5cf05260a3c0c584f70d3608240dc828b12ed082645485ef0b9e0a74232804509e613dc27a84f90cde277c4ee89c5132e279431e86ab0cc2202440087c12082187465688970412253a579caf5115308e44548af301e644642e7824903c22f222e7c23908ca01142e78edf11512bce11d82491935173e84c85cf1ab213dc27c8af511fe03041238c2f1852307c220893c91ff091c60445cf8472119402285cf115219bc123823b1822152c8a248a9848e092461d45cf851e1a6c0c581b9051608e4232804509e613d46ab8af504762bcc47f8ffb049234a464d8cf319b20c4c07985590a92058411984e11a8e173c640865711512bce57a8af315fb13cc27b85aa95eb11948e5804495e7092469d4aef848a3b6a576c73301092bae132808495cf13dc27c83638ac20d8a572c441145e31348b84add95ba2ee41b58cc895c7091c6174aab95562ee41b78d0695c3010c0884adf85920b9256ec37106d22e9256cc54b21612ae62b1857695570dc41b68bb0946f2d7c1da4a3589ee13e41a24a2f888240b24f3ccc918ae4dd45dc47ed80721fb2495c0d1079d241627a84f714322f0c5458c2891ff13dc27c8381068922ae2a38243262122a62c2901690c32b044304777840e074a346c38f21611196346846522c91a5647f8b348d1b1a3423284f309ee1a5421184170eee22a41c3847e9153490461747778d2a107c211868d08ca490460d46958d1a35642328695198a10e43bb46958d1a356423286950eef490461446958d1a11946ac921d15122ed46818bef031e13cc0be84f5029e034406d88ab095a22a2346c68d0d2a12ac33884650eee2414517477789e613d43bb892b095a12cc51b492b89ea13cc3bb8a35097228ca482c46509e613d4482892b1455241627984f5241d12be1f18ace88cb119425590d488cb0b8c6ab84af120a12cc23284f309ee2ae44f384831a39279e27b84f316e211a45be490588ca13d427989e688cb12bc27a84b9095a241423282e305b22b62482c4f709ea0b8c5b5446585c612bc2568465120a083c55544af89ea274c25782e313b512be25784f313a92ae627984f709ea2dc45ba83f916c9241627c8905095a12bc59d83e311f9241627a84f9120a0f8c908490591ea12e44824aab89ea13e455584b916f20f845a34aab89ea13e48f08b32954b0f9459a4137826e2642549d22513712a2e1258d289433286461d8243182128661258241193512c650c84bb0961286650c84ad1429201e2e985d5198a45b4645444590121d1c403879d088926564ca83e124bd265699089c291ff0f8c1f28b608e6b250439a894490fb47dc898485b939a11b44e2483b9076049c22d48599c22090c6fc48578496395a42ac64724c9214e372918285870b0c9424131896e04c2428d1a51fe23f82412c1f5104921263608674908b134409d8fd29087030c0154131826240ac93a9276908347dc7fc937090771164898861f04651bde37b8346907337447c583751f5920be76a8d7706ea3b32232c465206d176e0238a92806300c403b4017802e176a325c0170c9520b600b8afe821b005c086482b802e43aa414c017269d1a7e00b869e904f005c916481d802e45422d9c0170b6516a600b85a88c8b005c3224819802e3f3a387c0171fa100ae00b802a8a77005c29d42fb84b60aca0fac1f504c60bec295c30305690b062ea887c804f009c00a811683eb210c17d830303ea14ac158823904b2096c41482c1103114ae17d830303ea209c0f8852b042216f4387823904b2096c414881d103306b40d58de71bb220646f84829835a06ac75a8e471dc2206607188190a01208e83090f70b2520760d681ab0a86404c38887150e661c9c7b38ea71b9e38ea40cc5d515151c3e7f282fa8a570bec181828f03ea209c15b82df05ba20bc42086b305fa1d343a48725208232b441c932300d6078a17dc1f50a7206b4013852b0356005455282fb10323ac438781f503562a9417d88191d8a150c6f490130e2a1c9c1ab81ab10463aa240cc29305360a5c4b582d710b50bee0fa882703e200740d5801505f620a411c82d700fe08446bc85bd1032150c0f08d6f1a9643fc80942fb85f608341ab42fb904e207442b81f5035a06ac42a82a303360bec3598eb11bd23b1410d874d058219fc3fa82430c610b062a1803910a2404c16f82dd05ae0b3438c871510b2212442a88530dd61c9c86e87490e7a0b04905882703e20844411c5bd1ecd1c3e12082431c7a42cc7634531873a26520facaab059a2aac0fa82df108907d61ab820d105e210c5558357041e0b743878749035a06ac41585d910461ab439e882705de14e429585350a6220ec41684ef0c3218fc0fa82c0908323fc4178843108a208c438884095573f94555482b904e06ec4154aab904e06ec4158829154b083c1ab48298a5614c42ba820d103220bc14e88289033210c29581ab035a14c42ba882703e24acc30b828502ee1764552882f26aa2062552c5390a5614d429884630a224ce2111c0e30baa088a4d5c9ab07752a8e2ec82b490c7060c431486f8b4221ba46dc8db15b908ae057905a827b04f4115445584be) (ReplayFast.packedGroup 6 0xefc1d184e096eb178c84743a187421c8a398c73113ad2dce55581d09683199c5a04b718c4a0d725b7c691058a0a225b6c06103ad2dae145828d16cb093415b4b2f965e39ca34dc69b115d2d8613e835c84f706a415a827b032120ee817883a96bf193429d4b5b8ae6188c29d4b51887a38e25a6c8a7118a23dc94788fc8ca3194429d48e591ca0f8447b4b4b884e10f471a4b4981f2423a5a3cddd1bca10946f04b418cda0d72397c4e70e5e0eea59fcb3f087210ec7a14b3f9e7e10f47b64b3d886e39c259dc43d08763e2259bc433086a10bc7c746258c4a188429d44a78c9604342534b318b160d72597c2411e312cae3748f8a964f090c6fe4aad9e820dd47ad48c39afa3bbc1ba8eea903f15ac40f47f38a821fcc3e143db918e0f6c46146e18dc200c2402c80515592c960798232964713a415a477f8a9e1dfa590c8951112041c44245b78b6e3422322c6450ce12c5e3258aea962b169c1e24b1196061c62587c2b910212c0e01b86fd0dd64932580cc41035d28a62a3803d14512bfe0a7854324e51e5e810879695fb150c2a38ea4855f092432e82ae95eb1c3c22d4af380724772577cfaf04863c9a119c4f504652bae2c583b490c7127c4314ac78746163252ed33705fd242e45883e314b9193e14b81bb0c9d23c656388c087bf23c45a683df121523c61f488f095cf192c253485f8a7e197442f8796903b023c4f34415903a00ac20a8ae3821a0e9404d4ae186ba19c417982e48efb1df412582411e6129c66f781db1c0d22d645a83df07d229c256ec12502012b6640e80da91030dd4829464f83c64cd47e143d98752193c44083d882fb12fc0be40bd817a080211fc23f15d52aae032806103212a2e1f0889a925700d44954a358a92488250cd26308212746122923c822f008408b46a380861a8a482c2531dbd236e12593488363150c0d84045808a445a465c04526d51fe602287f8857b011415e48b9808a444a439c045260520260229368900f011491a45e3808a178a386c04521ad15a602285688d4701147fe45e5808a48e227cc045169113de022907289eb01142f240f9808a03e2279c045200107fe02281fe89bb01148494465808a40ca077c04501dd0d7602286a2832301140c8417d8d4e2cba08cc19710e642e2058c5610e19011608c854906ba00ec0589099234213e40be9255008a04641b3837319cd0d761ae811908ca2f3c6c2909917e90d7608c80b106ba109c623435d823200fc1ae84f320ca1d8438d84dd016213d48098c0489eb046401f835d09e641943b0871b016235648098bee89e713746a38d591a49137608c854506ba00fc21e83270ec21c6c2804465823202c4623435d823201140be84f709f20d941b3837306ba42646734045808a341c232838d02f9119602291f91a0d011623280450882340c232811906d235646ab916d1a2e323c4048c2488cb05f427c925519c1011627b89d102320c7423280451172106490f8d59239630a208cc4f502310b8626e82e109bd04660be8afd19920e3465f8cd3120a336429f8c6d09e613e440380c9119616f47b381190fa5201e5ef88db19a602c44f3411998da334c2c2890519b214fc5ef817d15fa332484a8cbb0232201c7f5870b248615442ac81f121c2312a4f3d013007246224efc52f0a4e15da4bbc5590e15241627a890515ea306a482c4f5213233246ac8cc502fa13dc27c921f24aa32ec22089d091b7023463644f591aa05f2201d2050786478c3b3418f85ba13820bed09915fa05f40c78cc91a0e2ee401980b108ca011427a84f917ea034446d8cfb076e0ebc69a808b0806028a46dc0b1079a34d20c7c905177202c418e838f067247c40ee91a682fb02c40be871917ea404c69a417d9a0e2ee44828033031e05f436f875f12ee077462b8ad91a76151c06d80b108ca011427984f911b60c9469a8cc9076e2fd41e68cfa92ef28d46738051006601d40688bf4920b0d9451a8aab19cd23fe29385749173487c45c8cd9187610646ab8d289173487c218841b23e6306a454c03303ba4552404c54515dd1a6e1f18a548cc342ac146461da1be184e10390aa830b14bc3084119861a0c3c65d40b1a1322bf405840c183ba06ca058c1850182198411c8465008a325434d8c2f02c203cc08c800f008e2b9c0588ce715ba279a10ec0330c260c8a0c2c661047211940228185043a325461780f302c22b8210ec8a9030a087430e89051876106c40448a9847211940228edf030a30bc10e84f9120a110492a8c1e830b061410e84f915161a6c92a88a90882092c67948a9843a0614545841d101313dc4e8469b843a092c69d4613a096062a10ec465008a0874060420986ee1e1a0c5c033009e077403b418587ee35646ab8904818303043098cb70496305411c869b0cc232140c58809051644cc15c8209030a063c0be88a8901303046338465008a184c65b824b182a05843308c8501e6151c27a84f7178632a411c81b90ac6310c40481f1040e2f64658803924861cac3af88b91ff644646508b9f084a0dac19348b98372310c0c7818b02fa061465590ab17a6153465048a995fa32aa104c0c118ce19846428613196e092c60a84f509ee2f0c6548ffb194232c41048bd8901322e481e461381821984642854b0bc208e423286130089198612086608d57226c44b846d113d)) (q (ReplayFast.packedGroup 6 0x3e45e14085871a0e1410780d701260964042808b021e09d434583d711aa03ea113cfc11d3e3cbc615850081f70eac1d68491063226d2045c085040a057a042c38d059a081415a826304b2093411c8093072201f406c80d7041e03241c28365051e03ec13a810f09921a2434584ab076e21cc1eb8319104a438c4eb8729011619f47ef87510e8e089c2cf85c3134e021207dc09300fa01ec06c80d7104a2f241db82dd05be318463480fa844f2b0c5838b3281270adc16e809281f72f040c84093856a093411c80d7070a01f403d80d9040a0b3416f897d176612ac1de8227163a0644086838d077a0e1403d820f06ca043c3618c4f01f6024a4bec07b041e44c423e8627025a0e0c2ec86c303224c544be4bb3871a0e1410282cd05be2ecc11c836521c6024e87688d501252ece15a80d700fa01ec06c8463226216ac13a86a50d16209458e8191021a043c15a84632262209458e85ab09ca0a3c639882507760cac2648bb3037231b2639c997133e11a433e4c6d80d60bf43a687510e4a31b4639846903c624ea639c74713b227a43f7898c98db1d34392806b03c624f2635c8d5077531a616f84e118cf20940864c61877e2b8c2704c5f9f06090c78e40a3820e246a042cc2f18b643b438887190e661bac0518e17010a37ea62dcc2f036d315e1a7839f0a75216e1f1885a98a7223c1f1899282bf0adc15a828f05ba0b7c126887d0b5630520acc15f02b20642536ca6d137531460ed92fc8c6b2a2c1f68634989b1a645bc429b92d60a6c49640fb903e4384997906f06b903de07b80fa8707401c1c18bca8e072504487892d12621c0c4a34c4b947e42bc5244c49a47e14cc10c497d90c63042149c29312f92cb659682e4988709246234c41985a4912598c5bb0e1916262c48b308bbb17741da4c3b8922103a2dbc5850b6d29e661d8a78972f28545cb42c18072106c1604c3f8b424c7a545c89d1516224a61dc29d0cf90a6e14d8954985f01046174c3983122d6a5b8c2f516e130de57c85aa9867120c80885d717950fc64a183f113e514b629685250aed30c647f83c8985f00e401e8ddc985b40648f24c2b94122742552c8e1077d23fe29788fe852f24ec14b867c91ef23e447b83ed154923de4628ecb11ed30a68768f7c984f209c1eb4c2580764822594cb2912691e9e30c87a69847401c972887c983f004c84d492b86ea24aa60ec37122dd11162598444967710d459d4c1b8a86475214cc6b30531036e05a80da982f1adc9a845b1807647a21ecc5b107b12e1e0208322822b0e1408a4b3789220edc29283b30042149c20944dd83721372423c56b06b9110e25b8442879f00d41e7480b8b0a211a25ac4b510152c6e313926694db22441f189b294d329a45364b0d88562e1a46ecb1b161a0f8c46e46ef982e2cdc3774c199ca610f47864c179f123e3421d8e7a81273be47bc8ecd1ee6024c7be44198832399420e8f3a91c323841dd4b89904a2e225c3c431170d106620c84331cd92e3e5c7916297773ce4735843d1eb92aee5dd83ba8e531ca455d4ba3974625020a2c14505c92e2e5c581ab050930564dd8b7b1d9626425ecc31912752a0e15189528d4f0a8c4e641338d4e04ca415c7bb105527be1b88f369317178c22e497b92ce27bc4c5897b13e1294e913899a92eb29b48578a5281f703ec0c84297852e25d2528cbd91e720da47a24a4f949e2a145248a83010229425c4c5a91711070e30c81c2982303e415e4c0f86de3cda5adcb5b06b930362d78566859f0984167823698132aac81e4c058ae214ea601c2c5049a201a5ffc70d221d2fee8de8f6697f31acc17e4b858d222e125fac08d13cd2f8e0f381db17c52fce0ed8d7297e3369c0428d8897df15049a0859297db311c7a04be98fb21d7c9224be383ce07745ce4bdfa0a6363a5eed18d036d2f6e6238f3c97b30dcc1b68f3697a707840ed8d76979f189c23f4bcd8372074c26ec1e709b92f2646a83be90fb21f42ec4bc3813200aa594c98f054626ba58fd03d00322c5a253c1a501b50d561a98355094d27ee8a589fa963b05fc04d8818959b104418c410b8216072255dc2f5103200ac0c880fb0519286e077811293ff12ec25c89fe896312c45948b1b096a286a547c70d0c15296e52d8abb151d285650a829d0542267a50ac96b05462562319cb1f0c662b3450a8b1d10e22c6a3f9c3750fe51f8614587e105192f0640c82b4977b148c297860a97770ed424c83be9773026408683b4976f4c2415b458f86ea163a5dacdad1bae10946e64bb3856a2de45b5458f8a92077492943f387860fcc2c78c5897631c3c40c86288127161c04983c31fce481255dc1bb15752ebe8dd907497032e047ce83791b692e061b68b8097570bd429d862509ea4aca5d3c1e11ba12e961e1919d0b1e0fca5d1d32513352e7e0f08dc4973317649b89130972f24b4499829f853e2512314c55f0c512e4600c907492f702044bd4b8f848e092474a4b8d8efa12041bb857c971718941444b898b1a14ea488c00f20e91946488810712911936164864d0ca12e1e59b8ea2955b2ab46ce4b5f8ac24dba232c2f306ba11945af41898d3a062422f4b858b1a20b25c0c36f1ba120e641c8b811b5a0dcc6e24b8186ee0de47c04b7d96fa363c1b98d9496fb0ddc1bc8f3896f31a442c68624828b194c0a24b778776) (ReplayFast.packedGroup 6 0xf221b0c36516fa0d824f7c88f0546227a47bc6a71325239e1e68d9291671b1c2bc485b849208ec6c6482f9e1e090c7a1479791ee27bc6c74295852a0a6a232c4651af21c7e2c28c80895b36647b48f571e923b04705836f01a24bfa1b0cf3d1b323d5c1ba89a2827b04f410682070b7a12b44ba8360839724d499381ca86c311c41a2c3450a461b1c3f28b29172e098c0df883910f608e41b091f717a64704025882f0362146438f43458af2158443d8b291e7a36647b48541068a1f0a365c5430f2e06ca34dd1bf202512b6256854d027a083410785bd216211c4592897b17462ca444383e91b823eb478186098b0a213a256c13d0b96173410682070b7a11c400384ad0fca2ca40df887b0ac20d848fb85790036152c5ba8bd317b112b679e8d991ed23d5c737854106ea1b2c1a2c75b0e4e3d9c778406380c60d12232cb2517be4c1c1b98b2c839736540e58f38868715bc41285710fbe2eac232834285cf0b9c7ad43598ade15c441288290c961382173cd9d1c1e3d8c7a88f4b01a2239a09ec56f0ae2172c2e6820d040e083c412885b05ce2e8c3f281bf175604f490b860906b24d0c1cf83a312761a6c7d584ad127d1a6e44383e3127118261068609076e4d0a304c4ab040e17342e5856f104a15c410687e5175615fc5cb823906fa16f430491c11f5918262e583d1041a083c34d413d840e17342e5856f0ae2083417387e5037e16ac09e8359040e083c412820d0fca2eac17a8b9726860e8c304485f8842217a304cb25207a0b74166801b03522aaa1acc20d077a4d0a09ec85b05ce081c10687e5037e16ac2b8813d076e182209ec2e7040e08343f281bf0b5604f40f08dc0827b172c42d837d07a208341738ba3041e0d641f186a702790d6642d820d05ce081c3f281bf0b560df41b285bd06b10fce7d18f0b07e63e721accba703c236cc6aa8ba51b750b9e107835905ce29b46cc8f57116603447054a6d8e6a0b9e1ac885b0ae2081c17386099fde003c86f8b2485cf0d6410382e70b56238430489ba85cf0d6442d837d0ae2172c2e68207041e2a3c7f785ab0022004c5f188e105ce4c1c2b98a6d04321142547c85b06b20df42e58207041e0f442d588e114da4c1a1acc5bd12f60d6439a497b9b323da47ab8e0b1de2150c411c58510450d6642d82070b5623840df8c370b560cb41be856f0ae2172c2e6820d040e083c4128be30c122a3c1de839f07460e9c57a870f0bba4b9400d80fd06b2031c0c881a905ba0b8c4bd4c8b8a863d9a61bc3b70b560df42b785710b9617344128be3151e14cc2c68b850c9630da644c96b08e6259a547c53b105a178c22c485b841a216c9a18a8e985346340d9485b877e081c1c791f70ade15c41b285cb0b9a0834107882509562a3c5d187e5172e06fc5d5823907760e7c42d92170d3630a242dc20d0fca081c0df8ba3041e2c94983885b0d552a3e54783650e6a4bf479e4c85a3822fb2547c207071e47dc1b285bd151e195c5f4cd7917be2fa42ca4a8f840e0e3c8fb8a8f1909321e06380ee990b0d942de8d7911be2f7c4d386d70eb61c9c7b38c819d5207746be4a8f8ae2172c2e68a8e98f7015c6328caf10162e72547cbe3151d31de00d8aaa98db1be43634c69937a22441f289b289bb1374604445788ae2d22630c459077102e60d280b898a724ec49e84691289282e5058f1297df153c8cc490b9216298234dd0a30d352f0e98d841b03ba3afa5e0d0ed1e792ece1eb80c321bd2d9e777905f1c0d2d765678e65086a3d0a599c4d917bd2cb66bc8bef17bd2c965e9930a961b153485545b98c4a0a2a062c5b9018a080256bc4530b112aae00c81471555156e007855a95ab18941434ad3a5661f7a567c431086639d2561c54b0ae9286650c919094d347dc1c74975808e2c2a304d30709fa25d2301c32d0091145e30485170c050a564a28295125d1dc63b8896a945b3dbc12582431ce6495c78c4a0b84863d724d5cd9f0486092c6c38b251ab5261e98d8d9e92fb2aac86f4343a1be006c1a1456ba00e185422c845b0ad649aa4bacd9b03ba3b0a47bc37706d23642470c1bf03a247dc0e9812b26dd21d66cd865d1b3903de07b823485270a841494729904e0f42022c04505ea0ad22e1c8750482092c77444afa2a62cb2164cb0d0ddd089e1df83bb092e2baa022c04502bf021c07dc20f0af502761fc8130808b417402282b6810b29a44ba4045810a0e1402282b5023644c2022c0fb0b9617342b8856f071a0e2c042838506ca0b24871815f1ffe142c80e819302ee05e42558817008a0ad42748c1f211e0c6416688250a7616f4131828f049a2dac5bc8617072202741dc8c7307460e4c3a88747031f261c58389d2813f2d9c51690d316b9027618c857f13b226d411392cd0746269c5f7859314162b545678ad3118a3dcc70c8f850fa6027404f918482bf209407d82c905be15c42b7838d07160ad40c783bf02bd063e2e585cd031e2dc416e8b7709cd063e325818e8593081c07d413d98a6266a022d09d008a43d207dc239010a0e141b2828f07160e341d588ff042244f407d8891136626f4826899081f7307c19a89ab077e427484784ab11c20c642d588f71851024e46284af15ad0116021815d02ae0112042c085056d022e164813d17850216049807d00f6036406b82b5010a04b41c188250322))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224172831f05e628b44d58b8f0536230c440860885372a8414d4295810a0efc26481cb239e4bc41e4813d090a172c10686bf104a16f411c86f9052a0b3483684f70c2e0fcc55688c3152a1a9a1f9c13d08c6083c2de83f3116a0a6c53285f514cd0a569b6857916b60b3483741cb827a172c042820f0b7a0d9423e8465052a207432b81ca903b183c18d88911c223d740688d9e852b021435f85bd22164bc41df80890c1e132463d829b159e0a54205893a88cb02141b2823907e624dc09e847d22164bc41df89470992207449d431f890a498c4ad8aad118616148e084ad17be0c7c23248cd88961fe245acac9119a4d5457b48ad86ce357a40ec945121e24fc25a893c8e3f423c20546fb95e223641f18b088df3015c6538b9d06ea31ea358c3671b6d1a9e2c284ac8d1b359c21e8dd28c672d446f14581967e399459e8e74810b0214244813c8ae700ec12844e78b0a0942232cbdf17c64c1c44083671b22311c2b0846489bf23c45654465a15a08e44d54453916a242a1ecc76f06490d66851893285cf061c58e42a1926e257415089be810b0d942de813d041a120c93187e5010a0b9c16e82e30c1e0c6c14d42e7810a083409e848324c61f941b284530b7a0efc25584db05ba183c14d82d1052a0b9c527429597d24a6414a42e78fca3b2c499429b9ede3bd41738f42810b083409e848324c61f941c085710b9a172c1b28453041e20942de829b06b2022463d8bff08ca195c414867116822fa45ad84df08960f64042446597fe139c3198b3f063639d21acc29b041a04f424192630fca114c16f8c148537083409e848324c61f9410385710b9a172c1b28453041e20942de829b01120efc1dd8c7b20e20d641c884e70ae613dc5ad865705a6112c1cf8be90462102c3c3848108c90a6e106813d0906498c3f285cd0b960d942de83bf05be31ec27342959af21c7c5964293852a0a4c14d44f5a0a62fca273c571104a0d642738b7716b511964b58a431472292445686b11629114e231813c888727944f8846d13e90d864da89bb08e626fa1a2c20723ed0d0e11b91910df50b9e4058d9e828b081c81e413d827a1afc10785bd040e08342e58fff0a1640740bb817902f6051404483430a9a014c02390c107ae044c19b92d10d02006c22d8a6d21be04243f2897b05ce0d1411c85bd103a3bb48e04345841e2254547893a8687081c106813d06861f940df86bf028a3ffc0bb850b0b7a0d842b8846706890d86221890505090d0e09e86bf203a05140448239040e0d0c1b08bc108a623841dc4453926e0fce8768bde86870d0c1f9857108ce1b1a1f9c13d0d7e172c7ff817b0d0229b428584c906862b3c1f9820708ca110e8fb868c868704f435f85cb1ffe05ec3408a6d0a1613241078145203a022411c820d040e16f447081bf0686149c2b886c7213e2df46368ac9126a2fb45558abd152223342c081bb04350d0e09e86bf1ffe05dc5af820711c2172c0bd868114da142c2648145203a022441285bd0af20d940c9857f0a66427c1a183f38df24d8a1a1c2391555064e5af853b105a262a0a2c13d0d7e3ffc0bc81770326407428585cb041a081c10788250b7a05142a6805307ae0d0c5cb87e5047206fc2298563207a42c45d5800f06ca15fc7f783370d02132422184f51c6e3eb46e880d107e5110e6398c530d4e27bc15180af13ea278c494844313d1114e3f2854d104a0a2c9a183b716f10d0e2e5813d0d7e3ffc0bc814500a60f5c285854d02f6081c10788250b7a114c2b188e1207a1f7c858800f00362eac19b8b750afe25ec17383430b7a08e427acd49095b150c8df81b686872de41a14453828a014c22984ad027a1afc2e58fff02f605142a6805308a629ac536817907ae142c10785bd12f613241db8467159e15bc17388e709ea2ccc5e18887148e07cc5c780d11c21291e4b58469148d2cce6cf8d5b0852365a27ac82504c213d429d857f047216f48e0881d84722f0c54788df103a364a473c20f112a24ec47388df260e034456bcd9f0496356a547c23911cf237c98380d111cd29ae34084ad877212b2229c13d0d7e142c0a2854d00a63ffc0bb901d0b96209422d845f08a629ac2728491170929ae35f85cb0a9a3ffc0bb845f0a16209453544539ffe05ec340845294d70edc5c2445382863fbc00982bc828b0834103814508a647dc1c7887b1651114e106813d028a22cc10387e5037e1afc7ff8177050a114c56648b392764d1c33e4453827a08340a28b970fca1afc7ff8177091a0f243409342828b081c0a2856311c247dc1c784671165051609e81450d020d8432b85bd03972fa449b4145827a1afc7ff817b02ee142c2e58a6d039605144da8319159a178c13982850c5213da0a2c13d0d7e142c80e81cb09ca172c7ff817b14da0834931845314d640bc0a24a6b881626d2229c13d0d7e3ffc0bb8b5f0a1640740e584e506c2172c0bd8a6d104a268c2b8838f0c9613dc229840b151e29aa0e5c13d0d7e172c7ff817b14da142c26481cb159e102c232c46512752b3e2f1840c839704f435f85cb1ffe05ec5368acf12760c6456b857103961b1a56bc5cb027a1afc7ff817b0bc605dc5af88250af214ec1c78ad707752b3e09e86bf1ffe172c0bd8a6d17be2c9456784658b7a1192555cb2d19092a3e205823917b62df45994a6d8e1a) (ReplayFast.packedGroup 6 0x23fc89890591792056414880ef11aa219422c86890d3220b42a5831909c2195c1058045052e0b3c16988cb146a20ac2e18b2f185e4b5a143cbc9050e31ac1d2849108b60c8c22c428791aa0eec10582868647083c2bd88ff06ae0c8a143cbc9099e083c618849701b2081487180450522035c5e48499032212441d28287099e13240ac80ef0d3e2354473831908ae0a5c53c81ad103201f419d8c472689125e5e484c90b55115e1308ade864701f45d842879792235424b83ba842b43b479f41598416017c077829111aa036406b804505ba056410290e282b321140a4820f05c60b441df81590c1a2b245cb88e701ee294410a845706322a9c51a882b0eaa396c2e18b2f0eae16c43b18de9145e382210aca5101ee083c57c828710e64bdc4f083230632208410a8a349593083c47f4a79841e29e45c742918d1e2b2a0c4c1890b56001a077c29101de1a3c5648acb800e062413a85aa9593010c1c6933d0d4528d6623882b9e7a3c3c75c8f371e76294457240ef81b2035c077829100861a8e16e81128a5b496c29683b485e738045fa8eea8523235406c80d710560a443518161077d0a4617882f505e62c1402b8291226632d46538ca31906090c1b390ec9057235422a83be8d3f035c10783d7247603ec564869f0a964aa2203c82500550c8e203882b154e28d41918037007e380251acebb1d7e28d47584aa79cae39b47338e65244640ec55b432386463cdc79d8f0f146b11041208aa686470c8c3ab876323ca28d4788482b9c163cf47378ec11e9200dc61683228d3f44f487180d707ae1a6403e882b01b201ec34f868b071a09d42ae86a1041e0d5c339802b01de09842d582930bed2b261058044958b102c7268e731bb641e4732486790ce4372437c86f212e430a55fc05717ae49a463248e79ed63cf49368e6e8c1318244734abd88722182555c35d04f2232a526c033180d031e02c80c6817f060405f431f863e2932548c04f25b529d62268b4890ab2154575867094bf23fc8874419882e10b47d444078832101a51ec54321924a124fbc66d06090cee53b8a6f14ae28f453a8a5f13ee1ae419d4a8f9cce3d342148f4693df2a3c4f7824910b608ec1ba8f1e93df29ec4f7824306ce3c42547d2df14152a2e20581db1c850a961529010950b15248284a6b8a9e1e4a0c2c523030929a60fe8b6094cf0dac7414a37a2e621ea4f7cc0f1b1d12766e382431b15040604c849d146d02fe0c38101017d067e8718a68826719e4099419d833e06744cd449f979a127c5b949ab8dd6418241dd1311075253e1a68728846738c41258dde833b0674447422f845e08ca088c155022123e6919891691df4c144c948e5905a27bc61c4609929e1824542484785b207320e9c1d30ace41bc42346d5856a0212312cb7b13750d8e1b1838e869f1b5436b4077869e309a002c6df000a01da311cb13190e044a164c46305910d4e3438624867b188c1a9424586260cf20e2c24503891bde18786f68587150c16148bd8d322e1234ac1ab163d088e12282228c4b1a4c60145b391de26ac47c869511c90d461148625051616cc45e417f86a227a204dc17f030e026a34ac3ed0d29299601c8b0094c73f247a142e785ce0a22530d2e5081a104c2ec81fb01f1296664489608c4314bc31092b294ab4bf47a146d58076480a0efc1df0da91dc65cb87711895293e6cf8d8f084a365a523cde31c7210a4719435386a61162290cd530a4236fa51dcdc90a423552061cff923ee030a516c8270e450fde1fb813090cb219422c49ff9d3a3efc2148fb693fb3eac7d784211f4913ce0ad815509e527ee009928093e306041eb8bb893df179c22c49ed84f20b141ae49e9817e0f5a117c2f3045d11de4dd8477137d0e8601580bf074127960bc8ffe860b0c1436149e398ee40f24e4c0d124e1254e0bc850e92a311a444b446d92a211b44a949ab88e6210a4a7c9ff11cd11b6236894e934f055c2ad498b84ee45aa1e9cb310c21030e1e983d101864c5a458c8b114c60fb453048bb87d20f9c45d4843951627241f289ec817f02fc421497b9b8e077476c492984160ada0aec5a10b3e28ea0abc15d02ae064208bc011022d242e76481dd1b491c3e8bf81b68137026c387490983ba35fa471c8e30569240640c828c91e3178c84846618c4a1982473c9fb14ed2076344881c91873e9c7d984251efd22d648082b4910f36bc0ee8ed0910336a40ee8ecc903b1a4434c8b5a81fb03f499545bb881a16ec56746f9855a011210acabf16aa2b1410a8b588d370a8c49443d987b2164a198c583095907ce0f9833112d5197e5a3865396964ca470e4609897e27f2222c4450cbd15f686e8a5488cb2424475853a888f464432992e487e71584856431f888e29620e5c1cb177d06c62ca902103610a6e0798806852b006455241cb8d4e2e6a042c20d03964d0c10681cb0fca021435f85cb027a498c2428571041e20942b78207175615fc5cb810905ea2dd41188365047222cc2de92f114da0a5414d8bb501a243b47c0429b934e1a6a14ac2951af24bf470d4295952a12b2118c9ef110d072e09e8085041e16f40e591cf090a498c14a89a3155a2a5414d8239221e2074169813904620224505848106ea15f214dc4ad0b0a230a14ac13d0396121493191cf0b96083404286bf0b7a442c97883c9052a)) (q (ReplayFast.packedGroup 6 0x392411c85631316007c8fb81ed042e3a2418780908dc3421474a46d186ea35b422bc02108ae1b441e088d51d0215240208e951d1244f41b390e3064a30b472446d19d2a235474092551d120d9c2a48041064a1d5c3b0875b0ec61bb43938ea50da239248f28ea51d02152474a8de51caa1b5e7b383e50be51b4646a8e810082152419287571fd6438c0f88e5524863792352c23b003d1a7e06883792051017e02f80568d171a2c5318f6c8d171a2c7b084251e7d1a2e7e484211e7519ce85583ab15a919b60f381b905ea0bc424b8ffb0da919a624592e482230dbc54740f181e20442331cd9f0486361a10ec253043917de4848eaa8be700e4684458f86ca4bf224cc0f304a647d48994415931a0a8c4bf4229845218820f6c003009607b40f8903c875b1a2413c822e87331acc1519260872b01f41dc40a7a0261c6437587111fe200e42c1808f07324334053848b23890c9e40e8458843b03cc0d68ad902b63f5a08dc57b21620212018c547006609240f081b4803f00c400f8f2280eb03442c7403189323adc0188d8d009e07740198f2b06de046c03a86dd0e263cd49428dfe823700c46c683271e55007e24c8eb7006236340ee8f2b003e3c7c1ba92fc803f007c08ac54d02030df43c94031875a007c02180211e56126475b8c99006249143ab87630236076c24b81151e363cc479190a9240a47948168a2f008a307c02c805b1e4a0f0421f8f2d061604040c8411b803e008401892fc822b00841c290fa8063010c795836506ce105200fce630062007c6c6802111aa3c7c219811b1e61007e79584991d6e07740278395003e126475b804f03ba398c795821d022a3c9210ec4991d6e07742fb8f2a803f00c4731821d1e4a007c78f854d232a3fbc1c3801100263cc4217841d1e663124796401f89323adc02781dd003e3caa10ec4991d6e013c0ee8f2b043a0e5678f801f86ea152400f421d89323adc02781dd1cc63cac8ca85f306ca3c8c90286e10ed900c6731821d00620e546c64115822a37fa1cacf251bfe126475b804f03ba3cac08ac0d100e500c610e8031004204541ca83ba843b00c410e8d8d0042115e1c28086843b115c7318f2b09323adc0ee821d1e3e17de1db8dff1e6a3ccc0688afe88af3cac24c8eb7022a36340ee804f043a3c7c6ff80d11e6a150c81483790bed087624c8eb71e560dd410e411580623cac24c8eb700422ba41c281151e3e176408d8f311e6a0dcc22b820714b501ce01e8af30dce1b74039403189323adc79180551cc600f479580311b1a07741b7866d0e321b7c03a832781a237fa018ce6300623cd479185430b7a00f479588d51e3e0d9c193875b0e4e3d9c77440319e46198c78f86691e4623546c68f2b06de126475b80551cc600c436e87130cdb19b42a18f348cdb49bc731466989323adc0ee88d51b19198e7318f2b09323adc1b3866303ba363401084571e69198e01e8549064e1d8438d926e88af398c01e8549064e1d5c7f584991d6e1e1c0ed8f1b060637fc22b82108bef465c798453586ea1b5a24ccf350bee36346ff85351dd207c482f8239093117de79a8535040a017477481f10bee3c6c03f80431bfe398c123905e8bef14d410180448b871b4492145359bfe438c6c684991e6a08e48098f2b0e321bac8718d8d20c23ba224ccf350a8614d486f91f70932012c7918f1b03c23cac068836f205114d679a81f11dd2420c795449992523cd42a184990606084477485bd1ece47ec795452d8dd6406a24cc08d1dd1125e010811a88af07c49218ee8882b43ec79143ad91aa3c7a1a1c2b1179620442ec40eba4c647dc075433b8cd2198c27c85748647081c86f42fd9aca077472142f3809e077452642cf841e42c414bc08701090a462a18c28850f153455c416994ea06420acd0f71205050601c8c552495044e8c190f723a904360b480cd02a5035e12c816280fb01f406b40ef8926304206cc20f010d035e23e834d0bda27941eb409b9b8e10f46b1407d869a01ee345869908fa49f2010c021070a03ea02fccb524da304a010c20f0af60d94143815911aa0324105804500423da47058f3d0a8200ec36b87610dda3424778402181de0d8410780210aea23fc06b835701b215ec03e83ab02b203bc2af8c270a1a0bcc1dc809b214900861058045041e15ec03e8357050e056407786c7059e008433983b8804303bc0ac820f0756082c02282870d8e0d5c2bd807d00f603642a582cf01ae0a4414b850d04ea1a2c3d882f30d0e017c47f802102820ee408984e522620d0c086845685e70eb42488c60859f1a2413a83608523082c022828702b203bc46a8290852f0d8436342918d92195c06483611ed2382c79e85410076440c778428781de082c9a14159841e0562077c20f01de05661c6857a81df23541dd869f050e0bcc03d832300fa0d945e483910956056414880ef11aa083c064829711fe0eac1da8021082a0e9419d84e10792415c13a831911661a944738c73123e0bf43a8874b0e8e1f3424b823921da0b3a24bc2e505722b1424b824b13a621ac4ed44979552204c557433ba1de19bc2d5866d0cce0c6427c833a874b0c0c022433b841e22cc2fb43238a6a008c1da42f3841e14b214bc69f050e083c47f83ab076a00842098296859f0bcc7a042978d3e0a1c10783ab076a00842bd836506ae) (ReplayFast.packedGroup 6 0x1c2c4451b800e2d0213dc00704f5146600387f8857b001c15e450f800e22e227cc00710e513de003880889bf001c4034477800e178a229c0070e190f6e00385688793001c2f2435d800e13e218dc00709ed03e600380f885f7001c1ae4191800e064217bc3ed206d05a6003816885eb0bd41ed84de85eb137c1f488c685e3473c1e4425784ae3f5a0c4c43903110b0e12481ec8567010c7eb4197832e264211fc1490112028c18d860f03d9028e0a489b501462572110c09110a5087e23b89a283cf315c51641df886210cc0f641cb8b5a44f45d941af8a8221320c6c00717fd062621b81ec830715342b0837d0aed018e2d68063102905ee1818e06822700e42a1811281cb174c21480e51fb9056636d8836810712f44878073820e24b2004c7930a4e45da003c1df207e001a002c54704960012003c1df001208fc110817b000e2e4c5df8073076e2ea40c483cc80e700240ac9194800f05ec0ac8009043e001c004854d02b21a840c6872300e62ebc5f04073831a1a8411f8723000e2f940f381dd02b20dbc041400780e6150c0f381dd009e05ec0ef82211a9208fc004854d02b21a840c680d1250a001c81486f5076e0dbc7f187231222336a039cbfd03ce0774027817b044208fc00480d1000e0edc61a807319f9001e11f81590012465c4648379000d05ee8e1823f02f61a3c28781df02b20024350818d03062f8c229805307ad060e11f85bd02f608840c181630d1e143c0ef8d4903ce1a5c35082f50d3a0bc417d902315c208e40e581dd035e182438c8bf7135631e211fc2f705e2344410885bd0442079c0ef8bad03ba2f9c94287150e4e00cc2a18159001208fc8ca8009076e403467a423f97ce4a1438c86eb184231c2110c15912ea002210fc3b72329077e46a8008838f23bc4e64189972a091c1258b9d20ba2f120acc00906fa00241c381890d1e00240bd83871ffd042e37288f880eb0edc409405f8a8205647b340578a9200ec0d987190ebe41fc97e87150e4e1bac3888feb24e201d4481400980ae1524020805f0566087c4308be303661c5439387170f961c643af86eb0e221ccc7f5866d238e040c08592fd20fe071c0048b9b1206342403ac1951199002602b8549008206cc38c875f20fe4bf438a87270dd61c44399871d1fd6079c03a800918ca2afc06788cc838f152402081b30e321bac63182c312060654684400983ce013c17a82f10476099489c81c70a32146c2d282d504420024532874f12dd042e8e3805703ce042c6008b9317aa2f5c7e682430baa08fc0ef80070c0e2fac5f08bf711cf45d40b0855a919b3d9c92191811206475425f86a9216e45248af42c38a9201040d987190ebe41fc37587111fd6318c1619181254e240a430c2f705e20084108421f85ea087a336c05703ce2ff45df80751a210ace02b854900be079c107866d000e0acc5fe8d1118fa023403a8373069e2efc8768149047242f2159c05f0cda001c8e3805703ce0bd4159858518e2318c1b992fd21da076c1218c6505f631fa159c0570b7a010415983d906a70d940af42b380be079c0dc82f5010a087e12c82b2839316141ec405f80ae079c0dc82f503920d4c02f82fb119a470c2de80851212239c6388c0b18ca076c12391a710c22af41e68365084e31e463789fb043e31d2484c05703ce344461a8caf03b6091c8d3836506ce0fcc67648e78a92079c2c28f6705aa12b412887d903b61bac60981071205017e4738021238616f402b83530392079c17a8909127a161416a84ad03b608e4159805e927b302c9368c7e9213350c9368c3491cf239c0f381b9010a46e2473c2f505e20ad2466c021207d0e261c4897c9197158c56948bb835616a42d78621181922c611c824b0486376c92b8df880bb0174456c021215121a671f849703ba3572427c20d056d21164d18071112109ce13983189057275c4e1867d1042275222bc457138e10ec2118fb8903b065c8e947e78dde2cec16484391f7d01fe010807e8fab1f541ba8a668fab22b46b142ed85da10fc8d64737861e25da37bc3c30b061bda303c53f086e1974303416da0821cdc0b641f98b4207e22e3d0790b6221a4684414d811a1504495830d0b0a05340a5802f0faa0f643e183cf0d521d5c0658feb248616842e387e702e6037c026809090272cdc7f78011002631221a5c7110e2e1d8c3e5834b0a361ff23c3c25523bd001601e8a2922f2001438c46418a021c6401e824b0c81008e011878682ff0c4c8d7401d803a05fa2aac0210aa90eb634c83ac8acb01842b24353863a30ba19fc69706a5036e01080da848b0cfc122435189f626520d6c1ad06a11eee17a8a6085cf1eec17347b1919a2dd21ecc54107b11e1e00c8ae282ff003c0bf40638ac2018a3b6d2fd1c011d5629d83a317111c4e0238fd48dcb06540cb888e8dc324f449d893f128e243c04e89328da300cc01e8d628d3f250445d88b088af271c4ff41ed9d2a115c6b6869f1d021b440f692fc8d3f1b8422b8d6d0dca0df47448051070e3a8474a8afd0d3e3792372c57b1caa3a942c286e108ae35b42de884e8dc3115c6b681ed83da078473a41ed8e263a9422b8d6d1bca39542a186e11d2a0344830927103da1b92389ce551d4a07c422b8d6d1bca420c74a46e188ae1b846b641ed9fd60ae404684571ada00bc2c281dd13ce))) (q (q (ReplayFast.packedGroup 6 0x1fac0fb806f00da19fc33d85a30b4a079431882bf0a8e17540738fc484e3252c0dc91f7039632b44d941c3841e22440569343126e16f40e18971056a186c0dd8ec50c6209c40f181f7048601bc35341c3a686070c3f086170c4e0ee426241c3825a26dc0e189b4898b4d0c31b405b820e256a02cc05900b61792039c90f00e624ea261c345010913062608d5306da3542260c37906e2387a252c303049a2a8a251c303176d0abe7d68fab1b823e947d78033055d114e2a18a290cba46321d0c825074110e656d8636884714cc472441f8e2e1474366440980664bca200cf831eea0dbc6d743ff8bc615a415e8ae70896218a161c2470585005e32584a50812005a0c6c18d0c1d0f463b78c1a84ab178412a910e829b20942d44009801205321afc0091f0d0d5600491e6865f002495643298012234a190c009224d0b2600487b882e700240b9425780121b62110c0090dc507fe004868482e300243e441658cd6199417d416383fe137209fcf6d04863c5a082c697056903fe16486ef0fce062474e40c18a96114c29d402d829e088200ac0330181002600a800901fe1154016401594fa2a1c00a80ff005a0024082841f148a177c12f910e820b005454380ff005a2a0400484ed09d641fc3ae87b30986052492040ff9502005401d84ed09d629f407f8a8708721e243e840ff801203fc522854b0cde466207fca81002a109c20087650eba41fc53e40e98a0a122200ac009152e153c00a8365150203a4197800914d60edc0168a8714fa053c2bd85bd0012153c27684eb01fe130c2628423020903fe004854f0f5e1ecc3c787d701fe1654082ca450cae4662074c015150229f40748a4a81ff108c20040ed86ba15e2074c4f1233a3fc43e987790e361bb4341816502e219dc2a1928515e61bcc8064095899a04ec0d18162802b095c5408009152e00b404a8015150e053c074835f15022a1c0a780e9001213c427684ef01da03fc5108a1f08fa04fa07fca81150e053c277807d142d03b60a784eb124903a6004854f09e213b427784eb01d20cb40768a23109628cc518839d06aa128a076ca870012153c27884ef08ae46645228423143a01f451340e989e213b42758a0d142644ac5084015805a00dc00484f1002a0edc5258a7d0622023c07687790dda1c6c074917b151a404c94291a320060414036800c81d30edc52580ed0ef21c6c53e802d09e213ac07480ff14462cd4083901281ff0edc004854f16320d341e88877104a177c41340e989da13bc2648b3900fa277200ac0090a9e00b42788fd9232e0d7c009801513d61e4452285df00ea46dc4a789b2812b0b740a4802d01fe27ac04a8a8700122a2454683210f5e1d8c0748053140d0c8600484ed09d61314261865708460c8204ac009232e02541db84d109b60dec3bf84d709e213b427784eb168621dc5b440ff805a002427684eb06522a1c3c88a4500ea1dfc26984db01fd0ca623184ab120e00b421784eb13a9095e540800904ae2a5c1be8a6a84af281c54b8009217e011c2768ffb11aa27ac54680e90ed21d9c3b287b30ee603b452583b7150e097c19481490e26095c522881b082e4762194c00909da13ac26184c5082e195c190c77f148903a627884ef26f500265408a4114fa0c845438009005a10ec0a7850104962c42004c4c113d619740748a9707fe29141948a0706f60022260c42d178e1ecc3eb87f7124d0ca632e80e9152e13c42778ffb13d610b45e387af12ea23543b1836526f62a32190ca4114fa0ffc522832913d6130454b8545005a03d41908a4b0bae30ec40d84490486281c876836510e50c8629f84f10642215a2a2c3ff148a13b418e843d10c212444e9432989822a5c218803b0a7e0ca43b0871b08c6151452583ff148a404c121885489830ffc5228075149613c48ce87790e361bb41ff8a450072140480991a3115600b21ffc79f152e1dd452584c1150e22c44f5841b07fe1e6438d85012026173c01648b1876e465a3bac4f1233a1dd43b2832107fd1e7e01d879e915708e40a48712864346743bc871b0a7e0c820b4c49502d1181e23b8607213e112c24982fa90e70dac0af8a8c8a8b2a0454b89eb0a8a10c442b47898eba053c3c448619502292c54b8545087a215a074c4ed09d603a421b932c90af03b4807924890ab175c40d485385b20842426c2dd026d207610582dd1429204e32e842d1155202697e8d8e8ce319c4307480783360e623fcc381070e072c1c680848f630084301472391f62d8a386c8a7143a0f8c51546e58d660f5440e46bd84b6297c2e5867194be063635d818c88af1af426a84570dea1af4321d0ad0cca0d7222bc4d50d7a1bd42a68fe30022209433886450c86158437288550779108621084571d3207b237ac3870a151b964a98c268c9b19340f68241003d19361218856845b08b432642bf825e0afa36dc8b11c21108622b89ff03da108474b4007800e286a279c00709e503be00380ee8677001c19d4327800e0c9a350c00715550f4e00383d28d3b001c53a45bb800e16ea34bc00714d1127e003849e8d1f001c4f6466d800e3022311c0070c45074e00381d28c13001c4f14607800e23c22f2c007134d055e00381568bc7001c3d8429b800e0a6a0c9c007032516260038ace8aef001c53644dd800e13722b4c00716e903de00380f68a4f) (ReplayFast.packedGroup 6 0x22c05293571d96005c2f784ab0c8902964dd89371322313c073935d056a25c43ef894b00f60214035864e811726fc35d801708c617b462740179376264441984391d9618642558b7b152626dc09d801680df26440378991268602944dc820f1122066c4df91d30ea21d1c378874d0e4a24dc35f88331346021c17c936d0cd208ac0f1894b136606e40dd85ad12e2050c7ff9385203a05e4255891b144a0f5c1c883b300a62c1c3d58011003202144c1863b0d1e022a0a1c20f112226440cd89bf126e118c8cb8399010a185c30c8bb7136d02961078891033626fc8e987510de21d343fa8725126e1afc03789a305f208ac0f189b3037216b4474891b0286118c1cc80a50c2e18644b882fb206226dc2ec86471306084c43389c08287050c4e089cb136919a63a886f10e9a1c9449b820f1122268c17c822b03c626cc332c1b9018913de02891568147081c470407ba32e01ea003c047000d01ee029854d15d2199435f90571ffe40749a1916102ee246c0178035232a2d4c1dc80a3002644c403d84f725260b7c305466595d219941b0802e8ccb08349a14637814600d231ac11f01a23882318c5470a863ed2219c05f086600d230dca3f10de28e2302c69116de0a24129829a8bcb15bc60245e196ba017a2efcb2b0dd239fc21a8f908183172c06045cf81ba282a2e3c041007238522d4c03d0069168e01e92888acf185c37245458042415209fc0dd027d14b612082551b0d07266a680851b1e16f41a28d951b220d9c6be803b03923672287c19b060102668ac80990321121e5a7848700bd13c600982bc86031ab4180886a89df47dc2b383d6882f105c57242e7989a0b9a276c20d056113ae1cf872880b3016403f44dd8a8e092431686050061134e224838122ea006c8e7908e89a30e1c8ca90ad177a115c24444c58b7a12b2261c2a51082498a20cc089006a100602d89a487e71224238805e879f02249188034835f022401a41838c1e4a640f6405f8306366402f88d51e79017e0d785bd1ed2060c6cc8e0b00763bc4353858509ce017c11c810707b2052401a8365101e389a0d7cf5703063664363934b1e920d9c7b48541248a1d5c3b0875b0ec61bb439381af0406438c76091e51c161b5c77841af83063664363934b004208440f88f571e920d9c7b48e0b035e3bc20c1c06b005f3d5c0178e0b1ed236640c186c7000642ac592402f9c163d5c7b48d9901a200bc2de854317f63bc20c1cd99079e382c7ab836f01a23d240c18f69040e47dc592854324e23bc21e7c3651b323cf41b583cf09863d221e7c6c706d62d147a443738c6a210a0adc64b0b11009e032802726cd049644a89d70cfa41344e140278502049409683cf06e6056c0138599161a23fc38f826112c10f3e032832286b715341ad43738a96019430e415b8ac6019486f82071586158c03290df040e075c140812d04c60174013859906e63fec5428a9511fe42440ad837586ca15ea1b9c06521be081c47f80650ac6437c103859903ae0a04096826300ba009c1b98a85152a0dd4848815a86eb158c03281d7025a01742cc836506ea1b1c55c437586ca45cc3cb437380ca0d7686f8353840e2c320adc1b721da1c447878aed1e75009e2b1806503ae0a04092812d21be08e42cc818702ee07f4338864d1dbe143c02380270d1615a42e6823914be056c06e868a82b723fc84840278472158c8d49367011215940aa8edf004e045c40c8047077e26d20aac15502b6064217cc845126d07de0fb92dc858b41bc1ae42bf8d661ab45bf42af98ba28a214bc27715b909c65e58482842f0bec16284de823f36f41e18db681bb0924352406f80de26fa058c2af1ead024620c8fa708363eca036c3bb1235015e08f8f66806b39ac6ed80571ab600d446a8e6480af39cc2a180d1006a3994726906124e21bb40ee87db1c7a3d9c2de8b0c806b39cc18e8057006a356a02bc35321da3934922875b0e4e08e402b85bd063a09c460d86570c19015e6ed80571ab6393404685491255015e739831d00ae01b48768c4706ce0dcc2058e67016239ba036c2711c99015e739803b00ae0f642c28e4c80af0d941b383f31ccd00d6732803500ae393414b8e7280af39941ba8e6a806b399401a806b00ae16f404285cd0b96209473985631cd603041ba857f07b1015e2a58e650a9200d41868ddb1c9a39cc046805703ba38f455c836520ca43b41e7875700da3fac048918101ba0ae410b87871cad0a5e876827183da151c32682970816160413885d71cd10a5e0f68e65008219341098ab70ec21d6c3768727183619742e38dda84e317f4205866910a1095e0ef8c18843f0b0c56b405b80b624620fbc40106ea1ac2001c0d10a86492c8148719000614b20e3c3e3038d079610785710a9a0a5a0e1cfa51f5e10a4747413985ba08345cb411d897226d2073c463189e4cc410f406f8d66083c448819b05f21afc9a191d30e9a1fd4037891b0272068c80e89c1252e26d4231913f136d01be1078207129622440cd82f92686474c3a490410e9a1fd439c87250d6609c40e18983025e0be4107889103364d0c8e987490e7a41043a687f50e4a24dc35982e9106a02b412b811d00de06ec4b880e70c2e19e41468213057d039e10788910336474c3a687f50d660be4262863108c64e142558119086a26d2037c0ad03c6)) (q (ReplayFast.packedGroup 6 0x63201bcac32552157c0b28c30805b16c46be400d802e00340168a6b006a00dc08d8d9b1a9a053c268805f085e11c49ad8a0e823700b40068136806f00b46ca84d100be0db40298d90805b046c006c3651b3a00341be8d8f1a9a00b432b83970eb61c9c2a08d7d21da3d9c11c85bd0c1900b61cb875b0e4e15048ea8d7c801b065c6c7838700be00346cd8d9106ca09546c3802d006a097c2ed8d97082e00dc6b8402d84aa361c0068d9b1b220c3c07181ab1ae201540818d4d0b5200b46be41ab832e363c01bc38700be152c01b81ab0c261f7a0d5c1cf037e18842d584570c1500de2b181d7207a081c11e400d832e363c1968d91061e36741b28d950a960edc6c98d4d011e0f0c201919d1ae21de40d5856304aa361c22a8035006e038c006804b05ce075a0cbc31d077e0c740e4833a8237152c08d41379b2a353409b8a6b1b3a465401a83b71b2614b41e641378a9a36546a69195076e36746c98793043e0f32076cd9d101a3b12048c3bf002d01b616f83650122158c85685cb041a1aec10390e123ee42c42a6883d10f64db43ef90df0252006c00c84a905a60b8c26f822712d60adc1448617214e03b41d8806d026e2a640cb92cc844f0adc4f740ed89aa18ca058c019044d024615881e506ca4db423f82b1104a1aec2de865701da15e432486670ac208bc05283bf11aa136c10682df0c6e4c1c04885db171e1dc2048c327012211bc0584637904a0d945c085430b2a1f6c38d8637064e121e5cb84868c6f176c4088d49023a06da26dc365045e0294244422f86ca0ac41178365232911fe35d864285630ac400b444f84b20ada158c5cb0562083c35d83650a9a03b4323869100a623540528b0b12ea004c15e84890d7a11642338a3b0a3610842774343a04206da158c20f06ca021c1b280a5077e172c412866f0686113c41c8561152a473c9b6853b0a7a136c35d85bd0cae083410382d30b2a1f6c38d866705be06dc15886a116362e344079172889f172c23f844f0a350d0e1b2887b08fe083416982df068518ce5e7851a8c5310f43ea462381121cc401a405b80b62a840f645fb964e38c22f2c1df0f8d16de4c788671301020e0f9808303d9126e2f1849b2431060e32b818281831734060400b8e663fdc2ea800b0e1515f66e3824b093a495c6b1454f81122c8401a44e5875213922a2c5bf0cb207fa277c9a5127601c444a41d183a201842774531904a1792291c3bb002d147e249831a89ff17ac22444f3922e1a6c48744cb917a313431443c58b3e1ad41e2444988922bec8ba433b8a960cec61844a9a3ee072a21cc4c90a151026021807f09e6203a1fdc12f0c7e0d7a1f3c15f07ce0e947b743e787ce0b0c1b2838b1f220e342ef84d887cf0d9402e8ee103b6235497e8f9087ab16ac02f439d82aa203a1acc11d14b1079e0f38c2686733a4474987f71ca10476326824902390c56328894c85470a8c18a82ff0cfe0f5218fd0dd24ea434a061c20f128612ac35a83e707c2030c18f893504160ce4231855512710ce686384ff0f8a1d4c16f8929172e0bfc1e7431fa42e082c1ac40c389561384061893512720e7428a40c38d6a082c863921709fe1ef43e2879d0ea60c7c1ce80c2863f29cc2be89f88187082c06192cf0a620ce401086990d260d0497a84a908220a34862831e85931fd416443dd8fca0ad402f43d785ca35e464082b90b6d0e861d58660812302444fe4399904a15bc3258244872b037478a42cf8b5a0e8215fc6af207103be34380ee80ef148c03b40238022008a150c6b7057d0a16020840884df153c31c41cd830e073200ec01b003909164128754847f156c311423d86ae19ca117c2cf0af508ae06e882e81df1a4c077410d832a0432112c365146d01de297807683c7077c31941cd82ee1a720e3cbd1038e294a0d1cb970fca089414241a1845e0a0c10b414389e6156a061c39d018504760f6801f047a193207bc177030e03da073c0dd10b1029622b92f080530b643814017805226ec052811d16f6039c4c889c11236428c00b89bd21d2224485a851f08c60f9c4d18555189d047608e80e7132200a44dd8017137a439c85a88910a3e04ee0d08544823b02944e08029023a26ea073c20b014a270401489bb002e22444de8203129644ec4da4029805204ec9a180298052246c052823f05ae00a448d80a5136a08fc4e089bf0bea12fc4c8887f0c7e0b344c1406f87f60912014c9b50286039c2fd80a5028601bc4c88937034600a4010826f040a0d0416e82b71b3e0e2498d4029937e00a44d18017112231a41ca9356828701bc42640e7814a17ec137806f039a3d72037c06f002e26f42d082ef0052268c36089b5014a2704354905702d641ec4df8463136e26e42fa86190c7a0d52014c017137a00a449b820512961684073899106ca050c4d9815f2645050e1ee8c170e9e1fa448d8753103a3f7a014c0e72686039c4488017137a264401489b303360d9405289c10d5224dc17c82110cca2972073c20b05b2224448d819501cd04ee16b82a081cf005c4de80a513821aa410189372282252a052c2df05b64d0c15b82e30117246c044863680df080c4a54017841a01bc4c889bb0d7224dc1078891137e4d0c26587510f82220c4d1801713660d8495c4017932224dc1078891137626fc265874d0fea4d0c419856f0ae2) (ReplayFast.packedGroup 6 0x6ac00a836521d905d601081ab002a081410592f5068206f486f81750b1d06f61e4880e83570c7400f4185806e38c20bfc0210416081497a8175006e158c86f8565073a0adc5c74175856e4c1a0b4d263049a17620b2c5f5121905662978563214105560448035257a275209cc3970f86353208ac617065100b66ce8d8f005a3532080c1690825018601b8a84803f005400f806106b903c62a690b080cb15342bc406180ca0184062c1550ab5007e005801f002902f61db8016814f1614777401f8a9a3fec053823904b2097c12988d5003e3b5402f8dc11f5e3c9c01882650e221c7441b81011f25007e46a801f022a02f46ca8d751b1636c46a98265007220dc1cd8c3c817b03140198547036a1c6436f80bd183a3b4a05ec547036a1c5c39d87190dbe02f460e82ab1e4103163168ebd1b2a02f60d585471151007e46a8f5d1b8e3b6400f803304ca014c7cb81591839029e2a68fe91ff63b7c023803701e2081c10180c512864aa405380bd01e62e5c2e789331486208452440f1806e3fec46a8edf008e03c4107820b043a043c4a185cf0c362922078c5db1dbe022401b885305a216f42e685cb02720a6c7ad8f551eba3d642e7885e814f03c4158850b120e17fc24c868715bd002e00a800b1fd2029a059c5e70635029e02380a70bb603d435140a791aa4c1c2b1856502ca00dc02380b303e205d401380a702aa08e47eb85ce82eb07841249236816723547fd930702ea05942a6803721be1f7c03280b30b9e2e2c11e857f0b7a05fc0f08dc11b7e354c6c5862d058105fe46a81851b2902ce86f80650ac615940aa81ea8017005446a800a814f05d491b81e116cd002e00581f1002a00dc1a981d91dae26a405381dd1b8e092c91b40a79db2092c82f8dee80473ca46458ee68017005446a80150da2002c8fb80b31ac6394474181e100a200d401180370a9a437c3ef835b1d26377c72e887d23b607b4007801b20260234388871502fe1c9c74683391fde0cdc20784c9014e3a2a059c0b302ca008c0de4165806e05920dec0b323ee00dc3688fb51b8e3c247cb8e31003e476c046830f00a24a1c80940b38da217bc12581bd0166140438887190e2a1ccc3758727038a274413187de838b3ca47738dfd191634242de81c4816747dc0dc81f5119609842a690df0fbe1a64626800f003627a41c889490166257a0dec24b0da207d4011854d0ac6437c3ef8175003606f4114853b0afe131485541bd8506153485581bb8b96173410b4023860609347e3400b802a1b4498380371dae008c00981d303de35d46c08dc70a42354c91b8585011a18c40db81bb037a1c440058feb039a362a0f7c1d9260e3b5c01b86d10c6207740db8ead1db237bc38887190b0a02347f586fd03de0ae411a8eb301c6200c53f919f0b7a1a9a11ac24d075a0cfc11a831b11fd074e0ec803703a507660ec8d6283a7092c4bd41cd849a2c3c0f741c58192481a011c015260e15340e285cd260e0c0c2a681f50a560adc166824d094a0b7c0118579070e29fc0e68c4d03a63fba0ecc1dd1c81074e1db86f50b5507362a68579070e0c0c15b84a516d605dc28885aa804715342af856f229e0b144808333030e008a0e2c303240e15d497a82b50abe2daa0bacb9f1eb505966e381e11eb9013e5fc874d0fea0a6200acef71f0200546d28165009e38548c08feb0e22404c11c8408802b3854019804f0a8646047f58711002a06cc8098ec903c208e401b8f39194a317a0b2ce77009e00dc7c185010e223fac8c08e14809f385402780371f05013e15c8543038a39dc0b28f1d01e6073412783ad046a44cc2f482771d920c0c0228da51216013c0ba81f10636481c4ef80c906ca40a20e6c1651e3a071473b80390a863ce412481b70e2a1c9c3fb89051efd059612181c50072150c0db87150e4e1fdc0e687190dd60aec0b28151032a17ca0b2c0390a86090c0db87150e4e417c2ea85850e0a1f3c0b285930b423f6a0b2c543036e1c5c3e58165057e18020e6c0390a861c3a0e2c585011a092c82f842f08ae05240f885010e2a1c9c3fb8f7f0572074c0e281cd1e3a038c12e85f5219907362f588112322093416f8f390c5a3df49728a190e5e073424a84930506141c2828162838b092c01c8543219a052428087170e761c6c38c871104960ae432b82e50552071418888311eee0c7c248883e838b092c39980e31fee098c2ea86cf0e120714025855103b23b22154c2b91e3a219c8c8824d04c60aa479c41d38a021c44399830306120c1c16d82d71e72074c22bd0771ef5074e12588111e3a038c7fb826304ca3b2424f81d2885f140401c917e848f4344435423b848e08ec73041eb84a607aa0e1c31911aa0c641b2837d0386291c237842f1f82115c6e9442f8a024094217446f9ace3a7c22bc1e1000510be2148f991b92078490d441780be00d420e84351ec901fe021855b00fd100e24081df0ef90ec627c842081070224041437192a2227a1b6c9c508d2273219dc5b71361004600c801100fd0b9e1c7857a8563142c286868925a90a2612f8408845f21941dc422787ae237a0d5c37106f23d120cbc5cb25510636103819e817f02fc40b4185806612b20b2c54317b904de299839f129d03062a58a5f030a184488885390181046e057859f0ef6436201bc54b006e172c2e6857705be)))) (q (q (q (ReplayFast.packedGroup 6 0x437c13b887b0032122455282f9093a00c2011c05d0a92003c01c8043040e16f419292fd21da1d6c1218727010e1f7c13b8022810f3b5c7b389a880bb0c740218207010a437c00d805d0bde0c7404290ed0472173c2e585cd03410176103831d008602148fb85ef0b7a0d9493c8f95239e4b7c623803103c225142fa81b08087083c8e6804311aa43b400a404391aa005401b904f0b8e0c943ad87270b7a010c7da8f671e11010e46a8015006e413c2e383250eb61c9c02e85bd0496090c01180870086484a043c5bd1d263d9c728405d91aa171c00a85bd00ba3d6c05383d880bb235400a805d049243b202ec8d5002a081c871803718a23b62028c5bd1f6a371c4058f088063171c00a85bd1b8a371c2568c4724da160c21284371ac636e46df8b831b85003e0c280310bde003c11c8249046617ec70380f3075a06ea007c00f00a22b040078549063a171c0db405180ba354c2f7800f063a10c421e843707fa38ac6ef8e2d23fe381c05488e71c3d00c601b8e3100a2003c0438d5301c602a40188e1f0e3247dc36f8def06ea062a071c05100f205ec1084087806e38c402ec05d049207aa02ec021010e017401b8e31001e0d9401084d9086e14a4716405d806e38c40078ddf046610f40af836509b1014601b800f00a238ac0728e1f06d201746ef88db1c610176028800f01ca0c74173805101ca387c0f8805d1c5637bc07481dd01c629c2074c00f06d204843b58721087e11043af8e29170e44142188e3081cb0144715800f01ca03a40f78431030907be703800f1c56354c0f0820881d3039470380511c56003c2b08385215a38c42188c4281cb0394022828f02f503960288e2b001e354c1bb854905e637bc2b69047158638c42fd933e81c70e946a940a986d613da028c051070215ea028ce1f0af60d9401b838d1c62354c02891570152381a02cc04300b102a67f48e31001e236c6ef400f801e38ac00f8ddf006e38c421a800b1c2a23540298d5309820012007c0371c62002c70a800f1c523fec1c38ddf14521c443c780e4801f3854718800b1ff60e1c46a8b0b1bbe08cc6a9800f002628a48ba87110e2e387c3b1871d0f96038c20892e50bd610fc22580f100ca37bc2a8855d227240b413180a9046e10ec81880e91c59038e1c38b0b001e45d470f87331ff6377c2a38dfd0baa274471787fd04c638b403a8e230b061cdc9b38dee81530d9400f8ddf1c6238545858013001628a4388878f01ca38a4054908f0a5e0192054c01f1bbe38c4005824b0a8e10fc0548dfd01c645e2054c00b06ca007c6ef8a290e221e3c70a871904961c5c3e580e51c52465c71788d51aa62c2c00791751c3e01442a687b50dbe3fc423192e5091607bc71183b7074638b4946865d055e0d2c55a84c70ac6145c28e85d1015237bc22983c5239107be24591a51bed07ae1d28e0680b7183c02d417d8c7e05f20efc4c9077907560e5857a83a73594068865e839b29dc53783e3116d071624183d483130f7c37d417f914a230446c831f11a1056e3a98544823f04bc0b940ef81de03fc74284351f3503fe20e841b03d903be7438f9f08523e6204dc43d084a3a32034c5cd063615c40ad4025874a0094722806901361f7c10382e6813703fc13e913104e60c6c1734069868a15b492c861523ee0c6407f856500d223fc4fb8509032212543dd40698ada15940ea8069103e0c6407f82fb092603bc04d82fb0a3642ac166906c81370c2c15b405583d636bc6ae84351b51009604d811f0372077401283a500a905d61c883ba80ab36a498e8886804b2a140ee81b9074a21a417e88871b5a134c21d8da11b5600542ac8055004a15ec47f836502ea112c2514175882246b46c481d31b4500960ee84d31b42156418780151b5a172c2e6847702ea104420691ad1b12122c6d185d50b060f0c012417583ba172c2e6847709a6368402a85590372112c18d849325ca36242ea81750572199c83682c50caa15e42c583650dee368a0bac30f044616142fb411f813606e420585e10b0206ac0ba81cd17be172c2e689fb0389026e0ee81b90136047c1b3817f006a102c2f0843d09a63d320bfc36502fe057c0f5417f874a0bf4269862903ed047e04d817f008206240ee81b903de077c1d2857b05fa23fc1c0811e83bf01040ef80ff0632177c83280170ec21c6c1dd81e30bae1df480941ef808216f42e585cd03de177c832875b0e4e322c12b41ef808206240ee81b9074a0bf423b84d3023f047c21e8d6b1ad2357c832855900aa31043ab83c30ec60bb46b0411f808236dc6eb8dd50ab201548328c410eae047c3b182ec82ff026c0dc8035081617840d58175087a134c04285cb0b9a05fc7a689fb0bc631041e18f528137077404d8bba83d7077c346409b874a026a0e9c5d50ded07162b482bd0896147a0dec1db1af506ae545857b11fe06f40e281ab039b17841c68bde838b2a2c0de81ab006a10f40bf41bda4c6104489b908e83570a4c13082cd143105fe2f0931b071a367a0bac03500422f7c21e898680f3083c2bd802106ca0324102817502fe0c7400580791d26358c2a1880d2052390402891f71d0501e60bf831d001600840ba86d1019201e46e28d53250a1c6437591dd0ffe36e46e183b7126d01e61b280c9006e18c403c417f802a0d94876823902fe4bf20bac1750472) (ReplayFast.packedGroup 6 0x9d443e868906c62c34146408b8a0a11f42dd4087856e0002039c83b06b1013e62c8e048057036c3d8802a8003083c105837501d600840008b97009e01e4107808b245214da000c0eb172e01cc07580fb009e01e41078087000205541c3835100bd00060108073040a0d0497a81490792437c010804f041e032405a80010dce1bb437586dd0fb61c6405d8c811af203642c2853f0b2e04642fe882a8177008406492851b3a2a4476240b5804203246a68e0f25fe37a2043c021040a0d0497a80870792437c05a88df0ed9021e07d83bf09560084075804f010e1e841c78463079e3b2c0aa407381d6039403980fa810f008407580e50192018454a8227010d01de1258f4280e704ec01082050682013c8048089065635245cb813b05ca022405d8021019200d403981f5044e01dc0f3822d03a103ae107810f009e01e429b80fb02420eec1df820501d608e4027811f0fbe1e84619819e8243013c072802125ea03ec1958387041e4aa4075805f0e6a07d410786c30756064c2d541198042032464088df17ea35e2087c0eb01ca03ec027820f0276043c08c8555233e402208cc04f0906046208fc021019202d40474119809e0f52087c0fb01ca03ac027813b0472043c1ea80fb01ca08e4075813b021e013c241410f80424bd405d804f0aa614542e48ab109c618941c38214820324744e78867130903ae07280fb2686013c0108ba300f2083c1f883e10fca4bd416e80eb06560efc061900911ed03ae1ab83ab215616e2072c0e505be2e5a072c2e301f6039416f83cf009e0714171820f0c46013c0aa80eb08c6155408040eb85c600841028089041e188c027815525ea017c76584ab077e0ef4195837b05a603ac0878553156209bc915410f80f20f84107895f021e19ac1e9410fa14e2b4408e410180f20f84990933281cb0b8c16f808a816b0084064806101ca02d46408c2517bd03e62a0813881db008407640f391ee24e2027c04f0042069410280ed86820e22043c087016b01e4010880900061db202ec5e10b02102c07c8100809f017405a80ed041600844a287e525ea005c87780f308c624cc4a3892f0bea013a079d0ef00be043c13a935b18a613243448933128e24fc48783f708b903b649b820f128603cc4a286af0d12423425592630c2e082c01090ef040a4a84264932325ea251c0ae86e1128a17d40d1832f1261039601080c9155a03b205ac05d1275021e0108aad010d0176107802101ca0eac8cf9323094e02d402e40f380424bd414540e5804235e413a868904161b2459280c901ca4bd45b587e511be320404683b926b600e44f3823907ad03a61e589f481cb09d43448021041608140df87e501b2083c2bd8d790a7e0d9406492f511be320422f8c2500a62f7a071c2eb023d036601b931b037a367a065c371112901b611d8b2e8083010432e843700d902a61869015072d029e412882881433dbc1218f18813f0a7414f409b840e308a047cd4d1bd2409c70740879e8200840648d9d24a63b12037c33b12310026046854100120d3a036c3d10fa1014602882dd0086083c10682e32402183c60f8b97040e017c2d58a59037e123c08e4051871a0362021c0d9041a01b49a1820d00a2010c036820f2216427419a8c1f154a0eec05283bf0a4a14cc10c860b0fca22cc5cb8261092e0e0c566406d8086083c19a9255092e4e1402f806d00de0ebc248822e80df15c42b7820f066a010c412806d162e0c6c24b839100be1afc80e803724aa307c028820d0d0210e484e83b50bba17842bf8865123e31cc01a820f0b7a30bc1c987510e8e027c2b3926d049612b47a0406d80a2148a02ecaa5002d01461c580d8809b0c6445940438ff20e142888179102d00f604d87a88063081c0cf90b0804700dc0078023007218c4005924b0e321bac018803d029e460c784824b08762c0a018c00f0046002c01b863124961c5439380310b7a3ec47b38f04807b005446a801f0da2002c01885bd1d223a4c36581ec8063010c01884ab041e16f40078037004600e431880150016007c0d98e931ac607b438887190e2a3fac3758727201a3a2c1db8075232e3a3474783130836174c26e8e51041a1614046924323021c2c148865b007a295c2d2935904361d242ab8328807b22bc08c80a08063010c255800f006e00f400b80511a1e37147da80230c62140400a800b0e221c641db8feb1fe21e3c3758fa115e60c440a0808f019e032c0a58031044205cc78387ad0f021d0c3db907d234a31642c3804d0269014600b800f0b7a008c00a800b076e0b542c185851dfd01361e39035085201bc8b84031809a037c36240238062008c028403180a200c4021820700ba49b43ea91f703b1017602880310b7a003c4a2805d24da3a4a02ec54924961c54393885d0bea1652028c03700620c74021820703da371c028836503ee0ddc8e791f71f5e3b640ee885d084e11247d44031863a010c103820f006200dc6e3805106ca07dc8fb808505f247fc1df403180460d948e7806d00ba17bc18e8043041e021c623803104b24a649a981f2810f0c742f7805d0046021c1b291cf001e00e42de824301520ddc1b580a71e523acc7908aef03ba45dc8ff885d0d96230a053c239014e495a054c239008612742be80a781e609e40dd408786ca4db48e78043040e083c25491f70fbe)) (q (ReplayFast.packedGroup 6 0x13c6f94073811206a40c1405d807a0052026c037074a125c46a8015171e1794623402f8ade00bc1c3838d010a1ddc1c085710ade0a943138098805f15c410388e1009a01740428053012e00bc9c2929700ea05dc0f3845e805f081c0df801d004600bc10681c6805f081c470805d010a00bc196807a805f013402e820711c202140178571012e4664029856f016601cc10381bf0b9a172c1188261088e091497240b3840e23845a98084812f081c470808500a606fc2b8801d0046219410b845b08b204ac0938037041a071c20b8097080e079c1d3807a812f0cb410a405d809a081c0df85710ade00740118043002223541c280510b9a172c01b820d018e05ec11881c700ba025c22c82150d220efc12284e0812f013402181d911aa17341c285710b9608c400e82070022031c01181bf041a071c01b805102f601742b8801d0046104c1cc8214809b15c42b7804d115a01442ad404d840e2384042804700a6013410b81ed08b2079c1d39160809b081c4708085008e2d4c96881f3213e187c059401d809a083415b82df0ae203ec2d6801d017e4e1404b851102ee05e451280b50c3a2c8a05ac531016a139205fc04d041a0adc16f80bf108e402400b40bf81f6013410682b52662011415b80bf0b7a014c40b81cb102a35240c08179030e13a42888531016a15fc1d485ab05c208e406b84b101fb12b47de404d841a03ec02693850ae216b407e85ab0b6a17b423b8531026e0d8207ec0fb009a15c42d6805f07ba2e5c9a183bf003a014c196861d02120822026c0fb009a014c40b8815041a05e403a83b70a2211449a183d4809b16b400e80fb0ae203f41c28815006e173402181d9017e01342288231043101362d58569009a017a07ec61d010903ee03487f8817f3fa42d6801d01ea22b409e40b58ae214c4119839f00a60eea04cc1a3063501a600b8207109e0b3412682dd0b960c0c04c83870ae215bc05a86bf08fa11dc034840d0a620e8c11e40b5916a05ec336860901fa05ba04cc84f006e0e1c1b2849701ea08e454282850132093418182b504c6045a04cc97301ea125c1c38049070200dc13886bf049a02fc5e582ad04c62a1411c85710ade0d941478023002e0eec1df80a5221613241c885070dc2021c2cc827d0131021e17e80ed01a202d404389d30cfa276c48f86ff026103b608780fb01d60c7c07640f5841a113c07a4117a1da06dc5048bf081eb1734062856f0ae2125c7fd8085022e05140ab838101ea058a08bc117029903d607a8607045d058e5e5877682af120c8858016828b031424b8ffb010a15bc2ad8144818b083406282b7049e0ad4242848911c604b42b1856502c6055c87a4163818a0adc12788e30ab60c8a08bcc0d0b5e22ec140848d235240f2062c4971ff602142b1936d090a122406286bf022e02248d4907b2216075c1d984c2818b158c129901126ce49ac5b680c481330eec2938099037a2aec0b1417f830e07ec5b54001800205fa034c82500d106260008188839b00040e6423f800216ca09bc825026d02fe41280be847b2094265423b8002481a11bc0010a9d071e00081c6846b000446b4233904a13aa092c001024908c64128422845f20941ff422d8002214a113c00118d1088e000872284430004386421d800213ba085c0010215086e00082f4842f209419340c78002031a0cec0010339085600088dc8423000411f420f904a2b52105c82513e1082641289e8840b00041b941f7904a20b20fac0010d3d07ce4128464832720940c940cb8002032a0f7c0010461024e000809283db209457a41eb904a2dc20f3c825117907660008c1e83a3209462641bd904a2c5a0ddc001100906ce000827a836300045a641a980022c820d2c0010725068e412864a83430004970418b80024b0a0c2c001042105ee00081a882bb000444a415b800222720aac001117d052e000888882830004446413b8002224a09cc001114104d600088c08243000446c411f8002234208cc001119d043e00088a681f7000447e40ed800223d2075c0011189039600086aa81b7000447940c98002228a061c001113502ee00088968173000444540b78002227a045c001110901e600088a480c30004447402191320006000892905ba0082015c34318350086010820b041e00ac1ab80790a9a022c1df402b926e00860158001041e467c2bd836520ba082c49482b504c608e40008259049a018401090ed016b38746ee8dfb1856316a010c2390042000412c824d00c22a5406490ed18b61c4438c87330dd634247728e4f13a23bf2015c20b03ea00ac2a68078810f07746ec40798002008497a820f056e0ad412683a0805700ac86380fb00020084147820f071e01e410287a11dba24a415a816925ee278461f846c80f30084000905d051e03ec1c780b7016a009401590c706ca021c97a80b9069a08140008929056a2dac11c861721da000414780790042083c443888108da110c97b89e105de1f74356815a81730004147820f105502d600080b5056d02de07d80210f420e3a05ac2590001022e015807901862502043c00105be24a2015c20b034a008405c802b211a1a2497a80010a5603b45b5402b802e03ec04380010042093415a80b5094e02dc1a080b9264609640d2820f0992022c56e8357005502d601084a7016e4bd405c9323041e) (ReplayFast.packedGroup 6 0x1ab486e863f15061d2419085a7022900e60008023003a011c02f80cb01a2380c70283c306da270a019c001070e081c011801d0082017c2d5873511c22354024400d802e0004011801d2216211c10682e3008200b2000c033001a00041f94033841a2ca400080330045004e2de85a31f461a9c780400d92e6417400b8013077e003401c821d0002122412c82dd05be1cbc18c4013802e014c1db8039043a0004244905d00ca25d458585cd0b9610842af80130a31014e0788053001a00e410e800108e2008c156819d051e1764031823504360b7c97785f50311014e126800c8073003437c800100a6122411c85bd1aaa374401c86a71b05014e0008470801b3f9410380010912003400088e1041a121a006c20d001a00045cb83f28093021418e80470b7a35e446f85430046208c640400d89da000410682b724c6121a000c20d009202c4024800102be1afc00b800d225616b4459821d0b12009c04d82b4809300040af8017001a01249c280a3116608740638467004e0edc15b91d71b510126006936d0092014c2424049802e1afc00680c50002057c8e7936d225616b405288b3043a121401381c1056a0adc3138049094a0bec16782c7052d00060af800d26da00dc011800100f20274062848500a6074a04ec07902be1afc00b800d006e442c9c28fff014605e40638817076e02748b940798002057c35f8017001a473c01b912b0b5a008c2de909f25ca0af405880131616177c02a8d490806034435381e31be900060af86bf002e00348e7936d006e44ac2d683c10046442c05284fb0b7a0fd43c6871b00f202a484f92e5057a004c0938b0b07760e4400080b1032620e402a853d0fe60de49648481036d02c635f8017001a44ac2d682bd00262c2c972815f09a607544718084815301e427d85bd004600341e083f50f0a1d643c6871b0dda07bc0af936d006e028c06280531aca197c20582b7150a08e480985350be63bea029c5ad06b6014c06a83168147114402980bc80f307bc0af8017001a473c01b912b221602940638485081a01e49c283b7044a02762ad8318801b083400680a902be028c01186bf07ba0274348855f0c4e0f6c03288ec813b005c35f8fff02ee4e1426480a307ba02a40af91cf26da008c052831b013a195447680f10fc1003624280f3001a0dfc05840f3a6da005c2af862701aa019414a9366801b005c0628485014a0bc4054815f00460c6c058809d025a113415a800d0222087206ac62703ee0ad40f240b18b964db400b86bf06360274230849b0776077c2788b0a813b005c02980b120e901e609a80790242047c04e81188153005c8858919041a005c885810b014602944d28b29131e26c44d792b70bea12fc09940a388c6119c05180a900a62192054c4630152005c23380a320ae2ca49c284c9221602949728bef17320ad420c878b04c1028e00b9057270a057c1dd80bd0bae2e6415a80a2817b401c2b586d48153005c35f84631ffe05dc0af846726da2d7c032883d17222a92049c5bd1ba235546dd8583230d023e0d287510e0e054c87c914280f716f407e8e9d04963efa018c037040e02142b187df0d2a0c6c018828301ea098202bc5bd008e00d4028825124da3dba028c433008d013e11181cd0442024c0d888070c322d5c4388b54808307bc5d183e301e500ce5d183e903dd00b61f9802f0389003e020805f006e384401380331c1e150c2a6802d1ff60e1c01a824b00a206d438887151fe21c9c6f98c8b23aa16f432e8ab91c1a023c00783b707ca013a028c0371c223fec01a824b070e009c01988df050e16f43538df2808300dc7088e0f1c0237cc02090ed11b6383411c8edf006900b6707854d11aa01ec85588df005a003c0298e0306de01ec2a690ab1bda150c5264047804e00b402b8037015216f402880468153125c02f80151e86005c1df8059006a178403b864103763cec16e82df0e5d011e7008f41006e011c01c86a71dd5015e0168027006e010c00b8e0102be0e347a0905726b606140f88eeb20be011e11c882f00ee0acc01a403b849600d2016c8d5004f3654006cd4d1b3a35f401d8d9b001a00d40a7811310ea00b2006c0271b1e36742a18d7d0b0a00ec6cd8ffb001a017c6cf84fd10ea10b43fb90cd147a1f4c3ec823904863fac3da85db00a6421c55a8d971b2240d42e9873722421d0201dc0271b1e00ec02382551b0e015c01a8d4d1b3a09041e6405788aa011e05480271b1e011c02b82391fda025a02bcd4d004e363c02b8d9c815335340138d8f1b3a087c02bc3cd007702f46c940279b3a0c74013802d801a367a013cd4d1afa02346c7803b0bde00b4527802701f602140f881850596286404b90ed0d4e279c1f58d94805b015c6be8d8f1a9a483404685850a8241fc2b99079005a1b4c3ab875b032a04bc7f5872702a2490c8ea8701015a1684354912920820ca406a85d503f2155c1f580a880af49b46c740279b1e353402b85bd006e009c2b18d9f0aca49b401a8d7d01f607c40c290df05ae0e7207dd24320be1cac7f5875f0fa62adc2fe8c1a80af35346c78d7d0076150402b84e70d4e052411c8107035d028e051808481af029400b40998d0e0262063c01d00c5003682e800c817f0f9c6eb40b583460912059c1ad041d02663498604812f216c33140758a86404c20f90cc809f))) (q (q (ReplayFast.packedGroup 6 0x42ea016c2cd028100863a587cd003a022c0be815c803b0b8c09c82d9004200740ae40218042069c26b80168043057406b813905ba006c03080470bfa00b401084b3034221fa016c0d702720b74016404781ae04e431f82d1028100b605b802d05a2050400d80810172005c475809523de4d32016c2d1028218fc03082e9005a1aa405d8017016e17d430c8047004244ac16e813b0342167c1648050808f12cc12387ee803b018406184b9214611cc05b401b8036007416c8958803701b406b8961003601b406b801d12b2183c023896a80a3186423492a2803b052c0cd806d01ae25ac031807f003a4a6c02882a3125901fe03680d712d901b64b0806d12b2020c00e8051216a259a036c07f00da0b641018a00810701b44b384b901060b6c04240839912259c25c806d003a256404182f70191020e4b3801d12b20b8c17b815480ff01fc16d807f12ce020c25c806d010b0b64502408383e2004c036808305b20322041c01d12ce1ad4028906680db01b44b3801d00a212ec43c406d929201b4101895912ce066400e805109760d243e2875321ce256486e815480db0b6c4b38199003a014425d83490f8a1d4c861895880af0fe402b401b8112006a02dc63f025e0bac02d826b04d205cc958405b8c7e0bac0ff805b0e8a099c3f1403f804e00fc0af405b832a0fea028c96b00a2052a02bc79b0f4a059a028c085002e01b4028805b2256015c06b896112ca244c4b184b512d901b606b89591092183c33e804781ae011c4b6405b87ca257a02bc3e512be035c1f5807d153626c48958a9f00ae256442480890802060c54e405787d6035c4d88051140612dc550850e80a31adc17483e512d6014400b935b00ae118c23e85bf12c6186406b896d12be4a6c89583550c7a259202bc96b0d6e035c9ad846308fa25b44af929b12c2258c8958619088a2592028c3eb12b5011e044818303524a6432b86af008e080c147831505de168423a805b002e069c0b584c91226258c3d38964808f02240c181a92532195c3578913097e065404182cb0406255c18a863f02fa04bc2d080ad10020cbc0b686170642255200dc0570306006a01fc03f06ca01440478e0f006a01ac0238b870ec21c6c3ab8feb0a02136477980bf047201b4046809905720b2c03f81e8813307648ef403f86ca0144035804709b2023c01a8b870ec21c6c280875b0e4e1d743d186ed0a9200fc18e838d00be005c0268037077e38442558ef518363d9c83c85b11a121aa42df872d065e11e430c847a8127490c16b807e80b3005c02c83be80a301ac023838d00be0144218842b012601647b6409380d60e341448050811f050c4564087892246b461d8533243102164b3814b07da007203fc1f10025000600089ac80f700040d54079800208fa034c00113ad0196000894280c70004150405780021cc2029c0010249013e000822c80970004113404980020c12022c0010409010e00081f48083000447f403980020eaa019c001215500c60008574805f00042bd402d8002056a011c00113e50076000896880370004559401980022672009c0010309003e1cb875b0e4e1d8437687571fd614fc9068c252302460c8ea80cf22510036000823a800f02b4055879480030834000801700320eec1be800f20ba01a4003938509921afc15a82071846172c2c48571056e14441668177095613ec16f8239008a0a3c006802303a247f45b58d490dc206e430e804b005a006c077801d0786004c06580ff01a2389200ec00100460d942de83ef0f061e343b1871b068e144c0db401b80360072016c00d0216024c0748c730d5a297200dc00d0216008c4ec801b005a034406d930101d500b62de83311c6d006e006810b0046032c639801b123d0076006810b0046004c07680e918e6247c3568a5d0037034404740198002005c007905d00d2001c9c284c90d7e0ad41038c230b96162415b82df0472098c022828f001a008c1b28391076e2a54542819f23fa09343708087022d001e000856f001e417415b82df002e011403482b5001a00740bd8207000e00640c5856504222c8c6a485310afe006c1d1816909c210142d5807a803700042b7857105be003400b83bd016a138200cc00f056e0b7c003800d02f6064412c800f000215bc2b882b705be001c10385cb0b9a011415a800d002e352430182cd005a006400d814703462b1c0f5402d80020adc11c8069056a00342de90df18ce2c8c2708c23080a14c42d5857f01f9001e006817b000241740228069056a0a3c2b78571004600740c3827f025204b418d83630b56068c003804f09c20ec2007c02f0066005c00083bf0776003400e800f005a1aec0538207099e00c4035838d00fe00440238035006e0ed401f857f00ad00c600b8001077e0eec042818d179a47dc619400f802e00041dd8571001a008c00e8365008602140e4818d08c600c411b80d1001d00ce00b8001005e0eec2b88023003a2e5c0208043006100be0008571002e008c00e831d070e0df446a8207006602949c2802f076e00e45cb87e503de22cc114860b009225144a389390bea18d2024c017000200cc35f831d070e0df4052802f270a0edc01c87e5040e2e5c1148531001a15c428882cd0c1610e4206814d116607bc27981770216007447b8415015e01240e180990b19012609780e918e6) (ReplayFast.packedGroup 5 0x4b94008801901ae12f403483eb01d90046014801f00b200c411c815f06ca43b41d2803700d600fc018823902be125c0088017070a013401c801d21c644f45528044803b076c9a28c451c7e3b3c6f58ed100f618b403a865904ba1fb400e80230cb6038406f85d1019a034c2df835e8063102400d806b074a00fc01b82c2805300a40058065003a00c44a083ed0e6a40da018c02900ca035c4a386a9003a002c0cd801726b200c44878033127e019c49d403380ca0074264912b0b2224e2018c00b003a019406b89470d524d643a587cd00c2251449d8165127d00a616d8065003a00c44a083ed05960b5c0144031802e1b0406b8675121e251c25e82d700a100860208365003e03042048a850036052454a816105b20b445cb91ef00be039c115813f064a0d3c3ae808d0f963b8c77a88131de5007e2a680310abe00cc020819700fe00bc1c3837d11aa0c7401b801f003601740258053059601cc010809701ce0e542ed80d1067a0392029c8d5005e0df41c3807f0a9a065c01880410066157c01b801f00960c7400d805d0016004c04f913d00f2017a025c31d0036017482b8013172e44f4100802702f205fc28686db1dbe012c068803526b606a200fc0370a9a00cc01c8031032e01fc017838706fa0b3416b82dd05be002c009913d040202cc0bc81870fca0f7485285ab0a1a007c1308213232200740808417209a01a200fc7e5063a007c02980e880ff0c0c03f80130a9a00cc0cb820080a7002c08586ad05fe1d443a384ab00a6012c2648081122a24843f789228103007435682ff0ea21c1c3a6873900ce04344c4897913ba219c071826d024501fe15b801303f6061c2a6824d0062453c2954067a1ba1d443a38707097e18f4180886d0852019a037c02104260b74166806e80fb0b0c02f40738abe03dc0ac4071805e3b7c1c3809080db29ec52a406380e2007202ec01f171d015e1c0913d00ae22cc0294057870244f401c8387006e005c23e838d07760efc55284d7010e2c4c02e801983a60072005c00b1336006402b800b25f2267c00e88310cfa140c3df84a125c61f3c2cd859d0be217d42fc90170b89015e00c805707da007202bc99b001700bc00c8063001601f400b912b0cfa267c63989970bea1aa430c862f13321fc425980568017264c03189330d52005c00e83e50016046c18e817480c7035c4d04061899a035c33a83bf012a1a1c16e85db095d014600d8089020e060a023c0dd014100b6161803b1edd0086130811d0035007600e804702720084039815c80430b5c016804702720074045806121ba008405b404781ae030c16d815d00c202dc00e808b08e6)) (q (ReplayFast.packedGroup 4 0x3b8a004c001006e0472000c01f00120c0c0008253056d00260008253005e01c40108088800b00440138a950052001446f8d79001e3202000c0370001001600884f517bd0006000830316c90006002800106ca43b4008821f058600b401a824b1c2232cc0044005800a006c0148a8518b6000e3888feb00050016161803b0ff500060088001043e0b0c01a802d049601dc7088cb3000a01f41bb800980123bd2002ccb3006a001477a806300110016008885d00da13fc205400180360004542802905ae316c00987110e3207c47f5875f000a00540f080630bc22e1a00ac01100aa311a002c011000e018c00240079a9e36b49218d7e800b0b5c16f806e8003000400d8a8518b61c4438c8feb0ebe000c00b83bf156e2a14008801c8007000c0f08e011e82024c77540038022353c6d680931afd000600c91a7002200640008d5d1bba39fc0018014800300640008011050a2a140da87190dbe084c00a80070046000c70e921b1c26001427f86528047386c4e48efa800f2a140da87170e761c6437587111fd600440138ba11a9e36b46d78d7f0b8216fc015846b2302460c0038659032a1f8c433805b0e7e0a9c31581708033005c1df8011050a2a140da87190ebe006455b801d8776175c01e8d650a6a197a00cc01507760e4402184c909ae) (ReplayFast.packedGroup 3 0x170022007c54a8007005e0d940148001047243b401b8a85000606da000c0070052007c01783650002004400d80090206001400581f104062e5c01b804701ce08ac00785c301f1002e00d8009009e203c86f40058022036412182490009001e01783651fca08e4876828f00220c0c12c825b05ba0b3416f800d0016352430181a503e21d443a3801f150a06dc3888feb000e00a429581dd0026073c0208039002a009400c83bb077e0e4425584c9031d00660fd8303009206cc0828c670ca900560fe81fb0072015c1c083bb041606ca009c0110bee3b3c9218dea801f000406e8ef50486))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28150 : (runProg 6 (evenMask 217) (s28150,get4 s28150 0) p28150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h38 h76 h84 h86 h88 h94 h104 h106 h116 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28150 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1181 u85 85),Z5088,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2105,(R Z6098 u70 70),Z2105,Z2105⟩,⟨Z2987,(R Z6972 u70 70),Z2987,Z2987⟩⟩,⟨⟨(R Z189 u76 76),(R Z4714 u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1381,(R (R Z5301 u84 84) u124 124),Z1381,Z1381⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6348 u85 85),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3242 63),Z7136,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z455,Z4894,Z455,Z455⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5781 u124 124),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2478,(R Z6631 u104 104),Z2478,Z2478⟩,⟨Z3451,(R Z7463 u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4992 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 Z1852 116),Z5875,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2701 49),(R (R Z6786 u85 85) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3688,(R (R Z7752 u104 104) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1259 u17 17),Z5167,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2142,(R Z6142 u104 104),Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R Z7008 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4750 u12 12) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1409,Z5550,Z1409,Z1409⟩,⟨Z2342,Z6456,Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z7166,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4915 u12 12) u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1733 u38 38),(R Z5802 u38 38),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6660,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3505,(R Z7598 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5011 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1901,Z5989,Z1901,Z1901⟩,⟨(R u63 Z2815 63),Z6839,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3726,(R (R Z7801 u104 104) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4106 u12 12) u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1296 18),(R Z5225 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2191,Z6246,Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R Z7061 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4849,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1471 u30 30),(R Z5637 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2369 u38 38),Z6546,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3300 127),Z7338,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1785,Z5827,Z1785,Z1785⟩,⟨(R u49 Z2547 49),Z6700,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3593,(R Z7650 u118 118),Z3593,Z3593⟩⟩,⟨⟨Z935,(R (R (R Z5028 u12 12) u38 38) u76 76),Z935,Z935⟩,⟨Z1977,(R Z6023 u118 118),Z1977,Z1977⟩,⟨Z2873,(R Z6864 u104 104),Z2873,Z2873⟩,⟨Z3762,(R Z7848 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1338 u82 82),(R Z5273 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2241,Z6291,Z2241,Z2241⟩,⟨(R Z3200 u30 30),(R Z7105 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4872 u38 38),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1545 94),(R Z5756 u38 38),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2397 u106 106),(R Z6576 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3359,(R Z7397 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1815,(R Z5847 u106 106),Z1815,Z1815⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6740,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3641,Z7674,Z3641,Z3641⟩⟩,⟨⟨(R u18 Z984 18),(R (R Z5044 u12 12) u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2038,(R Z6066 u70 70),Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R Z6895 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1216 88),(R Z5120 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2121,Z6108,Z2121,Z2121⟩,⟨Z2991,(R Z6976 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4737 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1390,Z5418,Z1390,Z1390⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6411,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3249 127),Z7144,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4899 u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5785,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2496,(R Z6638 u104 104),Z2496,Z2496⟩,⟨Z3460,(R (R Z7473 u85 85) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4997 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1859,Z5931,Z1859,Z1859⟩,⟨(R u113 Z2738 113),Z6808,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3692,Z7759,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4066 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1265,(R Z5173 u106 106),Z1265,Z1265⟩,⟨Z2146,Z6148,Z2146,Z2146⟩,⟨(R Z3068 u124 124),(R (R Z7016 u70 70) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4763,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1417 u12 12),(R Z5567 u106 106),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2347,Z6472,Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z7295 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4919 u12 12) u76 76) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1737 u38 38),(R Z5807 u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2528 113),Z6672,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3519,(R (R Z7616 u104 104) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5016 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1911,Z5998,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6843,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3737,(R Z7822 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4138,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u18 Z1303 18),(R Z5231 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2217,Z6255,Z2217,Z2217⟩,⟨(R u127 Z3154 127),Z7067,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,(R Z4859 u38 38),Z353,Z353⟩,⟨(R Z1499 u85 85),(R Z5710 u106 106),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2376,Z6552,Z2376,Z2376⟩,⟨Z3320,(R Z7355 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z671,(R (R Z4952 u12 12) u76 76),Z671,Z671⟩,⟨Z1789,Z5832,Z1789,Z1789⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6713 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3614,Z7655,Z3614,Z3614⟩⟩,⟨⟨(R Z939 u17 17),(R (R Z5032 u12 12) u76 76),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2015,Z6028,Z2015,Z2015⟩,⟨(R (R Z2885 u24 24) u52 52),Z6869,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4606 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1345,(R (R Z5277 u38 38) u84 84),Z1345,Z1345⟩,⟨Z2245,(R Z6310 u85 85),Z2245,Z2245⟩,⟨Z3215,Z7110,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z423 1),Z4878,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5763,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,Z6587,Z2401,Z2401⟩,⟨Z3375,(R Z7422 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4976 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1820,Z5853,Z1820,Z1820⟩,⟨(R u113 Z2634 113),Z6744,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3647,(R Z7680 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R (R (R Z5049 u12 12) u76 76) u124 124),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2048,(R (R Z6075 u70 70) u104 104),Z2048,Z2048⟩,⟨(R u113 Z2956 113),(R Z6920 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5152,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2133 u106 106),Z6120,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6981 u70 70),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4742 u12 12) u38 38) u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1395,(R Z5466 u106 106),Z1395,Z1395⟩,⟨Z2326,Z6430,Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R Z7154 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4906 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5792 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2505 u104 104),(R (R Z6646 u104 104) u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3488,Z7569,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5003 u12 12) u38 38) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5951,Z1871,Z1871⟩,⟨(R Z2775 u22 22),Z6820,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3699,(R Z7768 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4079 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1283,Z5179,Z1283,Z1283⟩,⟨Z2150,Z6155,Z2150,Z2150⟩,⟨(R Z3093 u52 52),(R (R Z7021 u70 70) u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4774 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5577,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2352,(R Z6488 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3270 63),Z7320,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1760 u106 106),(R Z5817 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2533 113),(R Z6682 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,Z7626,Z3542,Z3542⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z5020 u12 12) u76 76),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1920,(R Z6004 u104 104),Z1920,Z1920⟩,⟨(R u127 Z2846 127),(R Z6849 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3745,(R (R Z7828 u104 104) u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4370,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1318,(R Z5254 u84 84),Z1318,Z1318⟩,⟨Z2224,(R Z6266 u104 104),Z2224,Z2224⟩,⟨(R u127 Z3165 127),(R (R Z7075 u85 85) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z366,Z4863,Z366,Z366⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5728,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2383,(R Z6563 u118 118),Z2383,Z2383⟩,⟨Z3326,Z7361,Z3326,Z3326⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4962 u12 12) u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1798,(R Z5837 u124 124),Z1798,Z1798⟩,⟨Z2594,(R Z6722 u70 70),Z2594,Z2594⟩,⟨Z3618,(R Z7665 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5036 u12 12) u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u104 104),(R Z6038 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2914 49),(R Z6876 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3791⟩⟩,⟨⟨⟨Z160,(R Z4642 u124 124),Z160,Z160⟩,⟨Z1363,(R Z5288 u84 84),Z1363,Z1363⟩,⟨Z2253,(R (R Z6322 u85 85) u104 104),Z2253,Z2253⟩,⟨(R Z3224 u118 118),Z7114,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5767,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6599,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R Z7429 u85 85),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4982 u12 12) u38 38) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1827,Z5859,Z1827,Z1827⟩,⟨(R u116 Z2685 116),Z6767,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3663,(R Z7734 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z1129,(R (R Z5053 u12 12) u76 76),Z1129,Z1129⟩,⟨(R Z2052 u38 38),(R Z6082 u70 70),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2968,(R Z6931 u70 70),Z2968,Z2968⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3974 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1242,(R Z5160 u38 38),Z1242,Z1242⟩,⟨Z2138,Z6131,Z2138,Z2138⟩,⟨(R u63 Z3024 63),(R Z6996 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4746 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1401,(R Z5533 u38 38),Z1401,Z1401⟩,⟨Z2330,Z6446,Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z7159,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4911 u12 12) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5797 u38 38) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z6654,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,(R Z7576 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5007 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),Z5966,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6824,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3706,Z7782,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4090 u12 12) u76 76),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1288,(R Z5208 u84 84),Z1288,Z1288⟩,⟨Z2154,Z6167,Z2154,Z2154⟩,⟨(R Z3097 u52 52),(R Z7030 u70 70),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4780 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,Z5607,Z1447,Z1447⟩,⟨Z2360,Z6535,Z2360,Z2360⟩,⟨(R u63 Z3274 63),Z7333,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R Z5821 u106 106) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z6687,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3575,(R Z7645 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z917,(R (R (R Z5024 u12 12) u38 38) u76 76),Z917,Z917⟩,⟨(R (R Z1972 u70 70) u104 104),Z6012,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2852 127),(R Z6856 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3758,Z7836,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4466,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1326 94),(R Z5262 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2236,Z6278,Z2236,Z2236⟩,⟨Z3182,Z7097,Z3182,Z3182⟩⟩,⟨⟨(R u88 Z396 88),Z4867,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5746,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2390,Z6568,Z2390,Z2390⟩,⟨Z3345,(R Z7382 u104 104),Z3345,Z3345⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4968 u12 12) u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1809,(R Z5843 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2610 49),Z6735,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3633,(R Z7669 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z969,(R (R (R (R Z5040 u12 12) u76 76) u106 106) u124 124),Z969,Z969⟩,⟨Z2029,(R Z6056 u70 70),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6885 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4678,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1371,(R (R Z5295 u84 84) u106 106),Z1371,Z1371⟩,⟨(R Z2264 u12 12),(R Z6334 u85 85),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3237 63),Z7131,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4886 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,(R Z5773 u106 106),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6611,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R Z7448 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4986 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1836,Z5867,Z1836,Z1836⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z6777 u118 118),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,⟨Z3670,Z7743,Z3670,Z3670⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5065 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,(R Z6087 u70 70),Z2084,Z2084⟩,⟨Z2979,(R Z6959 u70 70),Z2979,Z2979⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5105,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2107,(R Z6099 u70 70),Z2107,Z2107⟩,⟨Z2988,(R Z6973 u70 70),Z2988,Z2988⟩⟩,⟨⟨(R Z190 u84 84),Z4718,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1382,(R (R Z5308 u84 84) u124 124),Z1382,Z1382⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6402,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3244 63),(R Z7138 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z459,(R Z4896 u124 124),Z459,Z459⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5782,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2479,(R Z6632 u104 104),Z2479,Z2479⟩,⟨Z3452,(R (R Z7469 u85 85) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4993 u12 12) u38 38) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1853,(R Z5879 u70 70),Z1853,Z1853⟩,⟨(R u49 Z2706 49),(R Z6788 u85 85),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3689,(R Z7753 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4050 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1260 u17 17),Z5168,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2143,(R Z6143 u104 104),Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R (R Z7009 u70 70) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4754,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1412,(R (R Z5552 u38 38) u106 106),Z1412,Z1412⟩,⟨Z2343,Z6458,Z2343,Z2343⟩,⟨(R u127 Z3263 127),Z7169,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4916 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1734 u38 38),(R Z5803 u38 38),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2525 113),(R Z6667 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3506,Z7604,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5012 u12 12) u38 38) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1905,Z5991,Z1905,Z1905⟩,⟨(R u63 Z2821 63),Z6840,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3729,(R Z7810 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4114 u12 12) u76 76) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1297 18),(R Z5227 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2193,Z6248,Z2193,Z2193⟩,⟨(R u127 Z3151 127),Z7062,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4851,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1479 94),(R Z5680 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2370 u38 38),Z6547,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3316 u124 124),Z7339,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4934 u12 12) u76 76) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1786,Z5828,Z1786,Z1786⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6710 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3595,Z7651,Z3595,Z3595⟩⟩,⟨⟨Z936,(R (R (R Z5029 u12 12) u76 76) u106 106),Z936,Z936⟩,⟨Z1978,Z6025,Z1978,Z1978⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6865 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4594 u38 38) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R Z5274 u84 84),Z1341,Z1341⟩,⟨Z2242,(R Z6298 u85 85),Z2242,Z2242⟩,⟨Z3209,Z7106,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z414 1),(R Z4873 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5757 u38 38),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2398,Z6579,Z2398,Z2398⟩,⟨Z3365,(R Z7411 u85 85),Z3365,Z3365⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4973 u12 12) u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1817,(R (R Z5848 u106 106) u124 124),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6741 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3642,(R Z7676 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R (R (R Z5045 u12 12) u76 76) u124 124),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2039,(R Z6067 u70 70),Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z6896 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5141 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2128,(R Z6110 u85 85),Z2128,Z2128⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6977 u70 70),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z194,(R (R Z4738 u12 12) u76 76),Z194,Z194⟩,⟨Z1392,(R Z5424 u106 106),Z1392,Z1392⟩,⟨Z2295,Z6412,Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R Z7145 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4900,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u88 Z1649 88),(R Z5788 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2501 u104 104),(R Z6639 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3464,(R (R Z7481 u85 85) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4998 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 Z1860 116),Z5935,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2743 113),(R Z6811 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3694,(R Z7761 u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4070 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1273,(R Z5174 u106 106),Z1273,Z1273⟩,⟨Z2147,Z6150,Z2147,Z2147⟩,⟨Z3075,(R (R Z7017 u70 70) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z302 15),Z4764,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1418 u12 12),(R Z5568 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2348,Z6474,Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R Z7297 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4920 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1750,(R Z5808 u38 38),Z1750,Z1750⟩,⟨(R u113 Z2529 113),Z6674,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3524,(R Z7617 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5017 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5999,Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6844,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3739,(R Z7823 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4174,Z88,Z88⟩,⟨(R u18 Z1308 18),(R Z5234 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2218,Z6256,Z2218,Z2218⟩,⟨(R u127 Z3162 127),(R Z7069 u85 85),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z354,Z4860,Z354,Z354⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5713,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2377,Z6555,Z2377,Z2377⟩,⟨Z3321,Z7356,Z3321,Z3321⟩⟩,⟨⟨Z676,(R (R (R Z4957 u12 12) u38 38) u76 76),Z676,Z676⟩,⟨Z1791,(R Z5833 u124 124),Z1791,Z1791⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6715 u70 70),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3615,(R Z7658 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z5033 u12 12) u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2016,(R Z6030 u70 70),Z2016,Z2016⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6870,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3773⟩⟩,⟨⟨⟨Z141,(R Z4610 u38 38),Z141,Z141⟩,⟨Z1351,(R (R (R Z5278 u38 38) u84 84) u106 106),Z1351,Z1351⟩,⟨Z2247,(R Z6311 u85 85),Z2247,Z2247⟩,⟨(R u94 Z3216 94),(R Z7111 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u1 Z426 1),Z4879,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5764,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6588,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,(R Z7424 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4977 u12 12) u76 76) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1822,Z5856,Z1822,Z1822⟩,⟨(R u113 Z2635 113),(R Z6746 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3649,Z7681,Z3649,Z3649⟩⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R (R Z5050 u12 12) u76 76),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2049,(R Z6078 u70 70),Z2049,Z2049⟩,⟨(R u113 Z2958 113),(R Z6922 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z5153,Z1235,Z1235⟩,⟨(R Z2134 u106 106),Z6122,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3016 u106 106),(R Z6992 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4743 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1396,Z5509,Z1396,Z1396⟩,⟨Z2327,Z6431,Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4907 u12 12) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5794 u38 38) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),(R (R Z6647 u104 104) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R Z7571 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z758,(R (R Z5004 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1892 u38 38),(R Z5954 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6821,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3701,(R Z7777 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R (R Z4086 u12 12) u38 38) u76 76),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1285,Z5183,Z1285,Z1285⟩,⟨Z2151,Z6156,Z2151,Z2151⟩,⟨Z3094,(R Z7022 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4775 u38 38) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5585,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2354,Z6489,Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R Z7325 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1761,(R Z5818 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2534 113),(R Z6683 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,Z7629,Z3553,Z3553⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R (R Z5021 u12 12) u38 38) u76 76),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1922,Z6007,Z1922,Z1922⟩,⟨(R u127 Z2847 127),Z6851,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3746,(R Z7829 u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4422,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u94 Z1320 94),(R (R Z5259 u38 38) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2229,Z6270,Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R Z7077 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z368,Z4864,Z368,Z368⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5732 u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2384,(R Z6564 u118 118),Z2384,Z2384⟩,⟨Z3327,(R Z7363 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4964 u12 12) u76 76) u124 124),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1799,(R Z5838 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2607 49),(R (R Z6724 u70 70) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3619,Z7666,Z3619,Z3619⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5037 u12 12) u76 76) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2025 u104 104),(R (R Z6042 u70 70) u85 85),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z6877,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4654 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1364,(R Z5291 u84 84),Z1364,Z1364⟩,⟨Z2254,(R (R Z6323 u85 85) u104 104),Z2254,Z2254⟩,⟨(R u63 Z3233 63),(R Z7116 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4883 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5769 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6600,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3399,(R (R Z7432 u85 85) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4983 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1829,(R Z5864 u124 124),Z1829,Z1829⟩,⟨(R (R u116 Z2694 116) u124 124),Z6769,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3665,Z7736,Z3665,Z3665⟩⟩,⟨⟨Z1141,(R (R (R Z5054 u12 12) u76 76) u124 124),Z1141,Z1141⟩,⟨(R Z2053 u38 38),(R Z6083 u70 70),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2972,(R (R Z6934 u70 70) u85 85),Z2972,Z2972⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1247,(R Z5161 u38 38),Z1247,Z1247⟩,⟨Z2139,Z6132,Z2139,Z2139⟩,⟨(R u63 Z3025 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4747 u12 12) u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1403,(R Z5542 u38 38),Z1403,Z1403⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨(R u127 Z3258 127),Z7162,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4912 u12 12) u38 38) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5798 u38 38) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),Z6655,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,Z7577,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5008 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,(R Z5970 u85 85),Z1897,Z1897⟩,⟨(R u63 Z2808 63),Z6825,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3716,Z7786,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4098 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1290 18),(R Z5214 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2155,Z6168,Z2155,Z2155⟩,⟨Z3124,(R Z7053 u85 85),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z335 79),(R Z4781 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1464,(R Z5608 u38 38),Z1464,Z1464⟩,⟨Z2361,Z6536,Z2361,Z2361⟩,⟨(R u127 Z3292 127),Z7334,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1770,(R Z5822 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2540 113),Z6688,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3585,Z7646,Z3585,Z3585⟩⟩,⟨⟨Z922,(R (R (R Z5025 u12 12) u38 38) u76 76),Z922,Z922⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z6015,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2855,Z6858,Z2855,Z2855⟩,⟨Z3759,Z7839,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4546 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z1327 94),(R (R Z5268 u38 38) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2237,Z6280,Z2237,Z2237⟩,⟨Z3188,Z7098,Z3188,Z3188⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4868 u38 38),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5749,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2394,Z6570,Z2394,Z2394⟩,⟨Z3351,Z7387,Z3351,Z3351⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4969 u12 12) u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1812,(R Z5844 u106 106),Z1812,Z1812⟩,⟨(R Z2619 u52 52),Z6736,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3635,(R (R Z7671 u104 104) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u18 Z972 18),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2035,(R Z6062 u70 70),Z2035,Z2035⟩,⟨(R u113 Z2940 113),(R Z6889 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩⟩,⟨⟨⟨Z174,Z4680,Z174,Z174⟩,⟨Z1375,(R (R (R Z5296 u84 84) u106 106) u124 124),Z1375,Z1375⟩,⟨(R Z2268 u12 12),(R Z6336 u85 85),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u63 Z3238 63),Z7132,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4887 u106 106) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5774,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2454,Z6612,Z2454,Z2454⟩,⟨Z3417,(R (R Z7451 u85 85) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4987 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1846,(R Z5869 u124 124),Z1846,Z1846⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),Z6778,(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,⟨Z3680,(R Z7748 u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z5066 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,(R Z6088 u70 70),Z2095,Z2095⟩,⟨Z2981,(R Z6961 u70 70),Z2981,Z2981⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5114,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2108,(R Z6100 u70 70),Z2108,Z2108⟩,⟨Z2989,(R Z6974 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4733 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1388,(R Z5309 u84 84),Z1388,Z1388⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6404,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3247 63),Z7139,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z465,Z4897,Z465,Z465⟩,⟨(R u94 Z1645 94),Z5783,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2492,(R Z6635 u104 104),Z2492,Z2492⟩,⟨Z3455,(R (R Z7470 u85 85) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4994 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 Z1854 116),Z5883,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u49 Z2707 49),(R Z6792 u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3690,Z7754,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4054 u12 12) u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1262,(R Z5170 u124 124),Z1262,Z1262⟩,⟨Z2144,(R Z6144 u104 104),Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z7010 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4758,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1415 u12 12),(R Z5558 u38 38),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2344,Z6460,Z2344,Z2344⟩,⟨Z3264,(R Z7172 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4917 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1735 u38 38),(R (R Z5805 u38 38) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2526 113),(R Z6668 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3510,Z7611,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1906,Z5992,Z1906,Z1906⟩,⟨(R u63 Z2824 63),(R Z6841 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3733,(R Z7818 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4118 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1298,(R (R Z5228 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2212,Z6253,Z2212,Z2212⟩,⟨(R u127 Z3152 127),Z7063,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4852 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1480 94),(R Z5689 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2372 u38 38),Z6548,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3317,(R Z7341 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z4935 u12 12) u76 76) u84 84) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1787,(R Z5830 u124 124),Z1787,Z1787⟩,⟨(R u49 Z2549 49),(R Z6711 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3596,(R Z7653 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z937,(R (R Z5030 u12 12) u76 76),Z937,Z937⟩,⟨Z2001,Z6026,Z2001,Z2001⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z6867 u104 104) u118 118),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4596 u38 38) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R (R Z5275 u84 84) u124 124),Z1343,Z1343⟩,⟨Z2243,(R Z6302 u85 85),Z2243,Z2243⟩,⟨(R u94 Z3210 94),Z7108,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4876 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1549 94),(R Z5761 u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2399 u106 106),Z6583,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3372,(R Z7413 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4974 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1818,(R Z5849 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2632 113),Z6742,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3644,Z7677,Z3644,Z3644⟩⟩,⟨⟨Z1037,(R (R Z5046 u12 12) u76 76),Z1037,Z1037⟩,⟨Z2040,(R Z6070 u70 70),Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R Z6900 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3880,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5149,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6111 u85 85),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3013 u124 124),(R Z6978 u70 70),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4739 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1393,(R Z5436 u106 106),Z1393,Z1393⟩,⟨Z2318,(R Z6423 u104 104),Z2318,Z2318⟩,⟨(R u127 Z3251 127),(R Z7152 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z484,(R Z4901 u124 124),Z484,Z484⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5789 u38 38) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2502 u104 104),(R Z6640 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3465,(R Z7482 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5000 u12 12) u76 76) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u116 Z1864 116),Z5938,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6817,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3696,Z7762,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4074 u12 12) u76 76),Z35,Z35⟩,⟨Z1274,(R (R Z5176 u106 106) u124 124),Z1274,Z1274⟩,⟨Z2148,Z6151,Z2148,Z2148⟩,⟨Z3087,(R (R Z7018 u70 70) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z308 15),(R Z4770 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1421,(R Z5569 u106 106),Z1421,Z1421⟩,⟨Z2349,Z6476,Z2349,Z2349⟩,⟨(R u63 Z3268 63),(R (R Z7300 u85 85) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1751,(R Z5811 u38 38),Z1751,Z1751⟩,⟨(R u113 Z2530 113),Z6675,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,Z7622,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5018 u12 12) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1918,(R Z6002 u104 104),Z1918,Z1918⟩,⟨(R u127 Z2840 127),(R Z6846 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3741,(R (R Z7825 u104 104) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4211 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z1315 94),(R Z5236 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2219,Z6258,Z2219,Z2219⟩,⟨(R u127 Z3163 127),(R Z7070 u85 85),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z357,(R Z4861 u106 106),Z357,Z357⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z5718 u38 38) u106 106),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2378,Z6556,Z2378,Z2378⟩,⟨Z3324,Z7357,Z3324,Z3324⟩⟩,⟨⟨Z682,(R (R (R Z4959 u12 12) u76 76) u106 106),Z682,Z682⟩,⟨Z1796,Z5834,Z1796,Z1796⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6719 u70 70),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3616,Z7659,Z3616,Z3616⟩⟩,⟨⟨(R Z941 u17 17),(R (R (R Z5034 u12 12) u76 76) u124 124),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2019,(R Z6031 u70 70),Z2019,Z2019⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6872 u118 118),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3774⟩⟩,⟨⟨⟨Z147,(R Z4622 u106 106),Z147,Z147⟩,⟨Z1355,(R (R Z5281 u38 38) u84 84),Z1355,Z1355⟩,⟨Z2248,(R Z6312 u85 85),Z2248,Z2248⟩,⟨(R u94 Z3219 94),Z7112,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z429,Z4880,Z429,Z429⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5765,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6594 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,(R Z7426 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4978 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1823,Z5857,Z1823,Z1823⟩,⟨(R u113 Z2636 113),Z6747,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3651,Z7684,Z3651,Z3651⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5051 u12 12) u76 76),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2050,(R Z6079 u70 70),Z2050,Z2050⟩,⟨Z2961,(R Z6923 u70 70),Z2961,Z2961⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1236,(R (R Z5158 u38 38) u106 106),Z1236,Z1236⟩,⟨Z2135,Z6124,Z2135,Z2135⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z6994 u70 70) u104 104),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z218,(R (R (R Z4744 u12 12) u76 76) u106 106),Z218,Z218⟩,⟨Z1398,(R Z5514 u106 106),Z1398,Z1398⟩,⟨Z2328,Z6432,Z2328,Z2328⟩,⟨(R u127 Z3255 127),(R Z7157 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4909 u12 12) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5795 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6651 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3491,Z7573,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),Z5958,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6822 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3703,(R (R Z7780 u104 104) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4087 u12 12) u38 38) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1286,Z5186,Z1286,Z1286⟩,⟨Z2152,(R Z6162 u118 118),Z2152,Z2152⟩,⟨(R Z3095 u52 52),(R Z7026 u70 70),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4776 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5591 u106 106),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2355,Z6490,Z2355,Z2355⟩,⟨(R u63 Z3272 63),(R Z7330 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1762 u106 106),(R Z5819 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2536 113),(R Z6684 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3561,(R Z7632 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R (R (R Z5022 u12 12) u38 38) u76 76) u106 106),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1923,Z6008,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6854 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3747,(R (R Z7832 u104 104) u118 118),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4426,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1321 94),(R Z5260 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2230,Z6274,Z2230,Z2230⟩,⟨Z3175,(R Z7081 u85 85),Z3175,Z3175⟩⟩,⟨⟨(R Z378 u24 24),Z4865,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 Z1536 94),(R Z5733 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2388,Z6566,Z2388,Z2388⟩,⟨Z3328,(R Z7378 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4966 u12 12) u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1800,(R Z5839 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2608 49),(R Z6726 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3620,(R Z7667 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5038 u12 12) u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2027 u104 104),(R Z6050 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z6880,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩⟩,⟨⟨⟨Z164,(R Z4658 u106 106),Z164,Z164⟩,⟨Z1366,(R (R Z5292 u84 84) u106 106),Z1366,Z1366⟩,⟨Z2256,(R Z6326 u85 85),Z2256,Z2256⟩,⟨(R u63 Z3234 63),Z7117,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4884 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5770 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6602 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3405,(R Z7433 u85 85),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1831,Z5865,Z1831,Z1831⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),(R Z6772 u104 104),(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3666,Z7740,Z3666,Z3666⟩⟩,⟨⟨Z1142,(R (R (R Z5056 u12 12) u76 76) u124 124),Z1142,Z1142⟩,⟨(R Z2054 u38 38),(R Z6084 u70 70),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2977,(R (R Z6936 u70 70) u85 85),Z2977,Z2977⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1256 u17 17),(R Z5165 u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2140,Z6135,Z2140,Z2140⟩,⟨(R u63 Z3037 63),(R Z7000 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,(R (R Z4748 u12 12) u76 76),Z249,Z249⟩,⟨Z1405,(R Z5544 u106 106),Z1405,Z1405⟩,⟨Z2339,Z6454,Z2339,Z2339⟩,⟨(R u127 Z3259 127),Z7163,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,(R (R Z4913 u12 12) u76 76),Z512,Z512⟩,⟨Z1712,(R (R (R Z5800 u38 38) u106 106) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2518 49),Z6656,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R Z7590 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5009 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1899,Z5982,Z1899,Z1899⟩,⟨(R u63 Z2811 63),(R Z6827 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3719,(R Z7789 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4100 u12 12) u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1291,(R (R Z5215 u84 84) u106 106),Z1291,Z1291⟩,⟨Z2156,(R Z6234 u85 85),Z2156,Z2156⟩,⟨(R u63 Z3127 63),Z7056,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4819 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1465,(R Z5610 u106 106),Z1465,Z1465⟩,⟨Z2364,(R Z6543 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3293 127),(R Z7336 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,Z5824,Z1782,Z1782⟩,⟨Z2541,(R Z6696 u118 118),Z2541,Z2541⟩,⟨Z3589,Z7647,Z3589,Z3589⟩⟩,⟨⟨Z924,(R (R (R Z5026 u12 12) u38 38) u76 76),Z924,Z924⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6016,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2859,Z6862,Z2859,Z2859⟩,⟨Z3760,(R Z7844 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4554 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1330,(R Z5269 u84 84),Z1330,Z1330⟩,⟨Z2238,(R Z6286 u118 118),Z2238,Z2238⟩,⟨Z3194,(R Z7100 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z406,(R (R Z4869 u38 38) u106 106),Z406,Z406⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5753 u38 38),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R Z2395 u106 106),Z6571,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3352,(R Z7390 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z710,(R (R (R Z4970 u12 12) u38 38) u76 76),Z710,Z710⟩,⟨Z1813,(R (R Z5845 u106 106) u124 124),Z1813,Z1813⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6738,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3637,(R Z7672 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u18 Z973 18),(R (R Z5042 u12 12) u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2036,(R Z6063 u70 70),Z2036,Z2036⟩,⟨(R u113 Z2943 113),(R Z6891 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩⟩,⟨⟨⟨Z180,Z4694,Z180,Z180⟩,⟨Z1376,(R (R Z5297 u84 84) u106 106),Z1376,Z1376⟩,⟨Z2273,(R (R Z6342 u85 85) u118 118),Z2273,Z2273⟩,⟨(R u63 Z3239 63),Z7133,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4888 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5775,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2465,(R Z6622 u118 118),Z2465,Z2465⟩,⟨Z3418,(R Z7452 u85 85),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4989 u12 12) u76 76) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u116 Z1847 116),(R Z5871 u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),(R Z6781 u85 85),(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,⟨Z3684,(R Z7749 u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u88 Z1162 88),(R Z5069 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,(R (R Z6094 u70 70) u118 118),Z2096,Z2096⟩,⟨Z2984,(R (R Z6964 u70 70) u104 104),Z2984,Z2984⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5116,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2109,Z6106,Z2109,Z2109⟩,⟨Z2990,(R (R Z6975 u70 70) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4734 u12 12) u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1389,(R (R Z5312 u84 84) u124 124),Z1389,Z1389⟩,⟨(R (R Z2293 u76 76) u124 124),Z6410,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3248 127),Z7140,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z478,Z4898,Z478,Z478⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5784 u124 124),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2493,(R Z6636 u104 104),Z2493,Z2493⟩,⟨Z3456,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 Z1858 116),Z5915,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u49 Z2719 49),Z6806,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3691,Z7758,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4062 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1264,(R Z5172 u106 106),Z1264,Z1264⟩,⟨Z2145,Z6147,Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z7015 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4761 u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1416,(R Z5566 u106 106),Z1416,Z1416⟩,⟨Z2345,(R Z6466 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R Z7294 u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4918 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1736,(R Z5806 u38 38),Z1736,Z1736⟩,⟨(R u113 Z2527 113),Z6671,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,(R Z7613 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5015 u12 12) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1907,Z5995,Z1907,Z1907⟩,⟨(R u63 Z2826 63),Z6842,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,(R Z7819 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4123 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1302 18),(R Z5229 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2214,Z6254,Z2214,Z2214⟩,⟨(R u127 Z3153 127),(R Z7066 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z349,Z4855,Z349,Z349⟩,⟨(R u94 Z1483 94),Z5709,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2373 u38 38),Z6551,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3318,Z7342,Z3318,Z3318⟩⟩,⟨⟨Z669,(R (R (R Z4936 u12 12) u76 76) u84 84),Z669,Z669⟩,⟨Z1788,Z5831,Z1788,Z1788⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6712 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3613,Z7654,Z3613,Z3613⟩⟩,⟨⟨(R Z938 u17 17),(R (R Z5031 u12 12) u76 76),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2002,Z6027,Z2002,Z2002⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6868 u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4602 u38 38),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,(R Z5276 u84 84),Z1344,Z1344⟩,⟨Z2244,(R Z6304 u85 85),Z2244,Z2244⟩,⟨(R u94 Z3213 94),Z7109,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u1 Z420 1),Z4877,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1553,Z5762,Z1553,Z1553⟩,⟨(R Z2400 u106 106),Z6584,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3373,(R (R Z7416 u85 85) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4975 u12 12) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1819,(R (R Z5852 u106 106) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2633 113),Z6743,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3645,Z7678,Z3645,Z3645⟩⟩,⟨⟨Z1038,(R (R Z5047 u12 12) u76 76),Z1038,Z1038⟩,⟨Z2047,(R (R Z6074 u70 70) u104 104),Z2047,Z2047⟩,⟨(R u113 Z2955 113),(R Z6919 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5150 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2131 u106 106),Z6119,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6980 u70 70) u118 118),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4740 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1394,(R Z5464 u38 38),Z1394,Z1394⟩,⟨Z2319,(R Z6424 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R Z7153 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z502,(R (R (R Z4904 u12 12) u76 76) u84 84),Z502,Z502⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5791 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2504 u104 104),(R (R Z6645 u104 104) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3467,Z7568,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5002 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1866 u104 104),Z5939,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2755,Z6819,Z2755,Z2755⟩,⟨Z3697,Z7765,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4078 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1282,(R Z5177 u106 106),Z1282,Z1282⟩,⟨Z2149,Z6152,Z2149,Z2149⟩,⟨(R Z3092 u52 52),(R (R (R Z7020 u70 70) u104 104) u118 118),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4773 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5571 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2351,(R Z6486 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R Z7306 u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1759 u106 106),(R (R Z5816 u38 38) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2531 113),Z6676,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3539,(R Z7625 u118 118),Z3539,Z3539⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R (R Z5019 u12 12) u76 76) u124 124),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1919,(R Z6003 u104 104),Z1919,Z1919⟩,⟨(R u127 Z2841 127),Z6847,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3742,(R Z7826 u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4251 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,(R Z5243 u84 84),Z1317,Z1317⟩,⟨Z2223,Z6262,Z2223,Z2223⟩,⟨(R u127 Z3164 127),(R Z7072 u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z364,Z4862,Z364,Z364⟩,⟨(R u94 Z1533 94),(R Z5725 u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2382,(R Z6562 u118 118),Z2382,Z2382⟩,⟨Z3325,(R Z7360 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R Z4960 u12 12) u76 76),Z689,Z689⟩,⟨Z1797,(R Z5835 u124 124),Z1797,Z1797⟩,⟨(R u113 Z2575 113),(R Z6721 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3617,Z7662,Z3617,Z3617⟩⟩,⟨⟨Z960,(R (R Z5035 u12 12) u76 76),Z960,Z960⟩,⟨Z2022,(R Z6032 u70 70),Z2022,Z2022⟩,⟨Z2912,Z6873,Z2912,Z2912⟩,Z3787⟩⟩,⟨⟨⟨Z153,Z4634,Z153,Z153⟩,⟨Z1356,(R (R Z5285 u84 84) u106 106),Z1356,Z1356⟩,⟨Z2250,(R Z6318 u85 85),Z2250,Z2250⟩,⟨(R u94 Z3222 94),Z7113,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4881 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5766 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6595 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R (R Z7427 u85 85) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4980 u12 12) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1825,(R Z5858 u124 124),Z1825,Z1825⟩,⟨(R u116 Z2679 116),(R Z6764 u85 85),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3661,(R Z7687 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5052 u12 12) u76 76) u124 124),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2051 u38 38),(R Z6080 u70 70),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2965,(R (R Z6925 u70 70) u104 104),Z2965,Z2965⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1241,(R Z5159 u38 38),Z1241,Z1241⟩,⟨Z2137,Z6130,Z2137,Z2137⟩,⟨Z3018,(R Z6995 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4745 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1399,(R Z5525 u106 106),Z1399,Z1399⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨(R u127 Z3256 127),Z7158,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4910 u12 12) u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5796 u38 38) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6652 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3493,Z7574,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5006 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),Z5959,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6823,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3704,(R Z7781 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4088 u12 12) u38 38) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1287,Z5189,Z1287,Z1287⟩,⟨Z2153,(R Z6163 u118 118),Z2153,Z2153⟩,⟨(R Z3096 u52 52),(R (R Z7029 u70 70) u118 118),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4777 u84 84) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5601 u106 106),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2358,Z6492,Z2358,Z2358⟩,⟨(R u63 Z3273 63),Z7331,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R (R Z4928 u12 12) u38 38) u76 76) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1763 u106 106),(R Z5820 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2537 113),Z6686,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3572,Z7643,Z3572,Z3572⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z5023 u12 12) u38 38) u76 76),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1955,Z6011,Z1955,Z1955⟩,⟨(R u127 Z2850 127),Z6855,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3756,Z7833,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z113,(R Z4462 u124 124),Z113,Z113⟩,⟨Z1324,(R (R Z5261 u84 84) u106 106),Z1324,Z1324⟩,⟨Z2231,Z6276,Z2231,Z2231⟩,⟨Z3177,Z7095,Z3177,Z3177⟩⟩,⟨⟨(R u88 Z385 88),(R Z4866 u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5734 u106 106),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2389,Z6567,Z2389,Z2389⟩,⟨Z3342,(R (R Z7381 u104 104) u118 118),Z3342,Z3342⟩⟩,⟨⟨Z704,(R (R Z4967 u12 12) u76 76),Z704,Z704⟩,⟨Z1808,(R Z5842 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2609 49),(R Z6733 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3632,(R Z7668 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5039 u12 12) u76 76) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2028 u104 104),(R Z6054 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6883 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3814⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4660 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1369,(R (R Z5294 u84 84) u106 106),Z1369,Z1369⟩,⟨Z2259,(R Z6330 u85 85),Z2259,Z2259⟩,⟨(R u63 Z3235 63),(R Z7130 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4885 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5772 u106 106) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6603 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3408,(R (R Z7446 u85 85) u104 104),Z3408,Z3408⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4985 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1833,(R Z5866 u124 124),Z1833,Z1833⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6774,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3668,(R Z7741 u104 104),Z3668,Z3668⟩⟩,⟨⟨(R Z1150 u24 24),(R Z5062 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2083,(R Z6086 u70 70),Z2083,Z2083⟩,⟨Z2978,(R (R (R Z6939 u70 70) u85 85) u104 104),Z2978,Z2978⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4014 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1257 u17 17),Z5166,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2141,Z6136,Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R (R Z7002 u70 70) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z258,(R (R (R Z4749 u12 12) u76 76) u124 124),Z258,Z258⟩,⟨Z1407,Z5546,Z1407,Z1407⟩,⟨Z2340,Z6455,Z2340,Z2340⟩,⟨(R u127 Z3260 127),(R Z7165 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1727,(R (R Z5801 u38 38) u106 106),Z1727,Z1727⟩,⟨(R u49 Z2521 49),Z6659,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3500,Z7596,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5010 u12 12) u76 76) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1900,Z5984,Z1900,Z1900⟩,⟨(R u63 Z2814 63),Z6828,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3725,Z7790,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4103 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1292,(R Z5224 u84 84),Z1292,Z1292⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7058,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4825,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1470 u30 30),(R Z5634 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2367,(R Z6544 u104 104),Z2367,Z2367⟩,⟨(R u127 Z3298 127),Z7337,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R Z5826 u124 124),Z1783,Z1783⟩,⟨(R u49 Z2546 49),Z6699,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3591,Z7648,Z3591,Z3591⟩⟩,⟨⟨Z934,(R (R (R (R Z5027 u12 12) u38 38) u76 76) u124 124),Z934,Z934⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6022 u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2862,(R Z6863 u104 104),Z2862,Z2862⟩,⟨Z3761,Z7845,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4570,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1333 94),(R (R Z5270 u84 84) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2240,Z6290,Z2240,Z2240⟩,⟨Z3198,Z7102,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z408 1),(R Z4871 u38 38),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5754 u38 38) u106 106),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R Z2396 u106 106),(R Z6575 u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3357,Z7391,Z3357,Z3357⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4971 u12 12) u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1814,(R Z5846 u106 106),Z1814,Z1814⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6739,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3639,Z7673,Z3639,Z3639⟩⟩,⟨⟨Z978,(R (R Z5043 u12 12) u76 76),Z978,Z978⟩,⟨Z2037,(R Z6064 u70 70),Z2037,Z2037⟩,⟨(R u113 Z2946 113),(R (R Z6894 u70 70) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4710,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1377,(R Z5299 u84 84),Z1377,Z1377⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6346 u85 85),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u63 Z3241 63),(R Z7135 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4890,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1629 u30 30),Z5779,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2477,Z6627,Z2477,Z2477⟩,⟨Z3420,(R (R Z7461 u85 85) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4991 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1848,(R Z5872 u124 124),Z1848,Z1848⟩,⟨Z2700,(R Z6783 u85 85),Z2700,Z2700⟩,⟨Z3686,(R Z7750 u104 104),Z3686,Z3686⟩⟩,⟨⟨Z1174,(R Z5072 u84 84),Z1174,Z1174⟩,⟨Z2104,(R (R Z6095 u70 70) u118 118),Z2104,Z2104⟩,⟨Z2986,(R Z6970 u70 70),Z2986,Z2986⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28150 ok28150)
