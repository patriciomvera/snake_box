import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s36314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 801722100888010760) (lf 57349)) (node (lf 129204361715851) (lf 927847087293972544) (lf 8707709972986590625834) (lf 129204361715851)) (node (lf 44535523139655) (lf 954857684640301100) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052579048063176) (lf 129749620613128) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3359067) (lf 120952453791752) (lf 1155085)) (node (lf 7852171285) (lf 1080983770423492698) (lf 129757942218856) (lf 7852171285)) (node (lf 64327672045651) (lf 117653516156980) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419314385) (lf 1004406082137194534) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159239) (lf 878307490923020316) (lf 8707773006888699510796) (lf 12282159239)) (node (lf 35738221977645) (lf 981870486714155036) (lf 945857082723811384) (lf 35738221977645)) (node (lf 138003542139035) (lf 981890277923455040) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 945860937054306354) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1826959) (lf 927837191689322542) (lf 9002920916466635718676) (lf 1826959)) (node (lf 113812943986823) (lf 1008916278968844328) (lf 7748569370736682729546) (lf 113812943986823)) (node (lf 1925351) (lf 8043735292514105196622) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 945864786217418822) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3473729) (lf 1062942977795899400) (lf 1597579)) (node (lf 59927477723149) (lf 116561655652436) (lf 129754318340146) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 9150593961442522431532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 882782499154460684) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171591) (lf 3342691) (lf 6936741460621285212172) (lf 1171591)) (node (lf 9076653868811560468630) (lf 9150341751067296202780) (lf 7305793456577180106802) (lf 9076653868811560468630)) (node (lf 121510330785941) (lf 1117010363385823284) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880275) (lf 909832139498405930) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550643867) (lf 819747502097350696) (lf 97866467393556) (lf 12550643867)) (node (lf 516143) (lf 9150566931048665137180) (lf 8117477222917199183932) (lf 516143)) (node (lf 53332555767837) (lf 9150666030031676768320) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056435) (lf 1004418177973239864) (lf 2056435) (lf 2056435))) (node (node (lf 1315106070263595012) (lf 10939367476) (lf 97867675353126) (lf 1315106070263595012)) (node (lf 114362699792580) (lf 8265105207707556298792) (lf 990907372917162066) (lf 114362699792580)) (node (lf 7315693637) (lf 8855419057754612645974) (lf 7315693637) (lf 7315693637)) (node (lf 2105569) (lf 990902975072010314) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 891810587452260360) (lf 13221601413)) (node (lf 131403384971431) (lf 123156241842252) (lf 134153036005436) (lf 131403384971431)) (node (lf 16174948553) (lf 7896161322331974303790) (lf 16174948553) (lf 16174948553)) (node (lf 16175177957) (lf 1062926485121916940) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570207763) (lf 3178869) (lf 7305712370893166362636) (lf 5570207763)) (node (lf 16711622839) (lf 109961632186396) (lf 8560199075189475590194) (lf 16711622839)) (node (lf 65426915254343) (lf 963870381587398710) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114405) (lf 14966882372) (lf 16712114405) (lf 16712114405))) (node (node (lf 85837127537679366701088780) (lf 1080971124227833896) (lf 7453286327881157722132) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 8855211866882985787432) (lf 8707755023276515573828) (lf 1597507)) (node (lf 778327) (lf 1080980472224153684) (lf 778327) (lf 778327)) (node (lf 17248985309) (lf 1004418178241675324) (lf 17248985309) (lf 17248985309))) (node (node (lf 8486285992611741450374) (lf 109963377926198) (lf 7305757421183091310630) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 927836086473228332) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 105013292728328) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 1062964973599031378) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972292462395396) (lf 3293521) (lf 1098981670956531720) (lf 1188972292462395396)) (node (lf 1089973376418857106) (lf 981901280086278228) (lf 115462680232016) (lf 1089973376418857106)) (node (lf 133604958691475) (lf 954868679756480564) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040714415) (lf 81370236518420) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 7305793435686459179020) (lf 83418980840616371454885892)) (node (lf 138001394393243) (lf 7822284264148849655836) (lf 9003001997752602951730) (lf 138001394393243)) (node (lf 12691900407449987498068) (lf 981886979388571706) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577781943) (lf 15570108511) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282651873420) (lf 963877534184423468) (lf 8707709960891962720276) (lf 990895282651873420)) (node (lf 117111478853765) (lf 7084369471799921393704) (lf 1062957271447437380) (lf 117111478853765)) (node (lf 123709958095056) (lf 1117005965339246668) (lf 123709958095056) (lf 123709958095056)) (node (lf 1056887) (lf 945863680263340100) (lf 1056887) (lf 1056887))) (node (node (lf 15570763945) (lf 927843788759089210) (lf 111062083518506) (lf 15570763945)) (node (lf 51132458688525) (lf 9150422824656682041388) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282196226605860028456) (lf 122608700391432) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408159) (lf 1062972122370768988) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 9518817189505810874372) (lf 3391797) (lf 945837291111350280) (lf 9518817189505810874372)) (node (lf 8633913990596238000266) (lf 963875884313002048) (lf 8707800044979138199594) (lf 8633913990596238000266)) (node (lf 100949364644900102929465414) (lf 1080958476085723180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579047833768) (lf 666609717040283660) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42334217805837) (lf 3318163) (lf 1062977062656868360) (lf 42334217805837)) (node (lf 65424633258023) (lf 1080987068958376032) (lf 7231952437086679138354) (lf 65424633258023)) (node (lf 51133264076869) (lf 136347495530548) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731837136) (lf 1004413778718703654) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12349259924) (lf 927848736091652124) (lf 9002956940865608237068) (lf 12349259924)) (node (lf 106115557187757) (lf 7822347314543632957468) (lf 9003074058645175894072) (lf 106115557187757)) (node (lf 8191345281055680184474) (lf 7822347334334842257472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283577) (lf 122607492595762) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6510092321) (lf 963865988708352046) (lf 8117513229723985657876) (lf 6510092321)) (node (lf 127008023109831) (lf 954855485617045544) (lf 945866978328461386) (lf 127008023109831)) (node (lf 1990891) (lf 9150548944137946316878) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 108858027212870) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3178821) (lf 12616957960) (lf 1089541)) (node (lf 130303739125901) (lf 119860190797914) (lf 12348751928) (lf 130303739125901)) (node (lf 62128917192783) (lf 7822257252446690033710) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 1004411577950584844) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3309929) (lf 9002776796880513089548) (lf 13892706443)) (node (lf 66524279136309) (lf 774704902915325980) (lf 9002893911361545863218) (lf 66524279136309)) (node (lf 134705007206597) (lf 1080987063388209204) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 1044940128319766570) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550627467) (lf 109962438402088) (lf 108861583835156) (lf 12550627467)) (node (lf 1564847) (lf 6420241649148895789096) (lf 990895278289256508) (lf 1564847)) (node (lf 123709890978005) (lf 119860189937740) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846315739) (lf 1044940129259290680) (lf 16846315739) (lf 16846315739))) (node (node (lf 10847144907794660253702) (lf 116561319460916) (lf 108862791794726) (lf 10847144907794660253702)) (node (lf 127557309112516) (lf 9150566937645734903848) (lf 8707908153360427843666) (lf 127557309112516)) (node (lf 827461) (lf 9150666042126304673878) (lf 827461) (lf 827461)) (node (lf 17249018049) (lf 1062960569982378058) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 97862440861704) (lf 4764803079)) (node (lf 1071961176664260774) (lf 131954482479180) (lf 120959433146436) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 837769590141796404) (lf 50033618231379) (lf 50033618231379)) (node (lf 1957999) (lf 14966489108) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3342709) (lf 7305739392490930634764) (lf 10403094675)) (node (lf 1116998273120780456) (lf 981870486713958428) (lf 8117504239017405317170) (lf 1116998273120780456)) (node (lf 135804116164807) (lf 8265105215404137693238) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117027414004498644) (lf 13556768842) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 86322065875085) (lf 783720904101576748) (lf 8117369114535909539860) (lf 86322065875085)) (node (lf 680003) (lf 783718699239850024) (lf 909834882774548548) (lf 680003)) (node (lf 1827031) (lf 1080981571735781462) (lf 1827031) (lf 1827031)) (node (lf 17248788669) (lf 990896933999181884) (lf 17248788669) (lf 17248788669))) (node (node (lf 3825541159) (lf 963877534855512118) (lf 882796792335859750) (lf 3825541159)) (node (lf 981897982089117834) (lf 1008900880973856812) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257831) (lf 105014769303560) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 1098993770618060882) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2885787659) (lf 3227987) (lf 107758045659144) (lf 2885787659)) (node (lf 3557187605) (lf 1117009268907638868) (lf 134154378182736) (lf 3557187605)) (node (lf 133605361344659) (lf 1080969471201902644) (lf 133605361344659) (lf 133605361344659)) (node (lf 111225898279995991999184976) (lf 1044940126843371540) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14295474325) (lf 756694358065217564) (lf 882782498684698636) (lf 14295474325)) (node (lf 7010609527555859234970) (lf 9150449837458353291292) (lf 8560136028093227171896) (lf 7010609527555859234970)) (node (lf 1794139) (lf 8855392020763685584954) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 15839518828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 270351) (lf 1008913530458210348) (lf 882786896731209748) (lf 270351)) (node (lf 954873085387358340) (lf 9150404808059149271080) (lf 8707908145663846449220) (lf 954873085387358340)) (node (lf 843877) (lf 1080980466318344268) (lf 843877) (lf 843877)) (node (lf 1007679) (lf 990899676537126980) (lf 1007679) (lf 1007679))) (node (node (lf 10994520702001000833034) (lf 963877535123947578) (lf 127554758180906) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 7896071249239915102252) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 122609103093768) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195173) (lf 1099005865245966440) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 11140382728) (lf 1335429)) (node (lf 3020251149) (lf 1008911880586788928) (lf 103366038880306) (lf 3020251149)) (node (lf 114912858300559) (lf 7896161321232462676012) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 12818939916) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988683) (lf 3473761) (lf 7305577262904345001996) (lf 11610988683)) (node (lf 101717107957927) (lf 6346436651858344083484) (lf 8707691962986127622194) (lf 101717107957927)) (node (lf 48933972254741) (lf 963886874261880884) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 1062972118746890278) (lf 7852679251) (lf 7852679251))) (node (node (lf 1507478) (lf 1008895937198424092) (lf 9003056020057410568204) (lf 1507478)) (node (lf 12685107357) (lf 8265096193911231774748) (lf 8117450201319434911804) (lf 12685107357)) (node (lf 1810525) (lf 8043735284817523802176) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 1062954527366152242) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3557138473) (lf 1008913530592428078) (lf 1044916484390453268) (lf 3557138473)) (node (lf 8486430125394151096454) (lf 1080956277062467624) (lf 990902974870650954) (lf 8486430125394151096454)) (node (lf 1990819) (lf 9150666037728258162766) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 1044943978019749958) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 13959299080) (lf 4630585349)) (node (lf 129753983303820) (lf 136352864952440) (lf 107764756545596) (lf 129753983303820)) (node (lf 1513271052884099148) (lf 954873083842953262) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129722662957) (lf 1004417075508805644) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14026924173) (lf 3309933) (lf 107761535320076) (lf 14026924173)) (node (lf 35737953542185) (lf 9150359765465805717532) (lf 891810588660383794) (lf 35737953542185)) (node (lf 1098999269653364932) (lf 900825490804703286) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724918087124272316500) (lf 1099000916034355242) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1286173) (lf 954855490918711336) (lf 120956211920916) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 7084324435803647606824) (lf 8560280145480326545468) (lf 96718788228421268288241696)) (node (lf 14832853149) (lf 954876384122667086) (lf 14832853149) (lf 14832853149)) (node (lf 16846119099) (lf 882810542942093372) (lf 16846119099) (lf 16846119099))) (node (node (lf 127005338443943) (lf 123156241842228) (lf 120957419880486) (lf 127005338443943)) (node (lf 43435877294091) (lf 783720896652492844) (lf 1062970465587003480) (lf 43435877294091)) (node (lf 16443613413) (lf 9150666047623862812768) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 122609505861712) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 1044936275599491080) (lf 13355835527)) (node (lf 32439284441139) (lf 963883583041880142) (lf 114362497499206) (lf 32439284441139)) (node (lf 102157552558725185994768402) (lf 1116992771199516724) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194347) (lf 882786897200971796) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 3424633) (lf 9002839847275296391180) (lf 14161207443)) (node (lf 32439015923739) (lf 819740899189112860) (lf 8117513246216660074546) (lf 32439015923739)) (node (lf 999917328870719638) (lf 900825491073138746) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986667575) (lf 14966997074) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230797) (lf 837764099630121004) (lf 7305739396888977145876) (lf 121506572230797)) (node (lf 1728707) (lf 109962437492776) (lf 936856480538820676) (lf 1728707)) (node (lf 70925010313305) (lf 1117012567778066522) (lf 70925010313305) (lf 70925010313305)) (node (lf 15906611389) (lf 1062954528037240892) (lf 15906611389) (lf 15906611389))) (node (node (lf 57727112241161) (lf 1080963977066709046) (lf 8117513239619590307878) (lf 57727112241161)) (node (lf 44535388921925) (lf 900819992575393836) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 1826824) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 127556167467096) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3408215) (lf 1098987168514752520) (lf 10403029131)) (node (lf 33538930286613) (lf 1008923977362178134) (lf 134154512400466) (lf 33538930286613)) (node (lf 8929206032956583854226) (lf 116561655005236) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323209296) (lf 1062972117538930708) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3691175955) (lf 878297595318222876) (lf 7453376395475658784780) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 963880281889751068) (lf 7748515317645549535288) (lf 9224227823600260169882)) (node (lf 104576584825608357357961290) (lf 954873085050912832) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528305946681) (lf 860290894866645042) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269911) (lf 95668450787374) (lf 891794095985967124) (lf 1269911)) (node (lf 1630279) (lf 864783492532666408) (lf 8707773038774536716358) (lf 1630279)) (node (lf 942183) (lf 1080981565829988428) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 1062957277017636932) (lf 2105591) (lf 2105591))) (node (node (lf 10994736881380318601226) (lf 1080966176089964602) (lf 801734198066298922) (lf 10994736881380318601226)) (node (lf 59929625468997) (lf 927851485944463404) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789388489) (lf 12818513928) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326245) (lf 882782497342062600) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1098969576328445960) (lf 1335431)) (node (lf 59926403964941) (lf 1116998271643877440) (lf 115460666966066) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 8855401020266358947884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 1004400582834143244) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907278172292) (lf 3162467) (lf 9002677717688710758412) (lf 774704907278172292)) (node (lf 135801968320663) (lf 7822176177757792567324) (lf 7674692309255023198258) (lf 135801968320663)) (node (lf 64327672045589) (lf 1117009263874179124) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 14966669354) (lf 16577896691) (lf 16577896691))) (node (node (lf 6107144219) (lf 1116999920441557020) (lf 8707610881700160389140) (lf 6107144219)) (node (lf 864795044787617948) (lf 8265105201110486532124) (lf 7748524327043827548220) (lf 864795044787617948)) (node (lf 51133398294605) (lf 8265123235300205346880) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058410180968632) (lf 882806688410271800) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1315079681447624708) (lf 102265520603188) (lf 8707908119275567382548) (lf 1315079681447624708)) (node (lf 128106595147973) (lf 7896161319033439420456) (lf 9003074068540780544074) (lf 128106595147973)) (node (lf 7852597349) (lf 9150566961834990714964) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 1004417079669555274) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 172037) (lf 3227975) (lf 15838576648) (lf 172037)) (node (lf 25841409253391) (lf 116561319460940) (lf 12617187388) (lf 25841409253391)) (node (lf 15101206735) (lf 1008901980485681198) (lf 15101206735) (lf 15101206735)) (node (lf 110016382146554406048989228) (lf 122604942458892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1704078) (lf 3457393) (lf 129751768203276) (lf 1704078)) (node (lf 12953526455) (lf 9150368772665060474908) (lf 7674755359649806499890) (lf 12953526455)) (node (lf 1098999269653250196) (lf 109963377213494) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724918087123332661300) (lf 12819333180) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 33537050976269) (lf 981877088682983464) (lf 6789203541226405904404) (lf 33537050976269)) (node (lf 106115624304824) (lf 7822194198753371848744) (lf 9003074060844199149628) (lf 106115624304824)) (node (lf 1008927827197329564) (lf 1117005970708299854) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846266589) (lf 1004411581171810364) (lf 16846266589) (lf 16846266589))) (node (node (lf 100617059360903) (lf 136350381572148) (lf 6789203551122010554406) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 837764092583641132) (lf 1099008059235991640) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 129755190755423) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 990907373118521426) (lf 3285391) (lf 3285391)))) (node (node (node (lf 891803995751956615) (lf 3178833) (lf 103359999082504) (lf 891803995751956615)) (node (lf 133603213631667) (lf 1080977173353726030) (lf 114362765934666) (lf 133603213631667)) (node (lf 120410953392339) (lf 1008908577555300404) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 1004413777510744084) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748479264659274694668) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 8264979100320919928860) (lf 1044932977064869938) (lf 103916399648939)) (node (lf 53332287348821) (lf 9150449853951027707962) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 14765514844) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730829) (lf 927836092177694764) (lf 7305757411287486660628) (lf 121508719730829)) (node (lf 11953940561512599404548) (lf 981877083783725096) (lf 8117513256112264724548) (lf 11953940561512599404548)) (node (lf 106390194929471084095537184) (lf 954876376337989708) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153058959399813308) (lf 1004411581708681284) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 128105521160359) (lf 878307492936286266) (lf 101166478721066) (lf 128105521160359)) (node (lf 51132458688581) (lf 900822191598682156) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282196226605860044900) (lf 122607894986760) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 134153237332056) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624270987) (lf 3227993) (lf 114355115524104) (lf 13624270987)) (node (lf 64325255864341) (lf 1117010368419266646) (lf 16375513176) (lf 64325255864341)) (node (lf 48933972369477) (lf 131954818023476) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074449) (lf 12819152934) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1499287) (lf 878301993364799516) (lf 7674755338759085572108) (lf 1499287)) (node (lf 35738222026781) (lf 1117002669220626460) (lf 7453376419664914595896) (lf 35738222026781)) (node (lf 121510733439179) (lf 1117002671636545600) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950812216) (lf 1004410480989077554) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237135) (lf 878307492130979886) (lf 9002902902068126203924) (lf 1237135)) (node (lf 12027736546106338197510) (lf 927851485676027944) (lf 990900775847395398) (lf 12027736546106338197510)) (node (lf 1925349) (lf 1117012562409111628) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 1099000917779185732) (lf 2056439) (lf 2056439))) (node (node (lf 102815948431499) (lf 109964049014848) (lf 9002839863767970807850) (lf 102815948431499)) (node (lf 100344237589254090412032012) (lf 1008916279237279788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 120952655151112) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309867) (lf 1098955282677071880) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 828743699054886920) (lf 90117)) (node (lf 6862972516324592599178) (lf 927848738507571264) (lf 9002893906963499352106) (lf 6862972516324592599178)) (node (lf 61028331806791) (lf 963864884029259820) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150666052579048063144) (lf 129757338238984) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42333143932939) (lf 3391835) (lf 129749620555784) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 1117012565295038554) (lf 134155988795496) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 119852807847988) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464107210014928) (lf 882796792805621798) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642887) (lf 109964250284060) (lf 9002920912068589207564) (lf 14429642887)) (node (lf 35738221977629) (lf 1008892084881031196) (lf 8117513249515194957880) (lf 35738221977629)) (node (lf 120410684874907) (lf 1008911876090331200) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 1004418177570586674) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 999903581216882830) (lf 927848737299611694) (lf 936830092259754004) (lf 999903581216882830)) (node (lf 127008023060679) (lf 1080973873006903336) (lf 936859779073704010) (lf 127008023060679)) (node (lf 1990887) (lf 8265096221399022469198) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 945864779774967878) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3506497) (lf 1098971775351734280) (lf 1335443)) (node (lf 11068532865973856059404) (lf 116561655914580) (lf 134152364916786) (lf 11068532865973856059404)) (node (lf 1712209) (lf 9150666019036560490540) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 1004410478438940684) (lf 16846250155) (lf 16846250155))) (node (node (lf 1433743) (lf 3178857) (lf 7305676342096147333132) (lf 1433743)) (node (lf 1515577) (lf 774704901304713244) (lf 7674728338052042227762) (lf 1515577)) (node (lf 134704470319301) (lf 1008926169741606964) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 105014769680426) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698127515) (lf 837761900606865448) (lf 101165002326036) (lf 14698127515)) (node (lf 1581247) (lf 8855446047466539712540) (lf 8707773033276978577468) (lf 1581247)) (node (lf 53332555702301) (lf 113263120072780) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056427) (lf 105015709204536) (lf 2056427) (lf 2056427))) (node (node (lf 1368103) (lf 13086851124) (lf 101166210285606) (lf 1368103)) (node (lf 1044949476249747652) (lf 8855401018067335692328) (lf 1062964968028831826) (lf 1044949476249747652)) (node (lf 893029) (lf 9150566962934502342742) (lf 893029) (lf 893029)) (node (lf 2105537) (lf 1004423676739420234) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 909824986230177800) (lf 13221666949)) (node (lf 131403384971407) (lf 123151745384515) (lf 111063828348996) (lf 131403384971407)) (node (lf 16175079633) (lf 8265096203806836424750) (lf 16175079633) (lf 16175079633)) (node (lf 16175177901) (lf 1062972117002059788) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570453523) (lf 3195253) (lf 7748434228663000907788) (lf 5570453523)) (node (lf 12953526441) (lf 85767007666204) (lf 9002920932959310135346) (lf 12953526441)) (node (lf 48934106488855) (lf 981884780365316150) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114389) (lf 13289119814) (lf 16712114389) (lf 16712114389))) (node (node (lf 85837127663781805736280084) (lf 1116985077504344104) (lf 7674647256766074994708) (lf 85837127663781805736280084)) (node (lf 565315) (lf 9150359772062875484200) (lf 9002902928456405270596) (lf 565315)) (node (lf 778319) (lf 1117009269243183188) (lf 778319) (lf 778319)) (node (lf 17248985277) (lf 105015977639996) (lf 17248985277) (lf 17248985277))) (node (node (lf 8486322021408760414342) (lf 109964250497078) (lf 8560136018197622521894) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 954857684640104492) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040927463) (lf 81370235961352) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 1062964968028889170) (lf 3293449) (lf 3293449)))) (node (node (node (lf 145138219294726) (lf 3342673) (lf 909834881834975240) (lf 145138219294726)) (node (lf 8929061901273685835922) (lf 1008922875703066708) (lf 13959364688) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 963875879145439284) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 122605479329812) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312403) (lf 3408255) (lf 7453367388276404027404) (lf 10537312403)) (node (lf 102816351084699) (lf 7896071240443822080028) (lf 9003056040948131495986) (lf 102816351084699)) (node (lf 1549291054346977364) (lf 1008908577555447866) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577650871) (lf 15571083368) (lf 16577650871) (lf 16577650871))) (node (node (lf 990895282651824268) (lf 981879287706239020) (lf 9002857866071852417044) (lf 990895282651824268)) (node (lf 125907571875973) (lf 900819992306958376) (lf 1098986069003272260) (lf 125907571875973)) (node (lf 140752589668572) (lf 963886874261880908) (lf 140752589668572) (lf 140752589668572)) (node (lf 1056879) (lf 1004418178778546244) (lf 1056879) (lf 1056879))) (node (node (lf 1400875) (lf 954865386523361338) (lf 114360618450986) (lf 1400875)) (node (lf 59928551710733) (lf 900825490133614636) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803303) (lf 108864469516296) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 1098999268176199772) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 81369766199304) (lf 1106053)) (node (lf 8633913991695749628042) (lf 963877535526600768) (lf 9002956957358282653738) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 1116987273641558060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 1004393985764278284) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 1099005860212703240) (lf 9887797121270128132100)) (node (lf 93696104730989123407855654) (lf 1117015863829921888) (lf 7305739413381651562546) (lf 93696104730989123407855654)) (node (lf 64327672078421) (lf 1008919572671742004) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731804368) (lf 1004418176765280294) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1228948) (lf 954870333855924252) (lf 1044912086343942156) (lf 1228948)) (node (lf 12953559227) (lf 8265069172313467502620) (lf 7305793462074738245692) (lf 12953559227)) (node (lf 9224371956933029675162) (lf 8265069192104676802624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 990896933328093234) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368227) (lf 963877534318641198) (lf 8560235087493820203028) (lf 1368227)) (node (lf 118211393151111) (lf 963862685006004264) (lf 8117513259410799607882) (lf 118211393151111)) (node (lf 1925315) (lf 8265123242996786741326) (lf 1925315) (lf 1925315)) (node (lf 1827007) (lf 122608834773062) (lf 1827007) (lf 1827007)))) (node (node (node (lf 872488965) (lf 3195205) (lf 13153894408) (lf 872488965)) (node (lf 130304812884109) (lf 123158725419104) (lf 127555697705016) (lf 130304812884109)) (node (lf 62128917192781) (lf 7822284274044454305838) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722712141) (lf 909832137485139980) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 3342697) (lf 97865930522636) (lf 11745222791)) (node (lf 35737953558569) (lf 7822194192156302082076) (lf 7453376416366379712562) (lf 35737953558569)) (node (lf 121510330671253) (lf 1117015860944044084) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 1062954526829281322) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698111115) (lf 109964250382376) (lf 111060607123476) (lf 14698111115)) (node (lf 1581121) (lf 774711498374479912) (lf 1044938474623008828) (lf 1581121)) (node (lf 15101305051) (lf 123158724870220) (lf 15101305051) (lf 15101305051)) (node (lf 16846315707) (lf 1062972119954849848) (lf 16846315707) (lf 16846315707))) (node (node (lf 10847144912192706764806) (lf 117658683621428) (lf 111061815083046) (lf 10847144912192706764806)) (node (lf 1663051) (lf 8855446054063609479208) (lf 9003056058540317540434) (lf 1663051)) (node (lf 15906709733) (lf 8855446081551400173658) (lf 15906709733) (lf 15906709733)) (node (lf 17248952545) (lf 1062972121162809418) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 990889780730806280) (lf 2617368583)) (node (lf 1071961176664260750) (lf 136352529055820) (lf 127556503011396) (lf 1071961176664260750)) (node (lf 63228026216531) (lf 864791188308672564) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584211023) (lf 1004400583371014164) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3252619) (lf 7453313345080875483148) (lf 12013707411)) (node (lf 1531963) (lf 1008892084880834588) (lf 8560226096787239862322) (lf 1531963)) (node (lf 118211661586583) (lf 8855401025763917086774) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 14966931530) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186389) (lf 94568939159596) (lf 8560090972305744085012) (lf 103914386186389)) (node (lf 1614019) (lf 819747494782468136) (lf 8117477227315245695044) (lf 1614019)) (node (lf 1827023) (lf 1117010368754810966) (lf 1827023) (lf 1827023)) (node (lf 16443613405) (lf 990895278490615868) (lf 16443613405) (lf 16443613405))) (node (node (lf 2751782921) (lf 981891933365026870) (lf 8707745999584586399782) (lf 2751782921)) (node (lf 1053955576127045770) (lf 1080958476085526572) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911047) (lf 122606955347976) (lf 16040911047) (lf 16040911047)) (node (lf 3391763) (lf 1099000918718709842) (lf 3391763) (lf 3391763)))) (node (node (node (lf 5033271307) (lf 3277139) (lf 1062957271447273480) (lf 5033271307)) (node (lf 7852171315) (lf 981902377450422358) (lf 14093582418) (lf 7852171315)) (node (lf 8929206034056162730178) (lf 1116998268757737524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323242088) (lf 1044916484390510612) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14295408773) (lf 774708756574732316) (lf 8117450174931155845132) (lf 14295408773)) (node (lf 9224227824150620029098) (lf 109961632383004) (lf 9002857885863061717048) (lf 9224227824150620029098)) (node (lf 51133398278219) (lf 9150593969139103825978) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122649) (lf 16376127604) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 221207) (lf 1080958479508570156) (lf 8117450179329202356244) (lf 221207)) (node (lf 1026930679425286276) (lf 900822191330246696) (lf 9003074065242245660740) (lf 1026930679425286276)) (node (lf 876645) (lf 1117009263874179148) (lf 876645) (lf 876645)) (node (lf 974959) (lf 1004423676336767044) (lf 974959) (lf 974959))) (node (node (lf 10994736881380318609451) (lf 981886984287633466) (lf 129753781469226) (lf 10994736881380318609451)) (node (lf 59929625501773) (lf 8265006130714777223212) (lf 59929625501773) (lf 59929625501773)) (node (lf 136904835915945) (lf 115461539381256) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 1099008064269221996) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 828753594659684360) (lf 1597573)) (node (lf 7315234859) (lf 1008913531800387648) (lf 107764085456946) (lf 7315234859)) (node (lf 131405666967751) (lf 8265096202707324796972) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 9396019212) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3490145) (lf 7748299120674179547148) (lf 10537246853)) (node (lf 101717107859607) (lf 756690502795198492) (lf 9002839868166017318962) (lf 101717107859607)) (node (lf 64327403610133) (lf 981901273039798324) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 1099000915765919782) (lf 7852679219) (lf 7852679219))) (node (node (lf 1507476) (lf 1008913529384468508) (lf 9003074034455920082956) (lf 1507476)) (node (lf 12953559213) (lf 8855392004271011168284) (lf 8707746011679214305340) (lf 12953559213)) (node (lf 53332555817045) (lf 8265096213702441074752) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284664) (lf 1062972119552196658) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3557105669) (lf 1080959579020197934) (lf 1062930883168370708) (lf 3557105669)) (node (lf 8486466154191170060422) (lf 1116985074618302504) (lf 1062960569982320714) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 8043744303011894837332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 1062972120894373958) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 720904) (lf 1409392645)) (node (lf 1062952877763674252) (lf 136352865214584) (lf 108864268189756) (lf 1062952877763674252)) (node (lf 1513271053890756686) (lf 1117002670428586030) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722466349) (lf 945832893937762316) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1163404) (lf 3285391) (lf 111060070252556) (lf 1163404)) (node (lf 66524816023605) (lf 900815593455075356) (lf 8117459203021131530290) (lf 66524816023605)) (node (lf 990909030104334484) (lf 864791189114060854) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724918087124272185396) (lf 12819251250) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 33537051025421) (lf 954870334661230632) (lf 127553281785876) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 900814494748737576) (lf 8707854098070271393852) (lf 11806492703664705601568)) (node (lf 15101305045) (lf 963883583377424462) (lf 15101305045) (lf 15101305045)) (node (lf 16846332141) (lf 1004410481660166204) (lf 16846332141) (lf 16846332141))) (node (node (lf 100616656707719) (lf 123158389325876) (lf 127554489745446) (lf 100616656707719)) (node (lf 58829979623499) (lf 900815594528817196) (lf 1098999263142838360) (lf 58829979623499)) (node (lf 15906676933) (lf 122608700391487) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 1062972121565462608) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 1098979471933243400) (lf 11208417415)) (node (lf 30240126951443) (lf 981897979403911246) (lf 13288276038) (lf 30240126951443)) (node (lf 102158438002440724053245970) (lf 864793387331960884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 1004410478975811604) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 3449251) (lf 7231970430594467725324) (lf 12013756563)) (node (lf 67623924949035) (lf 7084387479601361141788) (lf 8560235103986494619698) (lf 67623924949035)) (node (lf 1108007568553951382) (lf 864793388137316410) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130803) (lf 1564760) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386137229) (lf 864785697394393132) (lf 7748461254658811691028) (lf 103914386137229)) (node (lf 1613893) (lf 92364077432872) (lf 8707800059272789360708) (lf 1613893)) (node (lf 53332555800609) (lf 1080987069293920352) (lf 53332555800609) (lf 53332555800609)) (node (lf 1153058959936815324) (lf 1098983325056270396) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 3825541129) (lf 1080971125167358006) (lf 9002956955159259398182) (lf 3825541129)) (node (lf 51132727140427) (lf 819749695282135084) (lf 51132727140427) (lf 51132727140427)) (node (lf 15503777959) (lf 105015306240008) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 127550328922200) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476770955) (lf 3490135) (lf 111056580591624) (lf 11476770955)) (node (lf 64325524332597) (lf 1080981569252753494) (lf 14764703832) (lf 64325524332597)) (node (lf 8929206034056095482002) (lf 117661166649396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132188991568) (lf 1098983322371915796) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5838921751) (lf 89620667072540) (lf 8560181039900245147660) (lf 5838921751)) (node (lf 1548349) (lf 981894680399265820) (lf 882806687940509752) (lf 1548349)) (node (lf 104575551798932480008470554) (lf 963880284305670208) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66527500640313) (lf 1004406082942500914) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269903) (lf 819750800632234030) (lf 8117459186528457113620) (lf 1269903)) (node (lf 47834057990151) (lf 8265006128515753967656) (lf 9002920943954426413126) (lf 47834057990151)) (node (lf 942187) (lf 1117010363385823308) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 1062957271447494724) (lf 2105583) (lf 2105583))) (node (node (lf 102816082665643) (lf 1080971125435793466) (lf 8117369126630537445418) (lf 102816082665643)) (node (lf 51132458639373) (lf 954873083708735532) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 6376062984) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 891789696731021320) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 11408850952) (lf 1597575)) (node (lf 4094009357) (lf 13423108172) (lf 11946098738) (lf 4094009357)) (node (lf 8191291231262545068174) (lf 9150548925446248644652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 846753702135431180) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3195235) (lf 6567788564747913576460) (lf 1171471)) (node (lf 7010591510958326464662) (lf 7895963154052764991516) (lf 846774592386596914) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 981902372551442484) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 860285396771553322) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107389979) (lf 774711505823563816) (lf 9002758786880050085908) (lf 6107389979)) (node (lf 532543) (lf 8855401011470265925660) (lf 891816086218522684) (lf 532543)) (node (lf 51133398294557) (lf 8855419045659984740416) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 1004410481391730744) (lf 2056315) (lf 2056315))) (node (node (lf 1315106070263595048) (lf 105564055535668) (lf 9003056024455457079316) (lf 1315106070263595048)) (node (lf 128107132035271) (lf 8265096200508301541416) (lf 8117513262709334491216) (lf 128107132035271)) (node (lf 7047258181) (lf 8855446078252865290324) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 1004418179181199434) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 16375513096) (lf 4630683653)) (node (lf 61026049810471) (lf 117658683621452) (lf 120958896275516) (lf 61026049810471)) (node (lf 16174948559) (lf 1116988373153185838) (lf 16174948559) (lf 16174948559)) (node (lf 13429720636300764741676) (lf 990868890211549196) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1704076) (lf 3482023) (lf 134149814779916) (lf 1704076)) (node (lf 136902151184567) (lf 819740897712701468) (lf 7748542335944778924082) (lf 136902151184567)) (node (lf 1761367) (lf 954873084379824182) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 14966816828) (lf 16712114419) (lf 16712114419))) (node (node (lf 51131384569877) (lf 1008898686447255592) (lf 6936777493816350752788) (lf 51131384569877)) (node (lf 1153027620231151800) (lf 7895981175048344272936) (lf 7453376426261984362564) (lf 1153027620231151800)) (node (lf 1826911) (lf 963886881912307796) (lf 1826911) (lf 1826911)) (node (lf 16846266557) (lf 909830485197799484) (lf 16846266557) (lf 16846266557))) (node (node (lf 127005875298439) (lf 136352529055796) (lf 7231925408891845099558) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 864785690750517292) (lf 9003056064037875679324) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 105012755791880) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 1004423677276291154) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188972292462395396) (lf 3211601) (lf 990895278289027080) (lf 1188972292462395396)) (node (lf 837769598262853778) (lf 1117005970372755534) (lf 13556711498) (lf 837769598262853778)) (node (lf 133605092925651) (lf 1116994970222805044) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 945860935041040404) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 3219847) (lf 846753701665669132) (lf 1220629)) (node (lf 103916399648923) (lf 9150422815860589019164) (lf 1098976173398622258) (lf 103916399648923)) (node (lf 66526426882133) (lf 1008916280176803898) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880279) (lf 14764728412) (lf 16577880279) (lf 16577880279))) (node (node (lf 846763051944411276) (lf 954857689941966892) (lf 7748479269057321205780) (lf 846763051944411276)) (node (lf 11953940565910645915652) (lf 1008898681950601256) (lf 8707809066472044118084) (lf 11953940565910645915652)) (node (lf 106390194929471084095471648) (lf 963883575726948428) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1126034063100707004) (lf 909834883244310596) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12349415590) (lf 109963646361658) (lf 103365502009386) (lf 12349415590)) (node (lf 59928551710789) (lf 837764093791649836) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040680) (lf 105015977410568) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490077) (lf 134155384815704) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476885643) (lf 3277145) (lf 115454627168264) (lf 11476885643)) (node (lf 4094074901) (lf 1008926174237950042) (lf 127558113624156) (lf 4094074901)) (node (lf 64327403610195) (lf 136352864600116) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303419347177) (lf 11140849702) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1761431) (lf 837759151358033948) (lf 7748542315054057996300) (lf 1761431)) (node (lf 33539064504365) (lf 927827290380402716) (lf 9002902921859335503928) (lf 33539064504365)) (node (lf 138003542139091) (lf 927847081589702720) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643491687329514818043960) (lf 891817741525762098) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1564823) (lf 109962841055278) (lf 7748542319452104507412) (lf 1564823)) (node (lf 12027736550504384708614) (lf 954873083440300072) (lf 9003002008747719229510) (lf 12027736550504384708614)) (node (lf 1990885) (lf 1080987063388209228) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 909835989198389318) (lf 2056431) (lf 2056431))) (node (node (lf 129205167038635) (lf 109964250579008) (lf 7231970447087142141994) (lf 129205167038635)) (node (lf 100344827939109294114947084) (lf 1080973873275338796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 122610311200776) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326251) (lf 747678904554258440) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155655) (lf 3408175) (lf 846758097832804360) (lf 155655)) (node (lf 8633913991695816810658) (lf 954868685058244672) (lf 9002902914162754109482) (lf 8633913991695816810658)) (node (lf 61028197556295) (lf 981879282807177260) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855486620552901755048) (lf 134153237331976) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 24740957888517) (lf 3473755) (lf 134148203937800) (lf 24740957888517)) (node (lf 1499191) (lf 1117012567442522202) (lf 134156257230956) (lf 1499191)) (node (lf 46734814781461) (lf 123151745384500) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 1004410480183771174) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429905047) (lf 89620667269148) (lf 8707800028486463782924) (lf 14429905047)) (node (lf 35738221912093) (lf 1080949679992700956) (lf 1044936275599753272) (lf 35738221912093)) (node (lf 138003407855771) (lf 1080969471202000960) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 105015306551346) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4362346525) (lf 954858789453594670) (lf 9002947938064399990804) (lf 4362346525)) (node (lf 118210990497927) (lf 1117002670025932840) (lf 8117504252211544850506) (lf 118210990497927)) (node (lf 1892547) (lf 9150539936938691559502) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 1004418178912763974) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3522881) (lf 11945787400) (lf 1597587)) (node (lf 103915460059277) (lf 117661167280214) (lf 103366441533496) (lf 103915460059277)) (node (lf 53331750412365) (lf 109962840145966) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772246187) (lf 891817738975625228) (lf 15772246187) (lf 15772246187))) (node (node (lf 1695887) (lf 3211625) (lf 7674611223571009454092) (lf 1695887)) (node (lf 35737953558581) (lf 6862963500321660567580) (lf 7748515314347014651954) (lf 35737953558581)) (node (lf 117112149942421) (lf 1080983764853276724) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315731) (lf 93464864423978) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550627475) (lf 864783498371137576) (lf 103364025614356) (lf 12550627475)) (node (lf 1564859) (lf 9150593952646429409308) (lf 9002920938456868274236) (lf 1564859)) (node (lf 51132995575837) (lf 116561655005260) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056411) (lf 101161445818424) (lf 2056411) (lf 2056411))) (node (node (lf 30239724216359) (lf 113262784528436) (lf 103365233573926) (lf 30239724216359)) (node (lf 127556839325892) (lf 9150548923247225389096) (lf 1098993765584666706) (lf 127556839325892)) (node (lf 7852564549) (lf 8855446079352376918102) (lf 7852564549) (lf 7852564549)) (node (lf 17249018097) (lf 1044946171204460618) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1105927) (lf 3260747) (lf 936846584397053960) (lf 1105927)) (node (lf 131403384938639) (lf 123158389325900) (lf 114362363281476) (lf 131403384938639)) (node (lf 1080987069898670280) (lf 8265105211006091182126) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 15906676909) (lf 1099000914021089292) (lf 15906676909) (lf 15906676909))) (node (node (lf 82814444134824463330082835) (lf 3277173) (lf 9002812825677532119052) (lf 82814444134824463330082835)) (node (lf 16711688377) (lf 954848888547082268) (lf 7748569357542543196210) (lf 16711688377)) (node (lf 103367511432038939215151126) (lf 1008906378532192310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641205973) (lf 14966898758) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663781805736280076) (lf 1116985074618228776) (lf 7748434233061047418900) (lf 85837127663781805736280076)) (node (lf 581699) (lf 783718697629237288) (lf 7674755369545411149892) (lf 581699)) (node (lf 1843423) (lf 981902379933450326) (lf 1843423) (lf 1843423)) (node (lf 17248919773) (lf 103360469073980) (lf 17248919773) (lf 17248919773))) (node (node (lf 8486322024707295297670) (lf 100066497495094) (lf 7674728331454972461094) (lf 8486322024707295297670)) (node (lf 129207314768011) (lf 963864884029063212) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577798375) (lf 122605478772744) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 1062972121699680338) (lf 3326217) (lf 3326217)))) (node (node (node (lf 145138219294724) (lf 3162451) (lf 936856480001851400) (lf 145138219294724)) (node (lf 3825639475) (lf 1008922877850550356) (lf 120960238452816) (lf 3825639475)) (node (lf 120410953375891) (lf 981890277923356724) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 990873288258060308) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 3506559) (lf 7674728317161321299980) (lf 14295408787)) (node (lf 138001260109979) (lf 8043645193033766928412) (lf 9003074055346641010738) (lf 138001260109979)) (node (lf 1549304248486510676) (lf 1116994970222952506) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9150697582724241866934) (lf 15839256684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270363) (lf 1008900885470511148) (lf 7305793440084505690132) (lf 270363)) (node (lf 125908377182341) (lf 819747496258879528) (lf 8707854102468317904964) (lf 125908377182341)) (node (lf 1153045214564942032) (lf 981901273039798348) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1007735) (lf 107758515585092) (lf 1007735) (lf 1007735))) (node (node (lf 32438747504683) (lf 954870335869190202) (lf 11409227818) (lf 32438747504683)) (node (lf 51132727140421) (lf 864785691555921964) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404873) (lf 122608834625544) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522847) (lf 1099000919389798492) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1062930883167813640) (lf 1138821)) (node (lf 1417261) (lf 981890282822516800) (lf 9003056036550084984874) (lf 1417261)) (node (lf 114912858300615) (lf 8265069181109560524844) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925227) (lf 860280996711710732) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 1099008059235991560) (lf 81000834017453136196747268)) (node (lf 93696104730989123407855638) (lf 1117015865977405536) (lf 7453313365971596410930) (lf 93696104730989123407855638)) (node (lf 51133264076821) (lf 1080977167783411764) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153054011597586640) (lf 122606687289382) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12349259924) (lf 963877533110681628) (lf 1062926485121859596) (lf 12349259924)) (node (lf 103916399599773) (lf 9150512887853136592924) (lf 7453367414664683094076) (lf 103916399599773)) (node (lf 9224371956933029609626) (lf 8855365002464456196160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 1004423675128807474) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1400995) (lf 981880387217866798) (lf 9002956945263654748180) (lf 1400995)) (node (lf 8486466157489772093634) (lf 981877083783921704) (lf 8707809069770579001418) (lf 8486466157489772093634)) (node (lf 1925283) (lf 8855446074954330406990) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 990900776048754758) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 13288128520) (lf 1409359877)) (node (lf 103365704237196) (lf 123158725681248) (lf 129754720993336) (lf 103365704237196)) (node (lf 12396716473473078771788) (lf 9150449847353957941294) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129722712109) (lf 909804096918732812) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13892706439) (lf 3195245) (lf 101164465455116) (lf 13892706439)) (node (lf 66524816023607) (lf 7895981168451274506268) (lf 7674737345251296985138) (lf 66524816023607)) (node (lf 134705007206549) (lf 1117024657037197364) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 1062972119015325738) (lf 2007157) (lf 2007157))) (node (node (lf 14698373275) (lf 92369916100648) (lf 115458653700116) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 6715389554328785485864) (lf 1062952873400926268) (lf 11806208975238779568160)) (node (lf 14832853205) (lf 131954818023500) (lf 14832853205) (lf 14832853205)) (node (lf 16846250203) (lf 1098983324787834936) (lf 16846250203) (lf 16846250203))) (node (node (lf 100617059377319) (lf 117660831105076) (lf 114360350015526) (lf 100617059377319)) (node (lf 50033081294923) (lf 9150593959243499175976) (lf 9003074072938827055186) (lf 50033081294923)) (node (lf 16443580645) (lf 9150593986731289870426) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 1099000918181838922) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 1044932977064558600) (lf 4765048839)) (node (lf 1071961176664227982) (lf 954876383787122766) (lf 129755526299716) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 954863182198259764) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584210991) (lf 1004406080929234964) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 3375481) (lf 7748461250260765179916) (lf 14161191059)) (node (lf 33539064487979) (lf 1080949679992504348) (lf 9002947954557074407474) (lf 33539064487979)) (node (lf 135804116066455) (lf 9150593966940080570422) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 14966980688) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230805) (lf 107213926858796) (lf 8707664924895688933396) (lf 121506572230805)) (node (lf 1630403) (lf 837761893560385576) (lf 8707773037675025088580) (lf 1630403)) (node (lf 1843297) (lf 1008926176720978010) (lf 1843297) (lf 1843297)) (node (lf 16443613373) (lf 1004423675799896124) (lf 16443613373) (lf 16443613373))) (node (node (lf 7046766631) (lf 1008906383028650038) (lf 9002893904764476096550) (lf 7046766631)) (node (lf 1053962173196812426) (lf 1116987273641361452) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911015) (lf 1564680) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 120952655151192) (lf 3195157) (lf 3195157)))) (node (node (node (lf 5033517067) (lf 3293523) (lf 1098986069003108360) (lf 5033517067)) (node (lf 64324987412501) (lf 981902379597906006) (lf 120960372670546) (lf 64324987412501)) (node (lf 8043744303020015894674) (lf 13422395444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510992464) (lf 1062954525352886292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954848892909928580) (lf 878296495806578716) (lf 8707745985290935238668) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 927851484870721564) (lf 7305793459875714990136) (lf 9224227824150620029082)) (node (lf 67626206978123) (lf 109964048302144) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077785) (lf 16375513183) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 221199) (lf 1080971124496269356) (lf 9002893894868871446548) (lf 221199)) (node (lf 8412670170696942895236) (lf 837761894768394280) (lf 909835982286176326) (lf 8412670170696942895236)) (node (lf 942181) (lf 981902372551442508) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 1044942878508122180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10994736874783114616842) (lf 1008908582051905594) (lf 134151828045866) (lf 10994736874783114616842)) (node (lf 51132727140365) (lf 9150449846254446313516) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108608430249) (lf 115455096930312) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260709) (lf 1099008066416705644) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 846767993437601800) (lf 1138823)) (node (lf 33538124898317) (lf 1080969474624847936) (lf 108863597101106) (lf 33538124898317)) (node (lf 131405532717255) (lf 9150539918246993887276) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040960235) (lf 14966423564) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 3514795) (lf 666609716570521612) (lf 11610988677)) (node (lf 135802102669479) (lf 900812294920142876) (lf 7231970451485188653106) (lf 135802102669479)) (node (lf 64327672045637) (lf 1008922871206674484) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332435) (lf 12819185706) (lf 8255332435) (lf 8255332435))) (node (node (lf 1269787) (lf 1080953531236483100) (lf 7231871355800711905300) (lf 1269787)) (node (lf 12953559197) (lf 9150539909450900865052) (lf 9002893916859104002108) (lf 12953559197)) (node (lf 53332555817037) (lf 8855392024062220468288) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121531563521933496) (lf 1098983324385181746) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6778429481) (lf 1116988376039227438) (lf 1098959680724205588) (lf 6778429481)) (node (lf 8486466157489704943750) (lf 8265069178910537269288) (lf 8707854105766852788298) (lf 8486466157489704943750)) (node (lf 1876069) (lf 8265105231896812109908) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 1098987173548294214) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 106501) (lf 3162439) (lf 14764703752) (lf 106501)) (node (lf 129754989961356) (lf 113260637044812) (lf 111063291478076) (lf 129754989961356)) (node (lf 123709085573321) (lf 954858784151928878) (lf 123709085573321) (lf 123709085573321)) (node (lf 13429734148749317144652) (lf 1004418175020449804) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13959807116) (lf 3375473) (lf 9395961868) (lf 13959807116)) (node (lf 66524279119913) (lf 783712102170083356) (lf 8560181060790966075442) (lf 66524279119913)) (node (lf 1098999269653364884) (lf 8265006136212335362102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434528969722038816768052) (lf 14966734898) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 33537319477261) (lf 963862690173468712) (lf 129752305074196) (lf 33537319477261)) (node (lf 11806492703664705568800) (lf 774711499985092648) (lf 8707908141265799938108) (lf 11806492703664705568800)) (node (lf 15101304989) (lf 1008919579651211342) (lf 15101304989) (lf 15101304989)) (node (lf 16846332125) (lf 891817742196850748) (lf 16846332125) (lf 16846332125))) (node (node (lf 127005875314855) (lf 131952334995508) (lf 129753513033766) (lf 127005875314855)) (node (lf 58829979639883) (lf 783720898263105580) (lf 1062977062656868440) (lf 58829979639883)) (node (lf 16443547845) (lf 107764958093380) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 115455096979538) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 909830483788398600) (lf 13355901063)) (node (lf 63225610018867) (lf 1008919577168183374) (lf 120959567364166) (lf 63225610018867)) (node (lf 102158438020455122562727954) (lf 109963645501492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 891794096455729172) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 3506553) (lf 7305757406889440149516) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 900822190524940316) (lf 9002956961756329164850) (lf 94905178124558541550665754)) (node (lf 1108007568553853078) (lf 7822284280641524072506) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130791) (lf 778328) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 878307491996762156) (lf 8707691946493453205524) (lf 121506572181645)) (node (lf 11953940565911115702338) (lf 927833887449972776) (lf 9002947964452679057476) (lf 11953940565911115702338)) (node (lf 106390194929471084095537232) (lf 1117015866312949856) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1153058959936815292) (lf 891820491177246788) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 7046897705) (lf 1116999922186387510) (lf 990883183661350950) (lf 7046897705)) (node (lf 59928820162635) (lf 8264961094718503436332) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908841) (lf 122607492284424) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 129749620613208) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624254603) (lf 3178841) (lf 1062960569982205960) (lf 13624254603)) (node (lf 3825639445) (lf 1080981571400237142) (lf 15570108504) (lf 3825639445)) (node (lf 1744981) (lf 119860189937716) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1099000914557960212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237139) (lf 107212853116956) (lf 8707754992490189996044) (lf 1237139)) (node (lf 35738222026805) (lf 1008916278163537948) (lf 8117450199120411656248) (lf 35738222026805)) (node (lf 104576584825608357357961242) (lf 1008916280579457088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943320) (lf 882810542271004722) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1564827) (lf 837765199141748782) (lf 8560181044298291658772) (lf 1564827)) (node (lf 12027736550504854511682) (lf 9150449844055423057960) (lf 8117504250012521594950) (lf 12027736550504854511682)) (node (lf 13060808272824844976194) (lf 1008926169741606988) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105567) (lf 1062972120760156228) (lf 2105567) (lf 2105567))) (node (node (lf 96218878664843) (lf 1116994973108994106) (lf 7305739408983605051434) (lf 96218878664843)) (node (lf 59928551661581) (lf 963880282963492908) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 14965997576) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 909804095508938760) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 846770192460890120) (lf 1204363)) (node (lf 7315365933) (lf 13423370316) (lf 120958225186866) (lf 7315365933)) (node (lf 8781650092566125297806) (lf 8265123224305089069100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 1004406080392364044) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3260771) (lf 9002758782482003574796) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 8043537106642709839900) (lf 8560136024794692288562) (lf 9076653869361651925142)) (node (lf 121510330785989) (lf 1008923970718318644) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662547) (lf 860290894329774122) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537361555) (lf 783718705078321192) (lf 6936741465019331723284) (lf 10537361555)) (node (lf 516155) (lf 8265123215508996046876) (lf 9002902924058358759484) (lf 516155)) (node (lf 51133398229021) (lf 8855446067257749012544) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255266907) (lf 1004413779926663224) (lf 8255266907) (lf 8255266907))) (node (node (lf 1315106069726691332) (lf 107215269134388) (lf 9003074038853966594068) (lf 1315106069726691332)) (node (lf 128107132035269) (lf 9150539916047970631720) (lf 990906273405534288) (lf 128107132035269)) (node (lf 860261) (lf 9150593983432754987092) (lf 860261) (lf 860261)) (node (lf 2105593) (lf 111057050468426) (lf 2105593) (lf 2105593)))) (node (node (node (lf 565253) (lf 3342663) (lf 846774590507466760) (lf 565253)) (node (lf 11142328850567594852366) (lf 117660831105100) (lf 127555966140476) (lf 11142328850567594852366)) (node (lf 132506252353737) (lf 7822347324439237607470) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177963) (lf 1044912086343999500) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 3506545) (lf 6789203536828359393292) (lf 1204243)) (node (lf 12416639145) (lf 837755296490618908) (lf 909824987169898546) (lf 12416639145)) (node (lf 48934106587207) (lf 1117002670965456950) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641320661) (lf 13154902084) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 51131384569869) (lf 1008913530189774888) (lf 7231925398996240449556) (lf 51131384569869)) (node (lf 140750441922748) (lf 8043555127638289121320) (lf 7748524331441874059332) (lf 140750441922748)) (node (lf 794719) (lf 981901280421822548) (lf 794719) (lf 794719)) (node (lf 16846135485) (lf 1004413780195098684) (lf 16846135485) (lf 16846135485))) (node (node (lf 6715398561535624495238) (lf 878304194132918326) (lf 8707664934791293583398) (lf 6715398561535624495238)) (node (lf 99740291233316286277107722) (lf 109962705928236) (lf 9003074078436385194076) (lf 99740291233316286277107722)) (node (lf 7047274535) (lf 76972189384712) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 1044950575089516626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 145136138895364) (lf 3244369) (lf 1044938474622779400) (lf 145136138895364)) (node (lf 1089973376620322978) (lf 963886881576763476) (lf 120959835799626) (lf 1089973376620322978)) (node (lf 133605361361107) (lf 109964048203828) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 945837291984273428) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 3416479) (lf 8707709956493916209164) (lf 46732801187861)) (node (lf 103916399583387) (lf 900825489059872796) (lf 8560280139982768406578) (lf 103916399583387)) (node (lf 66526963769431) (lf 1117002671233892410) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 14967079004) (lf 16577880247) (lf 16577880247))) (node (node (lf 990878240020267148) (lf 954870334929666092) (lf 846758099712180244) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 1080956277062271016) (lf 9002956971651933814852) (lf 97926681115943859833552900)) (node (lf 106390194929471083827036192) (lf 981897974504865868) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1153055660864929980) (lf 1004413780731969604) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 15570641062) (lf 109964250529850) (lf 107763548586026) (lf 15570641062)) (node (lf 42336231399437) (lf 7822257251347178405932) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004648) (lf 122608163454984) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522845) (lf 1044956066809110620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624369291) (lf 3293529) (lf 990907372917112840) (lf 13624369291)) (node (lf 7852236853) (lf 1008926176385433690) (lf 129757136912476) (lf 7852236853)) (node (lf 48933972369429) (lf 113254932774964) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856721) (lf 14966636582) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 878304192388087836) (lf 909804096448970764) (lf 12282159251)) (node (lf 33539064504349) (lf 954848888547278876) (lf 7748542339243313807416) (lf 33539064504349)) (node (lf 138003542139083) (lf 954868679756578880) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445145505848) (lf 1004411580500721714) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1826967) (lf 95668450983982) (lf 909808494495481876) (lf 1826967)) (node (lf 118211393167559) (lf 963880282695057448) (lf 8707908146763358076998) (lf 118211393167559)) (node (lf 1876163) (lf 1117015860944044108) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 909835982755938374) (lf 2056415) (lf 2056415))) (node (node (lf 102816082649227) (lf 105564055633984) (lf 7748479281151949111338) (lf 102816082649227)) (node (lf 100344827939109294114897932) (lf 1117002670294368300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 127556167467016) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375405) (lf 765693303332175880) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155659) (lf 3506479) (lf 882786895388639240) (lf 155659)) (node (lf 8633859947400709554314) (lf 954870336271843392) (lf 8117477213021594533930) (lf 8633859947400709554314)) (node (lf 43435743043599) (lf 1008900880974053420) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150634525732254580904) (lf 134155384815624) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42333143932933) (lf 3244381) (lf 1098999263142838280) (lf 42333143932933)) (node (lf 30239992635415) (lf 1080987066810892384) (lf 6936804531906789441586) (lf 30239992635415)) (node (lf 64327135158293) (lf 131948912148532) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085498367919587536) (lf 1004411579695415334) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416376981) (lf 107212853313564) (lf 8707809035685718540300) (lf 12416376981)) (node (lf 33538661785629) (lf 1116978477548535836) (lf 1062950674377670712) (lf 33538661785629)) (node (lf 9224371956933029675210) (lf 1116998268757835840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 97862910935090) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6509830173) (lf 954870335063883822) (lf 945837291514511380) (lf 6509830173)) (node (lf 127007083520135) (lf 927833887450169384) (lf 8707800062571324244042) (lf 127007083520135)) (node (lf 1892515) (lf 8265105228598277226574) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 108864469663814) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 12348489736) (lf 7158066364012550996100)) (node (lf 130304812884139) (lf 117661167542358) (lf 107764488110136) (lf 130304812884139)) (node (lf 62127843434573) (lf 1116988373152989230) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023324234301610) (lf 891789698409218060) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 3260777) (lf 7748398199865981878284) (lf 11745222795)) (node (lf 31339772813353) (lf 900814493943431196) (lf 882803389405626418) (lf 31339772813353)) (node (lf 134704470319253) (lf 1117012562409111604) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 122606955724842) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698111123) (lf 878307491728326696) (lf 107762072190996) (lf 14698111123)) (node (lf 1564855) (lf 9150666010240467468316) (lf 9002956967253887303740) (lf 1564855)) (node (lf 12839366271999406669900) (lf 117661166649420) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 2056379) (lf 122607895248952) (lf 2056379) (lf 2056379))) (node (node (lf 10847144912193109426215) (lf 116559171977268) (lf 107763280150566) (lf 10847144912193109426215)) (node (lf 127557309112518) (lf 8265123222106065813544) (lf 9003002015344788996178) (lf 127557309112518)) (node (lf 958565) (lf 9150593984532266614870) (lf 958565) (lf 958565)) (node (lf 17249018081) (lf 1062960575552520266) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 945853783786012680) (lf 2617319431)) (node (lf 855780147877691534) (lf 131952334995532) (lf 13154058308) (lf 855780147877691534)) (node (lf 1728595) (lf 9150593962542034059310) (lf 1728595) (lf 1728595)) (node (lf 1080994218402152620) (lf 860280997248581652) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659219) (lf 3309941) (lf 7231952416195958210572) (lf 10134659219)) (node (lf 16711622825) (lf 963856087936040988) (lf 936846584934170674) (lf 16711622825)) (node (lf 103367511432038939215052822) (lf 1116992771199696950) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547861) (lf 13557555274) (lf 16443547861) (lf 16443547861))) (node (node (lf 85837127663781805736230924) (lf 1116999921246863400) (lf 801722103438393364) (lf 85837127663781805736230924)) (node (lf 614467) (lf 900815594260381736) (lf 7748542345840383574084) (lf 614467)) (node (lf 1827035) (lf 1008923977697722454) (lf 1827035) (lf 1827035)) (node (lf 17248919741) (lf 122608163684412) (lf 17248919741) (lf 17248919741))) (node (node (lf 1384489) (lf 954870335600754742) (lf 7748515307749944885286) (lf 1384489)) (node (lf 1053962173398212802) (lf 981879282806980652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257863) (lf 122606686879752) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 1098993765584617535) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1138699) (lf 3195219) (lf 945863679390810120) (lf 1138699)) (node (lf 4094074931) (lf 1080980471888609364) (lf 129756331606096) (lf 4094074931)) (node (lf 133605092909203) (lf 1008911876090232884) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722695761) (lf 1004423673115541524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312389) (lf 3539327) (lf 7748515293456293724172) (lf 10537312389)) (node (lf 138001260044443) (lf 8265006121918684200988) (lf 846777890921480248) (lf 138001260044443)) (node (lf 1549304248956297302) (lf 9150512904345811009594) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2039929) (lf 15838576735) (lf 2039929) (lf 2039929))) (node (node (lf 270359) (lf 1008900880973979692) (lf 7748515297854340235284) (lf 270359)) (node (lf 1026937276696404162) (lf 7896026211044618059816) (lf 9003002007648207601732) (lf 1026937276696404162)) (node (lf 140752589668560) (lf 1008922871206674508) (lf 140752589668560) (lf 140752589668560)) (node (lf 1007727) (lf 122608700555332) (lf 1007727) (lf 1007727))) (node (node (lf 58827026571307) (lf 963872585778118714) (lf 120957688315946) (lf 58827026571307)) (node (lf 59928820162629) (lf 7822284272944942678060) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404841) (lf 111063492804616) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178789) (lf 1062977068226936936) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1098959680723648520) (lf 1204357)) (node (lf 4094009387) (lf 981891934036115520) (lf 9003074050948594499626) (lf 4094009387)) (node (lf 131405666967755) (lf 9150512896649229615148) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742795) (lf 765688908842614796) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246859) (lf 3440993) (lf 81373255860236) (lf 10537246859)) (node (lf 93696104730989123407757334) (lf 1117024662070427760) (lf 7748461271151486107698) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 1117005965339246644) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 1004423674323501094) (lf 1990771) (lf 1990771))) (node (node (lf 12349259924) (lf 981891931620196380) (lf 8707854071681992327180) (lf 12349259924)) (node (lf 12685107373) (lf 8043735265026314502172) (lf 7748515319844572790844) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 9150512907644345892928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 1044940128856637490) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1466531) (lf 1008901984982138926) (lf 990873288056700948) (lf 1466531)) (node (lf 7896134315035445444742) (lf 1008898681950797864) (lf 9002956974950468698186) (lf 7896134315035445444742)) (node (lf 1990851) (lf 9150593980134220103758) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 1004423676470984774) (lf 2105473) (lf 2105473)))) (node (node (node (lf 73733) (lf 3260741) (lf 13556596744) (lf 73733)) (node (lf 129754989961386) (lf 131954818703472) (lf 134152767569976) (lf 129754989961386)) (node (lf 1513262256791076940) (lf 109962840342574) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129722662989) (lf 1004413776973873164) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892968591) (lf 3244397) (lf 103363488743436) (lf 13892968591)) (node (lf 66524279136297) (lf 8264916049926136627228) (lf 7748524321546269409330) (lf 66524279136297)) (node (lf 134704470204565) (lf 837769591349788726) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528305913909) (lf 1098983323848310826) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8043618171440365453450) (lf 927848736896958504) (lf 9932832788) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 6862963506918730334248) (lf 1098981670956761148) (lf 11806492703664705601592)) (node (lf 121510733455517) (lf 136352864600140) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 1099000916973879352) (lf 16846250171) (lf 16846250171))) (node (node (lf 96218610196615) (lf 119859854393396) (lf 11140792358) (lf 96218610196615)) (node (lf 58829174317131) (lf 9150666016837537234984) (lf 1044956066809086040) (lf 58829174317131)) (node (lf 15638241477) (lf 9150666044325327929434) (lf 15638241477) (lf 15638241477)) (node (lf 17248821441) (lf 1004418179583852624) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 1098976173398310920) (lf 11208351879)) (node (lf 1466419) (lf 963883580894396494) (lf 134153572876356) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 1008906378532012084) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 882810540257738772) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3408249) (lf 8707691942095406694412) (lf 12013723795)) (node (lf 67624059232307) (lf 1116978477548339228) (lf 945853784188928050) (lf 67624059232307)) (node (lf 1108007568553951430) (lf 9150666024534118629430) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 14093639762) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186381) (lf 819749701120606252) (lf 9002812830075578630164) (lf 103914386186381)) (node (lf 1663171) (lf 864783491727261736) (lf 9002920942854914785348) (lf 1663171)) (node (lf 53332555800657) (lf 1080983770759037018) (lf 53332555800657) (lf 53332555800657)) (node (lf 16443482301) (lf 1044940129527726140) (lf 16443482301) (lf 16443482301))) (node (node (lf 57728185999399) (lf 1008913531129298998) (lf 936839987864404006) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 7084369473998944649260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 778248) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 122610311200856) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3342675) (lf 1062958370958917640) (lf 9597722763)) (node (lf 4094107701) (lf 1008923975214694486) (lf 129756465823826) (lf 4094107701)) (node (lf 8929188018558074372242) (lf 113263120072756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132323242064) (lf 1062930883168428052) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1237015) (lf 783715955829489692) (lf 9002893890470824935436) (lf 1237015)) (node (lf 9224227824150619963546) (lf 954873082634993692) (lf 7453367412465659838520) (lf 9224227824150619963546)) (node (lf 51133398212635) (lf 927851487286640704) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528306077753) (lf 16376389748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86441664369572614215221262) (lf 1116987276527599660) (lf 7453376399873705295892) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 900825489865179176) (lf 8117477228414757322822) (lf 1026937276495052932)) (node (lf 876647) (lf 1008923970718318668) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 1044942872669577284) (lf 2105595) (lf 2105595))) (node (node (lf 10994736881380184383498) (lf 1008913531397734458) (lf 6789203553321033809962) (lf 10994736881380184383498)) (node (lf 59928820162573) (lf 109962706124844) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803301) (lf 122609640030216) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 666609712007053320) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1044926379994693640) (lf 1204359)) (node (lf 59927477723179) (lf 1080971125838446656) (lf 114361155321906) (lf 59927477723179)) (node (lf 113813078204559) (lf 8265105209906579554348) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 801717705861644300) (lf 16846266603) (lf 16846266603))) (node (node (lf 11611119757) (lf 3539297) (lf 8559955859918876213260) (lf 11611119757)) (node (lf 100617327796375) (lf 756690504405811228) (lf 7453331380370105925682) (lf 100617327796375)) (node (lf 51132995510293) (lf 1080980466318344244) (lf 51132995510293) (lf 51132995510293)) (node (lf 7718199347) (lf 11409285162) (lf 7718199347) (lf 7718199347))) (node (node (lf 3959660571) (lf 1080971123422527516) (lf 7748380189865518874644) (lf 3959660571)) (node (lf 12684992669) (lf 8043744272225569259548) (lf 7453376421863937851452) (lf 12684992669)) (node (lf 53332555816989) (lf 8855401031261475225664) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315186360) (lf 1099000916571226162) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3557138437) (lf 1116999921649516590) (lf 8707854076080038838292) (lf 3557138437)) (node (lf 114912455614661) (lf 8855364989270316662824) (lf 9003056054142271029322) (lf 114912455614661)) (node (lf 7315726437) (lf 8265123246295321624660) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 1099000917913403462) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 15570108424) (lf 4630618117)) (node (lf 1433647) (lf 113262784528460) (lf 114361826410556) (lf 1433647)) (node (lf 14027448521) (lf 981880382318805038) (lf 14027448521) (lf 14027448521)) (node (lf 13429734148749317144620) (lf 76972190007308) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13959807116) (lf 3441009) (lf 120955675049996) (lf 13959807116)) (node (lf 66524816023593) (lf 7822203199355556839452) (lf 9002902918560800620594) (lf 66524816023593)) (node (lf 1098995421161226388) (lf 9150449851752004452406) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724904574675183108148) (lf 12819300408) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 51129505521677) (lf 963877533915988008) (lf 134150351650836) (lf 51129505521677)) (node (lf 141300197728441) (lf 7600833269868454576168) (lf 9003056046445689634876) (lf 141300197728441)) (node (lf 14832803997) (lf 1080977173689270350) (lf 14832803997) (lf 14832803997)) (node (lf 16846332093) (lf 891816086688284732) (lf 16846332093) (lf 16846332093))) (node (node (lf 127004935774343) (lf 131954482479156) (lf 134151559610406) (lf 127004935774343)) (node (lf 99740291233317385855918146) (lf 819749693805723692) (lf 1099005860212703320) (lf 99740291233317385855918146)) (node (lf 1099008067021611204) (lf 12818571352) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3219847) (lf 122609640079442) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 945859281344233480) (lf 13356032135)) (node (lf 63225878454323) (lf 1008919579315667022) (lf 129755660517446) (lf 63225878454323)) (node (lf 102158438020456222074355730) (lf 954865381221548084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194287) (lf 909808494965243924) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161436819) (lf 3539321) (lf 7453331359479384997900) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 837755297698627612) (lf 990889780731117618) (lf 94905178124558541550600218)) (node (lf 9076798001593970114710) (lf 8265006138411358617658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 1826904) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719730837) (lf 94568939356204) (lf 7231970434992514236436) (lf 121508719730837)) (node (lf 11953868503918561476612) (lf 954855485616848936) (lf 945863679793578052) (lf 11953868503918561476612)) (node (lf 106389051217826615441096736) (lf 1117024662405972080) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1153058959936684220) (lf 891820484734795844) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 7046766601) (lf 864793393975787578) (lf 9003074048749571244070) (lf 7046766601)) (node (lf 44535388921869) (lf 9150404810258172526636) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642281) (lf 105015708942344) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 129757338239064) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476787339) (lf 3211609) (lf 1098989367538040840) (lf 11476787339)) (node (lf 7852204085) (lf 1117010366271782998) (lf 15838576728) (lf 7852204085)) (node (lf 51133264076883) (lf 123158724870196) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107217) (lf 1004396186532397094) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237127) (lf 819744752848519196) (lf 9002902897670079692812) (lf 1237127)) (node (lf 35738222026797) (lf 1080973872201596956) (lf 8707746009480191049784) (lf 35738222026797)) (node (lf 104576584825608357357895706) (lf 1080973874617516096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943288) (lf 882803389875388466) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1826971) (lf 864786796906020910) (lf 8707754996888236507156) (lf 1826971)) (node (lf 12027664488512300269574) (lf 109962437689384) (lf 9002956972751445442630) (lf 12027664488512300269574)) (node (lf 1892581) (lf 1080983764853276748) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 1098986074036666436) (lf 2105535) (lf 2105535))) (node (node (lf 129204361732267) (lf 1116999922454822970) (lf 7748461266753439596586) (lf 129204361732267)) (node (lf 59929625468941) (lf 981894681473007660) (lf 59929625468941) (lf 59929625468941)) (node (lf 128108474212521) (lf 120959097602056) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162411) (lf 1062926485121237000) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 882798990016725000) (lf 1335435)) (node (lf 7315234829) (lf 113263121031246) (lf 127555295051826) (lf 7315234829)) (node (lf 8781650092566125265038) (lf 8855446056262632734764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 882810539720867852) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171595) (lf 3309923) (lf 93467883945996) (lf 1171595)) (node (lf 9076653869361651826838) (lf 8264898035527627112476) (lf 9002857882564526833714) (lf 9076653869361651826838)) (node (lf 134705007206611) (lf 1080981565829988404) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662515) (lf 891817740988891178) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537361547) (lf 92369915904040) (lf 8707628896098669903892) (lf 10537361547)) (node (lf 516151) (lf 8855419025868775440412) (lf 7748542341442337062972) (lf 516151)) (node (lf 53332555767885) (lf 9150593972437638709312) (lf 53332555767885) (lf 53332555767885)) (node (lf 8255135803) (lf 1004417078461595704) (lf 8255135803) (lf 8255135803))) (node (node (lf 1315106070263562244) (lf 13423370292) (lf 93469628776486) (lf 1315106070263562244)) (node (lf 1044949476249747652) (lf 8043744278822639026216) (lf 1098992666073038928) (lf 1044949476249747652)) (node (lf 7852630117) (lf 8265123247394833252438) (lf 7852630117) (lf 7852630117)) (node (lf 2105585) (lf 122609103208522) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 882803388063301640) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 119859854393420) (lf 129754989428796) (lf 11142328850567594819598)) (node (lf 15101206729) (lf 9150512897748741242926) (lf 15101206729) (lf 15101206729)) (node (lf 15906726061) (lf 1062954524816015372) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 3539313) (lf 6936777489418304241676) (lf 3422724115)) (node (lf 136901614297257) (lf 864776894657495068) (lf 8117477217419641045042) (lf 136901614297257)) (node (lf 48934106587159) (lf 954863182198439990) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662549) (lf 13154115652) (lf 16443662549) (lf 16443662549))) (node (node (lf 85835946946058649289785356) (lf 1080956280485314600) (lf 7305712375291212873748) (lf 85835946946058649289785356)) (node (lf 140750441922744) (lf 8264916056523206393896) (lf 891820484265033796) (lf 140750441922744)) (node (lf 778331) (lf 1008922878186094676) (lf 778331) (lf 778331)) (node (lf 17248985325) (lf 945859282216828988) (lf 17248985325) (lf 17248985325))) (node (node (lf 8486322024707362447522) (lf 864791194952532022) (lf 8560118003799113007142) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 94563100688428) (lf 9003074085033454960744) (lf 99740291233317385788735498)) (node (lf 7986798663) (lf 122604941836296) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 1044950569250971730) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972292462395396) (lf 3260753) (lf 1062952873400696840) (lf 1188972292462395396)) (node (lf 1089971177395601554) (lf 981901277938794580) (lf 129755928952906) (lf 1089971177395601554)) (node (lf 120410819158163) (lf 105558217064500) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 1004418175557320724) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645083369476) (lf 3359103) (lf 9002857861673805905932) (lf 10182981059645083369476)) (node (lf 138001394393259) (lf 864776895462899740) (lf 8707854092572713254962) (lf 138001394393259)) (node (lf 66526963769429) (lf 954865381221695546) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 15570821224) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651873428) (lf 963864889196724268) (lf 8560136008302017871892) (lf 990895282651873428)) (node (lf 125908377215173) (lf 1116985074618105896) (lf 990899676335767620) (lf 125908377215173)) (node (lf 141302345474257) (lf 1008919572671742028) (lf 141302345474257) (lf 141302345474257)) (node (lf 1056891) (lf 1004417079266902084) (lf 1056891) (lf 1056891))) (node (node (lf 127555698237606) (lf 102265520750650) (lf 108863060230186) (lf 127555698237606)) (node (lf 59929625469003) (lf 8264979109117012951084) (lf 59929625469003) (lf 59929625469003)) (node (lf 13282196226605860044840) (lf 107764957872136) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359007) (lf 1062970465587028060) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624500363) (lf 3342681) (lf 1098993765584617480) (lf 13624500363)) (node (lf 64325524299797) (lf 1080983768276009050) (lf 134155183489116) (lf 64325524299797)) (node (lf 51132995625029) (lf 116553870311476) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347153) (lf 1004400584578973734) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14429642899) (lf 864780749122306076) (lf 8117477196528920117260) (lf 14429642899)) (node (lf 33539064438813) (lf 963856087936237596) (lf 8707773031077955321912) (lf 33539064438813)) (node (lf 121510733373595) (lf 963875879145537600) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955257345633878072) (lf 1004413779524010034) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1564815) (lf 107214061273134) (lf 8707773011286746021908) (lf 1564815)) (node (lf 127007486189767) (lf 981894681204572200) (lf 9003056051943247773766) (lf 127007486189767)) (node (lf 1876131) (lf 1117024657037197388) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 1004413780866187334) (lf 2056383) (lf 2056383))) (node (node (lf 129205167055019) (lf 107215269232704) (lf 8560136020396645777450) (lf 129205167055019)) (node (lf 1695823) (lf 927836086473424940) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 129755190755336) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391789) (lf 9932275720) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p36314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc142908cd8aa0f0ca4051940ea39b03ec8e65505830a0be408b8142aa0716ac30347dd8f26137c29094f30443061c44b8221028505063c984df29e6061c44b81410443209c3ee4141828608840a04cd983123362a80c11b0e3e112427a54ff8e4e0baa2aec53d0ab953f626f84db174153ee2e48606a9f3194c3288592a9ef0c9c07c829aa9eb223c468c8d311a153ce29e81870a421562a78c5c90c0553be1ed83f5220553b68b6936308fa4d72a75c7710ef21d4aa54c3430076037ca54835a88df1aa42374be186a20d2c25b4adb97c22ba456d82f7156153a63cf86430ea947362a486df0706135288dd11b23a612148e654e7a49e44dc242927088df035c23754e58f3e513ca6d8592a9c70e941d4840d0729336629e879b0ab2516c1994be199b22fb417c8be0a9c315143d0856285db0c9417647fb90321feaa6fc0cd08e153762a3854908d5536e2e885cd0f19336617f830519b1536639382eca89f1e7ca2754d786a211baa6ac5bb0092534e2ee94d180c2533e45487c391121f0aa66c0f9053d532e0c585c9037d0bbe19282eea9930c9439382eea98f04840b054c58c4a01fc104424d8652093210bd09f215e085c85c54c38b361772a5fc249221f197c32d8592a1ff12f4272435786860d5a2b3c06903dd10f621e87ab0acd1ebe1d483a508260e5219fc7af067d43ae87f94bf21d60f6c88754bfa1fe52fc1ec90eca983166c1ad54bf87be43fe88090ff07e2438aa5ec7790ede1c5aa5dc0fb09a54d961f083dd26c952e601b94b2a96f05c408554b580da07baa59c5a106b920c64448830a96305c408854af818200e414084870e0e506aa56c8890fa152ae0c780f7019e070c2c1825ea95320cc3e9c8190fa52dd62e98b74a94f03740a154a58b561724390441d8a8a10e4052841ca9470c8c3d7833aa9431e8c3ac549f8f5e0cf2a4ec31529371e8c19e549986860f9c2d08358a92f4fe43f354958e421e743c65493869a152c2a48394a9231ebca05548f8e0a1c343c641ed80da07b2a46c0a50169522e2d385a326d552260e591a6a90f035c239428d863e0a32a42c03106b2520e02e94818f8220aaa2cc31b28b151fe0188358a8fb0d3402880af072951ee1488b74a8f301d41e454779036200e4708802a8eb14f42ad814128e722343ebc8dd0fad51c607d8110916b22d442747218e461c842c9546f814602e2a36d1ad039640c20e0c18b03814e1e03a83ca96eb062c5ba50f9a4ce0f6c92c50e5a1f24d4c8729344a1f343e41ee83db220943e69c383f521f151ae31083cb078e007c3948592a8d30c8c19f54678b5a1c2c3015465823213da872c3e307b64392a01c54b015e500aa31c07507995186394845d0a15517e2d586190c8d517629e818928b2156ca2dc82311272254449545983120cd2a2bc03f018e009aa2ac0f905720442a29c71f02360b52a28c3250e5e513e328878ca89b010c1b5544b8d861d5aa24c6a901ae097aa23c0a3016551162ce819ea8871704026837aa883072ca1fc19d287b017ca1dc7e90f83236c3e054398cae1a22a1bc7af286b10fca055433888e12c238cc7270f191c5638c87710e2950be1f7942ea86322bc3f5542f8cce10c2a16c1d7033950ae01583ef011550a601a821f0341509e16e8182a84b20b4457c8cb115d1fdea1287f68f731ee446286b6907f20fca12c8d91051508e01b8211284316a40ce541f8cf619d43c6541d890e0304070541b8b4e0a040d054198dc604142695417830e05bc2ac87df11c2222aa0ac0e10f9f1fb445987ce8e0f1fb43dc87cf01bd1c0638087070f19504e020836aa8231954344540f8cae0932466c80b11c22332a06c7250a15502e2a285668f7b0d3c3de54098b920764149805303851a3608381828d0f1a1c3b9868ca80f183c1ef863a8f7b189403f83ca8f6f16643e087c30f6e1ef446188a90d6a15c42ee54058e5e0baa063c0c9018e060aa01c661083950061a58397081a0dac2bc83caa7ff0ca4125475d8a961984210475b8eb61dbc3ae53df831e4f7a9fec54b08394fee3b6867111be22d647088b4906b236441f47b38f6620d2426c8bb10994fb61a593eca7f323643fb53f7906e21029fac0fb030521ae3dc886aa7e716ec1bc48a58f6e22929f8c5dd0ae21ac29f7c5af27dd20de3db88368feb236c3fa53ef86960e741b553ed8b6a12bc1b742478652091a3f9c8d90fe54fae049815ca7d303fc081802681fb040407e8026a7cf151c05280a1004e117c28585090c420f2a9f2c0f701ea009a19ec32306794f8e39281230a1532de34485ab0d152dd602b81c286670c6c1994b698196097a5b0cb6105660a941588b6896c32d8465b82a716e92d8615482b516c14f8684f821f23d542ee10f90baa6030bec66a52f3a5e611dc24492f0a5e74bcc23f9300a7bf032c34f825ea5ff03e408852f7823e048c1e652efa5ee4bfc1fa92eea5ef0f8c1ee92f6a7bb0fd498653db82e605829eac18b0b0609640e253d1a7aa4f6c9e850bfa17e09ac86f53db84ee099494f53d584de4f529e9c26f27a54f663bb876f02420bb29ebc26b24214f469e893d584fa099c94953d384fa48ba9e8d28704d64baa9e7c42b084e34d29e6c7770eea4f2e02780530305043e07c810ea79301041b753c7807e03b29e2c479091246229e1c221042e427a9e0c1890661) (ReplayFast.packedGroup 6 0x55963a684b8a86350c431d556381d20572ab0c12d0e621432628c78109a919ce6288c7a8cdb19cc3b1866caabf061c2ad555d830a556a628cc89195a2d7c179943519561e5c2159543159e0c5418b8c6b179a0c6c0c495530c66552440f88210a2a20344598ca70cde19cc2a381230c9619340ea81cd191e309c19480af18a2060aaa1c2f3030e148c2ad9549111a31ac3eb9542aab71e6419955598a9211649f1555781464ffaaaac5350ac5554e3cd8332aaa351cc0a2554f81b6042aaa6cc272a97028ca9755498f360cccaa3d45b0ab555164598670aa870c4c1858bcd18b6022408b8144aa83148c644553f80ea0262a9ec7250a1954ee41288beaa7350d463d5537aa621572a9ad447184d54ce2ad9531912622f2a97c65727fd54b633093feaa57193c11f54e7a2d2539aa80c5af06cd53b6435882ea9cb03a4085433f86460cfaa71c7fb0fc553360918ca6801300243ef54c18b56180a44ec16f113952fe32a841ea9731694a8d54b38b5653c2a55c6550d0552961be84d4a90b1954345547f88821a1aa3ac0d70d520982a35c00b002e03b2a32c18b29c94f9e04f93e6848b0ca4122545d869e538aa0bc53d282d4fc62cc93f08497062c12541418a420502a27c3272999512e19494bea883061ca3a541b868652129f9c02f28814f068b494eca6cb0c6ca2e51878a8a461a473c53f2a0123961f1936491c70fd4a5c48e18062530246fc723289d237607c94aa91b7062ca5248d9868652ca465c34328fd07b630981ec918b1eb434448bb8a7e519245cc34527e5225601c941a91130d3ca3548558f3a512a19ac31b066908f6190823c877f0d1c1df455b8a7a156a1bac34506e90dee1a2837a851f0c7c147423f864208fa1ddc34707750a2e18f828a904f0c6c9e0433186360cc2197c31b065d0cb618d832c86b30d0c1ac435586860d521aec34306b9114e1a4845286ef0d141bb4379868a0de2227c349089d115e1a4845688a30d2422844f38a7e13ca27bc53f09ed102e2a1840a89e314fc27847cb904e1f2a412c8271049205e41388169023209c408416f912a05ba3edc8950fb5206644a88548fe320643f847c990321f223e2c8190f890026444800890fb222443e4861911221823e3c8890f8d21b6444886c916722ec45c48539176214a400c8bb1001031646e80c491072374441484991ba212240ac8dd1029202646e88088fff23743ff489b91c2226a3ddc8e10f7522064708880909f2384427481391c2204a405c8e11015228645988c490f722cc43d48879196221a42ec8cb10b9210e465884290ef236c43b485b91b6216a3f2c8d90fc91ec646c87b090cb2364432476d91ce1db244fc8e30ed92276472876c9137237c3b64575913a15d244cc89b0ae91f9644c85748fc722842ba47df913e15d20b7c7e302dd1f2e3f2816e8f771f7c0b740c58f960312004c7bb00111ed63da80088f631ec40045529808612ac1b742d5863a0b5216bc31d05ad13d629f84f4898b150426244c78a82131a204c54308110ee61a383b8877b0d1c1de43b7868e0eda22ac34908a9156629e85588aab14f42aa45578a7a155a9e2c4912789545e1a59516aa130624a8454ff864a53faa06c547281910f62a2843ca7930d2c9e454bb8a9252eaa6cc32529b1537e1a894dea8f7174ca3d55278f365162a5ac613296951e61a79478a90f1aa4a435463869e518aa14c5a32851514e18e9452a70f0d3c9c35443868a510aa26c34b2899504e1a59412a8c3151ca30540f8652503aa02c32528094f8e29893e284930ca412444218a961082101c18d0405081e0c68206840b06341025525869e4f221b6c34b06d90dae1a5836a8a0f151c283436986960da21b7c34b06dd0d9e1a58366879f0d3c1e743c9869e0f221e3c34f078d2da60c78b688837152c20d44198a96106220fc54b083d0a7e193829e85430c9c150446b86a211aa178c32505e10bae19282ea85d30c9417441c38316070a0dfc18b037d07160c581c484130634104425b831e096a12fc18f04bd11ce1a8847288db0d4423641bd831606f21c9c34d0725135e2a484d689ab152426a44d38a92134a14dc32705350a76193829c84c7063c131425d831e0972130c18f04c1082e0c6820a872b0d341ca4391869a0e421c6c34d07190e3e1a6838e87970d3c1e543cd869e0f32238c35108e1133e2a484ce89a31524268433b86460cea19cc3230671158e2a285628a1f151c287450b8a8e142a284c5470a1114362a3850ca5ef0d3c97b45618a8a15822b2c5450ac954461a69510aa170b04a8554dd86a25372a62c18d298950662a49418a893063ca24552380824fbaa04c18b28114fb602193ecaa43195c3454ca18172013c0e04c5181de03e407d8ca118a1092e0de81c30b9a092a650cca10da20a3a3f0c7e102dd1f4644487d101bd234e07d810a90e72254439480d91a62032a8fc04f0305547632b8684aa371ad41ad95199062231a88dc0bf2951445688a911aaa2f16cc1b755158c7a19042c9551380ae0e92122c78d048a060aa88c0570ba60e52a87c0ab014e009a1adc34306b554362c2801b0381542e19386d901f20a72a84c53d0f3615628c3c5330ac545a68b4847b0926123c8b35169a30e121c2419168a30f461c24d935688df0d442375115a22a445c24d91c6a22b121c241911499b3)) (q (ReplayFast.packedGroup 6 0x3374188812129b2339c3aa818f0d3e081c010859299cf0c44aef4c3399d6109467347fd884656cc3cf946f0d0e17f461995b717fa527467c86890ca219242f982cb040a079417b87fd23b647ac05d941307d60f9c0ac92488ffb1ff40f2823d1006206c6be88018312554a3fec09d1ac1088e0f282f704461ff44008803104208f43b18332ab6f108cadb5605ac0a581e6bf84251b2158162158d2eac070484a6c460b8d3e1b22304c6090aee182a613c121184d580607280eb004d57fe22c84d2abfb011c0d555778cc255daafcc0e902bd57de135903aa8a70944a2955c981e65722af3c0cb04b5579608284d4ab93150418e86d104a20a34408876caafb0d441a78508aaef02bc12648578da20a323e5c7cb10ad55263b787732a5b1434656c17327f932ae07d94a4994f05cc2864c8f914a2262644c0af2a5931ee452882a98d70104a8b4c5b864a57225e6c17301712b3e18295ee93771e84a1a49b9991226e46568c7b137610f465549bbaafa051a4dccc892aee051a0e7c6430d11051e4dc81cf028e48dc4dd8bcd2bca31ac17b8c5b0242532405d808f2bce51bc10349bb9372025cafb49b9abf2073cafb89b919561e842b2852b2af2329c64481cf191d26e6afb8091012a2b3c0a3949b18d632244dd89b90a461e6caa49364a1f343e492255f9abf22f32afdc5890d91561e10382030c4a561aafccacf039e051ca4d9237060a31aaafbc1cf01751c8e3918208abeb087490455f386fa0e7aaf8c883111957be19995ed828a57ae3ed8822abd355041ad55e78c3608749334c8f991e51e41d69258ab671e84a0555a58f3e190ca1c55a19126156a0e7d5b3039d563e09694c8aa930a8ca9ad3e50221073ead081cea99b025c0594c2783e653220e7ccab039e062463581872bcd073e6568cab1912309c56795e518d61e5c0e78bcd0c665334337864b2bd153360a389bb137222f445f8893104a156caa98515299a0bdc653808f012602c462d854702464f8c392832503060bb407e9448839f32b46558c89184e2b3caf28c6b012e53340e79534823b047408f8026839f025cad281cea99b051ca6641cf8c9a1e5c2ad93651116224440188b3039e19c2613d5e518d61e5c291855b2a92222c44882f9060a200c4598c5b179a1e5c0a395eb184e563c0f986490cde18a411755eb98d61e5c9b2864d0ce2073c04e95e9991e10dc63d41cf8baa0a8c11f81a3039d533628885152999579ea4e8aceabcb051ca4d55e381f6135214bc29704bd57864418850abbf0484a6455dd81d20432aedc3710baa0e92aecc7710ef21d62aebd0b721620f6485955d583e608b2ae9c1e523b557461ee924cab9f1b6c3c655cd875a572e327840aab931cac17695c78d461e32ae2c64f0479570e2ee95c1914a1fa2adfc82311261572aded5bd07e60f8492155bda4920f7492e4b5f8e5e0bba0e7c1cf03be2d7aa66d4cd02c156e6392852b0eb1560e34c86c8aad3045c17c81448fab1eb419e4147828e55a43ea84232b060564adc8c892afa1f52adcccab2b6b1eac2b247d5ab6a051cab495b9179a0c443cf8c5b28de309c0f291e30faa56ee30d8204ab7356d40a395b7812e02eaadad5692b67110463d53f58a924fd2ad8c7ad0d1556be9f28108ab5b039c0718026ab53025ca235569828e55a4aaac7a12aa9568621f8c7aaad332b40a382f319561e5cad0831506220c5c6358bcd0312556caa488210a2222cc64486330a2a19bc65386490c96193439281232ad21432ad1c0e9022556360c49548aa6f54dc337554388b252ea0a3c1472b5154e60208368a90b1e64ac64673834607720a3c673028e108ca9c8cad0f3e32242129484aa7356840a3cacf030e54e45e682f32a8631ac3cd8c890a4602242ad888d112e1f5c4128147104e036c1518112aa87550c656879f2b1219caabdc247049a196c10455438f2e550c56755418fe220caa9cd5a30f3e5504a9c8caaaa83568c32186732af65502ad5c71f075a13daad1d5a32b5332ac3d09538ab4f025405d55a5813602caad1ccad2a8256862158c88aa830c4c567954118d606141799548ab3f108c2b25543aa863222acec7ad2b11566e398850eab3302540488026ab2f05e408444c78da203cc263559581f20a72ac9c0a101715646326958cab1f028c0f993feab1b5574ac5d53b0cdd56261619468ab0f04b4286548598f6323c2fe9484ab07108c05d557b88461a1c2fe8c7aaaef108c213957aaa9b087c85253eb82361c7c16b4c9987da088a3ead26728721a241098651040a478a339d5830ce655dc65582f3137626e464487d5159e0c5463581892a92144428a851f18f6329c64c80e9024611049f593e701711f56ac1957719560bcc0c385230faa552463547d5aaee32ac29181872b0619cc179831306162f3462d8089022e05143ea87d7102622342ad875f05ae078c0f2954cab0b05e40855583aaee32ac644957d884655f2ac0c37f0b2555fe0a9810aaafb1094abdcc8f2af3029405c55778ce655d622187ab281555ce2e481c0aae316cc1b3556f82461432ab6c16d0c96102aab5c5d30725559e0b980b48ce719cc3b9876f0f1e32b41798c892ace32ac21587490f46550c6358acf031255241888317066614545e68821194e18cc45981230cde1434325864d2ad353146478c27015e4ffaab3c7a10ce5) (q (ReplayFast.packedGroup 6 0xc94193825704aa32ba727c3250652083410982051d2923860eb88e12cfa3b0a723c04500c138fe018804907b638ae75183589c3f13e403a8471079a005c2c081c491c3012401788e11ee250f41928323288a06741348267041a393c7988319043e054c70f48e19c1a23844654e0d805e012475148e1805e01241a28e0d1d462382706c02f00920c9419184751c5638fc1fa8e6d288a06741348267041a084c7238e9d2cbe3832736c049287938fe01780491d5650f41928323288a0674a11826904ce083471f8e6d2cbe3d42715c5bb068a0c9419383291c563b1c7d383dd1c7e598c039820d0416067430685810b121f9c0e287b30fca005c1bd86970976535c7e04ec7864a0ca4757c62500fe082a715c3f507b63abc039807f1c553abe1928329041618947634ea390663a863e28060828f39e4b3e8325064e0ca40a385770b2a15e42bd85af0b6a16cc0df81c5038e011400a80170416098c7758ea306be3a847ca8fe91e2a3fac75783450b7600bc3088213033a1f9c3d987e506f61a5c25d94d71f913a86192832704c60ca41058ea11df63c3c74d8f11068a16ec0178611042606743f387b30fca0dec348967e9d430c94193826302f61e1475084d529ae3f9ca6a969b08f63e02a6ac6ed29a93f9e3498f911f7a00bc13584bd08f6030c0cf8ea9ad06114a750cf871fa20d1434983250652082c2dd8fe70f661f9475488b91d560ffc30783cb1d413f9e3f38f05805e09aca224ea98b760d14b4f4ea39cf259f40a385950b5e16d42d98329064e15dc0df81c7038a0c942bc8015041615ec00b82631dd6011400583691d523f447c383250652082c751802f1fb216ec1a28fe71e0a09aca2287e72d3f1ecc3f288b90c2618441ff83cb1f4d3f9e3498f049dd738146ff8de31bfa37246e98611068a16ec109869304d61f943f3819a9d530c94194820b038e59f47548e051bfe378c6fe8dc91ba618441a285bb0dda1a4c647cc8f0bb93aa6b3e878502f6135423a83250652082c0e3969b2d3e3aa43768eea9d533f9c754802f042650fab4fc7770f0a1c3c0bd8d4b097a53547de84a502155a7630887e4a9ab00bca6a569b9f223bec7ca802f0d2609ac37686b52c8251120a3d69b028e39e2b4dce792d2705ec19383292d26532ab4cc61307755a5e005836ead2b16041e5569383b204420a3d67d02f6042c021944d06de0e9c2118146ad230c94193965cad0b16641369684ad1f21ac41d55c38b3a570ca2241478f0a59f40bd83250eee0c9c191811102164fb4252870f2bce0b240e3968f2d2237f40a38df0ad230124b488fd11fb23c14b46c26b005e5a32b48c02f009201843e087e92d223fa478785a704d6067ab48c04900c21efc3d985bb2d160dec25e8fc8ad1f1ddc3c2870f2d1e3e1a0a3ce05028e374ab47cf911df63e540a3c6ed04d6051ab46d43d28895a2e2cc86ed29a95a262a1809d02dd5a1e05f82690f9d5a16349966aad0721b43f756818f7e0182b3fc4bb29ae3c02b3ec32706523cb62e9805703893c8e7918f2d1fb21bbc7e84f2d8de61bc47f44f239e463ca43768f2cacf700e413a87ceacf317e438756778b0200540e256758c32518ab39c5af2a5159c6af481a0acdf16ec1ba566d89f2518ab35c6ed09261ad2b34c5b509524f22b33c325064e035c3548262accb22bc31b5663864a0ca4b295661864a0ca4add565f82a60c62b2ec69f04b9596e34e96598b5a1b22b2bc155278d595637689b8aca701cc10147cf81be1f3ca2256518b7601241bd564f80725912b26c7770f0a1c5ab25c5bb298559262e38392ac8f1a5c0618452ac8b1c1c0cf564383421ad4b20c8a10fd958feb1b82c8ac7b036cb1c563b82f60442b1cc17b021558de3bb87850e1d52fe21d94beac6b55040ce563388ce135ab18c7a50bf61a12ae3c6a72b8d58be01c8198ac5b1eac2218564ac574ffc12681f70362164ab14c7732815572e04e95caac4f21ac2ba5581a7fa107c1e09580ac4b1dc43c08684ac4700bc0e985a704ee5886030943b033d587e09687310a1558763ce86c30e25586e04f80a1004d58663d38562ac2f0c3ca6456158dc20a829c2c515075a10949c256138da203cc147489f902a227ab08c5a906b5583e81381d724555836447889111a222cc37e876b0cd1582e9f484d4a8af01cc0c69456ac1310a457b5551aaa21562b03c21f2159577e93b821f2169571608284d6a17742ec94255b78d9a1be29cad0eb11ca4d2c1fa939481a303540688182aaa74e4c88683dd26c1546622c84cea7d710842224d61801633ae00a809899bb0c9409081828fff04841774297a7aa0a5a111c4232b661ffc1118cdd1b1e109c6be4cdd844610ac2148d608447108cad982232c0e36c264cd5190d61311e857821123b5215e0798856987f0bdc0f293ea98670b5c61983329877079417b871f0236554c16b8c33902a2072607c0730ff91ffe21195788ffb186c1034223884655e4a4e842328de56dcad987fd0c5218f466e8ce7186630ec1118d1f1842311c6c782f703ca02748ed95c50ea220148f387ff1931088e2118425187e343c6078189017602e4040809b044530ee6be8d611876341c60581890c9e02740f282f72aa63396a3b823c986730cc6724cdd840e01dc03980b68ffb1e7c211946f2b6e1a1c34485fd0bce17cc3bd86510ffa) (ReplayFast.packedGroup 6 0x403c7f786911d5615ec2ca826b04fa09dc80090052006097c130829105960b647fd8ffd0b7a1844a718f7681c315e42ca85770052003400580e10c761a44060834905021f4c7fb8fc108a6115425d84e907260f347f98ff50b76183c3dc85749f830a0443288c10d6d1f4e1408fc110de1f4c3f8941d112a02246924fc19f821a44060845309760e4c83784bd21053f0614086911d573aaca144fbd8b7601241bc4f778c2208642b34f2987c634923fac29103851f3e2de95fc8c770a040eb80c10f9d03862bd85950052003c0708ff903ae18ecb4390c48f6b16ec2ee463b8182075cb3d90d1222659140eb827b04be098486f828505220b6484e90a90b7a011c10981ab1e520672070c0c10af61654014800f0692038484681d72cf64c2431d92e52c8a09ec12f826126720a1414882d923ae483c2de804700d206ac3fa87b48c77075c014968681c315ec2bc85950052003c0068fbd043e3ddca1487e70fd6219445780e1209e39cc27483cd20ee183c1f1863a81c30304a1487ef295a038409c9061043e2f0c18782609eef087c134827b209e41847e0826120320b2c16c81cd1eee408a7e0c27504be0a448294f879f0e0dd27dec5950052087c0eb8fa7833a1fbc3e180649f2b01ac1f1808a9f2322e47c3d68f08a13e061f78d249ef70f8c1dd4f718522097a7aac57b0aee00a4007800b1ee23d549db85950d224ed4885821f05023aac44a4f71a332466c84b8f7109760e4c8ba84bd23213dc67b88d3a9eef18440ce94970acd3dc6348844728323ddca1487e710ca114c0618f709eef09ac7b8c25f22953d562238f55072612eca0c8f7b1eee3dc49df4f7b9ee244427bbc0c11ee23ddc383c70728513dde134825f25c53dc6060869108a621bc3e9828101bd3d567aa90f326fa4dfc7b6c21f295d3d5625e84471a763d4e07d84d09ea311f423d919a9e9f1b8cae24f498af215dc2068391002a0f2a7a1c03d03413cd601f80ed1e63007404c4f0b9e92099c7854f298fea1fa2791c4f929bd3c560c295ee9e2302fc3834e7381861a5c22a4dc1904a235a657c24f1b8216a42d38cae8c730d74a1286389cb70d6ca7684529b833af477d8f0f007a370472d849b0502387a72dd6912cce051c7e48e05090a3c426e0cdc12cce396cb488e730906051c788c0471cd137c62d58df09e1f051c0e58dcc9e031a4435b4efb864a0c9caf34899864a0ca444c4ef5843e0672778c4eb07793b1e2dd86670bb53b0e02f94cf0bb53ade2dd85da9d674fdc1dd4e9d8d3a535a73cce9d033d051e73c9693028d3a8e0a980989d3f52041ad4e9b84ee067a734c0311d460d6a712c235045a186c1054dfd864e0ca4a6581d91d6d37c633e86009bbf184ca7194b48107020c3d84dc9a7f207ba12bc325064e0ca410296770405051e0a382571b7716742d48f6c84af051c12b8e78859b18649c3425784ae36ecb3e87770f0a0b346e48f911f2a1c3cb3e89b90dda3e1a6e4c32706520c8c6ef8dc91fd258dc6f881c7037a0b240228dfd2c463ca26f8c03d033e1fbc418835b091e3f426f1c49b223537263bb87851b921c3c01e8327064626e416481c7033e1fbc3e18e4f1c0a1bb46f84dc98eee1e143888f2313710b36b1e82cc91c300e40e99620859b095c6dd967d1de2372416688e11cd205ec3c284d5074a3f4463984bd1d663ef2470c049007a075cb1042cd8d5a238401e8dbb2cfa3e440eb819f0fde20c41ac8de31d3e59f4166874d1e690b3619282cd074a31526f1d66104523b1c71283dd1ef53726b3e8dfd1bc61ab477888e12cfa0c9419383291d86071c74d81bd037e00542c0820b074a37241668c549d873b0c01e83430b621dfc0ba83270652067c3f387ef0fd21ecc41888a506b60d64b2584750dce1b243a585830d1e162434e81c50fca142c022801506f20f341d78de69de359f47aa8ddf9eda377c0eb8edf805e383602496209b7736ec7068ef51dbe099c7bb874d1e613ace34e80cd094e535a706ceb311c2099c74d8ef1007a59f43a6874b1e6a3d247a1848906b638346ed4ef19d3600f4b3e8f951ea638140248ea306b63f643a884891fc53a6e74d8fe903ae381274dce9b0e9a3d3a74dc1d71b9923866dd967d1e2a23847878e9b03ae374a74dce9b007a3bec0ce4e9b841a598474d820f0e9a3bc277dc5b10fde1fa441888a506b6592c23a86e70d921a743a58f0108fe3c2a775c327064658fa759cdbb04d63aca76fc26b1de93aae3dc87ec9c3f57a40cf425784ae387a727c04900c1387e7598dbb864a0c9c194825d04b6160c00b81c491c30c9419388e0995f0c941938f772cba3bd2470cefb2cba3e5212bc2571dbd2266039820a84af23846ef8dff04ae379c76388990c22372244cc2571bce22643478697007a0c9c1948dbb038e06f40df8caf002a16046f587b3079a20a427c835907e237da6ddcec7007a0c9c1948dc91bd6084c0ce87ef10620d641ad83f107ea11d46fb8e1f1b75226612b803d06863b0c19288990fc620dc3f88caf038e067410682131c9e53146e44cafacfa0c9c19481bd037e011400a85811bc6379c3efc3cb07fe22e212bc03d06863b0c1d583db0c1e393c7558257195e1f7a761d67d0b76378a727c77f064a1e241938329041a393c2c08627038a00541014eab87b600f40d08e9d8fde32be418835884af)))) (q (q (ReplayFast.packedGroup 6 0xd74225844d076a20a4435c7b10fca01141b9886a9e733fcc7dd84791f9d1f2678e877d1e86166c7a68f390f91238e2a285470a36238a79ccff309123eda3e4c3e11fe602043e48f391f893d3623f87d29e870f847f980810efa15140bb85471ec613ac3e98d750a422c040b0874d062e3dd410f8c049e3b3fcc0408f9b1f463d741f9847f1e3a3eac79cc54502ee151c6b28d670a2e3bfc57e4f1d9fe63e6c7d18f5d08fe0fcc3be87750a8a151c314821f1aca359c6008517201a2bf277fc74d02c139ce7f9808102ee151c7338e5902ba397c2758e73161e11dc7314e739cb2399c7f98e5f09d60f843be87d30a8a151c471c5211ae922be2ce80350341022e0458e488f930fdc01b835d105a22bc3e4486b8b72524c7c748458d3e06ae06582608117129c25784750eea15142a487830a8e022c0d588e31ece3d8c7ae8f6b09d623943078d6d1aea3bc426e88451af221ac38b82c11ce64f7c77c48e39dba0d0c471882d115e3b8c2cb8ecb0f93087ca0341ab9dc61dd42a285490f06151c7d58fe11fae3f147ba83dd09d6166c01b8d6d1aea0d7426e88291af2219438b82c11ce602369ef8f1281173b8c3a68475095e129c0d580810a9205dc2a3816101163d9c7b18f5d1ed63ccc275813d162e1b0c8a6408b806a16741ad80350b3a20a441988650f921fc47a1819d03aa07340eb8eff07ba01ac0468f391e9a3d04275808a9dff3cf41338efe811739cc0458eff9d123c7477f829127bd022e1ee806b01153ce609e8dfa835700d42ce85490a96086c3a68f331e9a3d1c7a08f3d09d6426441487f3106a21947788e730ade15cc7798455089e4f7c00284bd050a3ce4a8881ab1d01475e2d48f42a33b151c2a59478a33315142a48d47085235228c9c44b0fc90de602685c106f1460ea7a86fca2ff1df43ba85450a8e14e40ac8754a2fb128c7f9517782fa45d69f6810a9d433a843f14ac3990a2b0c28b8c82a2e311fc6b251618b6654a28aac3dd06b945362a28547163a13745905129894a3fba88fc5490a8e152c1e483c7003a446e2c48472a233151c2a5807f0c4a0f3a888c69f04c1442e06d9052a1e7151c2a583c9078e00342bc836e8ec71d8c2ad50a991421ac284ec5490a8e3faa84cc3f306b9425e0be8110a12b40142ad508f90ee20aa672c79b28b202743278ce4a0df1104837508d8f0e1dd4345506f830216cc830d4130165414e0be810aa01b0c5c3ac500ba0060cd2802d5310ce1227e38f889f28a5400eaa288209ffb002c2bb836a9ff711d423c8fef1c693fe606684729fdf15242a38fee9fe71a74a6e4fef819a11b23dcc35b0f7220ba7f5c351290d3fa671495111c153f9e2a3854b1fc718641e346398c1e168431c4fd9ab7a575a7e8c2c528d13f2602b956a9f8353d437c4f81ac122bb2782c7a50e2d1c663cf87188fa30af414f45758b3259aa22bc0291f0240ec2ba8f050b4e11d414086910fa2115a7cac5c90fe906ae0e681aa9f03010c0608ffe9de301ac1f08ef09ef7087c44a4f7784d60a048004f558b8e0e421d9c21b07653d46a0a94288aeb15d478247d3888e14443e94f2984fa086c0d04f0580863ffa2bac57520753aae37684e0918f1c9428347d38a0e13ac1f08d648f8f13ac6b24575890e1a4401482810b4e1f1c2ba941c8f8f121c34885a705021adc46487f1112a022463f463b8c36191a2bad4ad08af231c35b43b384f604e4a0a81a0875f18641e543638c4a0f32003c041008616d42d9836306ca16bc070800b001a003c0148007090e11f493c4007800e3d448c84007800e403c23d900a800f15ec2bc85950aee0ebc2ba83b3000e46040eb821f079606741ff87e70fde1ecc4308fbd22f21034a179184800f15e42ca8577000e11ec8be4007879a0f2c0eb821f033a1f9c3d983ff1f7a13a4432847b0d22001c22b84bb072645c2003c1d7043e06743f387b307fe3ef423d800722e2075c10f819d0fde1f1ca15840d23050ece8ce917f0d22075c1d983cd07961f9c3f784e907fe1ecc43287c31f7a45dc1c984bb08ae001402f45759e52467423d91928767075c7558f0522990ebe84c847b21290386014800f001a002c7aa80e10aea423c2bd85790b2a15dc1a4863b233a1a440eb83b322ee012469296810b761ecc3f28fbd075e0ffc1e5917e8767075c348839309763aa48a68eab07661f9c8bf88650fa60f32754c1d70d22030c7548f048767075c34883491d561f9c3f688651142349422783b30fca16f488c8f7704ee097c14891549eef1ad437691929d57067410d821122c2447c16c82608c7715ec2bc85950aee18ec7c081d7043e06743f387b31d5646147949181079610341ff8fbd22f13ca60eb821f033a1fbc3e38f949d57075c10f819d0fd222943f383490d223aac7948f77088e45bc1c9941904bd3aae34881d7043e06743f388650f660f341e584e907fe1154227800509760e4c45c91288c77165431d87e703ae3bd231dc8650af216540eb821f033a1fbc3e3863b229e39cc7ca84e9079a460231dc21f0b2a075c0ce87e9114a20d47c0857906921a4431d826b22863aac89f8f778b761f94692862b0bb53aae2bb83911e920ffc8a0806b0c1e3dea31dc691043e075c0ce87ed11421fbc3e386b50dda18ec8a347d389d2113a31dc8651ce63e5427483cd22f915d62ca8349201a) (ReplayFast.packedGroup 6 0x82416c8e67034e00bc023806103521fcc3df41a79bea39246ee408b8a8e59d4771859d213a069c7458e891cee3a341a486910c26022a0d3c5472cea3b8c2ce909d034e1bb47538f9f1f6e37d41a386130d2200bc0238ea0834f427477185490a8e177445188a70fe6228474c8285057a1f3c0d38b43174a2ea44a28dcb1bde079c8c94e9981961df40bb8b692bce1a3c1778153278e11d4358486b8b3a382c71c8dbf039a1bb44354e719dc6151cb3a822b1b66077475d827d0a8e152c5a989b916b22d5437683ad1f3d399e7408e8d1c9309f4b2a4e1f807a387a70ac07304120b6401f80cb031e1dd43c1829116d20cf42c78027035e1c3c1644dfb80e6081a6a8cd510e963b726a8d053005638546fd8d510a8e59d47654dfb9ae63b426ccc153278d35468bb84eb1b32354477185490a8e152c1d2951103ba36cc5c683d91d8136ce0e68e7c90d700bc4354d518a8a15242a38d3d1a9a351469483d91ece13743618d509b3311fc6cc4da38f8a20f26ccc4771ecd1f1e23f83d90f8d35ce2538fee9a73075c6e84c7b8b66504a601c5470a9601d41e74bff8f0e1dd42a2854b0d0a1112578c02b0f0e1dd42a285490a8e152c6a58af11a6635146a3879302325104211868323312c562cb969c8dd3097c1784611893e3fca226c5bd0b763672034cc7b298500ae0158ee3162a35cc0348e710ace113488f8fc48acf15242a585bd0b761ba2226c567223234e42ce85470a96113430683c68acf446469c80350fce1f4c701444d86924fe43f285670d2e1a441658f13108a3fb2034c0691c91112e02393f280d335cc30880690056446458a8d39006a3b8c2ce80810462151c2a5911f07920f1c76880150b0215e4a498ec50b76112c1fb83f51dba54a4760444b869215242a3854b180a2ffc601844d06e6112c0044d738056446474c4d39843e08447564b159fce00aa1ddc5450a8e2c52015c02b20a60eec01a8ee30b3a3b2c774821f1a720f8c30794309a731f4c6e843bb806a3b8c2ce91611d820eec41987f10ea23aec69c88af843609f445743bb89de1d2c1dd8f9b1f5a120c1ad437988020de269cc74b1ddd323e2568eee962b055c29c47d38b3a50b23e5c59d03391ba67c995111d21154e30d820889df12847f744c18c261f921ddc3dd06b104f60c4879b066a516ca84408b8dda323a015c08102ee022c0158e671cb205741f08e751dc61dd42a287831cc61c3c37684ef026f2c1c28b8d7c8057022c1dd802b098204dc1f091290eea1e0c2a3870f027a154c37484eb08ee3662374cfcb091635aa2a9c54509de35f40748517160d13be2a38d78827b0f842a38fb709d635e209bc3bb011600ac26083e122523b8c2a384ef0aa61f2c37686e91f6e13ac3e98137162a04f42ae4b158a8e152c6ae84011f162c54694413d912e20942a38137054603a45808df5027a0cc468082c303ae2e3209bc13701d22c0258ac08103020e5c05a47d38a8a151c6ba47cb8a8a151c7ed8fcb09d635d42a4854709ba35b22a9c5450a92151c2a98fdb1f9611dc6fd45539dc61df43768fb709021f4a277c4ef0dde1bb479344ef9fb61bcc79744c19dc63eb427784c10dda3e7a277c7750f061c3a260cfad22523e6c2408f9f22523e6c26084ef0aa315142a38d511aaa350c28b80e915f113be2a285490a8e0e5c7bf84bd1b46369c28a8d7289833e7c2a28f9907da153c6be44058f96102a1a1c5490a9616f42dd8e852a223d62015c3bb01160d0c7ae8ee31ef23d9c3768db30f061dd438785450a9214ec2a3854b1bc200ac58a8e852a223d641d28d391aaa35446a58407080a154c2a884ef09da130c260889c962b3d9c7bc86ed0b3216f479c486b808e534a1a1c78301161dd438783bb1dc62c541a186ed1dad0d0e43583429b3b15242a58e8d2a223e2a58acee3162a16f42dd83b4962b3b8c01b859b162a42647d688330f8a1e0c3ba870f06863bc46ce85831e06381c786c1d71c9d3c0e77183b51f2e524c0228e0703a2017a778cfdb0a8a15242a384b11f9637ee2758d9709ba364a58ac49509123f6a435c0370b3615c42de85bb076a125464c9098876b15242a58e932a223e5a1a1c3f3006e166c1a1854710d63eb47ed8489213220a441a8b151bf63fbc3f28d790a8a152c1da8d8f0a2e03a45864dfb8a8e12c47e584eb1b3136762a485471ff12c562a485470ae61a3c7788ff91f9521ae01b859b0efa1dd42a28547092a426441788a110d612c46cc8d9d0a2e1ac458a868f0d261a443ab831103563c0a435c4950b3615242a380cd08e61a3c35843bb81163b8c2a485471f463f942cc83bb08ea21ac6fd8f6b1e863eec1a894871e1a3f3c34986ed04d6546a7a1cfa301160eec43594331bf73b8c7f285990eea1e0c8948fbb0e1e3f3c37687c90a92152c78e84bd1f1e54447478dfb1e73011c0e894d29e3b15242a3854b1b4636241d68d7287770eec435c02b1bf50eee7f28fef1f761a4477185991f4601ac4358e731ed6120c1ee85490a8e152c6b18d651ab20d7422683b5077620a2739c0432a2d21ae7f78fbb1fc20f8c7f28ee30eea1e0c3878fcf08f61bb46b547c98a92152c2de85bb1d1e54447c7408b9dc6022c73993ed1e3a1f2479c8f6a877720d41a3886b07753ce61ee80371dc6166c7f98fbb00d60d1c2a485470a963ce46b18d651ab2)) (q (ReplayFast.packedGroup 6 0x3e8e3d09186904f1e6c4134c0f8452303a7cbc0a5297d3e4e2a393e29f1f00f41ac4f8b8b36232a7c2c0412a7d3dae2d2835a9eb313e41e64f4daaf6080a7a1c15701d93ce62c8858f27d2009c1c284d49e5f031c0764f2b8dc65792793c5c30b8a1e32790c5af28253c362978f0c9e3f1b3c1464f1d80e601bc9ff4f0d88b23c0e091850a9dfb1e043bd86ab29f13bc630a85ab0b253ba63c487810a92040c26a829f80a2060a0d9c1b3053d3b1e13d8267228d3ac605081829d5b3ab4134828125993ab68c2826b22853a86750826b04d245e2750d13f05024ada74cce9925c60a048a54e9984d609a48cd4e93a68609ac9504e91a9b64f2c0e14e8f82ee05d4744d5c704c13a1e2a580a503053a0628b8558928b13744a24e7f910e21a273bce7707e20f6c9904e77a6220f7c9864e71a092099c82c4e678626526a72dc6590b2539263bd93fc959f061c3cd8ace9c8f1e6c9b24e1980fa13fc1e64e0b80e608226e5c7730ef61d4a6a2c79d0e1d34ce3d48fd0980711f424984911ef23fcc7b14bff82322e625cdc18702852e660c3814495e30614ab449458f2656da44ac897104a549a3f2c5490a8e148c3ddc5171ad90ed62a285490a8e2bfc58b85151631030e8bb80c283cf12bc82940c3833a0d1404585470a961754760859b221600ac8298d511ae6079c0618e391fae3edc784803d0d2e0ed43f2882906b20f6ca3c8f9e876b18343078c031f3d030e0f385d52216414c6b9802b1d82166c0ce83b51c3238d47fd8697018612f401e8e5a876b079c2ea910b20a635cc0ce8d511d820dc41d2819d0baa414c2cd803d112a20a4419882b10ca1f1445287bb076a3c346f78dd5097a591a1dac6e720a612241da84db02aa2bc244ac5450a8e0d6c23a8e1507691eee69c964a876b11e42448fba83cf06741b885d51d82442c8298d511ae6079c9ef8291074a1e0c2ea87750e2e166c3dd8fd71e4e00f40ea88951f620ed4a4c48958baa2ffa3ddc5d517fe1e1c3ba85450a92152c2ea86830f761bcc6a58d552c0a12f47d747bb8f0e1dd42ea86830a923c847958f1f097a199c6a44769817e09a4a5444f589ea1da43dd47c9973213745cd45b98d3a11ca2a8d4791eb9113613a819e876b20ac4528ec683cf3a340ce817d0baa0ed40f38e852a9e15242a3854b0056414c7059129233a3a2c74484bd1a6635141d68d2683cf0ed40ce808b0eea1e0c2ea859b007a414c2268e8b1fde13bc25384751d1e1c3c0f38550889b12f423c835b10521ecc1bd80491b8d0ed61da95db03390ed62268e89033a1dd43c185d50b72382c3e48e8f2cd21c3c0f383b510d731ac8bf47c98b72382c020844d1d121f246358e9107be1dd43c185d506de15ec2da94dd0e1e3a4c0f38e8b08f635aa3e4c44d1d1206743ba87830baa414c89484af1d161c3c0f384bd1e3916e60be85d52a9e00aa1dac49d076a3c722b3d62708a511362ea919d1c16442c01543b5897a3a2a1a1c895292e07b20f3ce930dda3a320d3c427172906762a4854b1d8a544473e408b8b7a16ec67581d7068616ec2de808b1c8e09a42dc85bd0b76079c743808b1c8e0d0c2b485d50056414c0d3802f04ce21ac3e4820d0fde0672045c17d022205f4aa785bb0b7a15a42dc85d50056414c04581a70ace00bc22683b527be0a4474387c90fde0674106821d10d51f262dc87c31b9511362ea802f0b7a16ec22687c9068615a42b885b90dda25140ce90a90fd9251613e820d1289391e2a4854b1c8d0d0e2dd85bd06863672260c1d7033d0d0e2de85bb068613041da4343a2ee0d0a3e6c7c10f99037e01c80de86870d0c3e485bb0b7a15a470f81d719d538560aa85388f9316ec2de84750f920ed47f98e491c2a11e41a147c98b7616f423d848b1c2a1f2427790529c9311d42dd85bd0baa3fcc70a847d08ee00ac3e49669034d391e77e95111cfd38562a4854b1d1654447c24dcb9c8e524a675c5490a963794a888dc689831ab42dd85bd0eea1e0c2ea84c0928b414c01581a71d8a21ae01f85490a965444a498e81002a3a8a260c70f2caa3672045c08b1aa23b8c2dc85bd0b760ed42608e871cfe524c0228db32d1a371a260cee303cf15242a595110b763b120d3c5490a963fa2045c02b1dc615242a5808b0b7a16ec7f48ee3011616f46a885bb076a16e482987750f0600fc0f384c10456054c38781a71d0e33aca4944c18b3a1df40bb82ef2bce0a447438e771d02524c107827d008a36cc6e3819b005e50f20f3cee30b7a16ec1da85b90b3a186c0f3822900e63a1c104949305b201147408db31b8e09f40d4c02f2c41022e77190531aa200ac0458e4510d63a4c0e685472cea3eb484e8fcb06921674703802f008e01843df87c10fe61fa40d487cf033a08dc142820d16d2303c34784c11d6121ae2a396751f5a42747e583491dc616740d1829103ce0ed45b48eb10d1e184c3f28e070f7e075c0178e4e811735443ba878301161c3c0d3d05305222da42bd85892bce152c2a49511019642743be8177034e0bbc435822b02a64f1c4a2875109612516323944d20de0e9a435c02b1dc636fc4358e28834f414c14895e70a961524a88802b1dc60b640f38e29034e21ae0eb802f2d1638e20f3c29116d216241148e15181d022e8298d5100563b8c3ba87830e1e21ac7388db30116186c6078073046e) (q (ReplayFast.packedGroup 6 0x1b3426e9182ae23035c238570f87160162b86d5e30826502ab85c18506065092b84c0cd09615c1e1c08058ac671dec3b99632adab28b4b6a8a1eaa8f1dec3c095469733045c5cc57058ea2158aa11c7890f0e1e0415081832196508ab81c2fd19a1432e3c48787019e432a05bc0a5087202dab80c79906615ba603d96e8adff094466256fd8b0e163433156fb8f2a0cc2b7cc5171a015bde2e58394adeb1a7c12f56f3814a106ab78c7930f2a3472b77c5a9089550963ca9424addb028402c543d805e50fa0ccc02f287a0662b75c0532d7d2c7e2918515163d332e36686cf19954a9e9b1826b254d5ba630f820aadcf3a1c22256e58ac61112b71c5cb07190406050810100b15b5e2bb96d6adc31e64b6956df8ef61dcc35f8754ac175784b0556af8d3e5abab6ec18d04615b6eb00810aad3f1e5cb4f56cf94665a6e51684dd144d33ce6798cf909b633c23d7c7af0b960e92686c0cb2d9d342e187969a99f7343467d8d0b084e340a67dc429085633eab6cc5111b9558862d59620adaf15e433156d5884a2872b67d6cf2c3516862d09184ada70614181967b2bd604faaf6c185060657b4b3d56d18d9e3f02b67c58f04bd5afe3c4877b0f0e1dccb5f56cd8c3a0f2ab65c9fb12060c0c4cf56a38f121e1c9b2c07100de060a121c7890f0e09041219364a84f1e243c396a32ad2509ab64c0d305b6096a028c0510721573603895ccad8f187c10356c584a2215ab61c52317115b0603d8182aa6354c4a4b4ee98ee61e04af185630b963ba2b5fd4db03895af69f294e49f83137c7e056bb82920262b5cc0b92d6f05e408856b584c20a82b2ac4412ca95ace1a8834b09615ac6aeb84b0ad5f575c25b56ad942627fc2128a029dfb00940668efcad5714d4b1656a98a6658b2b53c0ef05415a9665082a0ad47187c10256a1abc229d2b4fc52328815a7615181daad3714b40975693834a584ab48c7730f0259e2b44c5c30c095a1e00c8390ad03062c0ee567fab0a02cab3ec0f9057a0442a68c0cb2cad3ba6a688ee8acf706141818330acef062c0ed566b8b061624331566798d60ea2552caa515460be45dc4aa586060bd455256658252081ab2ec179017159562fe8686ac9705e405b563d8ef61e0412c963d0541116e22d84d2ac8b03dc08854a7822e0bf4a53563d82e20bc2b19c6bf0ea558ae30f8dfaac4f53d437d56238b86180ab10c5c30c015826017943d0fa5581630a86469cb7197472d5155a646455498955fd8026008404c55ef89ba2fa2af2c423017157861a8834d099d576e08282a12832575e0c783510d52164a4b4c96512d2164aae6c1510131571607c95bf85820442adec2b3165556ae0c6818b21ad1d8634e86c88dff116ca5d46fb8dfe1d8437d559188b6133aabdc45b28313ba63c0838d072252ec46980171dd212840a680ec9f831e4c357851f1f8152fe0c48303297d545e2f89516aadf110405d5517aa2e11042d983a8aad711041d44b999732155aa69c4d529a6133aab4c077040d2ffe0448bfeaa9f3f3caf08fd6aa8f143c0b884d6aa8b37ec10380770165546e5fc8bf1084a2fba7e0cfc10aa9545e22085f10d0d538e298956ea8e714fc18f5339820a0a82262c0f30989227e99c957a863f0c7c44f42218442156a5ccd4731731537602496511b46017aa6ac26b2099534e07f8470a9a3002c1c854cf86024b92a5fc523297d530e3cd94bfaa8e209aa56c7970ab9525e3cb8554a6cb4d940c152ef8092534475b50cf8872502a865c0d30305431e97790cf218e0f6c8654fa7805e3e9a46cc3db11b152360178e6d0fa5521e01e819ea8fb00f4a3e501f805e00f480f47ebacca1faa8c8d19104d24b62a3ed6351f1d3dde7bb900f04d2413aa2cd4f50ded1f7606e87dca8a75444a3e8246972f0e44055824697232e5c5c88baaa88b014c0e15433a8ea0a826b8cd7f09ba35c2686cd051a3a10946864b91884a2e42a18c057038150bea4080648527014c149542d80820262a15c04723094ce60539338a84b0cc46e086fca6cb05cc9b28246a8470b6c130541da7ce198aa0ac7730f021c5aa03d40903054fce21b8662a7cf029421b80b8979f2f3c5eb82a517d94f8e16182c50c114efe00593b485270a4c0e152e583124b929dac071029e02629ccc0491cd14df641487b306f54d9616e807b2af52f3e15482b3179d4ce60398246a6430c2c130531182f202ca972c79b2b7e209a907c0d108e546763b987810e1d460e8c1855ca33306b43e851938d9e1bf28c2c0311c5545fea7a855ca2f3234445b50d78146091a334c891116619a2869d0d707b6434a8aac3dd21b945360aa8f34a25305cc0595113a6d64e641ee91129bc70bbc3ff81290131103e207938684db09b46f1509984820812806c17327cd3d4601a8f508e0f00d43834ddf868e377a7fdd10f2c553ce636d8f38876700d41d9463987b618e27fcc0392d0d238613a88e0852f014c14b4fed8f3256427f4c48f1ed53bc62e18ef09d1f034c7474e81830e3a025ffc51717fd13062ce84c09deb00d477a444d807211327f2c03722a91c6619287189fc30c84b444fd7813a57327e7c11b2b553e3e2d48f8e9f8b1eb4a3441b3820206ca7ddc3052ab9300e23a8c028fa700bc3e948e38a4a238a3e7c1d10f9d1f4607c87d09f5f1b6cb194fad886e5232613c30f184d) (ReplayFast.packedGroup 6 0x1940008062886b1e9c21a8564ae5f49e493f8489249d562e325958aade3173c3c656e39e4e1802ae5d4b702b9059638f8164a6033f2412686612dc5201e07380e30652543c0c1811f2b5916e625c85b9096508fe32795cb100e08fa62bc69d08d52f769808c5717860bd45ee4c5786020bdc62b530197ce4c046305687ae5e5da4bb3555b8b0e5a1aa19c58300a1125e24b924924fe126c8985179a2f219c278fc18f01ea03e478f526da49249b424291309867010c1b448198c420f1a0b5c81f10362034409816b051920563bd876f0d0920162f285f10e4104160828f2b28321874a1948038ede1de4387423d8ef61dbc344416d8bde178c390416585ee07943cc864d02ca08f40b4816d186505964028803102a206c16b81652ab5201e40c8806acd3179c2f98720ac43030c77156038f4e502aac5c7992b160cbaac8c5fb0f4a1a2aa71c5ab0b02185ca478602a12b1e5c0c39094a1db0d34876543196d62a5417c8b6e852f033c14b4c3b831230ea22dc6db08b548263c896f0a13319d4b104fe98db656427d7c61f21313bd60188fe8898300bc2604d4b8b463bd2435d66910d534ee3d39434998f1c94a7146ff8db61bfa30ec5d32861103e30e840e997b03fc7d74cb38622580a202c54308091ebeb8d87ae996334ec9048d5509b2352a5b2cb65196632c46834cb385560adc6634cb1855e32ca5b1cb63197a0abc15b8cb0997b32f41558cf8aeb319d4bac50ed8b96164a872d0e521c743b41f383ef07aa438abbfc1371af14376b9086f10de64a0a850d0a121b95d5e1f283d324854f86bbf93e1042242e2904cd3b09be5d5a69dcd3f1a86137469d5105aa9a48241089104ae5f5d9c2478491226d4f0e215842714a942869e190a0a69b2f94b978aa8a1db43b41eb83e9269943b687683d12201428610f821321414f065c18b8108562dda8c6d43b248945a69e09169092211e48c6578ba4ea07348d757898b56191abc3d6410d715df63bd878109ae05c428556718a3a148c6cb512780fa140c0974e798b5200f473c4c29985230ac17c8ab6972300f4b3841a797225df421581a6892f125c89b8495224d125e24c8497249d5e1633b80baa41355349045783830a54eaa99c5cd037d19be3cb95330cdd2d8e5b78b85055a2d8aa9dd53b066919a63cb86690ab546fe8df9026aa9b084caa6578196de391c5c04edf8b3a3b7a5b2cb9316e20ab45b255458166028caa2577f84264f82bbecb8f08522e1a66bd3110221104e2e584130cc52b6656c8cd6aef72dbc599830515295de6a9d955aae4b5c94696553baa765c8ab4cc06d2d315dde0e5805eabd32f9c55582f917b952a60c6822ea877475c2d4803d2bd141460e990109fff030424294a8868740bc1a18ffe834300bc02e943b0341405e2d39284a0275dd480981d50392405a809d01320a15dd60e991bf83ae072c8df53698b3a168c2d49368aee717340e05013839a404abb8c1cd2b85403e2d385a9249d40263488693208d401ebb890072012120c8075771aee2126c242907eaee341b42439066aedf1f1402e574983965d22bb6c3e70b415dae8f2821324ed5da693c849b225d5d9e92792470926449a8e1d767238640dabb3c1d7039646cabb2c1d5206d44ae8959131224e1f1c8964f31801e3cc28e1c1d7039a404280ad1c320ba073480a51c38396075c8e15763a0725d86109901aae8f072cba3575fa066072c8d7575da4ce084c8f1575ba8365222bacc5c30b561812babc4db1a8d47a68f4820f24795d56b2e8bcd01723a1c0285753a066075c93a573185f25cc29e7d3cf1a555d465c28b8109ba2df2ba7c65928c65bca69bc4251a6d5d365bd8b810a422a52ba5cb8516f6137c5c05749808e06a2ba3c047277150be12096c6a773168c0d453ad88f2123c83f53a3919600c4a17536ba7464d849b5847b26b54e8e9d18479091e4eb29d1d3b909064e8a865c18f21955d16024804723515c463549710ae87168c0cf4cd799ae2b9aba0d1290a1d5cde8f59736ae7f47a41099280ae7b0f541f39242ae77084c8ee57338426477a668d73315ba2f8c17f8cd0a3d7087410791eaae73187c3314215842a4f0c8f55737a3b6084c91f4b99830e2e62801c7992006557266bccd705fe2faab9ac5171ac95cceb99830505f22f62b99caa705ee2b52b98c1171e2948062158b1ea1bb43741089200ae5f0be41828bda99a70bfc669572d8f121e1c236c0d108d95cae2d1844aae53004400f8098a79f4f3c6a94b9b8232145c5cd4cef99ea33bc67b4a7f922a145c53f43358f320cd2b93d0b5248e496c1ee947d8b5251f2b92c4291a450a2e367828aae471e643375721a45249d4377927899df10a467755378f2e54daa2dc1890f361574a2d8800ae3f1f6c09f4ad9ae3e2b6417b8aaeae3f0c1417c8bdeaccb53fcb3294d8ae3b148c6b6571b869a0d2c1d25719869a0d2c1d0570d83e60c3c11756e9810208b29cac7730f025c328bfc8252cf525163c984dd22fe251278fc25f0b1e4f9240bc7890f0e187c10596e900ee060a408c31d0d9e0aa4128876d1022205c78f816b82d60b52875c52d0ea52396875939511ca0fdc1f9934cac6714b4b195717831a08b2b5ec1192bd93106620898b2d795c560c4855cae2719142c950cba196009aa8fc7890f0e5baca8f81c4a97f1e6ca5f51838f26))))) (q (q (q (ReplayFast.packedGroup 6 0x21d443f88650fe239fc6e1849d1e6e39926e1cf371cb9363623a8df31bf23aac24e88752f8e37b26c2c5d500763b9c2948d3d010222bc776836f2ae200346c683d71b86150429e8d8506fa02dc6ca4d858a8614f46c183af1a763e743768d849b870f5c0068dc3075e3e742498e569b8702047d64d919be6124c6e14d8d9dda14fc2a0853d1b2235bc6b18d8d1ad936462a1853f0a7a0df46af8d591aba36362958d5b9cca124c7e64d3d869622bc77685430a82108c28883ed10b255c451d8d632f2e356251dc48b0932398242cc5430a7e150429e84b510b234f451d8d6f1ab635b42b2837f08ba55246c0c6190b2534f62a1853f06fa11646ae48598a7e150477045298baa22bc776853f0a82108c1d3836b06ce5134006802908ea216469e85290a220fb477084b49a7b115c73f886f107f1fc479b4529810214fc2a0853d107e349c6958d2908b214a47dc48ad90ba20e242cc5411b8639540eb94dc907f20fc1eb966f107a1fc442c8e651cba5f2472b48599e6e373a41fcf8d1c4e3e0c1eb97c91ef90d66b418e7e80773bb42cc8ebf06b200ec1f4883e80773afc1ac8eed0076120c73f886710ee139c7ea403b8b3200ec7d483d1107f3b3c7ea403b8b3252641d58fc30b323f7c77b84f90b125f44737803b1c1e3f521acceed10b220fc1f483e5115a16641ac8ec91a7a360424786191c023f326c0c22b041a36346c08f4a9b1b18641068e1b1b0309f45c84d3d8b3200f4a7648ad86b23b242118e3b115a38cc2418e7f10ce21dc7558e36915b16642ea84f91c6e123c7078d3d00761284704483f9dda166479d43598b320f4441f8229007a0d644148835077e3a5a41fc59907a222b401b8d93107e0d6242cceed115e21641f483d11c2636042cc803d1c1e3e726c0c6191b02191a42cc8af1dda150c29e8859085d22b67678e3690b3166476785430a7e216442d883510560d640018037077222b43238f9d1c6e3606abc9386915b18647ce43bf8a8614fc0368613077d21862a1853f0a8214f46cf837d1b15113601f8153276a57f4b0d868c833f1664249803905023aac43a887f10ee1ecc3f888c32cde11340cf96851eae3c640e381cd1d0518d62c086468adf075c33385430a7a10b442d8861115a22a42ed856f0c6935262a1853d07aa183c216884190b62102457c8af0b5e16cc2118ed50d0e360477686ed115e3cfc33385af0a86150429e84231a92354c6d297971b1935262a08d491a76150c2a08d912f2e36a26a4cd491aae1e9cbcd4f3f8b663b9a273c6ed0a8214f42734eab8a8214f475548878a8614f44434ee19a4e11646944e9b9b7a00bc0eb97430fd222942f086ed1c6d360645785af1dc107560ea8e9a915f3afc7768d81115e3cfaa4cc3e5092a3b3ca4c8354af8f219473f57c387ca3f7aa4cc82b10b63f54847c5430a7a0f9c333842c9e7f165479f83e5007a3f34707c5410a7a123c3768e0f06b53cfe2ca8f3b9d9e3b5279bc28109813b3e2a0853d091e1bb41aa8e0fa11e1382457cd810baa3bb42db88af1c1d386e1158f3b2cda3cfa707d7c307a21d442ca803d29da15ec7648ecf1c66386c27c827d2fa20d8c7048e0f0936083ca1d4ecf8b2a00f4a7685791c0359b476748af8b2a00f4a7683e906b220a441987b3106a1fc4b3788af1b263b243a885430a7e150479f8f3709f234a46ae837d1ad9364e2a1853f2f8d36067768ee10b563604415885b0a8614f477383e7085d36062ca8d810062232ca7694992f9d3606700803d293134f62a1853f0a8234f46c095f31b255f4625094deaf9f0f94be754ed890653b2be7c3e907a25f3aa76c35b29da39fabe7c5791dee16ac71e8fdd1f4a59b47df4ef79fbe39047d4966d1f8539fe29f85410d22113a293c53f0a821a4424085271cfe113a293c53f0a7a12042934e839dee51ec74157cd89c6012443a87b306ed5f162a0853d08fa138cbe297cb90ca21d2be4c6191eb101be037807527f9183e2a1853f0c1e0eda431c05f0f8a218ab37c5430a8259ba226c1d508995f1e03583b8af8b14fc2a080c108a152ae36b94ba910f34b46918d2b0f5652aa434c53f0a7a21a44438526af87150c29e8f8f105a10babd5c5430a7a5eaaa1fc02f01320834a1f4eb78fce3adabe0c83d0f661fc475bc8a30fa618cc75b57bf8f2e156a11fc09d047d530e0c494c2af7b0c9c36c878caf77195cac8436380fe0d8aa07c43b0146503cbdbc0572f6d5ee62f785e30b254f2e9e581c4a27b0a04135913caf6f174c1c857ad8dbe1352391c2df0e45092632b940f2f5a0922bdac5810af2181abd9c313293d590e2d39642a80f501ca0740a7802a029c0e1940e8d431a94350878caf631b6c3c686a509ad5ebe2d9836aaf5b029c10457ab9f1e20b421657a98b92070a416c85d10595e9e34d86990f195e9639382f0adb729c453796daa8731e94a1c552b813a54aabd1c5ab0c015e863218686af3f1b543698592ac63190cb1857138c7e5c4abcec6e30209513e160944eaf371b5c38754a586fa52940bc841e9e0b17e4782425384a60a32bccc7ab0d155e5e1be83a6af2317a4bc8579588461a2abc9c6c31a895e462fa8720af1f1e743a9578d8ed619c2bb4c3150fa93b6600f83cc97bb3b6475c848917b955e621d9578aecf1aec6a255c98dae1352234c4690a1d019615295c880c7) (ReplayFast.packedGroup 6 0x139c25580430bb2142c1e18d84876f3bb4457886100fa0edc529803b08460efc1e283992de50f167e984931cd50efe23a8d92876f11d41b780431476356c27c83b70926121c7da43b79cc211ec72e407d94a636342658a531b6e0e642a1853d115e00ec43085411b0e295452b807d078a360c776853f09ce363c23185930c1a0f5c7c48df31f3a01241bb883910860edc1df83d51d4a186c7ea43d78a8614f452b8a55115e15046c388611dda00ec52984cb00fa0f146c1848b07ae3644a948df887af150c29e88af0076218452985411b0e295452b84cb00fa0f146c18eed0926122c1eb8d5b1b27010c1b743d78a8614f452b8a55115e15046c388610076294c265807d078a36dc1cc93c92a52382472a8e5707ae364c02493f706ed36de2a1853d115e00ec4308a530a82361c52a8a57099601f41e28d831dda3f4c24584931fba54a47354d8f8a1e05c426883991fa611ec7df43c588b20d8469e83830732139c7e98fbf0a0e5f142558e6a80fb132c2a1853d14ae29542a08d8714a6218401d88af078a360c22c83611a7a0e141c1839909ce3f4c7df97c51cd654a4285807d1b0b049c01343c58996150c29e8a5714aa15046c38a5310c200ec4578eed084636147e983a708f60e141c183c51f7d361645784cb08ea150c29e8a5714aa15046c38a5310c23bb46c28d8d2d2e0f126c6c5410a7a150c8e68d869b0b294c26583990a8614f42a08f531b0d0f16232846309f2164c1e28027008628ec6ad44cb8a7a150c4308eed1b1a360c2658c0d981a123c245847b1ed213e47b04c0d9eca120c24a8fb509f23f32265cc0d0a8614f45298423074215046c38d850996042a606c5430a7a15046c388611b0a11946c68c0d001a331c0764c0d8a8214f42a18d8710c236142328a5514ae294c21183a1070a009c01f83a90b8e22bc23185931dda36346c18d5f21ca18fc6458c0d03221abc5ca85ff1b1d36162a1853d1dda22bc4308a5308460ea41d085c70a82361c6c68d8314aa295c273850f02e2134c36b8d849b1b14f42a185411b0e11646c4c52d096121a64348fd29b0b363c3578c8a9a7b11647f4951909a21de436f817127d2164c1e2850e94a7150c29e8d3510c222bc29e842314a60d4421684631456396c6538389195b164c1e0883e994f396c20c841f078205e4bd6859294a7150429e8a531a8d29de0b881791c92143a529c0fb0846232c26988610ef2293c3c28bcd0a76060a527c173082e143a465c4d1099e05e43c0841e918714fc29e85411b3e1e04a5d48a78846502a43fd5eb066121e676c859290eb108cad94861884656cc4304869891e3dba430c53d0a7e353429e853f0a86362c21188610a82367c052841f0f025d3cb2584d4907f02949fe449b907e3d8424d8e5c907f120c41f485f8832106c3bd885d82e6143a42cc7250a1d20fe2438e508f6f106420d877b194d176628385090ef632b22ccc12d2b3515be7ad83e51f4114a61e883d31ed1149eaa3841889cf1ca4396859289c3029420f444d80860db221ac0491cfe10ceb478376885b150429e8d4686b31e0420a84d683ab171436d8592833f1e7c344403b9dda00ec0ea86670a86150429e819f086a10cc1ac83eb0a4e3ed4376848b085a217427044358a8214f47b28f610dda11ec29484e08867067c01d8667115e3bb42a1853d086a3ed4a948e61090e39fc433885b086510d64578eed086a124c23d95291cb910d677686ed0076199c2cc88af1d5621d443d887710ca229c4618e7f0bb215c4a9486b5050239721accfcd1f7211ec69e419f9dda00ec33383590a8614f40cf842d10be21ec273419f8076199c1ac8d491dda07541f583ef086a3d6c7b48e2109f259b42c497d1033e394221ac03b07de0fac3338d491dda166421a8e3b1c5a127427c97111c2e09ac74d443580760fac457804106de127476d43599dda00ec0ea88af1eca0d641f583ef1f9a38dc24e93c886b337cc776803b0b3215ba0eac59907ce423c767885b1056232c6f9403b9dda1664457803b1dce0d640ea836f18d639cc0148e371c1236f414081d70dda124c3db8061000a593a0eaceed115e11d40ea85112a52127421a8eab1b86363221ac4751cc23ed473f886f107e3632217c0ad004d075623a834b115e3bb421181d50dda3aac43a88651cfe113425a8e33085e010ca2688591b0a21a41c0837d06fe10d42c9872928c2141c064807d004d21a643493870a0e14243bc817109a51136776847503aa3aac43f87f10dda17544578423094a11347048f371b7911361a5804128260e9c226885908be117422c88690702396c037802690d3150c2a0853d1b12361c3d3856490b31584430444d8a8614fc21a837d08b2294a21ac5430a8214f45278a6f086a29da0eac34b0baa22bc77685410a7a108c7e68e371be60104a0983a703aa129442c83d31f3a59d403a83af08be11641c080270ac229ba0eacdb708ea166429d8541096a3ed473f886f0fe200bc75487d303aa1304783820d1e4a09f40c780cb089a3d12217c7b310ca59bc73f8f8286b300ec77388af1dda150c29e83592a5239cc23a84a51a7a0fb44348e7f1f6a3aac217885d90ba21e26c2c6170c32141a69ecfcd1f723aac294d7cb1cfd0d6601d8ee70a5217547768d3d1b0a11d46c68dc31d563f34730849d1e6e0d647da4dc388ea)) (q (ReplayFast.packedGroup 6 0x1dcc29e80a9145632b21bec37d0a820dfc29e8a6f14e20db41ac807d0ee6108c6a380a52b010df61bf803b0a8214f421185b50b5a0ea46a3436d80fa14fc2a0853d08460dfc6cf83811a990d6603e87a10a7a0d6429f842300fa1dcc01d869d0a82367c2c480a527fa518c3b884232c96134a1acc03b0d3a01f43b9876f0ee2150429e842306b20db42858f0302e20df41bf83c309a6183c6ca8b190a4a3ee423e84791cca4fb47b443c386fe01f43b7803b0d3a0db428581710ee2150429e84d31add0dfe211836d0ac10df635f803a86db01f43a0803a86b3106452793fc80fb00ec21188a706fe01f434e869906b20db453b84d286db00ec34e853b118610d21acc03b00fa1a741bf853b084610d420a88ca80fb0dfc453803b0a7a108c03e85b50b5a0d641db95f31a550d66211807d0afe15e42bb841706b20dfc453853b09f213fc27e88cb0786293c1be836d0f0a13340c1407d88460dfc20b842d114e01f429d853d083e298c22c88cb06fa28aa216c351069e0d34293441f9cb602a465384e70b260f049fe817f09961e3220bc35906fe229c03e803b0a7e14f42118d97093e107c465435986fe229c29f853d06b2105c20fc37d1a99105e1bf803b0846105c34e88ca882f108c29f88a70a7a0d6453e8a7b06fe01f46cb842d1cb6107c0bc84170076232cbd684a3077e0f5c6ba442d807614fc29e84230b6a16b41cf8d4c882f229c1ac853f00fa14f46cb837f0dfe229c1ac842d0a7a14fc53d8a7d1cb6105a216c53f0a7a0edc6ba4417884620fa1acc37f114e01f429e842306b217643db845906fa34fa1acc0a50e4a0d621b6c34f007614f42c983bf0b6a10bc695435988460dfc1b6834f114e01f401d853b0a7a0d6420b837d083e5df422c850314c6359c24d8876882f14ec01d837f06b2108c1b683c1069e229c03e853d10c210b42c985b5082e0f5c6b3442d914e01f429e80110afe10b2430c53b00760dfc1ac842306da229c03e853d0b620efc008842d94c60dac20b43598d3a142c0b8817506b25e9a20bc37f114e00ec29d853d08461164285817102ea0d64bd3841f06fa105c2d883d71a55105e1bf8423083e0df41b683c1069e229c29e8a2b0b250dfe453807d007614fc2a0853d0846367c5388a6f1b2a218435f87250d8e396ca9683c10b26105c20f837f1a8d105e29e8541114e29c4537807d1b2a00ec36386bf0a7e367c21188610e4a396ca9683c10b2614ec0b9817f082e142c793842d09460e7a19dc2bb067521de273859307821432434d62f00723c42430c07d114e14f42a08d950a7e14b46cf407d8846502c03e485f87de0fa47b9469b8d361a74781407d8a8214f403e93e71a8d210e096873105d920e6162833a80fb029403e465d9b821bda307c03b1f9a0f941f68f651c6e16d4a9244cb8ef21324527449b877e16d41ebc3d7093510be29d83d7085e1e3427e849b9ed20f9c7ef442f9b6a0f9c6dc43d787ca0fac7b9438987ce5eaa1b6c65d0712107a03ec03b00fa132c3c0836d078b1a74a5d436d8f02578432c84750076534c1be8415078a16d41b6801121d90f1632a803b0a7e126c72d85b10b5a0edc1e283d7085e353a265c07d0846107c1be8423281614fc29e8d4c893714fc29e8423281629ea231c5b506cd0f1623a8f731faa124423c8e6f29be3f0a1dfc34f0b62360203ec03b0a76108c1df93fd083e0d3c1e0837d07120f1421a85930a7a108c03e8a2a886b5e9c34e869902f6134a1e2c03b0a7a108c2da85b10b5a1a0c1e284351ede199ca058d52886b00ec2da85b1078a16b429e842307ce221c69586670aca3f4c27c84791f7d0f167b98fd508f212247e184f91fbd0efe01d853d084619541e183bf0b6a16c42d683c509f210542b2839f1aa634ac21a97c31ee510d61f3842f8cce3dba1dfc03b08460f0c34e87812bc2196432e83bf0b250f1601d85b50b5a0edc1e283d71eb63dbc3338d4887af0f5c3078fa50cce5eaa1ebc83510523e3a1e2c03b0b623b9a1dbc03b0b6216d41db8fa907a23dca1e1c7811196134c20a8a76877f108c03e87810a7a32ac51543b787aa0f9c7ad43818ee61dc4a5240a98b06161c1c48ca6807721d401d407d8a56159201dc86100763bb42a0853d0846294c03e83b7015211d44348381077e0df423783c31b4e1abc64e43c386fa3034a0185ff0c3a17fc2a0853d188a2e84a858cc9034a39ea1c0ceed10c20edc0548c0d00fa108c42f84231dda21841db80a9181a01f424d8a53115e150429e834d06fa0e041bf8a6f09ce143c0958127004e00fcab340a9876e01f452988610a8214f405483bf06fa36246ca43bf8846294c1db83a081530edc529842307420d4403e8a5310c222bc2a0853d08460df41c0837f14de365422e8e5b0b260f049fe817901525b6a1dbc07d14a6218445785410a7a108c1a583b7077e0f141be838114de365422f845d06c2009c72d83c301524ff21e2c34b0a8214f41e28a6f1b2a117c22e8361093a396c3db841f078610ba1e2c46308b2298c65343bf876e01f45298861007622bc77685430a82108c1df8399078a37cc7da84351f110f162a0853d084601f452988af007621841db8eed077e0e642a183c510ce39fc6f697cd1f050f162a0853d076e21dc27143bf8696150429e8fd3074e3efcbe2837d07020dfc7358a6f1b2a) (q (ReplayFast.packedGroup 6 0x11f46c0446381b622d474c870687670fbc45a92ca81c315d424383ef1a7a038496285a3043e3522070c4871a7a03842ba883701b60e7445a92d30182168c1d98707253a1d3c74c4367aede20f2070c83701b618a4040950106ce118c1b480e1116a4b4a69ec5751a7a20dc1f783e329ae34fc25d92b91b0a540445a92c09b0b0e741cb8d85258115d669e883707de0fdc964821f25ae363c96894d7097636341408f7b0fda22842ba92dd1b230e74a804d8fa59252bc6c692e1097a118c6a3c3972565121e69e83e307ee363c6c8883707de4b1c967821f090e4b6c2318d47072e2e849584d95843e2e826c8d2bd1a7e4b5a6c4c59729ae12ec6c28d3f1b1136162cb8d849b1f34f441b803307de0f8c1fb849308fa3604a6b84bb1b1a34fc95c92c30b46118c1ce8397258236166c292aa9b1b4b8496484630b460e741cb92dd1b134acc6c2c1d72f8259426c0c3ef258a4b5410f8463073a0e5c96992af1a9f1f4c0eb8e6c9a7b20dc1f783e307ee16242bd836f06ce00346a78d3d092611f46ad83971b0a0e741e68d8125ba13e49694d85a5761a749614d818b120f2c1e683ff1b021a7427c92e09b03165c95781d72f823ef26add2c925723d649624d4f87de0f8c6a392c71a9b165c1cb92b1257a075c1e597c107fe3ef26a3d2c7073a4b6269ec57b06de00341b385890d1e20dc1f783e307ee34f42d1821f1a8e4b2495c8f59258a352606094af07664b343a792989a8f0e741cb92dd25824ad47ac83cb079a012496983ff09d2030425e843308a934f641b88b58b2e087c0eb8fa6906f036c1f783e307ee001c69e904b208a0e7482690491a9222d40078d4686eb20dc1ba4d4787ee412c2d183e32086351c82380c107661d3c81e4d498b463ddc82794290dda5e1a69ed04b208634f445a800f209211f48238d478d3a34fe27c8470800f0d9c1b485792096410c00680071eb2411a69ed04f092641222bac1d700721bb42ba85712b8534d6135827d050244ea664ccc904d209ec94f4cc9a2c6099c8a741ad835a0932656c17901d6042a655c6d9289d329e2908e46988b10ac84a4c0d85f255723d4c7a910712e860eb948c96330c94191822b2cbd29de38581da94ab160c2bd860694a70c4c19e4a4f84a24a1a51dc5492b9d232e18987d4910b18cca4248778a4a529a429c0891e2905a61d6871f02363f3c43b888502d2214c20548c389723d6425b48b5895216d41b748af8b4e3ca220ec0752c521072453c48d091644da443c515075a21de2ad95f109ed0b563b282d490eb54cca65868a90e3028c86b93ff0306197ca224861843247e219dc7a90675217e45a8fd68f6f1e5cad04761840601dcb6046c58392072c81346bda0a2468a34dc6d90e2d183e4ff89fd004d17662c3857f0c0115be0c693e112ad150eaf084d303060334b0d4529a27a4aa4134916c8a4f16042bc86028a0716142be860289ff161c2bf860289fb16042bc8600899b17ec3d282bf0e2d132e3bd82ec893716bc2e383990c0d1196a7c868480b700bc02d4435881a0f2a217c0f9064e1b8c3c682a105ca3a3a216c2ab034a468a20fc5490a960e6403e4417897a594220ac03f1d450f5e21597be87871a4422a40d9824e03621dfc59d03ae1f4cae087b4876f1eb43424385861653621c0c88310e10db636286bd0b250d6604b8160825753e434540a9830e554203ec5c7071900ee43a807d0076150c2a0853d1b0e0d641c080a9070a0e0c1b6812b01f60edc26986990dae59621dbc5410a7a150c03e8d8700760d64054838107060db41c2812b0d3a59642a0853d0a8601f46c3803b06da03ec38581108257150c29f853d1b16295c52a84e70a82361c22c8a5714aa04ac296850a825704acb0094b686db01f42a1853f0a7a362c2a08d87076e1b5caa185430a7a01f405485411b0e0edc36b853f1b160db421194bb08ca0efc1d4804301d90efe2a0853d0a8601f44698d86876f150429e854300fa361c1ac803b076e0efc0b886c90d3a1a6426943bf86b201f42a1853f0a7a362c52b8a550a82361c1c080a90706139c1e1850f077e00341db803b2bf60f2a1e1c03b076e0d643b043bf876e0d64054842306de0ea21dbc35900fa150c29f853d1b16295c52a85411b0e0e04054838309ce0e1401d842308b20ea425483610a160e260958d848703150c29e807d1a6a14f403e85430a82361c01d83810d3a1a6426743818a7a01f42a1835914ae29542a08d870a7e362c01d837f070203ecae486c887030d8469e437f88460e821b6c5430a7a01f429f8d8b0a620db21bec07907950db61b683590a8614f403e8a5714aa15046c3853f1b160df4a09804106de3c3469e838309cd0df601d836d27da150c29e807d0a7e362c091815c86db00ec03e85430a7e14f46c5812306da357c77f83d686db00ec03e85430a7e14f46c5869b02460d642a1853d00fa295c52a853f1b1600ec6af83d70a520db42c093870add0db627383bf0a190d661ac803b0b5a16c42da857900fa150c29e938706da357c01d85b10b6a217a1b6ce411c7a3884333838886b301f42a1853d076e357a054c07d0a8614f469a407d815200ec2d885b500fa1dc41be842307020dfc1b6853d06b234ac1eb84f929750d66054837f084601f41be83810a7a0edc69540a980fa1dc41be95e108460e041bf836d06b2) (ReplayFast.packedGroup 6 0xe52233cd0309ba33fa1bec0a506f903fe1a6838301fe134c233859288c71e7c34544579e3a0262228c7710f021a2a227c643045d10d62d48e1e886749a4931848f24891046051824c87df108c1e6c08101690f0e052865508764ff21d9c1870a2e156a1bbc6330856148c33743758c3608a47054371855e312a1b3c79f2a39085e07c9444842b0bcc10a82168693087410d90b8868b1b8c99c4219a44609a489b406980d23e2a070d30910c2434206cc2bd1e5902f603c84110791020e6d18e4e8067160c2bd8600800f0fd490983f7017a001c0198083186500ce01991208107513425585af25b9001e05e808300660f8c1fb80d9000e03842cb9149095212748a79147000a4512070c59727da30cc25584a525c24b5c00292d0817b020c01983ef07c60fdc05e92c922864ae4a9484ab27da59cc2ca857b259a4b2c79192c5000a4b1a05ec08300660f8c1ce80bd22824b0482192bd27da4b0c376821f077d02f61ce8033017a452c80080d99b2a020a062c0c50fc102f61ce808306e20f8c1fb93ed008602f4970904b25ba4b5c2cf800525a21294066836f0af6362205ec04327da0e7404183ef2a5212ac2ca85790af63c8c05e8367209a4b649718035009212f423d869101b21efc02e40d98f6621941bb844f07fe13a41e340bd873a020c1a283e30b7602f406c92db2092121c34881d700fe3adc58a91f081b3001482781d72f82105a002c4bd0b761bb423d8691043200141bd90a9107502f6823821f077e4b5437692ce810700cc1f783e307ee020c06c80bd072e410489f92b325564ac4a9493ed095615ec95b86ed043e075c3e987ed0fd2228445293f108f63c8c95740bd87de0fdc1f18033010603649649143257254a49f684ab0af64b3482292c703ae1bb46a587ed0fd2228445293f108f63c8c962408381c20d2404192c9017a450a1a4d13f017a4aca070d2bf228202f62558c3281073d24206836b00160034b4a839080670fbc1f18083001a02f401980d906d616bc95a92cb1e924b0206cc0d925960e6495640d9873a0e5c95a4033817a00cc1ba8397242900ce1fb83e307de0384041800d017a0d2423a803301b602041b585b501b201fc1e18f49259a4b1c756954d07650f0e23a843525623a843768691043e590a06cc03301b24af21d9c6ed06cb1a44b21434986920dac1b2849d255e4b147a492ba86cb0f0c9644349869212746a392c886934abc1cb92c484331a442cf84bd0dda114c43288c10d6102f610c80e1017a1274041800d08ea0fbc1408f7b0fda22841b2834906cf4b149f792d286cb167c41b83498b3e3c0210cc0e1017a1274254847525b64b541b3904e817b020c00680e107de0fdc96480bd25c216d4251836b20964b5c1e692d0817b0fdc82583f701060f8c95f807f23e608641b2408381c20fbc1f183f7017a16041a48083093a128c95f92c925c218948f9821907664acc1b2c0490b3e0d921d9c39707665002041c37524320d2421984510092038423a83f725ae12a404192da88a302f41fb83e301c210cc7b685790b0210d41cb836b00160e4420692bc88670d2405e85790b02038423a83e307ee10cc1e6836b00160d9c21a8391081a4afc25492c286cf00cc1b343cd88ea00cc1cb843506cf012425e83cd0ae20d9c1bd4435a56612a495b44338182038423a8574879b03040198049097a114cbb7886e8767002c206839086eb0fbc90b434987de411407083f7017a15e4825849d0952183423a83e3208e410c82790490692030422b859f0d220daca00839d2082413425e85bb0acd02f607083f7017a0dd4825849d208d0dd605e80e106ea127490c437587ee0f8c1f780bd1ab6038495f92d10796128c231840d0b3e4acc024821f06cb0a040d040bd81c211d41f783e307ee030405e92bf25920f341e584e907fe103482592b325ae012425e8364817b0304070847507de0f8c25480bd076641141ce8397209e4124821904d20821a441e585bb097a0ffc1ba8452876702f407084a9018211d406d83ef043e22d438394af25c60e7475640bd81c212a4060847501b60fbc05e8ead0e0d02f60708475095202f41b5845707660f8c7b692c3086a4ada1d9c0c107c60124041804925864b6c1e683cb097a13a41ff83658866114205ec0e108ea0d2c1f783e307ee15fc2da85af06ca0d7c05e8027008a0ecc96192cd25c6118c1e683cb1e924b5427483ff256e4b6c06084bd1f210ece1a580e106ca15fc05e8027008a0d7c2d783ef07c60fdc1d98d5b1ef61f9c3d9883d093a4afc96e87df078520f61af85af25764b4c1e58f4907fe22e495743c3a57e3d2495943b3869603841b2857f017a009c0228475010703041a4803305023dec7a880830fcd02f6070835f0b5e16d42ca857708ea00cc1f183f7076602f495e92bb258203669618691043e1bb41409642817b005c05e80db079a0f2c27480d907fe03fc1c983c325aa4b6c97192b70b7612f47c3437586ea219a1e1c2811ef61f9c3f6886511420f0c9698837a59e1bb435c43b3893a117c1e692be81c30fbc1f183f7106e038400780bd003a0da41b785790b6a16bc1d984471ab6121c23184930aeb0a043834463a5863d6497043b381c2003c1b785af0af20da400e883707c60ecc23184879a9a4b62231c0e1001e20dc1b785af0b6a02f401984630926)))) (q (q (ReplayFast.packedGroup 6 0x13c446a88932e2a1d8c0f544f1863a1e5c1a6834b074a1754b8c84230aaa1b2c3b586cd2bc2166c52e851f09e1166e2aa86cb2bc21b343b2831d0f2e0d341a583a50baa5c6421183510b361bec3568be10962036c288949711165834440852d0a6e29b4486811911760f8ca20459b8d9e1b2caf086cd1392166ca2a81ea8b371b2caf086cd056626b22aac31d0f2e0d341a583a50baa5c6421186fd05461554b8a8d9503d515761a5834f248e0f6c92d45558696155444888b30aba0f6c923455d869a0d2c1d285d5063a5c64211866c8aab0d3c92d431d869a0d2c1d285750bfa17fc2ea971908460d3c1a88a49151e166c205843f14b2363c544831d150214541d6855520e64d249c4936d111e012446886950de90c761a6834b074a15d42fe834f06a216644f9831d198e245a18ec34d06960e942ba85fd2e3217542ff843f1512363c2058a59151e166c5248423069e0d440c3855d111e223446887d70dfa1bd418e907326924e249b680490d2b16942418e68863b0a8c054896d022e148c18e834b069a1a5499f8407282e03bc088469587ba2bc473381ea8b371b2c36696a08aeb5c641a6834b074a11042ea85031a6625040f587990846102c21f892f127a192c80297148aaf120c2ba44f1aa6219c220cc5152a9d07ae012801b0042004c4fd840b03d6183a205c34d069e10dcb7941eb9a6a284c1a783512d5a106450785991f26213429689d9120214445038187081607ac2ab440b881605c4426852d140e34d4509834d06a2136450544199a6a5ab45018a1302d225e4010858b069a0d4428a83ad1fae553c428884f13b2220c44584f11202339c1888121040e0d6404b8537140e10642208a17292e13649888a0a89e322ec3af83b288330d2c1a7934506a24e0423c938288170d3c1a8885887f314647eb83ad10a2213c205888311160fe42ad855708f21d7c27843fb869a0d3c20c4169924e05a473395fd288d05a6010858b069e0d444638169141e16641fd8a172a96190c10443fb82d2283c42689ff069e0d442968a070a2216644ec8927120234d4509818707ae07ae44687d710ee26720b4c9fb1a6a356c501834f13fe5ab41d68169142e110492c41699ab6280c4ff83ad1a6a5ab446381eb0ea2249c4808a130a2e061c314857d0b161994325879707ae191c0b4888d13b221240f996e907f507ae4938901023234d45098517030e231c3148d5b140608dc2be858b06820d2c1a6834f06a227ec4ff96ad075a4e149a5938b26de110450b86470c961e5c106866902d2221c2cd85bb13b21a5438e81f30fc6481c3fd81ea918f231c69ac7a1286a27ea4aac52b1099231e49389011ab6280c05180210696004c1a783511a6a25544ff8099011243944fd8441142e18cc88083ad141e231cba04d35804a006c01080130c1e284c4fd8d5b1406109449389010a465c344ec834f06a234d4ad28a170c961e5c0b48a0f0e4a2f342874d359ab6280c21289271202148cb8689d9030e110450b864b0f2e0f5c44687d702d2283c426852d140e529c4ce4927ab5215f42c58d350c8e028ca4e8da3124e255269ac0a3293a368c4aa8d35124f195c0d689270322267269acd5b293a280c4ff89551a6a285a6d1cda30042162caa582090b1e009412f8cb29b4752744aa8d5b140615f42c58a1713fe191c69ac633069e331c50789ff075a497a664cd351991367e14a81c293bb0d3c1a889dd0b3228a26cac7a328d1363e6c78a8d0f2e2a3a6c7c7910f262a226c6c3150671362690e826b24fd231e010858b0ef61c9c10493fe909b0d3c1a888c6908f192ca9b47638f465622205c847109a213c44887630815282e2688a0a9b0b17fcb8d4d818d865aca6adc661069a0d3c0578420938f4e849af84832765261e1a683511ea5106632a84188ebb048cabe416b86960d3c485816b1fb228e20b5c16b0246298409089e502e615f4010858b06960d3caaa8a650eba281c04b8a3912ba082428a82f7187639dc99989872a5e191a3aed55514ca05ac0918a610afa162c3ea809714ce28e44ae86470c66145493e433b815e1d720b5c16b135109161ee8a3882d7163c2be858b02d61b243ad82450e4e1ffca63875704521e7c32342458afa163c0b586c914d200941a6835113ca09840af93d1020e55542688a6514ba1b3426e8e71048a271c12892db04fa4a6a122c2a305720af4503893305ea06240eb942482d755f4530858f004a09144e3825f1966279438f825106a21ea4a558a072c32297415282f514ca1b440b58826848b1e742c780250db20cec503950b04c21c9c3ff8759298e08a4607895d060203e46558ebb04893536a9c8c3302b9352e160810e9a9356f45a14d478f5a0ae4a344d3f8a0a0c5c0974d3d84fa33225d2c7450e721e32416c82d0861103620683ae962b10ec34348b9857253da054c1170a460bfc04480a8916b061c28b8220914b110cbcc486f8a2a148c28f8b0e90cf188c16f820a90c3185430b878c907b16a42ba4383870620ee37195da88c7195c2314837a32a09ac8a347ed96b6137c5ab47e7a21e164c30d93fe8fc31cfc3a284b88fbf1b64b0e47178c2a186caab47078e460cdc3c642018402196caab46bb8f3a1c5a2cbc6bb0d82164a2bac03d2c6a0d6a2b8d5770f79159e26f84d9174913a65c48b9309be2e3a243c5cf0dae) (ReplayFast.packedGroup 6 0x15cc22a86b1264e1b0c525445588ea12f422a80c122b212b4358931c86670d2c1a683510665106e2968a7c86674c3c25e930a8137261c0f78511069a0d3c08c84f709ea2a345388a571ab6264419087a903d606142e087fb15121e643fb8333084612fc04d841a8ff70d347cb47f78cda13cc6ad89911fda0f8c52245c1860626ca27ac4f7130e07bc28881870b8213d453c8a511ab6262c3f1830505f225844f486c30f3a1c9c51e94e90eaa29d4314866f8c9a10ac33747e3869a0d3cb7985758846563227ac1ef130e13dc2e085750a2213d418189a5014a0d341a7841b0842108c3c0961d0546391a27ac51106960d341a784f501365634211841b0742287a336c34d06a2435425e90d889eb1e6c18d818702320ccc25fc53f069a0d44411881b02de13d425f93188b8307ac3d48575ad9e102c52d44f7930e07bc2888409151a29c452286c30dfa0eb427981190b1e15f42c58585030a0c1417c896913de1c9ca748a89084e0d74aea899089e70d341a78351262e12f498f440982320d2c1a68351030e102452586c30f52287425b81eb01b61e6c4d1830306fe0882204c1870232109427981eb08121ea41ae8a7889e710941d6818702321e6c2ad888b110213cc427840489e71e6c0c3834b06a229e436184b701b6088418188ba881305a40f587a9132d101627b84f30ece12f4204435d875a0c847eb864f013a21442028883097e13ca13ad49f03d507be4c387490e9e1f8c0f7827514d229742c7802506ba25b412f82c10db21c4a1aec7510fc607bc13a8a6914ba1fec2ba8a390b1e00941a5834f050209dc463866d218d09d63f181ef14ba13745118a650e9250d20f7c90103de055c13a890d09ba14cc48942758ff612b40f787e30036161413a832b02d251540e2835d05860cdc2c7802504be006c2c2832b02d207140f785c109ba46843fb918712791fde0e590248b83006c2c2832b02d207144e4898b126e0c4c0d28a3d12c2022484d435d8b1e009412f834b069a0d3c1a887f70de246e494490bd251a4a2c947804d0b820d7425e937c8fef163c012825f252625b415489c884eb055c06d82f30a2207ac1598795030a0cc441187db11f2137447041ef8ff60bcc288834f06a207bc151890101b6055c13a81eb10160b0448c881d10461f6ca8287f713ee1664542481d904e59ec546878f230d202e0ab827503d6036c15182f30a22202c486818511f21f5c40e832c91f30d3c1a895050fee27a42cc8a6c901707ac1798511069e0d44405885711f2061419688230fb654143fb89bd0b32272a405c1eb05e6203c40587db1036209c470c2f30a221d248c3852d122629f43fbc1850232050a13ac58f0036161419582c305720b140b4894703862da44ea8997034a46820f7c7fb0fc6163c012827504be07bc3ef8a7883df1d3c0f7435d8b523f920f7c58f004a098416c82cb06960d3c1a881ef0fee12f49c7910924160d749ae47f786960d341a7937321ee4d0c902835d80d60f7401a85a90422184c3fb835c83df0d2c1a6834f03de169c13b92f9219247d4976806b1fca084430987f79b9220a20f7c4bd04ee0d2c1a7835125fa43348fb92f100d60f74108861303de1fdc7c742758ff60d341a8892f04ea12b44b6827711c125b61a6835125aa12f495b492f8ff60d2c1a78901095a1d4451e90c704ee249e96190c507ba4aa2480c74f17c109d61a68351118e09d4470d28b097a4a3a463c34d06a2451425e913e8ff71fec45dc98713591fee2c780250042004c3fd825f1e3e267c45d811089eb22042a084bd098613d245dc34b069a0b0415e83a51372140c26e843d13651fee1a7835111761fec25e90c32576411c2d483dd0092506a3fdc34d069e1fec95548bb86960d341a892a5097a4a823fdd0c107ba268a3f1c475004a0d2c00983510e9e3d0c8b4476ba3ca084485a476582ee1e323b1c5a9290d1d7e13791d68e3b03a425946fd8f5207aa2abd5530aae4d241f190e88df734cc0f546f586061a56a4d81ea8cdb0b0412f4575804a004c7a1455787b6155a2aec169040d155e1fa90fc89e312dc3a784b2899b1b64266431d863a40cc1a5834d09e2071c923803124a601241a8926b0b52155c91481db11c244bc2ae8f4f144e15d493c8277090610d22bac34f24b60d44935858f004a267c132921b04c20b2c4ee84eb089249cc2568a228abb006c2c289c3038a05a41528e0c8aaf0c7481984f1069e496c1a8926b133e155c2ae921b04ce48e415e89c304a22774275874f24e515762c780250aa9155e4cf858f004a49e4135921b0aab0af412f44f1803615f42c2892b0396075c0e991af24ea48a4a7d87f50e16486c93c826b133d0c761a5834d2e320e9418e903308820d2c9238031038e006c2c281d3039648a48d784f10fea486a278c35124d61a5c1a592470b0a140ca3386e724f2120c13594b8863b0d341a583a52e3215d42fe831d09e215f42c5834b069e0d44923926b24b615741ec927724e6191c3a5820d24f2403c2ab44f1887e291218ec31d069a0d2c1d285d52e32108c3cb84f10aaa40143cb9715295a07ac0c3949d120d1556326864b12fe356c51b44f1869a0d2c1d285750bfe13c418e85d52e32108c2aa9497112222cc3cb86710b3719343258a5b1ab6265a2aac5110a2a213454244f1863a1e5c2ba97190846)) (q (ReplayFast.packedGroup 6 0xcce01a80810a2229e43ca82b32aaa255448696bd14d909be4cf82a5138507be26c84dd14d104ce52e84df14f1031608c813281370b1c0894035813607bc062875106ae09bc04d89b303de00d4133833284df026c0f780c506ae12ec26c826f2d9e288c29b87510e8a0ccc41c96ca84df026c26e84d903de03141ab851106a21d44199826f006e14dc1ae426f83de026c062857d0b1655bc3a883330c8e13741ab84bb0a2209bc2968e67081607ac18189a5081226ba1aecf9306b90dce29b891886cb0c6c190816913210aee325864d14ae356c4c84245830e03820f7c357013612ec288834b06a2291426c84dd1472292c50e86c30a5a0e7c25b8a3f030e036c08c971b0bf229242058a37081210a41798797044103161a5834d06a203140f7806b07c60aec87340c5869a0d4412280c507ba441c25e90f486af04d450e809b06ae07bc1b2806a86af0d5c1b2c7a112aa28a41d690cf143d0d5e299809b018a1d2c4aa8a29144601ac1a783510892123c9c742bb897a4382035c34b069a0d3c1a8806a83df0fd41ed81ee848b0d2c1a6835126b612f49a041ef869a0d3c1a890f1097a43ea04dc98701350386214864b0cd1026e070809b14e103860708a5d0a22137c53c8a2703de243412286fb04cb15d4b8c424585e60aea0f7c0e106ca29741a5835102ae1d3c8b440e1806a07bc17985110042162c1a5834f06a21d3c3a885370a6614b425b890d14e229b451e80db030e046487182210f361e4c0b481eb14f20c2c18989ad04162584162826b04ca03820f7c1ef14f214cc122879314e10d061ee9324848b07bc1b2890d0a6629c4b678245147907be1b2890d0a221b9c3d481eb0a6614b45388a6d081229441a087e2806b07bc4c3803506ae24341b2c51106960d3c1a885372aaa331c52e8a71147a29b426f8a790f5207ac1b287e314a20eb498f847926190d962c7955514e2137c53c87a903d600940108013135a0bd44f48cb304be3c7cadf4357806a0d5c1b28373073f14dc4834373948a136451c436583de00d41ab8333006e14dc1b284db09ba29921b2c34f03de00d41ab8333006e331c29b851106ba13645168a7d08920d941d6840b14ad0d961a5834f06a24d1c87d83f5091e4e343a5837286bb0d2c1a68a6914ca298451187a906ba17e41d2435d83d606245118a6707ae10ac445884f11020d742058a4d2ada10121aec3ad0816293201bc51106960d4448984d909ba242c48c87a903d606243ce852d0d86243c25b80db11ea0c0417a803711da23f41d6872712121d54a748d5b0c52245c33788f086af14ccaaa890b09b6240c69d8918818b0d341a78351271a12f49b84035806a0d5c26d80c506ba14cc511435d818a04d61a5834d087e0e82062c03506ae137426d898703de1444b4d8a6508360d9419981350dea031209ac119026a102ca238a572e322644211835c866713cc33683dd06650d9626e8a4486af00d44c381ef01365a6c53884df0f26297451e8a71048b061c288852d14da04642058a512e365c6421288870baa11043b38a750cd218a4319823512c1026e3d09435144d00d64c381ef006a091453c809b0a66297204dc13101360aee1a086fc813711d4012834b0026026c15d80ed22ad0d0618189ac848b00d409881ef004a0d2c0098351048a0d041ab81eb06060c141b2437386960d3c1a8938f07ba4d721b2c9a901da25348b4874b04690d5e098858f004a004ca51835701da0d9415c825e86cb09ec46343578f5226e21a0c5330069091601a81ef0cda14cc09883330576091427942bb804a004c1a88475057500d6098898703de00940098351006a04e413784f30cda0ccc1ee8a390577026c23c80ed22b509be098834f06a20aec53487a903d60be413789e4857704c41a7835109b22a343d481eb05f209bc4f74139826214441a7835114ba29e45388a270f5207ac09c82f913d209be2cc853882731ea40f5879b06960d343f18a51013604e45368119116a108c214839f0bf229d209cc187069e0d442cc89e9022e08842128a3c81370d2c1a8847d09224c3a01ac987013600d4099c52d14d900d604d847503de0d341a8841b006a19b40628133097a09f413d90f7095a4242099c27d04f644242569092818b00842c5834b06a2031425e90e728760834182820f02d2081c85340c58042162c1a5834d21c250ec107820d060a1574851403588ea0d2c1a6834f06a2115409c8035006e04cc035d347097a4cea01bc34f06a200dc25e917b04fa12b49c74037869a0d3c8b7827d095a4dca01ac13908ea163c012834b069a0d3c1a880c5097a00d425688c722ca086c2d48b91060609bc12f826103d60aec8a84035897a11d41a5834d006e4d0c13e821b006a0d9201bc06b0b1e00941a6803707ba0d5c4148833105e20d43f888a1077a15ac2b986b112da086c5c8875f06064bec12f82b903d5031623a834b069a0d4425f84ad018a4ddc99e827d0267086ca1d40c5827204cc0c384c306960d44062935d04fa00d42d39787115d0316035854106820d4401b83dd06ae20a4417883511420ef41dc856b0ae60dcc20386b10f623f1c06244bf8272163c012834b069e0d444639167043650ec181826f04be09840f591530577166415d8a8488ab11d41a6835109e601ac199803707ba0d5c414882f106a219445083bd0ad6) (q (ReplayFast.packedGroup 6 0x24740c889490626232c279c4ff2029050e4b8828112e204c42628975031e008c0c58011028603b41628cab12e6094413b913882873e8c4c78143099b148c4be41439f46263c0c38971098a25d408b818b02861f6440682c5195658744b986d7131209dcb6242d585aa0a32262c18f031a0c2ca7f4335825a0cd2261c42913023eb44bd44bf924a247449f892311d20be47f644778026039cad6961b011e02d222acd59085235a2224c013017602e40509598883715c486b440b8f26464a204c3152941101e17682e90c4637ea202c6770cfe5e9a1fdd4fd0f910fa6188815e877b16f42ce81cd0bb90ee689788a722610e7e619810a86ff0dfcbab925d07a249221bfd25924ca0f649224373a38624a21b2cfd906bb470c5bb435780261cac39797b886a34024827869720fd0d3e1359642869b123c23d93588697122c244847726b90cd60c7818d0e620bc2199d0b324860fd492f432f8f32402a195c2c51b190c7e3d28fd0863b147c72342cf8f4a59e201ac79b00690aee1128722826b1b4409a42ab88923b42153c64d10be5c8a14dc7a50bf61c4213ac6c50d7909be3bd875684cb0fa4241910283df1c9c18794e883d71b3c15686f882d71de43ab416982321474182885282a3444ca77934f07c643ba09cce7726464c4c1ec9332826b11242624133884a1062084c8652c8d01ae1519468806b2254b8a40258f263a02010d1d9042648b200dc7ab08861a22009c31d130e01ac0f78021006a01acb0c8a650036244c0128013109a29f428d813280d70084035810909b604d44d98fa3135104d6035810909b6008401a8151026a01ac08486cd0042150400d803506960d442588fa30d5a244cb67884d14fa5c6c2ea85fd1512363c15d813903d6061418182b30cba5bea09cc2c328aa0ce44e782f306160c7c4f7413580d604243668021006a0d2c1a8813509623e8c35696cf127a0ad409c8a891b1e5c6415d85d70dee108c8bc413984ca5b3a09ac06b09b6008409c813514c90426010806b151a3e8c1378a68804301ac00d803506960d442a684d909ba008453496cf123212cc06d89b9109a2a1408482f30de9042608c834b069a2e6c084879b06fe22d2084c7d9101a07ac3d1958903d605a44cb858f004a251ca86810913aa03e415c829b26420ce2084c2a72d25008603584d9003600840f7890a804305ac28b81ef00d6136400d858f004a008400980ed13520aac13a825f1e3e0b0408442ab806a0d341a882ab097a09a48c442ab84d245ca13ac035069a0d4496884bd256507be01a8d8082d705ac03584d9006a0d2c1a884b1109a29820b5c06b09b200d442686c314c101ae01a834b06a201ac52e84b10d86006c486806b14ba3e8c538818706a200d41a584b3135a036c53c96cf0f26213453681190a2e05ac1108303060e07ac733896082d70d2c1a6837e80d700d403584750036243401280130a4204ce076803506960d44062d3c522d611f49ac401b818a04cc01a96190036289c6c28a710eba29b452e85132b8a272449b89ad054e05ac16281eb2e32108c723416b806a0d2c1a8930308f24bd200dc0352c321d740b5803506960d4426c8a7d136628b42248d85127a006c1608cab2a1a05a415892f32605006e49e8035003616141a881c303de47440e5907c83df0d2c1a88489238e072c833416b806a04cc098816b144636144998317135206444ae40c5826600d406281ef04e909be0f7803504dd09d60a8826f89b653845464151a9c22992099c03506960d4438e40c5806a04cc035d4e114e100de23b9166806b01ac01b8a2d006a01ac4c380372d9e031426c8a231a6607ac137815108460fecb6a426f933e09bc15884cd1255054628881eb298614dcb654035930e01ac01b96cf006a054451786fb04ea0d341a7842308525bcc50f42758a220cacac68e472d960d5c137415180d628b401bc06b130e031401a80810a22099401b8a8902a2363c54684db14ca5c6c281967d0a6e26cc4e789132bfa0aa4733852d03d65af453e41519b0a24f415d83650a825c64b8d95c5084617544e78d330da207ac3cc82ab0ce24fec45b88bf0e3620344128857066a0cbc12782cf030a0bcc4f7891302a20bb201bc26500d6261c062851109b2137413a8a67151e36144db89412e32571421189d3149234cc15381eb298652fc1798537006d09d64c380c509ba00d41998a4b081628dc21482748667261c06284dd006a10ac199835d04eb1e5c28897192e3602c42ea8d3304ea07ac33881890f6e22f21aec987018a13741b981ee8667261c06284dd006a1444b8c971b0162175462282758816006c2c286490c9619342cd89831b0a57140e1824c84cb0d2c1a68441074101ae4c380c500d604d429981399466136c511406b8a6634ec5118d3b2aaa04e43d390cf143e01ac4aa8a2880d7261c0628025002603b41a7835108920eb4035849122f504e609a8a1c818b00d40108013018a07ac09c826506260262132c0c50d2904e609c803502b203140f58a710a6e1ea40994139806a056413a80c5806a020428889ad066629c43cd8139026629e41598537121a0314af64139866629c44d685110b1e009409c825f04ca0bd418189e91966243209cc79d0dce00d416086d90fbe0d5c389890d0e9e04e21abc1551a9509961328a26866726b41998d3b144d) (ReplayFast.packedGroup 6 0x5a044918925127e12fc08b879908463c542888564850f09940a28e67031e0634a7f818b03ba248c17c892484cb05140e3803b09ea062c0c6822f238608e62bf85870cda53020a2c1450076063c0c694ff02861644011857f003e16340089729050e25444a989570a6602dc4ac83cb04725aa4b16844312b60dbc288852b21ca258c238874b075a553c9868265263d08e64ab818f031a53fc4a881430afe1634323896b0472109c4b1851d2a9d0a1eb948145031e0634a7f86bd13ae14cc2b9423b8a56538211cc7a12b710516a4f803b8ce2399c01d818f031a53fc0a288ff0eba275a0a2c03b031e0634a7f814511f60bd44794145831e0634a7f803b05f20c0c4cc403b8ce20634169803b028a23dc733844f137e27442b589c4828b19c401d818f031a53fc0a288fb0472399c4eb4239831e0634a7f84f513e215ac4ef4145898a0514338803b0b821a540a18239047614f4190818d05a20944143844f09e517060c481871cce23fa279c797136900ee1698671028a063c0c694ff02860c840c589ed1222273408b8695045e399c27a862914222a1c7f681850f32193401d91a504720a1a169c671028a063c0c694ff028619a42798a1113da244427a8a870c9a1e6460688252dd229040c7818b068a29bc2a0818d29fe27b40a183212e621444292851d14c629ec392885515161b343b682d30d2913ce2798671028a170416886948b83063c0c694ff0b8113ce0a28143031613cc11c91a48b831bd447d44f389e60af42e0466f91fe148c4fe44f38cd219c4358853d0cd2063c0c5867102860c8427a86c50c5219bc0c48801104605bc07782a10db213ca337c1430cde23fa362d4a90ce11ac649284f50d6119c60a2818f031a53fc0a1818b0d8a25444758965022e061c3658695234a0b4c11d82390df6253c338949b12a51bee128894a8d97063c0c694ff0cb919c629e81430642063c0c5879b1002208c40d816f0ce2226a362c18f031a53fc32e97290ae50516a4d81448d6323a449f856b12590516365818f031a53fc3588143031a08bc3148643028a23fc508866f942a27f40c3866e828b063411786430c52051437d814303161bf4362818905f2245448288e90c9a10ac8cf81c92a751bf637d818d0df9051637d818d028a284437ec91105f2476a0a2c6fb031a1bf4b8b822f0102190c38e88ff142a27f408b81870a460f5c44687d7028a1d7617e899a8e3b18a40a1818b03121b1417c8915120a1934215969d2a751bf6365818f031a53fc358c6b112a51bee365818f031a53fc4a888fb13da1bd60c3818f031a53fc0a1822f0c52190c4ef89f10cdf148c33746cb841a063c0c694ff0cba1b160c691da8d7b0bfc2b946b18a66476a34bc2f5054a293a34ac18f242119c636596a68cdb34ec3024669831e062c45c4143ab56050a32ec65d0cd2254418388fa8cd30bec17e88ea8cbb252c4cc82ff11e517060c7818b29ed166e07d95c88513062c8e1428785a60a1c144889c8b1f0bd44a5458baf4a0c622bac473096915be53f8a868a6714cc47582f912a114ce17b830511f513de4b58a1505ee27c2261d6dd0add0e061c088e6828713dc2618949028616342bf86470b1513de2618949028625f44c986330b1a15fc3238533031e5ca40a99135244209a44b841438aea163c29984c3129206340a1898f088658b43a891048287163c4be84f7028625dc00f858d2b1a148c28a859b11dd15d62c7853309ee130c0a189772e520564b16898f0b8215d4a6145c18a66130cb9481592c5a263c4be801f0b1a14542cdc98d2af20f2c663458f92fa14cc26184230b1e5ca40ac95b50b81163e4be858f0b3617064c784252af226022cdc5330ea21e7cacf458f898625242c5c18d27c115f60c497788a6713dc2618949031a15cc29997368ae706346234533898615fc2c686470986050c4bb818f003e163429988ef12fa5994b55957912ea263c4c083cb0f3606242128cc7131a046c38f88868a67130c09897288987130c27a897d0026130c2b9898f088658b43d5857d11de16440c780230afe16342c380110c8614cc3a7852b28222614076836f12e2263443c84711302037429483ad2302120c8bd45738986162c2be88ef028625dc3cd85850c8625d4b6e8971022e02042b995ec8b1715f447784c30a22148cb16898e8afb0c5c27a84c38986157447744cd8856530a261c58512ea045c0a18977030a264c3cc8971060615cc198882311261f6c2be80dd130a3e8c4c784cd028a5efc04084c2899b25c42be80dd130a3e8c266898e8afb16142be89748b0b063c0c6830f29fd15f60a1897712e20c0c0c289930f3215cc19888230fb65414266898f028625dc4b88303030a264c3cc85730662208c3ed897d10ee3e8c4c2457592e215ce0a1897703160acc1528995195625ca2b5c42b0a4656322aec3170a0513de0a18977031e063417994ff09ee25d2281c0972e2d13de17a897089eb063422744c5831646920a1c18f0316050c45c8972828734cc27a8143098a25d40c7818d132a13dc4b8825105524a4c94391ef0e9a0c4c9488213129113de1618971123a13dc4c988cb0322252227bc4c512ea2654128891d09ea063c33285d709fe4a740c883131291050e0a184f5898a25d44b882fd09e9050e0a184f5a93a23ba0a1c7a328d225c40a1818b0586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207621594be901705c40ad8807811e024c33847eb894e596a31cc5b30c3255e432346378b0e15fc30346278b0e17242e38059004d18362f7835709ce04ba217c177085d1326a5881d9007e01c40648bcd2a4619e4340867d088655e42fe85fb0bce17cc0b886650c72183401f817302ea05dc0a482bd038e05c479784c90dfe164caad95e309a21de425084a70ea518361c685c12dda009a264c03f02ea05240bb81731e5e2004064807102e218342c4858d16d2009c02c838d0c6e189c40581fb0ae604bc264881c8c4f163434a86268c6f12ec23a820d28f211643f5883d2396471c8dd85a30c6e591c43688b08fd7083441e87eb089640aa3f5c5a3249918e601f817302ea05dc0a481d910020834a9181c7100e3cbc23a86390fd64e1a31cc63926c25cac83446398b5200f422590730c72420a3f5c60d0fd616a42d193608fd7112c83490830fd614d240ec52d0a0d202e27382e7025d201e01f8801041a05240bb817502e6071c79791c908ea20f2402c7750ee6068c0a38183279a03e43388f1d0389200603896ba8ff74e1c2cc4377830e0dda3f3c7810ee61c4223bc0e308ed178626c945a8bbf018c3e288ab0bc215a42ef43818b965bc209ac3810269004e00987e68b2f004c2cb47f780265c4a1b6c01306d9139e00984e683ab004c0ea4465802611921c4c013071104ae009812a823b004c08e47e3802659a23efc0132f2105b6009816c8fb3004cbcf47c98026201a3dbc01310091eae00997b88f53004ca9a47a3802656ba3b6c01321951d9e0098e5a8ecb004c778475f8026586a3aec0131ff51c8600995ac8e3b004cb0046fd8026515a37dc013221d1bd600995988da7004ca8a46cb802653e2362c01328c91af6009944a8d63004c46d46a58026525234ac0130e4103f600980fc8ce3004c9f2466d80264032334c01327d1009e00980268b27004c2c942d5903e206c406881305a9197635284fb08e50d3e349834e8b8328c451584dd1449163e3bd868a8ae705d43b244f58af613d21a6c48b069915961798d3c883b10e420e44bf8e4a43aa129c441281d03c607882528487090c25f4535807a5082299c79b2e2906b632b81ac88d3049c23445318da65d9a15dc0730575140e00982370286543a27bc989188108860c3822089eb160cb5744f385464372262d3951dd112fe30f9426890b0accb85444f831e34321fcc1d72c110f5e2929670875b075c76f42d38b9a547a143c0ad2e0d0996644945282c7164401194d729ce288209cd65d2afd0276134921c8077050c0c6809d02c6574c09c957902720634227803b0b1a007c1e58cc7013a255c4ac8963075a48d209cc2650076140c4b5809d2936254c09c89651002208c44981890afe1634323895707ae147c28a895b12c65564143413984ca00ec28182d3013a15fc00f858d002256cc21c843f0c8e255c1e5836b02710b4e01d85032936058c04e81430b22008c2bf858d031a004429a85370a62191c1b7847105a60fe40f290a123fa47ec242815522390fe601d85350a22140ca4d809d12a625ac4ab896508565632169c14314be28145318c3b12b50a1e01d859100463e4c298812329ae1d6c253815e82c7063c0c694ff050e058c21195b305a5058e0a1818f031a53fc14389f12936275c4ef809d007615fc00f858d0022058c4f695b30a6a10e421f83cb13c20dac6638e77054e27aa0b1c143031e0634a7f828713e2526c4eb864d13be00ec04e858d03125634bbc85110c5218cc0b1809712a10a1e0c7818d29fe277c04e803b003e1634b5595792ed227b41e5841913ae331c4f585152b1902760c7818d29fe027421195b307f20a1c17b82d32af21062143d49b013a108cad98287142227f4abc8425140110664f689e1084a277a1fcc4bf12ae027421195b3097e2594215842512d655e44ac409d897e063c0c694ff013a254401d949d0a65027604e866504cb12fc2bf858d031a191cb9b409d897e00ec0c7818d29fe007c2c684f32b6609941fc95792ed202741e58cc70832275c0c489ec87f3050c2bf858d031a27c432381e52be90276132803b09e656cc2628081031e0634a7f8143003e1634abc97690796331c20c89ed13c2277c4f5809d270a0fe427a44f3807612fc0c7818d29fe050c00f858d293a13dcb55957908820f2c663856509e5131625f818f031a53fc26282650ae6526c27b45738076063c0c694ff003e1634b5595792ed211041e58cc70acb10644ed44f58a6e278a20cc14305ee27f45088a0108322832132c4bf0076063c0c694ff0286007c2c6895112d65aacabc896512b20f2c4ab8cc708320992262c4bf0076063c0c694ff098a5da427a89510a67163c4a944f5831a086c10790a489e725444b2895912ae10644b144c5828606344b589f103ca086c852416382c6058497b88e527da1d6a25fc50300750c869e18a41085228d2169c9f113be10ac4f642d1936a26c421589a0850f28544fe842b1421099627a8962828b083c84f403b850e00ec0a2869480770a1c01d8265224905160a2826911e50a1e0c7818d29fe051447d803b0f42197447982f514a623fa132c02300223e8c0764145828a00ec3d0818d09ea0994117940b047215fc0c58587087e180416381da84cb0a1c132814509ea399c01d87a1031e0634a7f8143046e5c5c11780810c52) (ReplayFast.packedGroup 6 0x3eda030c06108ca01a40988005059e2aa2034c061055604c4032817d29ca56740028787030215142a3813b076a2c0456f813f0c9e04dc55a84dd035a093456881a3055a584c407889310e614cc20184c680c3019433280050a220ec41f6806b038e01a42fe8ee309da022c2ce85db11521f0c4188f8f1bc200bc7278061008e0672035c547000a01ac22a42ab800a151c2428455055601ae2f0851300d630122f0cc0103222e222bec15320a513b63be817d0eea05748ba87528557019415583ed090a14440028069088217f4846415d82ee31ac739815c80d306040bb8d4d00d257942764069838e1b9c2fd82c71dc63c6c6ec808b00d113b63be818102fa1dd408584ed0166054c3ac87570cfa19ccb1044ed8a8a15246588fb0890b0aac232c17d29c90fb61518d8d0546019400287830a8e0fb422a84850a2633f415982a5056235ac65f84651711121615187830a8e340415982a5056235e46618b8d08cb0a6c65585fb0346588222acc830a2631fa204c5471e7a3ccc3e38f4087db0a8c0be95dc855704c40328005076204fc58382ab07da2b7c15983e087db0014ace83e1056a2a5a155c131000a019455482ab15be5674167c3e103222a5a155c2ab06020f82155c18906360ed400283b1027e2c1c366879309ba151c58087870eea14ec2a5942525ca209c2ea842310361a0c44d8fe309da3e7a09fc7830d860b3c575413180ca00143c185470262145c3f283b1027e34041558d790d860b3c69442ab8a8e13743668c830a8e30143c3877505661214a6785d52f2904fe2a380050a2e301409880652b3a0f84035c1911719019600287830a8e414c06d8065026204ec1d883e105560f1c45f8517030e35dc602864b060e102468083ed027e35e401585d500d6460a204c7830a8e516c80184dd0baa5e4c6bc413f830e1e0c2a383ed1af21374a56888d0fae04fc08b8ce106163d1a155c5451af6036c60383070c960aac23282c3065706445c742ab8a8a151c6ba81191af6301c0c08d031f76061441187db027e00ac2ea95e5200501963d8832b20a600142a582ab01d2019431484090a2630046b48d5918fe115467e864b060215f2204c0050a8e30146b28c831a020c042044065a0a603a4288800506560aac3be87750eb20bcc1888065081300142a485470a96144c6b68d771aba340421485e080cb15243c185470a9630046b48d631aca356463f8cfd19be06443cb864b0e3e30ec0328b89186a466465f42ab8a8a151c6ba85491ade03a47f782ab1acd0cae82985110efa1dd40748409062a0cac0f387570b621b223d8c0050a2215143c1854702760ec41da8b0315522c141e3864b07c21ec456f83ed160e151458184dd1dad1ec62a28b030efa1dd40c483012ef2516c31484dd0ea61b0c58344658eea51a21f6c2c52c3901ae3ba806a87c300142a2854715850f7e1408fca87a70f4c73a826b1c950f4e14082691e2d0f1e2148b050a2e35da1d8c0050a8e231c1a3c3470a425cd21a3cb010a262bf20f3c5890af6191a09dc0050a8a151c2a58d5d1abe145c57d405f800a15142a38d75160613ac09d8f40800b15142a581e7000a017c1a383b11eba0f947cc844507363dfc6f48f9f009200c4244805d0f8a20ccb0843b1868e017c00281e70a8a15242a5841f1efe0ec41ce84651f323e7c2a7910b1cb222bc7cd84bd1b0e109c6d243b1868e017c00281e70a8a152c2228f2107da3e621a3c00503ce15142a583d307c20f641a3844508ca3d7c63d8e30868f0f64760805f073a0f4c766405f800a3b2c1ec8ec1000a3b2c1e981e700be3b342a2854b088a0e5c762405f9ba20f1c0028ecb1dc60f7cb108d5122fa00b40e88049068e017c3df87b31f7a0ec43d880c11da10f7e1e38ee320a622bc2ce8ed7009234e4017805f29ba1f1425e88ab1f961bb43da43c7800a3b2c1ec83df0a221df43ba8f7522ee1d4a002c5470a963f9c00283c687db0fb471743f7808e01240ce41e783ce152c2a383f7078e3b2a0f3c54b0a8e0fdc1e383d307c20f7c1ec88cb11c2236c33e81e71e423dd246dc7870eea1a2446d8f5e91c3232c1ec83e107a61e1c3ba86851d82236e63d906f1c61232e0c0844101710fde2c085890b1a1b4c3ba800503ce11941fb88cb1f560f647ba48cb87e20f7c7ae446588ca0fac1ef8f9888cb3eac1e98fb287ef15e42c685892a4611920f3c1e71c860f847d541e787ee0f7c71740058af216042a3854b223e51e41e488cb001a00541b590f32926079c46d83eb07ee38a47228e311c6a167c1ce8ee3000a38e246dc8cb0a22390c1f68fb3073a00ac06d84b483cf079c465c8cb1eea0fdc71148cb87e20fcc72148c78a8a151c4638b111606146458e48c78a8a151c47183d71acd22fe3f283b4917b17ec0f048bb89be53ca0e7c79f039d22e6213958a916f0c8c3d686a0907720ec458c61d1e551ee62d4803d09061ee2457c4a51ce5227609687312b1e0bb403f94490b3122561fb924c9117063c443d21704d649a243cc18f031621e2441c18b14ee0772440d5f7204921e68d0826b236d21de385965890db44dc135912090bf239426148538ce2042a428cc7318ee1364638429f80aa0a7a427c5f50bd2164a426c7972abd081e35f845d096101fe03f8625040d0fa609083e89073192c3199778906b068ca6d85c92c41)) (q (ReplayFast.packedGroup 6 0x1ecc43d81371f960a0c70384bd082e43fc404804909c61e4c467837b0b7e1bda09bc4750b5200f40be810b06b620bc43d88290f6600ac84b878703020a6c6f7813721fe0a4437695e716d23b8c16c858303b24ffc0df429b88ea16a40f1c03d06b620cc3e281e282bb05f408580051dba0a14255819d03da02340da8f1702ba3be4017804929063bd20cec285033a05f408580051dba12ac760419d88ea37440d9819c850b00ac0028edd02fa0eec08541ed8056001476e85450a8e0a1473181570a7237d40028edd08ea12ac7b381ed1b3a06ce01781b32c2107b60028edd09563d9c23a8df5005e06d4784802b212e151c2a59611105220cc9fc87c51c9e0a740e381d703223a3477182910536579c5b494cb002a0b642c482371d4e0f3c0f68f9e850b02341408fda8367520414e408d805600143a78edc80570aac84b81b5000a3b740468ddd1baa09ec34f8dc5095a032cb2b8dbf10ee00aa046c2ab000a3b74167808d061a06d40028edd036600ac8298f0929a238e20d9c27b1e8d0236167832b1dc60aacb1081d1011606d42ce905301b606cc6a8832d0bba228c45587f30fe21f3c3e98285043a0232196c1d107ee425c0da85450a920fec15e93df2c120874789432b8556001476e830d895a414a16bc4ad02150b3e0be810b055616b484b870b036a001476e84ad0c163ad2155ceef04fa3aea14ec02f008e5dda14dc1d91f29078e024805c81e7001476e84470c2213bc07941b584ce3aec13580051dba1d3c77741b39c9a001476e84ad0a8a151c0158e151c3906b62b38bac82ef0a8c84b40df8f9a037a0b3c5c70729046e25e811b2d1e591a0aece0704d6375209fc5c90c0904ee2a4854b00f904de6fa8dc71bde046e25e944281e7151c2a483d31fd60f7c72f406580ca3ad2035c7630b5255041aa4069834636ca030c0392ee1017e76884bd1d890016288817700be03cc00283590761001628880f30efa05dc42a95f900d2018400285450a8e22fc26e977e80d3151c002806100d21df407987750a221d641f0854b1fc61d5c0be8f47067a04c4085830300d62c02034c06901e614440bb95f880d3151c2a5877d01e61dd428887591fc61d5c00283b11fe605740348fb722e23d9a079c05f062e03cc179806100be001428887870efa06043ba854702760ec418986c302621d4c0c486290c86089c1e393ff0236145c582864b2ef1046e6bb8b011fda30da079c2f300c2017c00285450a8e046c18981312efe01840c483e1117e04ec02f80050f0e1dd42a384dd0d9a0acca1292e50baa108c1e386430d0501860d680f30a8a001409b8d03190a04fc67182f500c2151c6ba851102ee152c0b08f4128f2059a0d6c0f302370c5c02f40f3800a151409f8ce3026e340c0308c850a8e35d4288877d0eea152c1d88b03030a046c6be86c30ea63f8c079411b85ea0c6c2a485451ade1b3415987952df6046c40d413f8a8a001409b8d0300c232142a38d7500be05dc09f8b03061e585c18191191e82059e2758f3c827f151400280610a8e35d402f851102ee152c186816128f203ce0798ed080c3151400280611a0604de02f877514a501862a28005213a04dc6718c850a9235bc02f81810636018417a813f1afa1b343ca811b103659eca668b02823715142a38d7502361c7c2a58d5f030214ec409889b05ae192c32781e31af654bc61c413f8a221df43ba85490a8e04fc3ab885518ad04fe2a2800500be321484e813719c6018417a854b1abe14443be87750f060c5c1d88b030d8606143a986290c8635ec32587992e022084bc988b30baa19aa09bc05f0efa05dc18782ec80c300140be85450f060a8c14e8cc5054a321202fc0050a8a018402f8c8481e713ac76540659fd63b4202fc05f0a8a00140308c0700ca06445c796551a55017e2a2800500c2301c032851102ee151c2a58fe301e6017c09b8cb319c60bec09f869d0e9a1afc0af8e73081104fe2a28a4102ce04fc66241678f161df40be87750f060a8441a86d2827f15146038ce305f609443a68ef2826f017c0798545000a01845208c0700ca1e2c3be817d0eea05dc3c183b116061afc3a686d3060e3bcc176883519c60a84b7f405f81e615140028061180e01943be818102ee017c06d884527be06445c781ad027e2c0c3a68307026e0bbc6078e1c827f01940c081ad0a2205dc3a68ce7181e058202fc5470a923fac09f80f30a8e152c7f18545000a01846038b030e9a0c1c726805f1e7904fe079851102ee1d340af40f38a8a0014030806501e60a8c09f8fc51a0504fe15185450f060ac41598b8f053635f2079c545000a01842a38d750efa1dd42888757059e0bcc6038065030204fc0b380f3062a0c446818ce3065a1c7c40d8813187e0b5c61c81e32a5d03ce002854500c215246b7813f01e633143be87750a221d5c03286410c7a2904603832b030205f43c1959d035a0af43e881b3036a0c6414e93d50b2504fe2a2800500c2151c6ba877d0eea14443ab82cf05e601941558b03076a2e3cace8d03030a04fa1dac545000a01840c88c0685571df43ba85110eae060415542cf8232046c581831119c50aae2be80b2827f15142a58d5f180e15246b78181065a207c411880d1fc230e4a8381a32c2633140d6832a826f00ac33e8181079904c6b7c8ade80d735cc034cf9f09d6) (q (ReplayFast.packedGroup 6 0x195caa58bcd053a0dd23dcc0a3012619c416747b5915a10c23d8d52301711e3601f82ab1002014a366c44118f51016320879f080a1ccc366478b8c021e1e3ec81ac8f071cfc1dd477d836a53023bac03d0ec7167497740399eaa1d8c01c4769a7ce0b323b2c1c5076a1d8e0908d608ec319f405d472d859e358238fc0470b7a3b0a38cd66b0ec9017e1e8805e8e0f13bc1da470187a239e237ec7a5282a1a2a375c1d303891b360e985928d8b002c01f810f03891ad606580268d53322c5658ca90d4b192c80142a9855232d2350cbcf176e2eec15689b88d3b1cec1954693abc6152a348c4e70a0d1a363b887810d11086614082188d075ccc92b466ba3ce084c93e4621ac0e48b222ad64108a918469cf826b258d183616b825e8c17005c00c80150bc61832282c5050ae5178617382088bbb139c28645db864a0d5c09b45bfa25e09a490d4599843a15f610d910c8acf0c8c3d6832a8aa320dc140826925b5152e5fe8bf509ba2fe22a4c5470d0e3c8405d454798f602ea2a2d0f90a875cf492f83d1249914ee21d94108a2f0bdca2d4069814601a405944ef864e03e408e44ed81460472271c1d52c150f061e0872d10ba1082263c2d928e9014e029804f0239035e06b86a91ee112162d4876882930d540a4811c882f1354ae49582876f12b4b2b42af8f220abc2eb8857119a1bda149c6570f5a0c8c3ea8fc50146541c20b811d079a0a4c1db873b03a5105eaa58fc50faa195c3d6832305ba01ec20b85530412547438297b488db4a0c0eb903a87930f2c1e486210a15119609682ef05da1ef4aeb859888ab168c0cd445396c22d2c4dc82ad169d001600288b6853f001414f4381800a0e02202c0050809111e0028860883f00145d24417800a1c1a204c0050ec1100e002854287ef001443843ed800a11b21f0c0052f610f7e0028e8887a70014b7143cf800a1f221e6c005280d0f1e0029364877b001435043bb800a5e9a1dac00527950ec600294e286b30014bde4355800a3cba19ec0051d210cb60028eb086570014793430d800a1c6216bc0052b8d0b3e0028cdc8557001437e40d1800a034214ec00518b50a6e00288de83db001436241d3800a536a0dac005291d06b600286a4833b00143804183800a507a0bec00528a105de002868c818f00140634137800a1e3208ec005030502d60e99764811b06b45ce408b830a0be443f950480d30014049808f0ce2025c19480a30306337408e81af113d019600286a1241d01865bc8b77168e2e045b5813316fd017e200804910c610c201cc005053e0e42015c5830af61812002c1771dae425c02f80051c0e00e40f6802b0dce1c2c771962100ca022c1de95c300c222ac01e8dc50fe202d46f0400582fa042c2d386ad007200ac0028edd09de37bc348847b00d21ad446487f1011a02d601580051dba21ac8b08dbf2852380a046cde1007a04da034c0051dba13bc6f7847b036900e601580051dba11d405a85a70072378401e9611105e228403484ef1e0237ba034c6ad007237846e284b7088e067404640398b4e11d401580051dba12ac24e8dc51bde00e434880c10536114c25e8de519d6107c771808b0dda01a4ae1429b88ea00ac43288c11e0102d60028edd1c0e12b42548dc51bc216a40028edd1c0e18446f7802b1ffd019677180692c41017e84b80b500ca017c0f6c02b000a3b740be89b9021607b464781b4850b046445a41ed805615142a4813b89be136c64e405fa12e02d4032802b000a3b740be89b90dda3b8c08596730056425c05a806513721ab40be813b036a53940f6805f0056169cba48e7c80bf0bcc2a4802b00ca26e40be86ad027606d4a72810b01b61bac2a595110742108c14280051dba13bc02f4285805600142a285490a8e326c64e8ac7023208820f6d097016a019401589b90dda3b8c356813b0a9215140be810b0b4e5d2414280051dba13bc3ba854b03da327414d95110742108c723833d18c50a6e0158e851d161a443dc42858056071c0ec84351d0907b60159097016a01942a289b909ba2b2c3768ee30d5a04ec3be87750eaa00ac2a28b5b0a92152c0f694c10cfa0e84a889489036639f20f6c6290a8a00ac2a58c8b0eea171c2f283a11952108c3259783067a319a0dac02b0a8a15240c0cc9509ba3242079c3a10b8e180a061c57b0c05019637380c30e1617d4079813b005e019209dc0051dba300c09d8f791cea11e42778fca8277300c0028edd091e11ec72984ef1ec503ce0be810b000a54a476e40c38dce00ac3ba87831dc61c3c04580c300d200bcae140b5800a3b740be87750f0603cc0f680b5050a0b5c38740f3805615142a4847510a102d684b828501e602d4015854518ee00ac0028e47058a317205ac0810302108c05a40f3853604ec0c080f3036a108c200829d016906d60da8f211d8106d671181b51c610a762a3854b1e42154214dc02b0a9631ba079c03106a6425c142870b0dce01962a485471dde03cc349869100c90a1601585450a920a0e6398c7704db13744dc41ed805631c209dc13b1d8906d60c09523016506762d2826c82bb160c364413780563784a5c8e0681e700ac76094b91ddd02362a485471baa3fac6f7402b83da03cc142819d02ba05f408580051dba12ac760817d021611d406d808d00560bcc0da8177007a16a41ad8829105e) (ReplayFast.packedGroup 6 0xe691e90292466167401792ee801f07fc40780510cca071c2fe85e703b2541c007867d18f6303c378801b043655e4baa82cd041e47848ee91df2036407c02f401b841a48dc8d290292462011c2d48e69230a11d41f283d1247648d43a5914d00ea18647ac94e6801f07fc0ec9507101e014410697372c56067c10681ff03b2541c028973700fe0f0c4078dfb0c461624b15801b2ca601ccb3185e70bfa1a0401c817d057a1a0401d820d0dca19a400780930eb21d5412f840702e204b429c849f09a107fe028803b03c2076c2f381a3028e07fc33e867b0cea0f3c34c41ff83b6203c028820d2e6e01cca1781ff033d1a665e681a3028e51bc47a41ff841a076c0289737101e068c0a380b10f1a043c40781e12a46076c2fe843b2f6e071c02897370f7a08340d1814710d61a04039942f0bce17cc3ea803b0fc61d6409b87550d321b2437285371ac207fc668486ba47e48d491990292462168c71f4813841a3344393864103a61e1a407c20d262244a445b8051028a0d2430d80b309da55a23f8c20f1d291d9610791d88437083c8f14145988e086c0a24211841a598410846c5a44a086c85643cf8c7a190434a885c86930d24857821f247d014602885fb058e078212bc6530b2e4672028c25700a2552c10683cf03c2077415e87650b1e1b123b2d54b0e0e19fc39d84088e0f2054362c79f0813068c0a386eb277e21da1e7d59d04ae014410685fd0bce0f3c33a8df10e0e2f34378965d057a55fc47943cf8bfa095c028879f047a1e7c2f385fd2b3a095c028954b041a110c05886790d8a0af41e784c9296d0f3e10682dd011e054c049963927ea5dac2e0885285bb0c64435832505ae5e9211ed65d179a1bc41968549047a5d7429d86890722194434193870a8a348c20091e10426497a14ccac10a4631da12bc0512a96095c05980bb014219f433f81dd03c20af414c42119d2a084470842998346051c39d86ea84af4f84028c1c7041a063402896610c36095c60783750146541c0d881af05b21b3414c81d92b3a02e41e7844104a61014b43900f101e23dc638429980a2095c60780a3017219f40f0425780a20834059931101461fc2028c0512a0e195c12b81d90edd095e028950704ae06bc05183290556044a12bd44700a35674106818d00a2598cb158dfb2ca616042bc858905ba095c15e819f01624fd44774257aca60b646fd85812cc6095cb1281df2b2a1d92028c20d00fe08140c688b701664c44ab48409048616042bc858905b21dbcb2a83c30166014404f80a10176110c2119311116e0bcc66b868105460af409b88ef02161c7420b94eb2176144448c829904d6204a48ccc6d11461abc6be8e471a0d228e6b38e4719f9206e2d19016853342ac003922084af179c2f981db0f3e095c0c6962b2ca60b74344881b10ca0a64451424d82f2502412649178bde178c38281ac8493082412485c9014d244e16c825d0b12382a487c07b0411243645b81b519ad242e9fa97512ed52426b2e810a81ff3ce407f8cbc8e5f1cbc395884e920f53ecb0a49038bc617bcb9481ac920300fc08948b586320c9445a469d8b561a7430348fd8ebe02e247dc5290b5223da47cc075084123de750852927323dda47ac5c9076923ce79886e08e0f597437883c701721054acb46c583b6068c3628147276a1c1a478c3bb077a12da477c5930dca0a6a476c4470c8d23ae4328801807e2002473c3d927251c4e3c087730e25238e2e397ac90370c9409b817d103523863c2817b09a907fe0ea86e3038a07fcaa547e58fca10223f8c7fd0fe2598404f811c91bf1f6438742df8f3e0b7c09b42058c46081246dc3250631233e067860c919b0f1c04c48cb82a6044a464c65106da5a4214fc29f07290b7e1c083930db61b4a102c2df0409231e1de94d6917f077406c83a480c30ea403048b782fe02ca45ac3190dc218f436e830c8edf1e7c342458f8ede163a054c793015122be2bb83b4915b0c8c1aa808d0586044a455c29f07250fee1dd86c90aee1b92046c3fb011922a602981bc91470aec16e88769143219444dc3c7025d21fe05280b290ef074c1da487387922392438c15310a521ae18c8f3104be5e923e4c67110c91cf639e87c890cb02c408e4863887e1582430c657046e050c194863d0f3e190439d885d8dba04da42bc71d0215215611b8143029e024c379484596ea0e921acc79d06b120de11b8143065204dc12686dd0ba2070a149c441052520d632b823702860ca43d287d9026d20a60e981c290431c84085481b8e56164a36fca3b0dbe164a154c2a91a3d204e6388c5d102631da407c657046e050c194879f2a3a1d343698751101d204e28f94c2901f0ef425a47e78b2e1f9a404c0d129ad1f263a4813687230e041c846e186321d1c30697a48dbb1b8436e859283fb08dc0a1832903fa0b743e44709846e050c32f865b06da4672381c7030e1204da3f9d4491ea50f3e11b81430652041c1e7811d05ba0c623f8c2dd00f6154a3f2c2dd02391f6e39d8747026d1f4eb02824c8de70ca433884ec8cd31a04058813701321b9433482ce8de305fc05c46ef8fa61bbc99b86f126551bbe37786f3265d1e263bb87890d091f4e97592e90dda4b9a101c073080e080a3e8c6e5088d1f3e2e88d9e8f9b54441d247c98ce20472366c6cd28dd1f1e01d80a30026)))) (q (q (ReplayFast.packedGroup 6 0x4082218c0c701a212da1eac213043a40720e8c1d10e3d0de62cc90da847b24043d4414f841e417a026c04d0bf21e94106814f00be1a24a1c962b04790136026800f00be0de4a37861c86f3177c9f383d5009a003c24d837887ab0f54007804d0936493481c91b50b52072ca154401880210c44209698809b3e5c1ea85df0be208340a7805f1dca01341bc804106de597431cd4e511990de61ea814f00be1a34772854505364e1a026c3d524ae0834007814f00be1a349338f970bbe1794332804d2cba55d426a83790b4246d21bcd27720720de40e5925f0d9a0232026c3d500be499c332924d1f1e20ac42d84310802497c02686390f7a552a31cc00f00be177c2f28ca0809b0f5402f92670cca08347c7882b10b610c4200925f10661f1401e9507236a01fc02697772ec50f5631c83d48cd313b465046398bbe017c2f2800f0b4351bc65043eba05e40b431c902a87ab16840a7804100be084c3348699041a5d74b9b83eb07aa479c8f081592a7d1a660a785a10082177c2f8836f041a017c03980992cba5392334c66904261684aba800f093608340a7805f0cca1a34b2e84d50d325d748cf86832ed6072c1bc808d23c21b36a728f848d331684007849b00be19a410e95751f2e053ca83820d0cca0634039962b00fe231434c86cd246648d41bc91a48e4746bc929837924b51b36020887128591a6610991ad28da1a64ba346698b42003c24d950700be199410690112ec640c4816807f06f240ba2d0c6cd0b4219a436697608e0f2dcc1828a9e86f30de420087b48d9b017c0a7820d2a0e598c6fd868d0535168602f975d00be0834a83807f0a8a40c48d681cb008e1684922469996e22e4c15983568bbf053c79085de8cbb0f44309806d08023acc1bc4639880220b47c745df8c72177caa5800f0b92017c65046398cba18e42ef800f14aa0f0c8da85a92e92011c0e58b851cd211d43579659250918e62ef954b001e017c31c85c9194118e62ef86390cba19a6109919f0786011c0e5976c8cbb177cbb146398bbe017cbae45df801e053cbda820d1bf6017ca37457d834a32e21ecc049008e47020bec6e3107605f4082435796e22e3c5c38ce516910b762be932c829f02ec02fc05f2b8a053a15fcb6f28b62e02102cb6f006a2e020a7c05f0f4a1b9c007820d0cca08140a7951d0d0a58aca9997632e7e470c2ef414f86ae0814007820d2a4610ec220805f2e6e0afcaa586790f4a108c16e870b0e0a240c0a9814f02b25a1c432866b097231c44678c31197634c46928b7b0a5206941ec823e85bb0d5c102820d00be5cdc33c87a51f8a044ca58815305b90d5e33c8205041a017c0c696630c7206d431183571c1518e610696630acb02c408996450555115e22b90d2840b4f84102818d00be095e3d286850ca2095a102c05f001e08342f18349040a15922f3cb7d16f613645c042058e46029c10245658cf2243402f445787c64f72229c2e7026d0dc60df8ffd03790b7e22989b9056e0dc210acb6f16ee2e0454a85231c8d06e610a90a080bf110c220843b001e199402f81b9102a1e2422b954b0aca1eb4a3482b92ec65cdcb9f80b1041a10248e182df121635849da839100520104341936925dd159622b97632a965cdc0dc805f0162003c106856509de03e49da814f00160c643b797732c7a508a2b2d737041a0b2438380212eea114a22bc1b90f12589402f820d00e6159410684568acb58943cf830d2a3a5b1a22bc29b1c1506e602f8441001e1a040dc845728d20ae42b24573811e024c0a787c88acb017c0dc800f0d021104221867908ae51a452a820d0aca0afcb9b9523016221949fa810703fe5dac09b873d19621cdc25c44578162083422b84ef0acb2004a5b445785922d8c01041b9801e1104bda86790d0202c410696631bf6382ca83878d08ae06e4277810f0f9e0b9c2b944578b925ea4a22872c87875cec92642df811e024c0a7886511520dcc3384039a47a40a40eb8038857f3a541098ee484a7197425b41ff8b8a1b920e2c4bf1141017e220800f27c2017c30f97b50edd017e9f0820d2a8901461ba8c0f00e61ee422b400f80a2071c407800f0bf607840ee805f057e068c0a381c503fe2f34b2e95912f760cb4b5f41ff8cca00e40d181470f4a1f5401d84410cee31ec0ff861b06ea303c03987b91025071679682532f75003e4078051041a003c0ee805f038a11041e186cd18d60e9c16f8f2c893f083c80d91ed23be09f41d643c3801e55ac0e2c1c5001e017c0ee81a3028e203c0288665038e31ec1e183e503fe174cbaa43e588c6303a1e1c80f001e017c63d81c503ba014433281c708765edc1e181ff841e07fa1e1c00f101e017c0ee867f016219dc22181c50346051c04080510faa00ec106861b06ea303c039878d080a1ee40d8864100761a54369875705ae0a742888565022a317463b8acf158107fe8f4901f23be1d8c80d41c5801e017c0ee880f00a219940e3820d0072015c2e981ff0d9a31ac0e282df85be18e41e142df8ba600eca88957b0da507fe0e38051001e077402f8665007255ac096c0570346051c01d97b70caa10ec2c782de80bf07744078051007619940e3820d2caa1a1c58a973701625edc039942f0d0a00e402f9413008215e404c8dfb1c1606bc16793d9019e009a02fc21d249a40e4940877524ad) (ReplayFast.packedGroup 6 0x552c32b80a309da02cc05c83670cfe114c1ba4293a38605f414a80f91a8e0a8c10481c7000a1874149837f0846110c349830c86ff470c0e381a3028e163c650879f03a50a4e8e181a3028e1104ab7947f06fe0e8a0bec2a30412071c0be80a301720a4c164417da386071c0d181472af20014a9988a9037a22945e69129001611049da87d502f90c365fc803517c50bde07c810a8413071c1e882090bc6085c08881c707a208242f182170346051c160810b2f52028402988010165082605a83d1038e0b0410486572a65082616087a50d0a08240e383d12a96028c38b80b31c160bdc36a830c85ef070c17b8d608413071c1e882c10412110422d43d1a386126c00285f92a0e32ac69983d08937470c2fc8cab2a0e116e69995752af20014204c2a302f91016b76871c82fb05f45f143e58a961a4c3bc86de87b31f6446f8733026d0f465e88bb3085a2f8a1a2c00b00a657349da875a8493023c049802684131e940c588752a96195ca1c87172a4232dc2b38248814f15dc2bc80a7288a0b3c10442f7aa96028ca8380a7288a0b3c2a942b1954e0c0c5de426d8f261abcb1388ba84372fcc5fc84df17f9074615882b7137105f65fc8bb317a22fc4a9381a503a101465a184dd167605f4164404d809a014461084db182d014602884d91835013660a804d182507960a381cb1bb50746a3b952a839351c42a541a9828e07240a381cb1bad04b60a381d282572f241368bc480a3137c026c4dd182100e65f192e517f1006e4588344801f01540854005809a003c002803b0faa18e431e8641003631ec01c80510cfa19d424d86f10d3a303c2e3821b1f2e04aa028c03900360134320863d0f3e18e400287d50076003c106812d088619dc05881a92a96382c0288727001620da0d4c63d0076303c8f487f10352470c30e8405093d06a65b78b8116ee0bdc3cd840916d504b601c8639009a006c63d879f000a1f5434583e50caa086c095c2cd0d3100e631c804d003631ec320863d0f3e001401d800f1d7200e433e867509361a7460785c90b8e0cac0968f970e4a206201cc01b000a003c332923d0072074200dc04d0c7a1e7c31c80050faa00ec007820d0cca11045e6965d0de20cb400d812b0cea17e42f287b709361b4c1e78ca1181e0eec51d829d043602e421e837f27ce0df4807839507a20fac5b297452eb60792095c4412cba18e402686f1179a0cb4320879f000a00ec345812b0caa0ea463583a708b65bda00dc4410de201343cf8639000a00ec00790290d9a19d42fc85e50936006c3698ca107760b5c8d283d92482072c2d393d703511b36220879f000a003c332952103a248f234ec7872a051a661e88ced060231b224dc67b0b5619f4a8385c90f8d0f4610791dd07a2478200dd0290936187400d865d83964692096d1db246248dc8d292330cba48d201cd507000a0134332812d0071074681480390b3a00bc30e81d1234918e6026820d000a051430d954488a314542918a9c85ff0bfc55f435785ee0c1456b41e596922db40f283568813339cac78a9502d22dfa172c46f29cd098e17280d304c50d9617b830515790d7619380fd004e047406982a08423009c1d7846881530a244984061a36249948f3925d2492197492a4005815208440028061009a1d34320873b0c7a20d43d2800f041a110433b83590812470c1ae87111dd604da108c04d00c21d34002821086bb24a43ec40a9809a01843d280052f0a02a4345421188a23512054c04d0e760184bc283590c8218f441a87a5000a003c22088b7026e1b543ec81bf06e50186002804d001e08343cf87510e7658b41ae832328d20ae418583152af202a4a9095b101762f34b2e88752d465b3428688cd2386010403040a986ba0c54185879f28d20ae4191804d0ea258b439d86410c7a0014007820d088219dc149813704221024b9491c30dbe5d445bb8b81170a2dac0548a9484234c44108944d02150d760268005041a0d9434c832701f20d7405d854787520dfe63580410c710d7634c80f9064e00143cf83652a4201343a8800f0a8e02ec5e695790d160cb4166977306fe0d7234cc365001e0b24b5c451b868e35d46b3851b16050d1e43783468a4314842f88b8e8bbf149454f45218a422a5c28f8a988a431484b614365809a1d44b16873b0c8218f43cf800505e6110433b8365064e04dc37186dd031617048e185de86cb013422084230ea258b4002800f06c917c65d3851d153d0d961648365016b02d4b07436585e60afca38975084230844059912906fa0cf41b245df801e108c15f45db96a62d345aa8b5b168a04cc5ac457d96ee15f461745979a4e165c69743e187c25eb42c9459789ba34aa002c005009a19f4378965d0cea1cec0da81108acf1f642ed4401985e2ddc2168cb887bf493c1359212862346ac8d48401233d04e6192811c80bf5224815400580be013433a867b0cfa003c106874d0c7a1d4439d8bcd02720c8c18583150ace1a749f38f312e524e1c1ef86d30a1a001405c875f008200fc656837f092e31fc10c912a8273013402f867d0272083402f8311009a19d433e8bcd0b565ca479888b486230134007820d06ea303c18888612a0e3584bd442df96c20b7a02fc761009b017c0268686843b00ec2cb87548427087410991fe8b3300fc1aa405580aa03ec1ca414f829e)) (q (ReplayFast.packedGroup 6 0x20543c480b1056200eca7487590ce2214c25681488563002cbd080b10f3e190c342951d0f1202540488097061e07740c596bf2dd6214c00b8149114258cc25f86c70d9505e632196310bf60b4c441919c80a3002c32196dd02da595415182d3016605e40bf809f0142042c38e839f0176108c00594470c861e7c29d8e67046a08c4179830f10ce1ef4028820b07221a1409b85790562105ca75851129860c342ab8cec861b33e426f8cf085a717ec12b42b18b12188c0ff8136852b4ebc9bc8ba121010a4eb2a800b2af20254048854d043a02c403e88d309924fd203ec54d00fa17040cf8671080a214a10ed5790172597410e80a1021632c42e0871c843b5974346806909a9086e89482d303b905b60058e67043a086c164803b02da1c2ca74421d8016086404880970f3e190c29d8e670546001418782250592552c10e85f90e1617bc7908183016219e4149955b0b360a547878928852b008c3858705036a1cf43928065025e12c40bb81628527245c136c1471d7a16a4129c44b1b99060e005809501221e7c321853b017259740e780a102165b340c186f5089e3bf210ec00b012e190c733879f2f421a1421195332386087449688e9124a52fc48f421d8016190c12b421b8016190c733879f0d0a205416486510ca6087210cc00b0c865b7445b80bb1cce0b2410c8679122d086600586432dba399c12b82c8841308247fa83db1fed08261fa83dd20e901ee03d820a83ab40d40e591b0839312cc06885b883530c8c164419f8a9a32c20c1c0110afe0dac01d800b017608ac2a28a1a82fb094c25c41338016025ca669311013e0284410405180164c4440b82308017002cb3e800b026601447e28005117a1a82005c00b000a01447e28b31026605f46a4800500a2002c36c8f05166505f6005800500a23f145988133165a0a945954133800a05f40c185fd033e110cb3e8bf9000a05f40c185fd00a204cc0cf84430392108c2ea8fc517c62ff45e8853329ea102a0cfc051030659dc05c80bb013e0284acb871d08ee3cd20c1c00b000a060c002800b1666002c09980051686014448d817d0baa10f4a3880b92b2e564c59f8b3b013e11dc26e871d15222cac1368b3882fb01440f0800b000a060c002800b03522cca099c00b000a04cc2fd85f9166504ce02888bd001600140c180510df901a6ac98f5480a3001415180510316068c0a3817d084610ec22084432f6e067c0ec82c705861e7c099865700d25474320863d07ca00e65f182b1007104ce00282a302fa108c21d84410886067c16382c30265074e36f8136833f0014005818302fb01440d18147033e05f40ec82bd0172163c051879f0dd505f6028817d0b92502410d417d80a2067c3cf846302f9067e0d18147179a014a0bec1a3028e3284ab9858f03a5014600580052a0e0144ace82b916522cb40be818388822cca0bec0052b3a002ca4e8a910faa0c2c59782f3063e2d0c5959579166e193c59981170d9e0014005891b087a02e459f87930fba51cc59c8b3d195a14b43364051aa0e0a8c005800500a2108c21d8441088605f45998133857a2ff45d98be3177a2fe45f88bd117de1e5429e864f0d9e52fc7e08aa717e614dc07483e917b20bd4099881125ca2fdc38d8f0d0a9505f61638b3280a355d4028800517f201440028be302fa014415e819f05465974abc800517fa2ef45e886cf17de546c7e094bf17e65394553417d80a2002c0028b3280a306a42fe81a90bca5974a8b843d033e1e7ca8382a30016001448d82c916622d0c59f818300a205f434686cb054204f434f96d883535974378956f0a8e1a1a0cfc00b000a0b1c48d8b330bf2067a0c1c00b000a2cd42ea863d0b56246c21e93e70f6e1bc459f8b370306062421281d523062cea0cfc7a50d16194c343956f1192599a0bec3270f3e0f3c344410f81b60862053c7d92f25002e0e3817d014e06a40cf85c90016043c0e088012251070610b805309da07020cfc275014f05f410481c7033e068c2e49409028e002c14a80a729f65ed4a8185ad04361a0433c81370526552c05183cd2a8a01cc2f042938346051cab980a1068a02ca10dc1a3028e2f3433440a788821682005c18b02fa08240e397a92996002c00a80170142552c47e80b30882026405394fa833f0a8c0be8209000a0a4c1938d4701f2067c10d842308861a0433c831110ca10bc2a5830c86230014104819f0526086c221817d038e18dc07c83a28437067c149817d0172028419380f901760f1c0e382090c6e0014aba821a833f0a4c19380f9033e1e04150818f06cd067e2208311033d0d9eab783c708822f34ac9843d04120014085975f007e1c74201804c862305f4ab782930cf61794193831100760f3a188c32701f20dd2149c17d0412071c0028f0f052618dc188844306ce1f541e880b10ae60dfc6b0817100e2086a1e8c00505260824188844302fa071c31b9311074702cc04f80a10437042cbaf871d04350dfe78793f50a965d7a1b3c0052a0e0c44221957905261022188d57902fa0a4c05c80a11eaa541c0e382092f6a02ec6fd837f0cca15249c3946d0a860c42149cf0f088255bcb2e83c705260d9c3ea43118622072c1f5437f85261f540be867d01763c3cb2e8375878e0d9e20a810a852708240e382c882fb02d48e181a3028e05f407c82950526) (q (ReplayFast.packedGroup 6 0x15d2221c4430b960f42279c27d04ce4aa221dc63f087513b639f873308a5136630c8e1885af59ac16b44c9821e269a10ec4112aee5bda067c0cf043912ce3d3869a86db11a41b6440b96662ff42eb8bfa87eb31dc01a8c5c84874f841a482430815097625b84b9118613e488d4139831e0a24087891e81a7034c067813904b90f6e4dc8b510bae31e213dc27b07b50fce1f990b1112a49221f9c3f507e20fcc85c43f5a4fa0fd485b449f8f7a0cca1edc26924210cce1ed8332893b20f491843bbacd60eea200c20d08011106b668440827b325409e8c60893731f46438429190910966548425191909165498b5516ba09145ad41ad835a1f6c01d448b9cce191a23bc7fd028911a6311861f0e05119e2939788850344cc1409282821f043c43643e198a20f82231d09b000e46f222ec79d0ead116e47081d288a70c9c42e43db87b6574485c44438a621fda220c889026d10ee32283d087b70f6c1f190b0885f3224a62833a885b16042bc8604881704dc208886688131114210840586c6210c757440180fe4f821fbd7251a55030e2c180c287d711fc9d243e988ba1a421f2c17d03690f667c08af4879f5cbc1e79247092a49ca1e8c79d07b10f3e247848b24910f3645383b9092649fa1e0c5ab076318142c0978882030404bc443ad89e65c8491586ed245d0e8e5bb8d2f0bae34b21c6c6fb08210e0e2d8873f11d90dfe2bb863486eb18742e9826485cb11d417242af8da20aba170c42710710a9e21382a683df0b840f74013ab56004a1b2caa506020d921b3c22512250d160bd88ce863f023c42a43118cea1c620f5c79503d50c3601d880a840f14b410342d98b1213d215ad5ab0eb90ac6ad586bc852719641e04263865213b2130c03d2c21095e353826284371ca4234412d834604b20f7c0d51a7d07b619483f6838b0e0c79541058a463112080c615076101f6926821f216101a62338d06801712dc25c852f08e50016002807d2a160014193800b020a025c04a80f90f3e190c0348687102a1a1408580b110ca052420780c9043622840f7830f04ad01a60058643000a03e403e8069038a040422085e503d9071600586430f3e001407c8105012a025c19385770b5a07bc13080b1038a2192130c00b0c86001407c81edab4a07b212bc3b70eb1086e25f852d094e141a0e2c10b019207140a441ed80fa01a4002868d2d49041600586430209074601d872102b504168948005064e4c44082807d00d2589440a82a1038215dc2c181ec820b01f40348005064e002c05d91292622110433e97b5020216b411880b309da027c0f7820a8203241c30340fd81fa040415981d1172504065b882b51a0d03f65a981d118bd01f61588101043601f43d28005064e1b640058097016202440c7809501fa047406986f504ae0c34069810484af1e9433c860b026d041636c91110e1d040610d807d0202063c12b41018562001403e86d90f4a086c0c78327001619e409b82d70f56188c118407d8562001407c821b064e002c188821b05b2589415884410876001407c818f00d20c9c005807d10ca034c37a82610b0652c41489507020204141c6407d84360b64b12800501f201a4193800b00fa16042c4912903820a4cb5a42d98562110410d8069000a002c33c86812f6a03e419382d906230b4c432830d85b60b8c11742d981f20c9c03e8e8f10c901f611880b3288e01f2158c00501f2063c158800a85a708c416c823485631124149c0cb0215086e321800a8433389404f94cc83ef143c24e85dc80d359f4002c00519ae002c00280692cee025404887a880d300147e2821b05be086c14985e30bde07dc10d8293299617e400580051f8a01a404882b10432060a158c00b00d2025404880050f510a4e00586430f3e00147e2951d0d0a194432995330fce404c0c1421b8436002c034809105260014b5c823d088218da10dc2930bc617bc10d81f7865256ac32b81f70f0d086e14994cb001601a414985f90122001413a821a85370c3c10542938016190c3cf80052a3a1a14a3f953300d202448df821a84db2e3c9728b70843b034c08e421b925208f210cc23d0286270421689f883ef002c0fb954a839f00ec3af4183923e248415289248253007409486e882672d4454a8b81297e2dba03ec09f041501a69888005022101462008cec800b04ccaba807d0016024432182b103b25954790806901620144002826d1456073a099c79f0016190c03e96551cce55d402882a32dba0b4c09980b3288e4c4404f80a102161c7406d81830be61f8c11a8231061e082c2c486c90ea614440d2caf51aaa33d466d87950115060ea23821b0d0905e6763915d04d24a6a0b6d32b20b20eb498d407d80fa002c733957500a2001416485f90bc61c1438585ef04323c840c1867904da0a6c3c38143139a24ec4d881a510f101f600586431cce014416482572aea062c8e1893a80a305b4005864300a2025404896550f3e14ec2a682a302f20ac40ec8f2100d202c410e803b0ce2214c3f181cf29d21e1476987eb09a601f210ec54d0016024432196551e4201a4058842302f2025c0408e67000a0bcc187826d05264b940e789d711fe19bc5cc41cf80160254048867110a6132408e4069801605e432196550f3e14ec33281cf043a01a4b6692630a8a1c8a158c00b012a0244321879f2f42) (ReplayFast.packedGroup 6 0x9ac98a44b3a8fa4c5224ac5190269120655b834d95c22c4c57e8b09054e2c3a1a5c34b06990fae649851518fd0f0622e86b11a890d2e1a583eb092a0f021f5c34b07d64d8a226c44d1906144c64243d7868e0f5c28d41d3a956506416440fb81f6134c3b881d2869b271c1a6936708f24e9a23ec51b0a32149458e445b9a26359c6cd8c431b2e0a9c6c141d38ef21e040e9444d8a3e1464651411f82c2047c390425f96d2097c07a810a84af06fc45482570259035606a9126887b21241fe43d187a20f5613e826725b50f46997826b2535034e069825e863b31e46388c6d18ee3174215831c878312049ab43b1985a08fc687410d8e4204321d6cb4d15260be45a7435786ae334c56f42a5854a26e463382ad189d0a764dc8c61055a31320aac29d02aa0eb2159d7451c550aa634a8754854b0aa415282b319990eb614e854886b355a43f2414f802a04ba081c3d5029d02b608180ad2e1d0cfe3a8956484ef1afc3638592843f2e245c78b71194e2a5a0fdc83d244d070e2e385c529a6133c22d84fb0ac505560fd8592827716bc22641058a72231c42c40b5937204ec0c04051820a014405a827700a2001410f83c0816b001410f8609067d01460e1815500a20d6438a405182aa070c05a805116860eb41acd3ed0225070e0aa805106b2070a19fd6b729620414277833f00a2102c5b1922a86b30554082833d887e0ea20e1c0b5166505560aa805129625adc08884ef01ee5ea413a8b3282ab04140aa839d2c0604140aa839d29220e6402881c30aa609d45a18b3116822cd419e82ad29625adc2778b2c867b09d491690270c5e5d14a1e41c3887a04120aac1051a76041419f805128e252c4b5b811109de03dcbd4827516862cc45968b3b055a468c9149027244e136c0d94051820a070c028815504ef1c543d3874b0ac505560288105038609dc2d596030cfa0ec2028c1c3020a1e9c0aa94bd0e2a593425982772c0652c408996b72c32044419e80f7067e01443a7834882ab5adca58810509de044407b97a92c7609dc08981c32c32580c19f80b300a309d42118155055647ac1238005168e01445b78b83152a19344424277838634ec08241c384ee070c08282df8ea2538213bc105067e52c4b5b84ef08fa041408880f72d6e52c427781132c760cfc155802116c610fc05c41c3820a528ca5896b709de070c16f86c483875adca58810509de528c01d81c3043e2d8c3b29224843f26ec082420f819e097a082d4b1022615b4b1d8105043e365410785b904ee00ec38a85b1297a50541e883590c364f7ca6485e48b731d3438a4277822203d410f8105041e1c542d88113282a58ec01d83d10d86186c0a285e1278d083e6ca856d041e2cfc5988b43022203e407d85ca841f083c13b821f020a5adc2b687510e9a02cc63585d0841f15b413b811101f602342dc9239041e47922e8c3ad079e2e721e2c0fb03a60f843c083c521d909de6ca821f020a58ec2b682770e761d1cb22811101f203ec16f85d084ef044c0748d95020a15b413b8d95022203e416f80fb2c8a087c082963b0ada1cfc39985d18ba25d44914427784ee26e45498b4f060a1bba2e8c00503ce17042d986470b021f422e0c7af0ba1010e0218354843f1704b5b8113043e054c059421f8bc6044ca5892ff020a15b401d821f0e2a52f49ef82ed0ba617965988b2d16561a5c597421f8076178c08985c101d25adcb1d94b127ea4bfc00281050ada023416f821f260a4c1c59f8b411662199c01a45e39b1a170210fd7370386087a2e0c1052d6e044c2e087150166044407a85e30d8636622f1c5c11a660014ae294b10b720414a5e81130e2a4f7c178856d0076174c59f8b4115222cc459782f90ad62cd22e9d73703860d222e8c5470749091602a83a4838701cc11e419d81f63cacbd681c2820b001408285ab033a4f9c1d8419dad6e02cc08285ab000a174408985d52c765adc2b694b12b8a591408882ab01ea178469986470c2a185c0ce86e10c52117413b8511048915d69ba84bd27350416b5b80b3020a00142e8963b2d6e044ca58803f27ce04442ba80fb0bc2166c47c8098820b5adc05985d11a6616e400281130baa58ecb5b856d2b8a591408880b9049603ec07a85e10846548c0b385d30bc62d045488b37020a2cd22f1d76307865d149e384750d86403c73445e182a600ec40341058c9604122e9cb3f17562a7c5b987070d4a2e522e8c5c1000a119a2e0c5b91b2a15b408880f901f6170459f8b431662172e5968b3b055a137491445c185be00822dcc18d2d6e044c0598111007e168603986708b37171c455458f8f2e0a122bac7130b5a5a222b6c0b504ea172410b811088fb0b7c3104277a7a611f413b9240830306044dc4567a87640aa2a9c5af29e115265af85928a8f04dc1c086e48a87005409780528a7b00c402e453b8e4e378a29bc6b90ada1aca299c767086e20fa268c0532ae5124ea0c8b75099e13442e89444891b171c302447da7a64892060c60d2892032c25a40bf817e030496740c5a5ae09a48c74037a78a0314246803687b333e42eb8cf686f333bc18183d885bb31d46368c5d184a31e41538c6e843f0b7410f837888f711ec9d5847d233511ee23d8493231514be23d8493222d0f5e1eb8b10884f10ac2138c8a89f34d5413592a2885310a442344f5883e))))) (q (q (q (ReplayFast.packedGroup 6 0x5bb2068c22b00760254048820d0dea08441a380d1028e3af4b778df681a31e0c06880cf02d61aaa034c01f0ed201a2113d085090641ea10dd1cf20f25bbc9a840698e8a00442f6801f045600ec3fb85ab0d2a076411490d7012a02440e3863f041a01a41d084e3086e198c08284750a26081c05887450e9610c44788161825e05da082c53904360844b76817102f60412034c745002217b400f822b00761fdc0ec822921ae18fc1cd86f100d214e4a0e88f101ca1122034c21b0891007e00885ed0bfe07642d58629054622dc05d93112252108c21b839b02c20bcc113874d0ea21cec3a390d700d2007c1d78fd9028627f44828fed148d01a631f86630c521fdc1f083bd0a1612c41a583470ba2116ca61851b00d1058601d944702b73894006801d009d04860ec8727062e1ffc0fc8229024232cc61383250c7e17b43fb86a302b6039c0b082870622107a03bd577045a38941c4807684cb0e8407f826487af35c46bd4287818e19c41434079868e01e21d6cebd1e1e20f207dc0d901f50e262b88eae867b0d1c932407780ee108217cc84523850b7e1da81dc856b18748e141af835e009a008ce670021047e01d811f2b950a9e3c986f880230044153874b29c10a9e15382df00210a9e15a803b054e0254048867100223e8c3d0810b1dd60524058940a856b0a9c008833d03ba068c0a3803b012a024433882290c8a3e8c15a83ad02150ad633882630146555c0d78389056a1e043bd876d098a5cb435542a787ae004405980a1013e44a40e8803b2622215c3d0863f0c8a02ec21f9447262202dc45b803b05463894393875707220f8417c82a705910f5e00880b3013e0284a2388b71c4a1e8439385ca87ab15f41d191b2875b1e847d185632aaa1ce4a3585ca867716ec6ef42f98f4e237a16ed23124821274247923882c30584a63807a853332241b1833a825b00dc936926b08fe491a008c0110c3608a4059837d014a02ec22291292622098c03b864501420a6445b818d041a56141d2871d0c3a110c8e1812d2e4d0a66008822901760a64150c87f08890a6600888bf0452511a10ac71d0429096692581d7205504b609682c8842b1f84478419da79e0fdc2158d36826720f492340c78e42214a008c011012e031a07dcc6d18f2317463b82990999036662a8c5d05f22b02063c13300220a8c06c8215002204cc06c863f0c8a08ac01d86290546068c0a38259012202543388853033a0b1c15e80c708922f3405c80e5019603341da8e8706fa03ec42c858319620eb416e40c7838e08ac01d80950122214c0d181470c7e083421180b1018e0d5437a8475036e1fdc13b86ff05420fd418ec27d24f10a86141827d107a493a0cec0950122068c0a38645045600ec151861d054205cc050875f038222a438e819d0196160c160831d19620eb636483d4854302540d181470c7e1914115803b018e0d5437a80a705920a440dd94ff0fee081c2a1425984b2004206cc63f0c8a08ac01d83a9074a03640ee91c321ae104c0488095016219c42068853054203b40a480cb01920334192877f1dd6143c1d6874b0a423c2a150c0a70e3a0b241c383270dba0a84276841f2d6103661d2825901b2187212ccc890bc908560ee81e5a3864f0410a4133841a0044115825907ae0254048863f0c8a00ec151885303ca04cc9e3835528d6033405280fb071e174a099c22b0076025404888530c52039438e88fd0846152423e81dd238604ca23ec22b041a015c2e941e5845600ec04a809110a6083412c83a9016207941aa4259828e36ec2258dda83cb0e9431f86450076083423a80a701ca1c740f281772a260e1c0ee87f70592081c12c812e87af004464485e521ad0d1e1a3847d07ad174e814802f0ba51796115803b0146025404886f30172214c06484452a261bd22f1c0d903b9174e91e90291a9e48ca2e8c45b25ca0d1c28d8cfc8b97077415e86ea8b7331849728c9485633224bdb82b12866091a0e2c7f70d2a1aaa096c1c5011902a6384850327fd01e6a3e9248809f1d7c059401980f20eba008c63f0c8a08b43a6873b0e8e0c5c00c812d002207740d18147288e1bac02780b280230b246a2853111be1b5c00880230152535c07694e6825b0af411680bb064e0c3c3a3873b288e5e7405980a5014211141d28381072900661168317061e1d1c3a8873b0e9a18fc32284b9096203342dc801903ba062c0d1812d028e1fdc10383bd0a86511cb5f401985925e4cbcd88df0daa00641448929125a51747ec45b9845a0af43a8874d097212c4066830f0e7618fc07594472f3a02cc894837d0ebe14342c8847287bb1284a5d41e583ca144a1a0d0bf09a60f741a0826b252d0bd617a8ad484b30964a7f45a581421c722a9c83d0aa6134a137c77304dd15b6a1d935e88a311442f84553907a13ca2a4cd2d19da2bac7f68c2e82d71dc40b5452b9996333c3688da883974eb423c848f0396474a1a0c34121bd14967b585a5193112362d5848c854f157c2118327007618a4322863f0e7214ac36e813705ba1924bb985252f164054679830315ee2acc5758aed054e2bca292cb6f17065e0c54a414d829a047228cc1b507a50d3628d8c29069a061417c851919d1146e6888c2b19aa553c6844519aa7619343258c3c8a2720f475e44fbae92445226dc03b0c8a1a543ab44d3a52a) (ReplayFast.packedGroup 6 0xa7e002848a853b063c35a4287800a2a1a13fc005122909e60028a7284e700145234271800a24fa133c18b100909963b883fa83ef139c0fb426183ae5a3212dc73108c9052601f8148840f1a841034257958a318418285b8848b1f340ef4239860e0d9417d8ad2845b08b4183830317d508b6557830115cd08a6b1c8210844f0d5c9a6421b8c365994add42198532210c21742158a5a11ca108d4b7074a234c14f420797862eec5e48ca7154507d627d9006827f0d9462982ff177504d65628bc3192e31fc6308c930f3205a205ac13d016a04d40fa413d889a0fac64a4135816a04f409f8207006a31646518c9d026a313a103c9b9054a0ab428b8c48827b0a7409e41a5999215540d241f983562da407c82ce83eb2ee45e28bbf17862f1c24a8bb683e3140c37d93fe83d32c9428e8dac81e703cc1d441cb8a4606b628a8b20834b06b40d241af83ea06ba0e2c2450221070ea948112835b06b489b8271248106b6139827922490696912922f04fe448a0cfc0cf04b505ae0b58ac28303321426e8c8082d714542918ac882c30f341dc9279093249ca0adca9f1542137454d4155873a077209fcc5318ca312c09a8c628243048493d411f823e4f6c02c41278db652ea092c26b243d048681a83bf24a9046e8d69251242e046c930410582d6071207fd03b0dda40da068c3272c7d02be0578340816f0c9412d40af84fa099c49340ab9a82175c6a1406d9e5a32240364077a60202ac057838e80db0ac4bdb8577172d0046836826b207d000e001955500065ecc3d0863f002216ac31482a300ee08e403686050c1200acbac813f0b8a1c2c11d96030822158c8678fa3084614443a88739083e070c2298325028e3af47698eb908d650c42be81cb069901de1638077012a0244115803b00da00440e3863f000616ac10686012132160c2e385c50f4216ac2b1823b1f46138c3a5841f08d6051c75e8ed3107a16a422593ac80ef01b400880030f4222dca2380b70166027cb8285ab0076389418887270a3101b64dd800280c35d248d3401784b61a9c1774013a052197416e40039cce18fc00885ab002e000c18b95a9012e533401d88b7017644a404f93db1c4a1ce43a280fe8007000c03b822b007608a400b801100261c2c386870508ba09bc26d83c10e4a1f7c2e3967500ba597403096ed068e067c37a405d81624faa009c22b0076025404894b32982182433885c70b8a5bb41d080b106ba0b22001c0770456005c00885ab041a1d2c39c80030c125d6409f81b501a23c3ca1882dc80071d1439c874b00ee08ac01d8229002e18fc00885ab041a004c165832501a2585c175958f065653c426c82910fea51ecaeb85390fee1b9c12b804508ea1a3c11b8003247201749184003820a0174036827d2c8614dc001901f11824fe40f4405d807a09842928833105e1f1443d805d09ca41fc25e9070820b491c18e943a80db4d749a19203269e43fc036861303e221f43fc40138c7e004c08285c3283904163a28739045600ec31f85ab08a6532c08286f106561df2082c22b00761ce43a285ab0c7e114c3a58095012210dc1cd82cd09c60b2438281b5109e58e4657810509421aaa009c7450e721d2c115803b012a0244114863f0b560ca4051955721ae0cac0098781281209944328121040e10c4450412186520524a5b4077802e18fc00885ab054622dc05d93112252108c03b8585061e1c9cb0b94d903e603fc3b8870d0e8a1cfca6086090b8e10dc3de84d52a7a3fac258834b068e007a07fc32b02aa03869f9860480ef02ec45b8017002216ac0708609091a5d6409f84450e0a1f6c03b40e1817644a498888b7002e18fc00885ab086e038438285e9035a098c33140e1916e16aca5994c12c4613fc2e284110fb6056a00fcfd91145005e00881d9002e0c942c280d101764c44894801f02425b9a068c30f0b0a0c9431f85ab0452024404a94c921ae05c40b98bcd024a1bd431396ed0736104c3c5401f81760a8400b8011061e08b40fc81f32252536405d842326221c9c2c2832503b218fc2d585d5041a18a415185ff0bda10dc1cd87f72bae119433196ed0f061a8c2678155042a107c3c783470696120422d81870ab6225c412801f2cf634240708d14803f06042b64017802e0c5cad480970431005e00881d9038e083400b801f01a208ac04880950076049c84c97a301fe171c2e28bcd2cba1bc427096ed059a1bd4a9e81a50076582c0cf8160834b16ac399873f07a5067eb8484b882c30d1c658932927224d7c10d83790e01049e385870d0bd6136a07fc445016208ac01d80950122004484c97a30b8e1084b3a80ff281a17142e3858301620254048960b024e117c37a80f70c4d049e6588ed3101103fe0b881270c4d034600b8069854202ea00fc017002216ac39c874500d21bc400f4069802216ac00b874b0e721d140348095012214440e3820d054602c416385ab2f460f4c2e385c502f6051c75e96390c4e036c066883d0b52069426b84750896067c1134069916e007e16383d2802f01a400885ed003e07642d580d107421bc4115803b0fee08a486b8095012218fc9f386630f0605ac07f8395002e1122068c069002217b400f822b00761fdc2d5869503b208a486b80910c7e10dc058839b0cc603441038277096212e426d84610eee0582068c0d101ee)) (q (ReplayFast.packedGroup 6 0x21a48af404baea200966a985d71aa900265658ca30a3a3212003c007095e16d4a09967e800f00942579585296e13bc08580f52dea03dc1b084a909461b0c35f940d1f46001c0af83171966558c18a8249028627b45088a7b050e05944b24007ab0a52dc277810b01ea5bd446996390d5a00140038e6705860acc1c280670012012c6548bc90c6649f2025c0c500962eac0c88c1e809718cc6108b3f17aa305c0258bde80cf32146bd8b8f1afa33146b78ce300970944157400988a2037c0048191155d002628e81911839001eac294b709de042c07a96f501de234cb1c82a30b6a1ab400282c902aa0acc0378007190a35ec6818d7d180e33145208b031ade290c6ba80c506361e540c2967b0c6218b436788530a82046440f882300ce57b440688d102de021407880090519001e00389b91596328c633804b1791001e04380070189021e6d88d1d183e36ac591804ba41205a2003c10b01de5614a5b84ef11a618bc319862b18422fac60e896512ce2f5460b8aaf24120c6c0c2967b0a7e046442986cf103e208caf68067101a23440b78087000e03c4004d6130dee09542de804b001103168cb826925bd01be002806f241207a46be406f821603bcac294b709de234c0378c851a0633145208b031ade35d40c2967b0232207c411880d2d8a338ca6c97a506c607f42998c391fc2357a037c00501be08b40378d1d183e0ab40b48daa80df03145738911155e214c31988b916163eb421b876700dd031628e80c514f63eb421b876700de214a06fc2eb0a3a328a062c51d1a32362c60e8089830a0b82012c025095e5614a5b84ef021603d4b7a80f70952128c361940d0112057c18b8cb32ac60c54124814314322a0c4fa8c3b12dd022601286c3137212a425794b70946503408580ef2b0a13bc46982a3000a02241648e67017e037c0628b930322302a06fcc2303222eba062c0c51562064455040c588562134447888d101a1f5c062819117ae306c368828f03460752062cb4317520c1c5ff40bf8a9a037a044c0250d8626e425484af296e128ca0680bf0216234cac2836105460d4c00282c302aa03140448d211afe36bc6118b270f3605a2044c7970112341c6bc8b0702320c0caf683ef298502262158e47085615341ae8bed01122132062c54d0a9e5dfc09894bf035902fe012854d095e5614a5b84ef021603d4b7a83610952128c361940d137202fc18a80c501bf072cbbf40bf937215340859585296e13bc151800505920314763813125ca088c900977e804b1e4c373854d095e5614a5b84ef021603d4b7a88d306c20a8c25484a30d5a0d4c23a86bf281a009416481c702b602fc26e81550312037c09581811936318c0b48ac6831311d40af8cb32ac60c7c153880709ee2824535895f1876279a06fc4dd0f26037c0c484230856592c67f8aff1ada0204b5e415581ee03d405986f52cba062c0aa418989ba1e4c37381eb109a062444b917f19fd07ae2a68e4706b9062640e884d17d202264468633011210f206fc0df0f762bfa06fc5230a2a2c5a05fc54d2b0a52dc277810b11a611d400281eb017e05ac0989563100e06241688945135502fe8c79081017e037c03141eb8f2603147638131104e4b9440f842b11a256dc0f58cc0826303dc07a81312ac60a9c403860f0a2a2832098c54d0262148c152415b8f261b9c2a6810b01ea5614a5b84ef11a60014295815b07ae137464f8d1704f2368442982a7163605a4a5f8c1908461122153c08f2ac5056e15388d511ae224c412815b18d2329464385152a11056e0628ec7104e346c28a8d04804b52dca0687930dce5614277810b01ea5bd44699639054616d435680051cce0b0c159831502b614ac1d982a711aa224c0128b1f018a15640c38acc804b2c140128d768767137464f8ba3032230620add4b7062a0b0ca0686e70a9a00140ad85bf02d6463c84093b1017e5d1c2d191d52c9e53c42eb93ae82b752dc18a82c31cce1e4c373854d11a60a8c26e83e302b606040b58ac708560fac426415b89ba52dc18a82c31cce1e4cac284ef11a60a8caf2815b07d60eca18ac31502bd056e26e815b03222ab21d9c84d07665c721f5c88f11222344459978d0ded056e26e87930dce15345b38b9f02b61b3ca2c83b287c7175c5c58b9f1676145431991971ff24b7a1f0c43524990f4e5a7958d16b5003e00783a0830306044dc43cf893e4f821ded06b20c60f8c7f8438f877a0e3a1e6c5a90b3a492a1dec9b9079a1bb41de43cd886a492a1dec435249d086e79587f2828b086c0a243798b620de21c4cc611c8e32521c1c4f309a50ace1bf86e50705018609b83bd0a8e07fca898058805f403c0e381dd073600bc1ef8881007a0aca017c389005e5d147158060878307643e643bf86fe079cb0286e50fb50ef60ff85c0824b1bb409241f583ea318213dc27b224902de05b860c87732f045df8bb1178e553c5dc43afa4f209ac90d438f886a491a1c4c43520550de60f386c886bb2ba457384dd15c50d5ebaf876b2e4d004e0a28012869b470c2ed401f879e007a195cbbb02564b945e443298fda26e218ecbe725ca304a17fc4332319020e0418fbc85f7421c135904a85df4214135904885d705ac56542cd8496470a090d27f24f61bb409042b198be530c64242ad963e2c8a152cae70a2a2b92150c5ff0e29) (q (ReplayFast.packedGroup 6 0x23a40d380fa80b3000407580e501fe00ec02780810ebe129405683971ea60e749f384ab10c6108c08380db0546001c1a9811902ee0f1c4668105022a0a74106824f008a01640d18f710522160c34785890d4e579c1e5850705960b8c117862904de555c060843b037e1e3c0e380bf1372002414a818107fa212c406828b1576510462740bf8242049405f812920ba09f4845412980c61efc9fc81290263169ca1e4129a72e52d490640bf87f2167405f907720460cec83840bf84fa1bb482b9055017e13ac6d6412582620fe4843827d20b5048609083f9265609f49db4121a0b209f48424119828e19cc7754105800203ac07280ff0076013c3af80ad072e0e74255835f094a041c00383c7119a1c7402c803b020a16040db85cd03761d6c14f843b059104163ad803b020903fe0568397073a4f9c00084ab10c6108c25280e501d6041c06d82f3024203fc0588efb02b60f1caf3829d0522016207fc2f3000212940568397073a4f9c255886306be108c07280eb020e036c00380050242020405881291dd605dc1e388cd022a08341158119024a05ac8e1818b0e3a01140b689b91036068407f416b96b62d4c5ae969f1525049614a975302dd046621182f30242233415183af02320c4c8e181a304560894040842308da04ac092816929d612fc3928d450f1e141c1d583b12da62ae411f8b0c82330f1c040842302320114013893b04e223a4b4f892c8233233411583c7023105a6ad5955703e2197c20783e88253000406d80eb01ca12ac2528423015a218c9f3839d05e604841cb8107000e11d40e382c703ba062c0d18147078e233438e820d0456011409489b902d2206c0b58199211642241a884550d6d05ae37680ff27724a120b4d275243649e41309032825308ac1d7811982d615a42ce81290232018c3df87b306f612f49d5859f275104ae18788a0824302cc894804f013e0f240c5850903ba470c49d827111d203ee2c78938815b000407580ad000e12acbd7875a815b000407584a5095603940838007000a04ac09081692826548c2ca857f01f63bac4668225015a05bc8e184931f461114644837105820f6c141927482df2d4c54985231f462d6a056c00101d65ebc07284ab094a04ac0b48107000e548c09094130b2a15fc07d8eeb119a08941e3871d016200140b780591f463d4c179844519120dc405682c105720ebc2cb846d024a355457c8d570ad633e20b7c00500ae470ca7080ad888a02b41d7975102db200cbc740fb81d6041c15182c303ba068c0a383c70e3a01147d1800502da0024b0f80fa82db071c0b5d43f110105a600080e501d6013c2bf944c8257041c0c78efb02b604ac027875f113605da090c00101d65ebc25284ab01ca041c00381692826548c2bf81211dd6233410682250dea53840028445015a32246c4816b06e20dd41608283052905ae8e18b50824359f40ee81a3028e2334106822500da048414a4169a252013c0c6818b2dba4f840ea858b0586246a0b2c49b084e10920afcc691c8e32a2004c16b0011056e192818f05b604e63af817682634eec13e9330815b124c056412bac3e06ac2bd836a825353548454119a6fe09ac95a404b87b2391c0254103a56609ac9bd40f1a5ae09ac9d940efa3aa112c8404035864644a4a2388a8804b009401a83d880cf1aa4633400180ce042c07a8001007603dc37a931080cf5614b3f87b12cfe000401d804110a601cc7c28081021603dc07a80ef2b0a52dc27788d32c720a8c0038475000a03c40e3809b0586005c66482e9137204fc08c835f00ce040c0f3960506fe1b940fb84f480cf332409f8bcb176e2a8c5dc8bbb00ce1e4408b81850662208c16a8ff92e3d040e08180630f821fa4260821326690466020800506d615dc1c9816d05062b0462e8c6d177a31e420e818505c231ba078d67f000200ec020885300e63e1408580f52b0a52dc2778007000a005c66482e901e216cc63d81e706fe3e8c299821703ee1f4c1a640f18002001ca5b958509de042c07a967f007601044298073002e332407b96392e6e0b345954017802e097a06fc185065d021666482ed027d00b6595802d1669000608580f701ea5614a5b84ef11a658e4003808506c20004a1b82c3058a0cdc9f380b901660e7406f83090dea067c144891f126a24ec4a184dd0aa1037eac280b3021603dca5b84ef2c72001404c8073049607b48e180d7021e2d145a98b5d15262cac5ad864d06ed035e12f966b06890006042836106be001c000402d96622a44a5f8b3e80030bcc08580f701ea5614a5b84ef11a658e41518005017202cc2118397073a10fc06281c7013605540ee831901323e141df80730b16035c14b8237000226e419597632ed65cfc08c86ed005a44da000c281000203c408c976a8003065c00083f901bd046607897630d065a2ca6e84bd24e103c606f80630f821fa43e540dfa0360d0c81d40c58592200c0628319013214c40398128818b04e437a4085810a0b0c06240839eee3a640418ea0818b042c07b80f52b0a52dc277963901664184020857b0afe083c37a885300e6162a042c0072c725614a5b810b09de03d404280f7000a02cc8308f21008215dc2bd857f042e083c42986f5238601cc2c582c5021e021e1ed973f1655021663d931080df043c1414007895e001c0894067a53a) (ReplayFast.packedGroup 6 0x24164801104c6014c69d93e700b60be478787050e1a17d42f494cb02ee2194220875f28da1514190827280b74f9c69d80e5020e053c0008475000a144c0d3817710ca1d7c1d4891f0e16222a029c10704c60b24072814f000211d40028049075a219474388a92c060674a3640498a2624a409c4011802a002416480e5020e053c0068091000205cc0ba8bcd2d920124685801105f21c2c2fa82f90736089404a820d08ea014ca1d805f299605a40954053844a11d40ca819307be0d6c41987c5110214f4022824b2e8900460a78d3b179a108c08a80db041a02040008475000a05ac029870b07360042029d3e702e6039400081310749012600a814f001a05cc00480e5020e089404a809100020014029804900b500c629e80311d3d016e16491c30152062c0df85770b02029a029c1150012005406d82a3029e02040028b6f16a22a54b708b828093189c302857f0e3a3e8c164870b000a10b45e68175088a342c64484b1299607bcb76801d882606d2004c01501ca041c06d814f001a089404a820d0546000423a8005038e0b1c00e81d90092014c9f3851302ee2194050844f0ebe0e842c6816706fa002425684a70e6e1584285830f00b620f49a990652e56471202dc3210ade0182004c0db05e6000423a800500b6144425094bb0ee21de4a0582f10a1e0024030883d09f1018667d8321083209fc143879b0115016e23a80050ac212c422c8009107a0f7a004c99b001226c40b294c280a70394083814f012a0244106800108ea00142ec871d0ebe1124b7681770c4e051c75e803d0c0214d42d48f490fde112c4188dff11b2379a024c14f044a435c00e81c701ca0244000800502e605d45e696c90846014c21f843707365bb438e85912dfa342c02484a70e861cdc7a9806080931c7410682f308ea0604032801180b620f47498049002101964cd89b101f64b9202dc065107a522a029c01d029e024404a80e502e6189cb648bcd038e08340008475000a1764300871d0b2a16b402296ed1e920c3c0978fa30a5a1c94283845900ca0a0c077819b0fde1f0c02d906900d60fc4473401d829e024400081dd0316068c38e814700a6544c0db80570039019641e8184803b053c0728449012200040028fa3061e1114097852d003a129c1498276803b00142588dcb01aa017200ac00d1cce234c000814f001a58e411280950122001400a82c92b0a042ca5b8853017203d407b81ed0b0e16342bf801d01c2040a00ec2c9012a1b0c062401591a600040a7800d2c7202540488005058e561408594b710a602e407a818b0b1a16440ee85d9086e4e1c068400d829e0004002800d02e6027c05080b1002a03ac227871d031a15fc2c582c3058a13fc07980f0802b5614006c14f00ca01c400681770646236a006c14f00ca01c4000800d2c72234c03a8073003a005400281050b160b1419b80b90496019c21b808701860342006c14f00e601c400e800d00020b0c2c583192dea51240ad84b680cb053c20a8064830b50f40084181abc63d4c25394ea82bf4a9c9d182ee80cb042c07b94b70002053c46981812c72041405c842300ca0b1419b815f057620a41858f4c82bf02e408580f701ea52dc000963911a600141258067086e021c061852707960346278821501fd021e08580f511a60e9411483810e6e05f2033c8d3000a18248e1808700ce3e8cba840678c125dac205919080cb00040a7963905460bcc00282c90b161b0c7d1879d09e212e425f851100ca034408786492c5619842ea815f00ce4254a618abe83030b0c18c83251f460b1c0e382a305e6053c0008475000a042ca5b810501ea03dcbd280b90846060421b87bd01fe14443a7810f06560f840af8633056106060c68fa3058e11140b88181285e108403f825d0c4a06c413b418183ba55dc27e8dfa82e3592403b85e2824304841ee875a816f083cb3580b6829f053c66b416f82e2301a068c4b701a24674bcd8064829f3e8c0a7967f01ca03ac06d816f0076013a0b8cbb518122aa46058bd317b6301432687970d9e0bf4a39416f858a0b0c00282f30176013c21184ff051224ec13888e90f2e0a1449c83351246045c11085231259012e0259750829f59fc07280eb00020014894804f031a063c01d858b000608c2098c30f0d861e74bc980d1097e121c0a781768253374c1a78e04824b5e4c090c7710ef257642568754823707740c5804e8233115c8aa4105821603e416c825e82071c2c1f240ffaa7a0722078c2c301830a2449440ad83ce0aca034c00500d1001e11c813e80030004ad180c1000e000408880f701ea05c400286f50b1a15fca09965d27ce044ca91843f03864e1c06d84a50a1202b2060c00100a2001c00081112cba548c0f0400799ae000600080c1011e024c074800711a6042c42980f5061a16440ac84b508e603c4b2e40fb937226ac26e89b081e315fca09858d086e4e1c66340c1800202fe074967e80b30b1c1e94001800e11d4002800101b6041c07580e50956129402c8561017602e45e686f1013e0284052875f053a062c2c6857f00764e1c284836b119a083411580ad07323d4c05f80f103aa001406081650aea26aa078c18b0ade0c8408d40c185f6040c024943d0262168c9de40bf817e00240b2939c817f184407883210add02b601d82f3031607748e1893b04e2)))) (q (q (ReplayFast.packedGroup 6 0x33b46968aeb0c9a0adc06f407b80f608ca067ca9515f2175c57b4025804a0812062c001000a55c400140bf8b0e15fc30240ab81562dea01fc03f119902265bb8b6f2ef62a545bc80891705014e0298a95022e526c1858b6a816f0644638405396f62a545a880dd00a502a628f85de808b34940228cf11a822bbc69883051171029e80783df2746220204dc10f092e095a045c31d17ce2aac1818bc2810f23dc09a4085952a2de45c18b6f2ef62ccc0448b7681030f24284887302de02d203bc06119920caa029cb85152a2ccc5bd8b810282014a010cdfb04061624069400d801a008203ac74300b501c62d4948a80db14a47bb81e31d41018666494ff027d016e132813680af2b045de8c5d18ee33646384053952a2e0c5bc8b81030e10a2025c58b05d10126b6b9688808b34945f986331a810076404966b118d00462bb815c8017000400283788013033c05b400780ee0a62000c00701d2000400288d30012024c04794e50226214c07a85870b22002c00894670512597449484370451004600380e90012024c047885329ca03d400088d3061a05642c8800b0b0e03e4b1c94b72b0a026c37280ff0e861cdc09b840f0171002605f8007800e03e40a78327078e000423a800500125714029820d012a007417b84ff0c12039438e875f0c4e0114088860328ce1654ac9839b2dda0a440088056803b000400e83a5000e03e40a78327078e0024029809502160ea421b804b02220014001820d08ea4da4024404b8e3a0a742c395ab00360e52024d513238601b200ec00728aa001c07c81111f460074072814f00a602541068009000e000423a804b09de0124144875e80970004002805300064da400e82a301b6053c00395c5001203e419383c7010211d408a8bcd00b6108c22291c32ea6062c38e804500c2165c12c8031206e40e41f8804a80c30e2c7954053800e03e4193814f003a03ac466401d85ee001a004d67d000f002401d814f000200140038091012a19c400e823d10a60a8c00180e50e3a1124029839b2dda08bc0ec94cb1bfa098c038807480af06842b34053803a001c004803b029e0254048885301ca112421f84230e3a1d7c06d8005000208f4338820d010211d41d2838700a6015c17c8513023a0454030816b0aa60db403ace67059101b641e806a80af053c0038091001200ec0008005047a000c1174053829e001c04880090076025400e88530e3a0004a8981dc803b053c0038091001200ec04a8671041a0004002823d10a6000c072871d0892015c03693e30c1210b4029822f0e0a226403896ed003a082c45095ff00ed007617381f3003901c6385870d0e0a532c0f982410a8606d42828501096101b602b8007001200ec0a780950122214c0028001047a000c73381250591015e0a780090076001c048823d058e071c04a885301ca1d7c0028001000619c41068475045e144c08e806100ae13f401986270b2616b47d181210aa60a0c0994057800a00040a7803b012208f4001822f058e071c04a88530e3a0394224875f041a11d40ee8057035e01b47d186c70d7e11143b3840880db154c1c7406ba056112c8d34067ae062b72030c2e3033d001e004803b029e0004002800728e25914b5b8111022652c4b1d8051047a0aac07a80eb00c24f9c12285f703b623d41008f1d03e25e24b6f40618012001c19c811301d6053cb1d96b72c8a0aac03080072c765adc089814f2c8a0aaca58805102225974004803b047a071c0758001000a019c0ed85c911ea099c64482012dca5e24256973705b9019e0f0805080c314ec6684007801200ec0a780072cba02e4378810b078e169202dcb6f16a22e0454a879b2da500861818be2800f053c004800100420024a4d8001000e053c7988009296e234c23a81050592016c36180608043041c07588cd1e1e008202ed4d919a1016e8929231090a4842003c1c7029e0024000802111a6001a010cd61007611d408380eb0e3a233403981471d7a144c0d987f11bb5001e010814f00024f9c1e081dd0bee10fc16182c7038e02c4004803b000a52dcb1c810500ba016c003840705da1cac1c6400795b204fc0038adb06ca57bc0bc406182fa021202ec1e70c8e1f840ff844680b711d4a6c889f2ca65cdc24e40219f46008408382c3058e0024002805b0f0a051c76981a303ba0174a5d88e3094e5e8c090405d864a0a0c2a582391d71016e01080eb020e23340a7402185860b1c0a780090002234cb1c81051f460a8c00280210066016c02e40218042016e141805b0a95017621180b10072083c1fa805b801a09ea010c1c708ea00140ee8fc9002a108c05c80a50339005601c83cd07ea00349189029273248ca006c301060e2b72004c009029e000423a800d012208ac112823d1cce59dc0c5827503060082006c0091b2a0024028800d06320c940049471029e000423a8005038e0054b2296b729620aac2c5820f27be079c15081db27ce403ca8880210d420f0cbb193990d05008601081fa802b003418c83251f460024a3880e501d6053c002967703b61d7c05c8111296208f42b280750b1600542228661052d0056002805d0b3601b40ef400d822600260a78001000a0024001800d020e03ac58c88cc801b000419f8009801a399c004401187be00c44404009802a0394083814f001a0254048820d0002) (q (ReplayFast.packedGroup 6 0x18141b9401b802e00140018009288e006c3048705005e10e4b0c80490e7a08d2017c01700d1006e733801b0872005c0028003001200bcae294470846001411887bd066603445bb402f80360004b3f946b288e005c0028003001206f421c823123861ef41998b76803702ccb3f9447002e001400180090846027c0528231046a399c1798867000251ac083801b2b8a06f48e1802f2b921e741c8402f8002179c15f401b80020a8c00282c900360096658802524e900a606c806706060bd2010c8530b0e13fc1144017886e10fc00280030012000400b80b1012202542cc885311a6042c2c3818b0afe063c01d95ab04520154a33860305e61c3403882c5003b0004002810b01ea0074a73806d18fe07d45628c970ad6325200bce67000a000c11a94470166027c1188867086e1ef405096dd087e0024211801700520e9401084871a8a1e743608469078900a62f49739036900861d287af090e1c0c6a24017800a000c11a82f30166027c118944700020b2400d8017003e149c14d401f856a0e9200bc08d002d006ea0c84c70035005e2ab80d4802b033473381d280130a8c21180012cfa0b0c163801f01621664469810b296e0024a9c8c6b008210fc1b781550af616d47c2809904be202442c80730a720d1c2c5866b00ed0026000801f0162166408580f711a60b1cb3e81c7000a00bc0048171002a079c056825f1012539c47d8c70802b000400f80b10b32234c08580f72cfa00bc004817101ea52dc16382c3038e108c0028029002a10e400b802103b200cc126889f04be132a010c1dd03621e842b180210e6a016cb7a94d91f5e5cdc02e85d2804300ec2db82a8802f166408580f701ea52dc16382c300425cdc00b804b04761e842b185110772332439a80470b95005608580f511a602c415184230002001403f84452aee0864a0496f505ca32c400a40298002007c058859911a600bc00482c305460014014843904761e841f685630e9e539c01cc04517e500a6161801f000202c42cc802f06321c9c469810b01ee59f40048171058e071c2118005007211141ff957719121984a04836703fa01d4014806f0106015a01cd4b70216234c16382c3007200cc27e825f1bf6162a01cc2c306321c9c07b82c7054607742e5829719621d243a1809b00710026000967d003e02c42cc802f021603d4a5b88d3058e0b0c0e38423000a10fc21b83c12e5207742fb85ed073600243e981e7015a303c1df8311299220240ff81a5083e503405a40098002166408580f5296e002403f889f049a1dec32d82ed04b65bd429c826e80ff042c07a94b711a60084b9b8017015d0026b9480010b32042c07a94b711a60a8c0028009049a091c20d836700f21d3c74e85dd025a0d1c09a809d225501e66e59687021e14441c4400986321c9c0008599021603d4a5b88d3000a0024b158dfb00fe0d9c03a858900f2558403888090696021a004c3190b32042c07a94b711a60a8c2c5825f28925bd400482e50b121fec3a483470cd60134045402f821603dc07a88d301620b1c0e38001000a000c04880950dea3c7c0c5857f0b22077436488090bb201c4a73839b11ee269a00fc001003e10fc0178081a6220e7a017c01f087e00bc06582c72cfa001489480b32622098c04080bd06fe5e8c16f40bd86920b0c11d80bd00ba04645f740cb805e00140018234805f007c21f802f0f420b0c18c8727058e59f400291292622098c43b81dd006613f412f83590b1500beb3e80050166000cac2802f05a6579a017c01f29c2511c059809f000a000c118886708721ef4894820d087e59f40e3855f0e9e21dc017833318d900be053807101b60544225826b08c5007e017801e815f081c026817880fb013414a40798e9214e400e8858805f59f40008069225202cc988826301ca561200fc079058e0b0cb3e81c70846000400280e100d24f9c89480b326220e6c2fb85ed04c6027cac2801f010200bc005945f2f1218ec0a29405040e0e0c1e8807d091e57a41a08c0080fb02bc11384b2805f0d24103802f00f90206ac2825f01961624ab4801680fb1d6c3f5841729b20202017c539113a011caf3802e808f59643a083ba805f00ec15483d10ee2578c026401f81c201a42fb912900f20b0cb3e8005003e079c31d825f0b15007e1618079063203840599585013e4c44894826300d217dc1cd82c72cfa0a8c2118001005e011c20093e12ac255a41a385890d92007a023c3190e4e011c2c593df043611bc026834b0115011eab4807f2b0e162447294df0d920d2c600402f81c24c44894826300d24f9c0ec8079058659f415180050e9200bc16b825e805f1d3c03493e7038e108c02395df00fa42ec1e7848f005d011e3a780710a220bcc988912904c6162c03f804680f359f42118001000a02cca23806922525614072800300f208d2072c39d1b26037e45781dc80f301a4059809f22524f9ca23820d038e0004002800301be08c43de886711ca143403c40e180d2511c45f40df800a000c17980690166561489493e7288e0834161967d038e0a8c00085110e9214e43a78725061e21dcaf3823100e21ef4023c04700d651f40a8848f1079011e038855702be0ac2018c047006102a675e81471b76144ca3e844b015237da06dc2090779035607e826c81a702cc1f980191fb103466978c2f0746) (ReplayFast.packedGroup 6 0x1c3788011001600342d78007000202e46c99584801b001cb5c800b000e00040028013002a10b405f86092c060034048809510a603b41aa80cd019202941be8859033a14e419e4015800a4f8c1518007000259f416385d9006602e4224965904be02840529585019a3d547a995b31962067430883f48027399c00980070742002c0038001017602e400a80952b0a008c0764015800e02e49f39593089256140b380cd03a5004e005800707420014001820d0002071cb3e95a7058e07642fb80bb017259745e693e72b2656142278167278e12ec01180cd0806049c3b886c9281601c403580150026029a00ac16505fd004e440888700c60f9c3df926f24424dac084400b8016004600680011e6a001c484400d800e02ea005c0072d72399c005800d000e02ec04a800106d20014001809101725614050829d179a51bc1518011045e10142a28013002e0e8c91e40118016001c00680bb000202e4ac282a31b3203340e980110027001c5e6946f000a5714b0188a903c900460528005054656cc0ce8024801b002c00383a9074e000405c93e72b2656146c985770afe0e5400a84488017001c0008005038e59f4ad382c7017602e4a378bcd014a5614227800b06d2000c0ee83b50b0200449c38545014e31b2005c5e3074d001e00396390016000479a88b680170014000800702f6002cb1c81110012003400c8003041a004a00cc1110e160044a334013ac7205ec0888ebd007a3bec769814700e2004c3738019091e00c40944019828e112c7024013864e06a2006cebd2c720834769814702fe00040e380b3278e03342d4844b1bd611e4289400b800e58e4005820d1da6051c45b8f0f002610fc00683971d7a36ec28980a90896123c23c8e051bd603341db4013916e05ec088820d028e0004062953926d2094a006c7852bc658e47698001087e0e9404693ed2c6d002e0038673028d00261ce813a800f001cb5b81130002166466b40078002001c6c88001000e0024a9c80808013002c000800700120a8c211843f001a0ae41628013008639cc6c98f35014615e401a956923864f8401b4013801a0b1415c843f0016001c00482a30846042c07b80f5296e5614469800101660064b948c6b008206f401391c300e622b4bb58036801b0034003843f0016000400484230086042ca5b8013003308dc0a180f9016607b402085a080270004021810b01f20b2407b94b7054606f405991c32e5231ac020802d0ce20dbc039857b0b6a5cdc12f810f0025003621f800b0002001c00482a3084605cc0519585016239cc6c985770af20704ab491c327c200b2005c0070002002c0b98043296d002e003800b0019005ea6c8028801b00040069585016239cc11a4013a7ea0bcc151800102da14c4288880907120164bc5847b039a075c29790188017001c005800d8002047405980f501ee025437a857f06dd002e00395850002027c05880a31ce6364c11885790535001e002800b0012001c30495c50056097c00b870b085a4f8c000800d28d65ea400985990165004e0b980a3016255a42c5805d0025003646995851012539c00d40078016005c0048001000a00340588007058a1664469801929c2527c3a7968700372fcc05b8b7a803332c489792750156033c06e83da800f0034058800b002e002400384391e6200641518001000a234c04280392ea60964b43847909223a748964007801a005c0038107007d001e00480170016003405882a30846000400288d3021652dc07b80f9003a006c8e197530382092c45488dd048221442c0810f088a382c3818731000d007600d8cb12ea50036005801700120014988912904c63a1c00682b9058a00d48e1801d29c2527c3a883d5079e2cca00ec2b9006a470c1628001000a5d2c029400d802e002498891291d0e098c0058423000a02148e188a92b8a4c448948e8704c600140068089238603440e0837f079d00365538bfb17e22ef45f18bb308160034327900280375d34bc04019820e200408e400b802e002c002800902020e6c21b843f0546108c00080191e6a041c89480b304c6134400d82b9058a149c1be956927c200dcbaf83331802301c26f8c0a8037002c0048423002e10fc21b839b0032041c0008f352252098c26880b3000a0404151802f00be5d7c04f8001000a006c16485271e5655a49f0804c80370a8c00087050e1a17d42f484410666090c6008be5180e1224723401980020014469810b2b0a52dc07c93112812006416280c30a4e119cb2c825f10124e1c03894e710b201b429c834703aa2d5a00cc10b26225ca4a0480f92b0a0a8c000800505921c2c38685f50bd200640398f4d0e5e06d431d82a906ce01e200cd00f021603e4a5b958511a600140f680d70b16018400e400b8036041c00080171e6a002421b83a5087e0a8c2118005225202cc131809f0c3a007c01782b9058a00dc022801903ce1ff4005949b06ae2da43a883291fb2029a022c3cf09d2577a01bcb2b166a2ce45968b3f2da22d0a017c0b3013e10dc21f84230002087c01680d3079e1d4423b401b8012005c21b843f000200144699585042216042c1837f10124da408580f901ee0e944699511296e561400080b305f208749c38dfb10b214e41a3866b01de00dc59c4017802e00240008005003602c404880950b32214c2c3818b0afe))) (q (ReplayFast.packedGroup 5 0x340898003000e000400280e30bc236640a4803b002100160038003011e024c002803b10a5001600480070006023c049800b000a214c00982c70bb1002600180070012003c465803a801f00240038003011e024c0008807021a1e8c05081488013001c001808f01260004004800f0027001c001800b011e024c000800502a605644298587031e519c0b084c88013001c001808f01260004004800f8076004c42980110291002600593e7000e000c00080930bee0dbc16185ff0bda071c151808f05e6054c0ac810b11a6214c007886301ea3c7c02a85910846535c3648065069623ea001c0bb000a002c0018009017e02cc008c007013e02843909584801300240084013800e041c1864009800a002c001800900a204041ce8fad000e02cc04f80a12b0a1c840ab80d3098500260048011800e02cc894809f01420742004c0070012001c0ab967e80130044ae540038016001c0008005017602cc988809f014259fc00480e701c6004c390858d2cee000cbc4837d10bd000e00196dc801b038c00c400b800e005404b808f0126000400580e30bc220046cc832d0076031a005c909002a02c40038001002e006c003801500020034a9c808f0126214c469810b0316008c01d8e9d0016470c0ac812d1261006e00a80b1000e000400b8001001a0054a9c8007011e024c42988d302c5005e2f08148802b0054003967f01c6039c00680c1009d0056003967f01c6039c08d401382ae073c0a6400d800e0004006801b121100360068007086e005400e8107002e004c432401d8e2a4fb40e283a50b9e1aea00bc007002a038c073800d0002041c00b8d9327da39cc2bf88030ebe0534bc74017802a00341638437002d005621b80070002042cb3f8093100e161c2bf836f045100360038001002a003400dc0e701c602ec00cc5e10039003600a800d2b2e02e200ac0070002005400d85e10031006e66b800d800e0004006801b020e039c07180bb003b05246cc81ce80372424006c001002a041c006801981620522006c007002a038c0738107087e00340008019072e39cc6c993ed0af215ec2bf875f059e04740a681f90296048c08f84710926006c48781b9009a01f41e8813c803756a403d4019802a10dc0068017800e038c07380b32252013c04f80a103a20a24496815701a5004607180e70021005600380012cfe024c047801506de15fc4294015acfe001c0478093086e003400280208027025c400400d83c20af40068007000202eca378bcd01260ea406f836e801b0034083800701c6039c00888eb0235004600380970aba013a006c00702160c34005c007262207740c58572800f) (q (ReplayFast.packedGroup 1 0x36649f68bdd1d79002e0048007000a002c001877f0eee000407196570ead002e00380090006054c45b4009ac72000a002c8b70007001c00080030126) (ReplayFast.packedGroup 0 0x2c003800901c6000c192832300023b4c00280972cae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36314 : (runProg 6 (evenMask 217) (s36314,get4 s36314 0) p36314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h68 h72 h76 h82 h88 h90 h102 h108 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z6735 u68 68),(R u1 Z3 1)⟩,⟨Z1065,Z4522,Z7442,Z1065⟩,⟨Z1978,(R Z5383 u102 102),Z1978,Z1978⟩,⟨Z2694,(R Z6023 u68 68),Z2694,Z2694⟩⟩,⟨⟨Z247,Z3733,(R (R Z6874 u68 68) u108 108),Z247⟩,⟨(R u18 Z1308 18),Z4700,(R (R Z7564 u24 24) u88 88),(R u18 Z1308 18)⟩,⟨Z2142,(R (R Z5553 u90 90) u102 102),Z2142,Z2142⟩,⟨Z2902,Z6252,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z555 79),Z4148,Z7014,(R u79 Z555 79)⟩,⟨Z1511,(R Z5160 u102 102),(R Z7673 u108 108),Z1511⟩,⟨Z2331,(R Z5720 u102 102),Z2331,Z2331⟩,⟨Z3099,Z6426,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z755 79),Z4338,Z7151,(R u79 Z755 79)⟩,⟨Z1798,(R Z5273 u36 36),Z7797,Z1798⟩,⟨(R u113 Z2530 113),Z5818,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z6578,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R Z6791 u68 68),(R u65 Z30 65)⟩,⟨Z1096,(R Z4562 u36 36),(R (R Z7499 u24 24) u88 88),Z1096⟩,⟨Z2029,Z5413,Z2029,Z2029⟩,⟨(R u113 Z2743 113),Z6063,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3774,Z6935,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1393,Z5071,Z7588,Z1393⟩,⟨Z2169,(R Z5575 u90 90),Z2169,Z2169⟩,⟨(R u113 Z2952 113),Z6318,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4202,(R (R Z7082 u24 24) u88 88),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5185,Z7708,(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2361,Z5750,Z2361,Z2361⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6472,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z4386 u90 90) u102 102),(R (R Z7307 u24 24) u88 88),(R u18 (R Z889 u17 17) 18)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5299,(R Z7833 u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2547 49),Z5854,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6615,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R Z6809 u68 68),(R u65 Z68 65)⟩,⟨Z1168,(R Z4606 u102 102),(R (R Z7521 u24 24) u88 88),Z1168⟩,⟨(R u72 Z2075 72),Z5488,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u126 Z2790 126),Z6095,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u1 Z415 1),Z3842,Z6962,(R u1 Z415 1)⟩,⟨(R u76 Z1430 76),(R (R Z5105 u36 36) u90 90),Z7609,(R u76 Z1430 76)⟩,⟨Z2197,(R Z5619 u102 102),Z2197,Z2197⟩,⟨(R u126 Z3002 126),(R (R Z6364 u24 24) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z693,Z4244,Z7099,Z693⟩,⟨Z1659,Z5205,Z7739,Z1659⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5771 u36 36),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u126 Z3215 126),Z6512,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z966,(R Z4430 u36 36),Z7344,Z966⟩,⟨Z1911,(R Z5332 u90 90),Z1911,Z1911⟩,⟨(R u49 Z2610 49),(R Z5958 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,Z6666,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3694,(R Z6838 u68 68),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1286 u90 90),Z4656,(R (R Z7546 u24 24) u88 88),(R Z1286 u90 90)⟩,⟨Z2119,(R Z5535 u90 90),Z2119,Z2119⟩,⟨(R u127 Z2852 127),(R Z6151 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z484,Z3881,Z6992,Z484⟩,⟨Z1483,Z5141,Z7629,Z1483⟩,⟨(R Z2263 u36 36),(R Z5675 u102 102),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3062 127),(R (R Z6391 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4292,Z7126,(R Z721 u80 80)⟩,⟨Z1753,Z5236,(R Z7761 u108 108),Z1753⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5794 u102 102),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u63 Z3233 63),Z6547,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4482,(R (R Z7403 u24 24) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1933,Z5361,Z1933,Z1933⟩,⟨(R Z2673 u36 36),(R Z5992 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3462,Z6696,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3564,(R Z6742 u68 68),(R (R u1 Z18 1) u17 17)⟩,⟨Z1074,Z4530,Z7472,Z1074⟩,⟨Z1998,(R Z5387 u102 102),Z1998,Z1998⟩,⟨Z2698,Z6031,Z2698,Z2698⟩⟩,⟨⟨Z267,Z3756,(R Z6881 u68 68),Z267⟩,⟨Z1356,Z4712,Z7568,Z1356⟩,⟨Z2147,(R (R Z5557 u90 90) u102 102),Z2147,Z2147⟩,⟨(R Z2909 u88 88),Z6264,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4160,Z7026,(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1528,Z5165,Z7687,Z1528⟩,⟨Z2343,Z5725,Z2343,Z2343⟩,⟨Z3110,(R Z6432 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z768 15),Z4346,Z7159,(R u15 Z768 15)⟩,⟨Z1808,(R Z5278 u102 102),(R Z7803 u108 108),Z1808⟩,⟨(R u113 Z2534 113),Z5826,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),(R Z6583 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R (R Z6795 u24 24) u68 68) u88 88),Z35⟩,⟨Z1112,(R Z4572 u36 36),(R (R (R Z7507 u24 24) u88 88) u108 108),Z1112⟩,⟨Z2038,Z5447,Z2038,Z2038⟩,⟨Z2753,Z6068,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),Z3799,Z6945,(R u79 Z341 79)⟩,⟨Z1398,(R Z5079 u102 102),Z7596,Z1398⟩,⟨Z2179,(R Z5581 u90 90),Z2179,Z2179⟩,⟨(R u113 Z2958 113),Z6338,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4214 u36 36),(R (R Z7086 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5193,(R Z7723 u108 108),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2375,(R (R Z5756 u36 36) u102 102),Z2375,Z2375⟩,⟨(R u127 Z3162 127),Z6482,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z940 u17 17),(R Z4396 u90 90),(R (R Z7311 u24 24) u88 88),(R Z940 u17 17)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5305,Z7840,(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5860,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3297 127),Z6623,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R (R Z6813 u68 68) u108 108),(R u1 Z92 1)⟩,⟨(R Z1177 u88 88),(R Z4612 u102 102),(R (R Z7527 u24 24) u88 88),(R Z1177 u88 88)⟩,⟨Z2084,(R Z5509 u90 90),Z2084,Z2084⟩,⟨Z2806,(R (R Z6116 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3849,Z6973,(R u65 Z437 65)⟩,⟨(R Z1442 u90 90),(R Z5110 u90 90),Z7614,(R Z1442 u90 90)⟩,⟨Z2229,Z5639,Z2229,Z2229⟩,⟨(R Z3015 u90 90),(R (R Z6371 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z702,Z4254,Z7103,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5213 u102 102),(R Z7743 u108 108),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5776 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u126 Z3219 126),Z6518,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u18 Z972 18),Z4448,(R Z7357 u108 108),(R u18 Z972 18)⟩,⟨(R Z1919 u102 102),(R Z5336 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2624 113),(R Z5970 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,Z6670,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3701,(R (R Z6843 u68 68) u108 108),(R u1 Z200 1)⟩,⟨(R u18 Z1296 18),Z4668,(R (R Z7551 u24 24) u88 88),(R u18 Z1296 18)⟩,⟨Z2128,(R Z5539 u90 90),Z2128,Z2128⟩,⟨Z2880,Z6158,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z498 76),Z4122,(R Z6996 u108 108),(R u76 Z498 76)⟩,⟨Z1494,Z5146,Z7640,Z1494⟩,⟨Z2295,Z5690,Z2295,Z2295⟩,⟨Z3082,(R (R Z6396 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z728 15),Z4300,(R Z7132 u108 108),(R u15 Z728 15)⟩,⟨(R Z1760 u102 102),Z5245,Z7766,(R Z1760 u102 102)⟩,⟨(R u49 Z2509 49),(R Z5799 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3240 63),Z6555,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z1044 u17 17),Z4492,(R (R Z7408 u24 24) u88 88),(R Z1044 u17 17)⟩,⟨Z1937,Z5367,Z1937,Z1937⟩,⟨Z2681,(R Z6000 u68 68),Z2681,Z2681⟩,⟨Z3489,Z6706,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R (R (R Z6765 u24 24) u68 68) u88 88),(R u65 Z22 65)⟩,⟨(R u18 Z1082 18),Z4538,(R (R Z7490 u24 24) u88 88),(R u18 Z1082 18)⟩,⟨Z2007,Z5397,Z2007,Z2007⟩,⟨(R u49 Z2707 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3761,Z6892,(R u72 Z276 72)⟩,⟨Z1369,Z5057,Z7576,Z1369⟩,⟨Z2151,(R Z5566 u90 90),Z2151,Z2151⟩,⟨(R u49 Z2920 49),Z6288,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z4174,Z7035,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨(R u126 Z1536 126),Z5174,Z7693,(R u126 Z1536 126)⟩,⟨Z2348,Z5733,Z2348,Z2348⟩,⟨Z3119,Z6442,Z3119,Z3119⟩⟩,⟨⟨(R u18 Z875 18),Z4356,(R Z7164 u108 108),(R u18 Z875 18)⟩,⟨Z1814,(R Z5282 u102 102),(R Z7808 u108 108),Z1814⟩,⟨(R u113 Z2538 113),Z5835,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z6590,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R (R (R Z6799 u24 24) u68 68) u88 88),(R u1 Z39 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4582 u36 36),(R (R Z7512 u24 24) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5466 u36 36),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2766,Z6076,Z2766,Z2766⟩⟩,⟨⟨(R u72 Z383 72),Z3816,(R (R Z6949 u24 24) u88 88),(R u72 Z383 72)⟩,⟨Z1405,Z5086,(R Z7600 u108 108),Z1405⟩,⟨(R Z2183 u108 108),(R Z5598 u36 36),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2986 u62 62),Z6348,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z671,Z4226,(R (R Z7091 u24 24) u88 88),Z671⟩,⟨Z1629,Z5197,Z7727,Z1629⟩,⟨(R u126 Z2384 126),(R Z5761 u36 36),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3166 127),Z6494,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z950,(R Z4406 u90 90),(R (R Z7316 u24 24) u88 88),Z950⟩,⟨Z1875,(R Z5313 u90 90),(R Z7844 u108 108),Z1875⟩,⟨(R u113 Z2572 113),Z5869,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,(R Z6636 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z6826 u68 68),(R u65 Z127 65)⟩,⟨Z1236,Z4628,(R (R Z7532 u24 24) u88 88),Z1236⟩,⟨Z2105,(R Z5519 u90 90),Z2105,Z2105⟩,⟨(R u127 Z2834 127),Z6131,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,Z6981,(R u65 Z447 65)⟩,⟨Z1464,(R Z5118 u102 102),Z7619,Z1464⟩,⟨(R Z2237 u108 108),(R Z5653 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z6380 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z706,Z4266,Z7109,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5225 u36 36) u90 90),(R Z7749 u108 108),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2466,(R Z5781 u36 36),Z2466,Z2466⟩,⟨(R u126 Z3223 126),Z6526,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z980,Z4458,Z7384,Z980⟩,⟨Z1925,(R Z5342 u36 36),Z1925,Z1925⟩,⟨(R u113 Z2635 113),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z6678 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3718,(R Z6855 u68 68),(R u65 Z225 65)⟩,⟨Z1300,Z4680,(R (R Z7556 u24 24) u88 88),Z1300⟩,⟨Z2134,(R (R Z5544 u36 36) u90 90),Z2134,Z2134⟩,⟨(R Z2884 u24 24),Z6164,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z524 15),Z4132,Z7001,(R u15 Z524 15)⟩,⟨Z1499,(R Z5151 u36 36),Z7646,Z1499⟩,⟨Z2316,(R Z5710 u36 36),Z2316,Z2316⟩,⟨Z3087,Z6406,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z747 79),(R Z4314 u90 90),(R Z7140 u108 108),(R u79 Z747 79)⟩,⟨Z1765,(R Z5259 u102 102),Z7774,Z1765⟩,⟨(R u49 Z2515 49),(R Z5804 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z6562,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z1049 u17 17),Z4502,(R Z7418 u108 108),(R Z1049 u17 17)⟩,⟨Z1941,(R Z5374 u36 36),Z1941,Z1941⟩,⟨Z2685,(R (R Z6010 u68 68) u108 108),Z2685,Z2685⟩,⟨Z3496,(R Z6721 u68 68),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z6778 u68 68),(R u65 Z26 65)⟩,⟨Z1086,Z4546,(R (R Z7495 u24 24) u88 88),Z1086⟩,⟨Z2024,Z5405,Z2024,Z2024⟩,⟨(R u113 Z2732 113),Z6052,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3765,Z6900,(R Z298 u102 102)⟩,⟨Z1387,Z5066,Z7581,Z1387⟩,⟨Z2155,(R Z5570 u90 90),Z2155,Z2155⟩,⟨(R u113 Z2940 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4184,Z7066,(R u15 Z622 15)⟩,⟨(R Z1547 u90 90),Z5179,Z7699,(R Z1547 u90 90)⟩,⟨Z2353,Z5743,Z2353,Z2353⟩,⟨(R Z3123 u108 108),Z6455,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R Z4374 u90 90),Z7170,(R u18 (R Z885 u17 17) 18)⟩,⟨Z1847,Z5292,Z7817,Z1847⟩,⟨(R u49 Z2543 49),Z5845,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z6604,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3645,(R (R (R Z6804 u24 24) u68 68) u88 88),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1141,(R Z4596 u102 102),(R (R (R Z7517 u24 24) u88 88) u108 108),Z1141⟩,⟨(R u72 Z2065 72),(R Z5477 u102 102),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2776,(R Z6084 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z3829,(R (R Z6957 u24 24) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R u76 Z1426 76),Z5100,Z7605,(R u76 Z1426 76)⟩,⟨(R Z2188 u108 108),(R (R Z5608 u36 36) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2991 u62 62),(R (R Z6358 u24 24) u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z688,Z4234,Z7095,Z688⟩,⟨(R (R Z1653 u80 80) u88 88),Z5201,Z7732,(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2396 u102 102),(R Z5766 u36 36),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u126 Z3211 126),Z6500,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z960,(R Z4414 u90 90),Z7320,Z960⟩,⟨Z1893,(R Z5328 u90 90),(R Z7848 u108 108),Z1893⟩,⟨Z2594,Z5947,Z2594,Z2594⟩,⟨Z3324,Z6659,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3689,(R (R Z6834 u68 68) u108 108),(R Z139 u68 68)⟩,⟨Z1274,Z4640,(R (R Z7539 u24 24) u88 88),Z1274⟩,⟨Z2110,(R Z5528 u90 90),Z2110,Z2110⟩,⟨(R u127 Z2846 127),Z6140,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z455,Z3866,Z6986,Z455⟩,⟨Z1478,Z5134,(R Z7624 u108 108),Z1478⟩,⟨Z2243,Z5661,Z2243,Z2243⟩,⟨(R u127 Z3051 127),(R (R Z6386 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z717,Z4282,Z7119,Z717⟩,⟨(R Z1735 u36 36),(R Z5230 u90 90),Z7755,(R Z1735 u36 36)⟩,⟨Z2477,(R Z5789 u102 102),Z2477,Z2477⟩,⟨(R u126 Z3227 126),Z6536,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z1005,Z4472,(R (R Z7399 u24 24) u88 88),Z1005⟩,⟨Z1929,(R Z5353 u36 36),Z1929,Z1929⟩,⟨(R Z2668 u36 36),(R Z5984 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3454,(R Z6686 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3727,(R (R Z6864 u68 68) u108 108),(R u65 Z233 65)⟩,⟨Z1304,Z4688,(R (R (R Z7560 u24 24) u88 88) u108 108),Z1304⟩,⟨Z2138,(R (R Z5548 u36 36) u90 90),Z2138,Z2138⟩,⟨Z2891,(R (R Z6238 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4140,Z7009,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1503,(R Z5155 u36 36),Z7652,Z1503⟩,⟨Z2326,(R Z5715 u36 36),Z2326,Z2326⟩,⟨Z3094,Z6412,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z751 79),Z4328,Z7144,(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),(R Z5269 u36 36),(R Z7787 u108 108),(R Z1788 u36 36)⟩,⟨(R u113 Z2526 113),(R Z5809 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z6568,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z1057,(R Z4514 u36 36),Z7433,Z1057⟩,⟨Z1946,(R Z5378 u36 36),Z1946,Z1946⟩,⟨Z2690,(R Z6015 u68 68),Z2690,Z2690⟩,⟨Z3524,(R Z6730 u68 68),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z6736 u68 68),(R u1 Z4 1)⟩,⟨Z1070,Z4524,Z7452,Z1070⟩,⟨Z1983,(R Z5384 u102 102),Z1983,Z1983⟩,⟨Z2695,(R Z6024 u68 68),Z2695,Z2695⟩⟩,⟨⟨Z256,Z3735,(R (R Z6876 u68 68) u108 108),Z256⟩,⟨Z1311,Z4702,(R (R Z7565 u24 24) u88 88),Z1311⟩,⟨Z2144,(R (R Z5554 u90 90) u102 102),Z2144,Z2144⟩,⟨Z2906,Z6255,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z556 79),(R Z4152 u36 36),Z7015,(R u79 Z556 79)⟩,⟨Z1512,(R Z5161 u102 102),Z7674,Z1512⟩,⟨Z2339,(R Z5721 u102 102),Z2339,Z2339⟩,⟨Z3101,Z6428,Z3101,Z3101⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4340,(R Z7153 u108 108),(R (R u79 Z757 79) u80 80)⟩,⟨Z1799,(R Z5274 u36 36),(R Z7798 u108 108),Z1799⟩,⟨(R u113 Z2531 113),Z5819,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),Z6579,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R Z6792 u68 68),(R u65 Z31 65)⟩,⟨(R Z1100 u24 24),(R Z4564 u36 36),(R (R Z7500 u24 24) u88 88),(R Z1100 u24 24)⟩,⟨Z2030,Z5415,Z2030,Z2030⟩,⟨(R u113 Z2744 113),Z6064,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3793,Z6937,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1394,(R Z5074 u90 90),Z7590,Z1394⟩,⟨Z2170,(R Z5577 u90 90),Z2170,Z2170⟩,⟨(R u113 Z2953 113),(R Z6330 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4206,(R (R Z7083 u24 24) u88 88),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5187,Z7710,(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2363,(R (R Z5753 u36 36) u102 102),Z2363,Z2363⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6474 u108 108),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z917,(R (R Z4388 u90 90) u102 102),(R (R Z7308 u24 24) u88 88),Z917⟩,⟨(R Z1867 u68 68),Z5300,(R Z7835 u108 108),(R Z1867 u68 68)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5855,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6616,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R Z6810 u68 68),(R u65 Z70 65)⟩,⟨Z1171,(R Z4607 u102 102),(R (R Z7523 u24 24) u88 88),Z1171⟩,⟨(R u72 Z2076 72),Z5490,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u126 Z2794 126),Z6096,(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨(R u1 Z426 1),Z3843,Z6965,(R u1 Z426 1)⟩,⟨(R u76 Z1437 76),(R (R Z5106 u90 90) u102 102),Z7611,(R u76 Z1437 76)⟩,⟨Z2198,(R Z5620 u102 102),Z2198,Z2198⟩,⟨(R u126 Z3003 126),(R (R Z6366 u24 24) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨Z694,Z4246,Z7100,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5206,Z7740,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5772 u36 36),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u126 Z3216 126),(R Z6514 u108 108),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z967,(R Z4432 u36 36),Z7350,Z967⟩,⟨Z1912,(R Z5333 u90 90),Z1912,Z1912⟩,⟨(R u113 Z2621 113),(R Z5959 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z6667,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3696,(R Z6840 u68 68),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1287,Z4658,(R (R (R Z7547 u24 24) u88 88) u108 108),Z1287⟩,⟨Z2121,(R Z5536 u90 90),Z2121,Z2121⟩,⟨Z2855,(R Z6152 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z486 76),Z3882,Z6993,(R u76 Z486 76)⟩,⟨Z1490,Z5142,Z7631,Z1490⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5676 u102 102),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3063 127),(R (R Z6392 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z723 u80 80),Z4294,Z7127,(R Z723 u80 80)⟩,⟨Z1754,(R Z5237 u36 36),(R Z7762 u108 108),Z1754⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5796 u102 102),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u63 Z3234 63),Z6548,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z1023,Z4486,(R (R Z7404 u24 24) u88 88),Z1023⟩,⟨Z1934,(R Z5363 u36 36),Z1934,Z1934⟩,⟨Z2678,(R Z5994 u68 68),Z2678,Z2678⟩,⟨Z3465,Z6698,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z6743 u68 68) u108 108),(R u65 Z19 65)⟩,⟨Z1075,Z4532,Z7478,Z1075⟩,⟨Z2001,(R Z5388 u102 102),Z2001,Z2001⟩,⟨Z2699,Z6040,Z2699,Z2699⟩⟩,⟨⟨(R Z270 u8 8),Z3758,(R Z6882 u68 68),(R Z270 u8 8)⟩,⟨Z1363,Z4714,Z7569,Z1363⟩,⟨Z2148,(R Z5562 u90 90),Z2148,Z2148⟩,⟨(R Z2910 u88 88),Z6272,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z4164,(R Z7028 u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨(R u126 Z1530 126),Z5168,Z7688,(R u126 Z1530 126)⟩,⟨Z2344,Z5728,Z2344,Z2344⟩,⟨Z3112,Z6434,Z3112,Z3112⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4348,Z7160,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,(R Z5279 u102 102),Z7804,Z1809⟩,⟨(R u113 Z2535 113),Z5828,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3262 127),(R Z6584 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R (R Z6796 u24 24) u68 68) u88 88),(R u1 Z36 1)⟩,⟨Z1122,(R Z4574 u36 36),(R (R Z7509 u24 24) u88 88),Z1122⟩,⟨Z2044,Z5457,Z2044,Z2044⟩,⟨Z2756,Z6070,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R (R Z6946 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1399,Z5081,Z7597,Z1399⟩,⟨Z2180,(R Z5582 u90 90),Z2180,Z2180⟩,⟨Z2961,Z6342,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z659 79),(R Z4216 u36 36),(R (R Z7087 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1606,(R Z5194 u90 90),(R Z7724 u108 108),Z1606⟩,⟨(R u126 Z2377 126),(R (R Z5757 u36 36) u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3163 127),Z6488,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z941 u17 17),(R Z4398 u90 90),(R (R Z7312 u24 24) u88 88),(R Z941 u17 17)⟩,⟨Z1871,Z5307,Z7841,Z1871⟩,⟨(R u113 Z2568 113),Z5863,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3298 127),Z6624,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,(R Z6814 u68 68),(R u1 Z100 1)⟩,⟨(R Z1179 u88 88),(R Z4616 u102 102),(R (R Z7528 u24 24) u88 88),(R Z1179 u88 88)⟩,⟨Z2095,(R Z5510 u90 90),Z2095,Z2095⟩,⟨(R u63 Z2814 63),Z6120,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,Z6974,(R u65 Z440 65)⟩,⟨Z1447,(R Z5111 u90 90),Z7615,Z1447⟩,⟨Z2230,Z5640,Z2230,Z2230⟩,⟨Z3018,(R (R Z6372 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z703,(R Z4258 u90 90),Z7104,Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5222 u90 90),Z7744,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5777 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u126 Z3220 126),Z6519,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u18 Z973 18),Z4452,Z7360,(R u18 Z973 18)⟩,⟨(R Z1920 u102 102),(R Z5337 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2632 113),(R Z5972 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3403,Z6672,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3703,(R Z6846 u68 68),(R u1 Z201 1)⟩,⟨(R u18 Z1297 18),Z4674,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u18 Z1297 18)⟩,⟨Z2130,(R Z5540 u90 90),Z2130,Z2130⟩,⟨(R Z2881 u24 24),Z6159,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u76 Z500 76),Z4126,Z6997,(R u76 Z500 76)⟩,⟨Z1495,(R (R Z5148 u36 36) u102 102),Z7642,Z1495⟩,⟨Z2300,Z5703,Z2300,Z2300⟩,⟨Z3083,(R (R Z6398 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z731 15),Z4302,Z7133,(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),(R Z5248 u36 36),Z7768,(R Z1761 u102 102)⟩,⟨(R u49 Z2510 49),(R Z5800 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),Z6556,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z1045 u17 17),Z4494,(R (R Z7409 u24 24) u88 88),(R Z1045 u17 17)⟩,⟨Z1938,Z5369,Z1938,Z1938⟩,⟨Z2682,(R Z6006 u68 68),Z2682,Z2682⟩,⟨Z3491,Z6710,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z6767 u68 68),(R u65 Z23 65)⟩,⟨(R u18 Z1083 18),Z4540,(R (R Z7491 u24 24) u88 88),(R u18 Z1083 18)⟩,⟨Z2009,Z5399,Z2009,Z2009⟩,⟨(R u49 Z2719 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3762,Z6895,(R u72 Z284 72)⟩,⟨Z1375,(R Z5059 u90 90),Z7577,Z1375⟩,⟨Z2152,(R Z5567 u90 90),Z2152,Z2152⟩,⟨(R u49 Z2921 49),Z6292,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),Z4176,Z7036,(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨(R u126 Z1541 126),Z5175,Z7695,(R u126 Z1541 126)⟩,⟨Z2349,Z5734,Z2349,Z2349⟩,⟨(R Z3120 u108 108),Z6444,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u18 Z878 18),Z4358,(R Z7165 u108 108),(R u18 Z878 18)⟩,⟨Z1815,(R Z5283 u102 102),(R Z7810 u108 108),Z1815⟩,⟨(R u113 Z2540 113),Z5838,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z6596,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R Z1127 u82 82),(R Z4584 u36 36),(R (R Z7513 u24 24) u88 88),(R Z1127 u82 82)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z5471 u36 36),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2769,Z6079,Z2769,Z2769⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z3823,(R (R Z6951 u24 24) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1407,(R Z5092 u36 36),Z7601,Z1407⟩,⟨(R Z2184 u108 108),(R Z5599 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2988 u62 62),(R (R Z6350 u24 24) u88 88),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z679,Z4228,(R (R Z7092 u24 24) u88 88),Z679⟩,⟨(R Z1630 u24 24),(R Z5198 u36 36),Z7728,(R Z1630 u24 24)⟩,⟨(R u126 Z2386 126),(R Z5762 u36 36),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3208 126),Z6496,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z951,(R Z4408 u90 90),(R (R Z7317 u24 24) u88 88),Z951⟩,⟨Z1879,(R Z5317 u36 36),(R Z7845 u108 108),Z1879⟩,⟨(R u113 Z2573 113),Z5914,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,Z6648,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R Z6828 u68 68),(R u65 Z128 65)⟩,⟨Z1238,Z4630,(R (R (R Z7534 u24 24) u88 88) u108 108),Z1238⟩,⟨Z2107,(R Z5521 u90 90),Z2107,Z2107⟩,⟨(R u127 Z2837 127),Z6132,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,Z6982,(R u65 Z449 65)⟩,⟨Z1465,Z5127,Z7620,Z1465⟩,⟨(R Z2238 u108 108),(R Z5654 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3045 127),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z714,Z4270,Z7112,Z714⟩,⟨Z1712,(R (R Z5226 u90 90) u102 102),Z7752,Z1712⟩,⟨Z2467,(R Z5783 u36 36),Z2467,Z2467⟩,⟨(R u126 Z3224 126),Z6530,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u18 Z984 18),Z4460,Z7387,(R u18 Z984 18)⟩,⟨Z1926,(R Z5343 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2636 113),(R Z5978 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z6679 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3722,(R (R Z6858 u68 68) u108 108),(R u65 Z226 65)⟩,⟨Z1301,Z4682,(R (R (R Z7557 u24 24) u88 88) u108 108),Z1301⟩,⟨Z2135,(R (R Z5545 u36 36) u90 90),Z2135,Z2135⟩,⟨(R Z2885 u24 24),Z6166,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4134 u90 90),Z7006,(R u15 Z531 15)⟩,⟨Z1500,(R Z5152 u36 36),(R Z7647 u108 108),Z1500⟩,⟨Z2317,(R Z5711 u36 36),Z2317,Z2317⟩,⟨Z3091,Z6408,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z748 79),Z4318,Z7141,(R u79 Z748 79)⟩,⟨Z1783,Z5264,Z7775,Z1783⟩,⟨(R u49 Z2518 49),(R Z5805 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z6563,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z1051,Z4504,Z7419,Z1051⟩,⟨Z1942,(R Z5375 u36 36),Z1942,Z1942⟩,⟨Z2686,(R (R Z6011 u68 68) u108 108),Z2686,Z2686⟩,⟨Z3498,(R Z6722 u68 68),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R (R (R Z6779 u24 24) u68 68) u88 88),(R u65 Z27 65)⟩,⟨(R u18 Z1093 18),(R (R Z4554 u36 36) u102 102),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u18 Z1093 18)⟩,⟨Z2025,Z5406,Z2025,Z2025⟩,⟨(R u113 Z2733 113),Z6059,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,Z3767,Z6919,Z300⟩,⟨Z1388,Z5067,(R Z7583 u108 108),Z1388⟩,⟨Z2156,(R Z5572 u90 90),Z2156,Z2156⟩,⟨(R u113 Z2943 113),Z6298,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4190,Z7067,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5180,(R Z7700 u108 108),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2355,Z5744,Z2355,Z2355⟩,⟨Z3124,Z6456,Z3124,Z3124⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z4378 u90 90),Z7171,(R u18 (R Z886 u17 17) 18)⟩,⟨Z1850,Z5294,Z7819,Z1850⟩,⟨(R u49 Z2544 49),Z5847,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),Z6608,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R (R (R Z6805 u24 24) u68 68) u88 88),(R u1 Z44 1)⟩,⟨Z1142,(R Z4598 u102 102),(R (R Z7518 u24 24) u88 88),Z1142⟩,⟨(R u72 Z2066 72),(R Z5479 u102 102),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R Z2778 u62 62),Z6087,(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z3830,(R (R Z6958 u24 24) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨Z1427,(R Z5102 u90 90),Z7606,Z1427⟩,⟨Z2189,(R Z5610 u36 36),Z2189,Z2189⟩,⟨(R u126 Z2992 126),(R (R Z6360 u24 24) u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z690,Z4238,Z7096,Z690⟩,⟨(R Z1655 u80 80),Z5202,Z7733,(R Z1655 u80 80)⟩,⟨Z2401,(R Z5768 u36 36),Z2401,Z2401⟩,⟨(R u126 Z3212 126),Z6503,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z963,(R Z4416 u90 90),Z7322,Z963⟩,⟨Z1894,(R Z5329 u90 90),Z7850,Z1894⟩,⟨(R u49 Z2597 49),(R Z5954 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,Z6660,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3690,(R Z6835 u68 68),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1282 u90 90),Z4644,(R (R (R Z7541 u24 24) u88 88) u108 108),(R Z1282 u90 90)⟩,⟨Z2112,(R Z5530 u90 90),Z2112,Z2112⟩,⟨(R u127 Z2847 127),Z6146,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z459,Z3868,(R Z6987 u108 108),Z459⟩,⟨Z1479,Z5136,(R Z7626 u108 108),Z1479⟩,⟨Z2245,(R Z5668 u36 36),Z2245,Z2245⟩,⟨(R u127 Z3056 127),(R (R Z6387 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4286,Z7122,(R Z718 u80 80)⟩,⟨(R Z1736 u36 36),(R Z5231 u90 90),Z7757,(R Z1736 u36 36)⟩,⟨Z2478,(R Z5790 u102 102),Z2478,Z2478⟩,⟨(R u126 Z3228 126),Z6539,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4474 u36 36),(R (R Z7400 u24 24) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1930,(R Z5354 u102 102),Z1930,Z1930⟩,⟨(R Z2670 u36 36),(R Z5986 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3456,(R Z6688 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3729,(R (R Z6869 u68 68) u108 108),(R u65 Z237 65)⟩,⟨(R u18 Z1305 18),Z4694,(R (R Z7561 u24 24) u88 88),(R u18 Z1305 18)⟩,⟨Z2139,(R (R Z5549 u36 36) u90 90),Z2139,Z2139⟩,⟨Z2896,(R (R Z6239 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4142,Z7010,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1505,(R Z5157 u102 102),Z7659,Z1505⟩,⟨Z2327,(R Z5717 u102 102),Z2327,Z2327⟩,⟨Z3095,Z6414,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z752 79),(R Z4330 u36 36),Z7146,(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),(R Z5270 u36 36),Z7793,(R Z1789 u36 36)⟩,⟨(R u113 Z2527 113),(R Z5811 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z6570,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z1058,(R Z4516 u36 36),Z7434,Z1058⟩,⟨Z1948,(R Z5379 u36 36),Z1948,Z1948⟩,⟨Z2691,(R Z6016 u68 68),Z2691,Z2691⟩,⟨Z3525,(R Z6732 u68 68),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3538,(R Z6737 u68 68),(R u1 Z9 1)⟩,⟨Z1071,Z4526,Z7460,Z1071⟩,⟨Z1989,(R Z5385 u102 102),Z1989,Z1989⟩,⟨Z2696,(R Z6026 u68 68),Z2696,Z2696⟩⟩,⟨⟨Z264,Z3738,(R (R Z6877 u68 68) u108 108),Z264⟩,⟨Z1341,Z4704,(R (R Z7566 u24 24) u88 88),Z1341⟩,⟨Z2145,(R (R Z5555 u90 90) u102 102),Z2145,Z2145⟩,⟨(R Z2907 u88 88),Z6256,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4154 u102 102),Z7020,(R u79 Z557 79)⟩,⟨Z1514,(R Z5162 u102 102),(R Z7679 u108 108),Z1514⟩,⟨Z2340,(R Z5722 u102 102),Z2340,Z2340⟩,⟨Z3106,(R Z6430 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z761 15),Z4342,Z7157,(R u15 Z761 15)⟩,⟨Z1800,(R Z5275 u36 36),Z7799,Z1800⟩,⟨(R u113 Z2532 113),Z5821,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z6580,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R (R (R Z6793 u24 24) u68 68) u88 88),(R u65 Z32 65)⟩,⟨Z1110,(R Z4566 u36 36),(R (R Z7501 u24 24) u88 88),Z1110⟩,⟨Z2032,(R (R Z5421 u36 36) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2745 113),Z6066,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3794,Z6939,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1395,Z5076,Z7591,Z1395⟩,⟨Z2171,(R Z5578 u90 90),Z2171,Z2171⟩,⟨(R u113 Z2955 113),(R Z6331 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4210,(R (R Z7084 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5188,Z7711,(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,(R (R Z5754 u36 36) u102 102),Z2366,Z2366⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6475 u108 108),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z922,(R Z4392 u90 90),(R (R Z7309 u24 24) u88 88),Z922⟩,⟨(R (R Z1868 u68 68) u108 108),Z5301,(R Z7836 u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2549 49),Z5857,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3295 127),Z6619,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R Z6811 u68 68),Z88⟩,⟨Z1174,(R Z4608 u102 102),(R (R Z7524 u24 24) u88 88),Z1174⟩,⟨(R Z2077 u102 102),Z5495,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z2797 126),Z6100,(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨Z429,Z3847,Z6970,Z429⟩,⟨(R u76 Z1439 76),(R Z5108 u90 90),Z7612,(R u76 Z1439 76)⟩,⟨Z2212,(R Z5621 u102 102),Z2212,Z2212⟩,⟨Z3005,(R (R Z6368 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z695,Z4247,Z7101,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5208 u90 90),Z7741,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5774 u36 36),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u126 Z3217 126),(R Z6515 u108 108),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z969,(R Z4434 u102 102),Z7355,Z969⟩,⟨Z1917,(R Z5334 u90 90),Z1917,Z1917⟩,⟨(R u113 Z2622 113),(R Z5960 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z6668,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3697,(R Z6841 u68 68),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u18 Z1290 18),Z4660,(R (R Z7548 u24 24) u88 88),(R u18 Z1290 18)⟩,⟨Z2122,(R Z5537 u90 90),Z2122,Z2122⟩,⟨Z2859,Z6155,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z489 76),Z3885,Z6994,(R u76 Z489 76)⟩,⟨Z1492,Z5143,Z7632,Z1492⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5678 u102 102),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3068,(R (R Z6394 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z726 15),Z4298,Z7128,(R u15 Z726 15)⟩,⟨Z1758,(R Z5238 u102 102),Z7764,Z1758⟩,⟨(R Z2504 u80 80),(R Z5797 u102 102),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u63 Z3237 63),(R Z6551 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z1025,Z4488,(R (R (R Z7406 u24 24) u88 88) u108 108),Z1025⟩,⟨Z1935,(R Z5364 u102 102),Z1935,Z1935⟩,⟨Z2679,(R Z5996 u68 68),Z2679,Z2679⟩,⟨Z3467,Z6700,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z6746 u68 68),(R u65 Z20 65)⟩,⟨Z1076,Z4534,Z7487,Z1076⟩,⟨Z2004,Z5393,Z2004,Z2004⟩,⟨Z2700,Z6042,Z2700,Z2700⟩⟩,⟨⟨Z272,Z3759,(R Z6883 u68 68),Z272⟩,⟨Z1364,Z4716,Z7570,Z1364⟩,⟨Z2149,(R Z5563 u90 90),Z2149,Z2149⟩,⟨(R Z2911 u88 88),(R Z6276 u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4168,(R Z7029 u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1534,Z5170,Z7689,Z1534⟩,⟨Z2345,Z5729,Z2345,Z2345⟩,⟨Z3115,Z6436,Z3115,Z3115⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4350,Z7162,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,(R Z5280 u102 102),Z7806,Z1812⟩,⟨(R u113 Z2536 113),Z5832,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),Z6587,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R (R (R Z6797 u24 24) u68 68) u88 88),(R u1 Z37 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4576 u36 36),(R (R Z7510 u24 24) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2051 u36 36),Z5462,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2757,Z6071,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z344 79),Z3811,(R (R Z6947 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1401,Z5082,Z7598,Z1401⟩,⟨Z2181,(R Z5584 u90 90),Z2181,Z2181⟩,⟨Z2965,Z6344,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z660 79),(R Z4218 u102 102),(R (R Z7089 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),Z5195,(R Z7725 u108 108),(R Z1627 u24 24)⟩,⟨(R u126 Z2380 126),(R (R Z5758 u36 36) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u127 Z3164 127),Z6490,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z948,(R Z4400 u90 90),(R (R Z7313 u24 24) u88 88),Z948⟩,⟨Z1873,Z5308,Z7842,Z1873⟩,⟨(R u113 Z2569 113),Z5864,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),Z6628,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R Z6815 u68 68),(R u1 Z104 1)⟩,⟨(R Z1180 u88 88),Z4624,(R (R Z7529 u24 24) u88 88),(R Z1180 u88 88)⟩,⟨Z2096,(R Z5514 u90 90),Z2096,Z2096⟩,⟨(R u63 Z2815 63),Z6128,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,Z6976,(R u65 Z441 65)⟩,⟨Z1452,(R Z5112 u90 90),Z7617,Z1452⟩,⟨Z2235,Z5648,Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R (R Z6376 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z704,(R Z4260 u90 90),Z7105,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5223 u90 90),Z7746,(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2454,(R Z5779 u36 36),Z2454,Z2454⟩,⟨(R u126 Z3221 126),Z6520,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u18 Z974 18),Z4454,Z7361,(R u18 Z974 18)⟩,⟨(R Z1922 u102 102),(R Z5338 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2633 113),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,(R Z6675 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3704,(R Z6847 u68 68),(R u1 Z213 1)⟩,⟨Z1298,Z4676,(R (R Z7553 u24 24) u88 88),Z1298⟩,⟨Z2131,(R (R (R Z5542 u36 36) u90 90) u102 102),Z2131,Z2131⟩,⟨(R Z2882 u24 24),Z6162,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z510 u90 90),Z4128,Z6999,(R Z510 u90 90)⟩,⟨Z1496,(R Z5149 u36 36),Z7643,Z1496⟩,⟨Z2303,(R (R Z5708 u36 36) u102 102),Z2303,Z2303⟩,⟨Z3085,(R (R Z6399 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z732 15),Z4304,Z7136,(R u15 Z732 15)⟩,⟨Z1762,(R Z5249 u102 102),(R Z7771 u108 108),Z1762⟩,⟨(R u49 Z2511 49),(R Z5802 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z6558,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z1046 u17 17),Z4498,(R (R Z7410 u24 24) u88 88),(R Z1046 u17 17)⟩,⟨Z1939,Z5371,Z1939,Z1939⟩,⟨Z2683,(R Z6007 u68 68),Z2683,Z2683⟩,⟨Z3493,Z6712,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z6768 u68 68),(R u65 Z24 65)⟩,⟨Z1084,Z4542,(R (R Z7492 u24 24) u88 88),Z1084⟩,⟨Z2015,Z5401,Z2015,Z2015⟩,⟨(R u113 Z2727 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3763,(R Z6896 u108 108),(R u72 Z285 72)⟩,⟨Z1376,(R Z5063 u36 36),Z7578,Z1376⟩,⟨Z2153,(R Z5568 u90 90),Z2153,Z2153⟩,⟨(R u49 Z2929 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z618,Z4178,Z7058,Z618⟩,⟨(R u126 Z1542 126),Z5176,Z7696,(R u126 Z1542 126)⟩,⟨Z2350,Z5735,Z2350,Z2350⟩,⟨(R Z3121 u108 108),Z6446,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u18 Z879 18),Z4362,(R Z7166 u108 108),(R u18 Z879 18)⟩,⟨Z1817,Z5288,Z7813,Z1817⟩,⟨Z2541,Z5839,Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z6598,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3642,(R (R (R Z6802 u24 24) u68 68) u88 88),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4590 u102 102),(R (R Z7514 u24 24) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2061,(R Z5474 u102 102),Z2061,Z2061⟩,⟨(R Z2774 u62 62),Z6080,(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3826,(R (R (R Z6954 u24 24) u88 88) u108 108),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1409,(R Z5093 u102 102),Z7602,Z1409⟩,⟨(R Z2185 u108 108),Z5604,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2989,(R (R Z6352 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z685,Z4230,(R (R Z7093 u24 24) u88 88),Z685⟩,⟨(R Z1631 u24 24),(R Z5199 u102 102),Z7730,(R Z1631 u24 24)⟩,⟨(R u126 Z2390 126),(R Z5764 u36 36),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3209 126),Z6498,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z952,(R Z4410 u90 90),(R (R Z7318 u24 24) u88 88),Z952⟩,⟨Z1885,(R Z5318 u102 102),(R Z7846 u108 108),Z1885⟩,⟨(R u113 Z2575 113),Z5915,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R Z6655 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R Z6831 u68 68),(R u65 Z129 65)⟩,⟨Z1239,Z4634,(R (R Z7535 u24 24) u88 88),Z1239⟩,⟨Z2108,(R (R Z5522 u36 36) u90 90),Z2108,Z2108⟩,⟨(R u127 Z2840 127),Z6135,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,Z6983,(R u65 Z450 65)⟩,⟨Z1470,(R Z5128 u36 36),Z7622,Z1470⟩,⟨(R Z2240 u108 108),Z5656,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3049 127),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z715,Z4272,Z7116,Z715⟩,⟨(R Z1733 u36 36),(R Z5227 u90 90),Z7753,(R Z1733 u36 36)⟩,⟨Z2475,(R Z5784 u36 36),Z2475,Z2475⟩,⟨(R u126 Z3225 126),Z6534,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u18 Z985 18),Z4464,(R Z7388 u108 108),(R u18 Z985 18)⟩,⟨Z1927,Z5348,Z1927,Z1927⟩,⟨Z2647,(R Z5980 u68 68),Z2647,Z2647⟩,⟨Z3451,(R Z6683 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3725,(R Z6861 u68 68),(R u65 Z227 65)⟩,⟨(R u18 Z1302 18),Z4684,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u18 Z1302 18)⟩,⟨Z2136,(R (R Z5546 u36 36) u90 90),Z2136,Z2136⟩,⟨Z2886,Z6168,Z2886,Z2886⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4136 u90 90),Z7007,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1501,(R Z5153 u36 36),Z7648,Z1501⟩,⟨Z2318,(R Z5713 u36 36),Z2318,Z2318⟩,⟨Z3092,Z6410,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z749 79),Z4322,Z7142,(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),Z5266,Z7778,(R Z1786 u36 36)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5807 u102 102),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3251 127),Z6564,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z1052,Z4506,Z7425,Z1052⟩,⟨Z1943,(R Z5376 u36 36),Z1943,Z1943⟩,⟨Z2687,(R (R Z6012 u68 68) u108 108),Z2687,Z2687⟩,⟨Z3500,(R Z6723 u68 68),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R Z6782 u68 68),(R u65 Z28 65)⟩,⟨(R u18 Z1094 18),(R (R Z4556 u36 36) u102 102),(R (R Z7497 u24 24) u88 88),(R u18 Z1094 18)⟩,⟨Z2027,Z5408,Z2027,Z2027⟩,⟨(R u113 Z2738 113),Z6060,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,Z6931,(R u15 Z320 15)⟩,⟨Z1390,Z5068,Z7585,Z1390⟩,⟨Z2167,(R Z5573 u90 90),Z2167,Z2167⟩,⟨(R u113 Z2946 113),Z6306,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4194,Z7071,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5183,Z7704,(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2357,Z5747,Z2357,Z2357⟩,⟨(R u63 Z3138 63),Z6464,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z4380 u90 90),Z7172,(R u18 (R Z887 u17 17) 18)⟩,⟨Z1856,Z5296,(R Z7823 u108 108),Z1856⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5848,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6611 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3651,(R Z6807 u68 68),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1153 u24 24),(R Z4600 u102 102),(R (R Z7519 u24 24) u88 88),(R Z1153 u24 24)⟩,⟨Z2073,Z5481,Z2073,Z2073⟩,⟨(R u126 Z2781 126),Z6091,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨Z406,Z3831,Z6959,Z406⟩,⟨(R u76 Z1428 76),(R Z5103 u90 90),(R Z7607 u108 108),(R u76 Z1428 76)⟩,⟨Z2191,(R Z5615 u36 36),Z2191,Z2191⟩,⟨Z2994,(R (R Z6362 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z691,Z4240,Z7097,Z691⟩,⟨(R (R Z1656 u80 80) u88 88),Z5203,Z7735,(R (R Z1656 u80 80) u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5769 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u126 Z3213 126),Z6504,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z964,Z4424,Z7330,Z964⟩,⟨Z1896,(R (R Z5330 u36 36) u90 90),Z7851,Z1896⟩,⟨(R u49 Z2598 49),(R Z5955 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z6662,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3691,(R Z6836 u68 68),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R Z1283 u90 90),Z4652,(R (R Z7542 u24 24) u88 88),(R Z1283 u90 90)⟩,⟨Z2115,(R (R Z5532 u36 36) u90 90),Z2115,Z2115⟩,⟨(R u127 Z2849 127),Z6147,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z478,Z3875,Z6990,Z478⟩,⟨Z1481,(R Z5138 u36 36),Z7627,Z1481⟩,⟨Z2248,(R Z5670 u36 36),Z2248,Z2248⟩,⟨(R u127 Z3057 127),(R (R Z6388 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4288,(R Z7123 u108 108),(R Z719 u80 80)⟩,⟨Z1737,(R Z5232 u90 90),Z7758,Z1737⟩,⟨Z2479,(R Z5791 u102 102),Z2479,Z2479⟩,⟨(R u126 Z3229 126),Z6540,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4476 u36 36),(R (R Z7401 u24 24) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1931,Z5356,Z1931,Z1931⟩,⟨(R Z2671 u36 36),(R Z5988 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3458,Z6691,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3730,(R Z6870 u68 68),(R u65 Z238 65)⟩,⟨(R u18 Z1306 18),Z4696,(R (R Z7562 u24 24) u88 88),(R u18 Z1306 18)⟩,⟨Z2140,(R (R Z5551 u90 90) u102 102),Z2140,Z2140⟩,⟨Z2897,(R (R Z6240 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z550 79),Z4144,(R Z7011 u108 108),(R u79 Z550 79)⟩,⟨Z1506,(R Z5158 u102 102),Z7661,Z1506⟩,⟨Z2329,(R Z5718 u102 102),Z2329,Z2329⟩,⟨Z3096,Z6416,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z753 79),(R Z4334 u102 102),(R Z7147 u108 108),(R u79 Z753 79)⟩,⟨Z1796,(R Z5271 u36 36),Z7794,Z1796⟩,⟨(R u113 Z2528 113),(R Z5812 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),Z6571,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1063,(R Z4518 u102 102),Z7438,Z1063⟩,⟨Z1950,(R Z5380 u36 36),Z1950,Z1950⟩,⟨Z2692,(R Z6018 u68 68),Z2692,Z2692⟩,⟨Z3527,(R Z6733 u68 68),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R Z6738 u68 68),(R u1 Z12 1)⟩,⟨Z1072,Z4528,Z7464,Z1072⟩,⟨Z1990,(R Z5386 u102 102),Z1990,Z1990⟩,⟨Z2697,(R Z6028 u68 68),Z2697,Z2697⟩⟩,⟨⟨Z265,Z3745,(R Z6880 u68 68),Z265⟩,⟨Z1355,Z4710,Z7567,Z1355⟩,⟨Z2146,(R (R Z5556 u90 90) u102 102),Z2146,Z2146⟩,⟨(R Z2908 u88 88),Z6260,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4156 u102 102),Z7025,(R u76 Z594 76)⟩,⟨Z1517,(R Z5163 u102 102),(R Z7680 u108 108),Z1517⟩,⟨Z2342,(R Z5723 u102 102),Z2342,Z2342⟩,⟨Z3108,(R Z6431 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z762 15),Z4344,(R Z7158 u108 108),(R u15 Z762 15)⟩,⟨Z1801,(R Z5277 u102 102),Z7801,Z1801⟩,⟨(R u113 Z2533 113),Z5824,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),(R Z6582 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R (R Z6794 u24 24) u68 68) u88 88),(R u65 Z34 65)⟩,⟨Z1111,(R Z4568 u36 36),(R (R Z7502 u24 24) u88 88),Z1111⟩,⟨Z2033,(R Z5429 u90 90),Z2033,Z2033⟩,⟨Z2750,Z6067,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z340 79),Z3797,Z6940,(R u79 Z340 79)⟩,⟨Z1396,(R Z5078 u36 36),(R Z7592 u108 108),Z1396⟩,⟨Z2172,(R Z5579 u90 90),Z2172,Z2172⟩,⟨(R u113 Z2956 113),(R Z6332 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4212,(R (R Z7085 u24 24) u88 88),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5190,Z7722,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2369 u62 62),(R (R Z5755 u36 36) u102 102),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6476 u108 108),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z939 u17 17),(R Z4394 u90 90),(R (R Z7310 u24 24) u88 88),(R Z939 u17 17)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5303,Z7839,(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5858,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3296 127),Z6622,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R Z6812 u68 68),(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),(R Z4610 u102 102),(R (R (R Z7526 u24 24) u88 88) u108 108),(R Z1176 u88 88)⟩,⟨Z2083,Z5504,Z2083,Z2083⟩,⟨(R Z2802 u102 102),Z6110,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,Z6972,(R u65 Z434 65)⟩,⟨(R u76 Z1440 76),(R Z5109 u90 90),(R Z7613 u108 108),(R u76 Z1440 76)⟩,⟨Z2214,(R Z5623 u102 102),Z2214,Z2214⟩,⟨(R u126 Z3008 126),(R (R Z6370 u24 24) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨Z697,Z4248,(R Z7102 u108 108),Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5212 u36 36),Z7742,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5775 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u126 Z3218 126),(R Z6516 u108 108),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z970,Z4444,Z7356,Z970⟩,⟨(R Z1918 u102 102),(R Z5335 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2623 113),(R Z5968 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,Z6669,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z194,Z3699,(R Z6842 u68 68),Z194⟩,⟨(R u18 Z1293 18),Z4664,(R (R Z7550 u24 24) u88 88),(R u18 Z1293 18)⟩,⟨Z2125,(R Z5538 u90 90),Z2125,Z2125⟩,⟨Z2871,Z6156,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z496 76),Z3886,Z6995,(R u76 Z496 76)⟩,⟨Z1493,Z5144,(R Z7638 u108 108),Z1493⟩,⟨(R (R Z2267 u12 12) u36 36),Z5685,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3071,(R (R Z6395 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z727 15),Z4299,Z7131,(R u15 Z727 15)⟩,⟨(R Z1759 u102 102),Z5241,Z7765,(R Z1759 u102 102)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z5798 u102 102),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u63 Z3238 63),(R Z6552 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z1027,Z4490,(R (R Z7407 u24 24) u88 88),Z1027⟩,⟨Z1936,Z5366,Z1936,Z1936⟩,⟨Z2680,(R Z5998 u68 68),Z2680,Z2680⟩,⟨Z3488,Z6702,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z6747 u68 68),(R u65 Z21 65)⟩,⟨(R u18 Z1081 18),Z4536,Z7488,(R u18 Z1081 18)⟩,⟨Z2006,Z5395,Z2006,Z2006⟩,⟨(R u49 Z2706 49),Z6043,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3760,(R (R Z6887 u24 24) u88 88),(R u72 Z275 72)⟩,⟨Z1366,Z4724,Z7572,Z1366⟩,⟨Z2150,(R Z5564 u90 90),Z2150,Z2150⟩,⟨Z2912,Z6280,Z2912,Z2912⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4172,Z7032,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u126 Z1535 126),Z5173,Z7691,(R u126 Z1535 126)⟩,⟨Z2347,Z5730,Z2347,Z2347⟩,⟨(R Z3118 u108 108),Z6438,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4354,(R Z7163 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,(R Z5281 u102 102),Z7807,Z1813⟩,⟨(R u113 Z2537 113),Z5833,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,Z6588,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3637,(R (R (R Z6798 u24 24) u68 68) u88 88),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4580 u36 36),(R (R Z7511 u24 24) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2052 u8 8) u36 36),(R (R Z5464 u36 36) u102 102),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2765,Z6072,Z2765,Z2765⟩⟩,⟨⟨(R u79 Z346 79),Z3813,(R (R Z6948 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1403,Z5084,Z7599,Z1403⟩,⟨Z2182,(R Z5589 u102 102),Z2182,Z2182⟩,⟨Z2981,Z6346,Z2981,Z2981⟩⟩,⟨⟨Z669,Z4224,(R (R (R Z7090 u24 24) u88 88) u108 108),Z669⟩,⟨(R Z1628 u24 24),Z5196,(R Z7726 u108 108),(R Z1628 u24 24)⟩,⟨Z2381,(R (R Z5759 u36 36) u102 102),Z2381,Z2381⟩,⟨(R u127 Z3165 127),Z6492,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z949,(R Z4404 u90 90),(R (R (R Z7315 u24 24) u88 88) u108 108),Z949⟩,⟨Z1874,Z5310,(R Z7843 u108 108),Z1874⟩,⟨(R u113 Z2570 113),Z5866,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3300 127),Z6632,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z6817 u68 68),(R u65 Z126 65)⟩,⟨Z1235,Z4626,(R (R Z7530 u24 24) u88 88),Z1235⟩,⟨Z2104,(R Z5517 u90 90),Z2104,Z2104⟩,⟨(R u63 Z2826 63),Z6130,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,Z6980,(R u65 Z446 65)⟩,⟨Z1454,(R Z5113 u90 90),(R Z7618 u108 108),Z1454⟩,⟨(R Z2236 u108 108),Z5650,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z6379 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z705,Z4262,Z7106,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5224 u90 90),Z7747,(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2465,(R Z5780 u36 36),Z2465,Z2465⟩,⟨(R u126 Z3222 126),Z6522,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z979,Z4456,(R Z7378 u108 108),Z979⟩,⟨Z1923,Z5341,Z1923,Z1923⟩,⟨(R u113 Z2634 113),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z6676 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3706,(R Z6854 u68 68),(R u65 Z221 65)⟩,⟨(R u18 Z1299 18),Z4678,(R (R Z7555 u24 24) u88 88),(R u18 Z1299 18)⟩,⟨Z2133,(R (R Z5543 u36 36) u90 90),Z2133,Z2133⟩,⟨(R Z2883 u24 24),Z6163,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z512,Z4130,Z7000,Z512⟩,⟨Z1497,(R Z5150 u36 36),Z7644,Z1497⟩,⟨Z2304,(R Z5709 u36 36),Z2304,Z2304⟩,⟨Z3086,(R (R Z6400 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z741 15),Z4306,Z7137,(R u15 Z741 15)⟩,⟨(R Z1763 u102 102),(R Z5258 u36 36),Z7772,(R Z1763 u102 102)⟩,⟨(R u49 Z2514 49),(R Z5803 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z6559,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z1048 u17 17),Z4500,Z7411,(R Z1048 u17 17)⟩,⟨Z1940,(R (R Z5373 u36 36) u102 102),Z1940,Z1940⟩,⟨Z2684,(R Z6008 u68 68),Z2684,Z2684⟩,⟨Z3495,(R Z6713 u68 68),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z6776 u68 68),(R u65 Z25 65)⟩,⟨Z1085,Z4544,(R (R Z7494 u24 24) u88 88),Z1085⟩,⟨Z2016,Z5404,Z2016,Z2016⟩,⟨(R u113 Z2731 113),Z6051,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3764,Z6898,(R u72 Z287 72)⟩,⟨Z1381,(R Z5064 u102 102),Z7580,Z1381⟩,⟨Z2154,(R Z5569 u90 90),Z2154,Z2154⟩,⟨(R u49 Z2932 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z621 15),Z4180,Z7062,(R u15 Z621 15)⟩,⟨(R u126 Z1546 126),Z5178,Z7697,(R u126 Z1546 126)⟩,⟨Z2352,Z5740,Z2352,Z2352⟩,⟨(R Z3122 u108 108),Z6448,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u18 Z881 18),Z4364,Z7168,(R u18 Z881 18)⟩,⟨Z1845,Z5289,Z7816,Z1845⟩,⟨(R u49 Z2542 49),Z5843,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z6600,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R (R Z6803 u24 24) u68 68) u88 88),(R u1 Z42 1)⟩,⟨Z1129,(R Z4592 u102 102),(R (R Z7515 u24 24) u88 88),Z1129⟩,⟨(R u72 Z2063 72),(R Z5476 u102 102),(R u72 Z2063 72),(R u72 Z2063 72)⟩,⟨(R Z2775 u62 62),(R Z6083 u108 108),(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3828,(R (R Z6955 u24 24) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1412,Z5095,Z7604,Z1412⟩,⟨(R Z2186 u108 108),Z5606,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2990 u62 62),(R (R Z6354 u24 24) u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z686,Z4232,(R (R Z7094 u24 24) u88 88),Z686⟩,⟨Z1645,Z5200,Z7731,Z1645⟩,⟨(R u126 Z2393 126),(R Z5765 u36 36),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3210 126),Z6499,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z953,(R Z4412 u90 90),(R (R Z7319 u24 24) u88 88),Z953⟩,⟨Z1892,(R Z5327 u90 90),(R Z7847 u108 108),Z1892⟩,⟨(R Z2593 u82 82),(R Z5935 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3320,(R Z6656 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R Z6833 u68 68),(R u65 Z130 65)⟩,⟨Z1242,Z4636,(R (R Z7537 u24 24) u88 88),Z1242⟩,⟨Z2109,(R Z5525 u90 90),Z2109,Z2109⟩,⟨(R u127 Z2841 127),Z6139,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3864,Z6984,(R u65 Z452 65)⟩,⟨Z1471,(R Z5129 u102 102),(R Z7623 u108 108),Z1471⟩,⟨Z2241,Z5659,Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z716,(R Z4278 u102 102),Z7118,Z716⟩,⟨(R Z1734 u36 36),(R Z5228 u90 90),(R Z7754 u108 108),(R Z1734 u36 36)⟩,⟨Z2476,(R Z5786 u36 36),Z2476,Z2476⟩,⟨(R u126 Z3226 126),Z6535,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u18 Z986 18),Z4470,Z7397,(R u18 Z986 18)⟩,⟨Z1928,Z5350,Z1928,Z1928⟩,⟨Z2665,(R Z5982 u68 68),Z2665,Z2665⟩,⟨Z3452,(R Z6684 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3726,(R Z6862 u68 68),(R u65 Z232 65)⟩,⟨(R u18 Z1303 18),Z4686,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u18 Z1303 18)⟩,⟨Z2137,(R (R Z5547 u36 36) u90 90),Z2137,Z2137⟩,⟨Z2888,Z6236,Z2888,Z2888⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4138,Z7008,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1502,(R Z5154 u36 36),Z7650,Z1502⟩,⟨Z2319,(R Z5714 u36 36),Z2319,Z2319⟩,⟨Z3093,Z6411,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z750 79),Z4326,Z7143,(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),(R (R Z5268 u36 36) u102 102),Z7786,(R Z1787 u36 36)⟩,⟨(R u113 Z2525 113),(R Z5808 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),Z6566,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1053,Z4508,Z7428,Z1053⟩,⟨Z1944,(R Z5377 u36 36),Z1944,Z1944⟩,⟨Z2689,(R Z6014 u68 68),Z2689,Z2689⟩,⟨Z3517,(R Z6729 u68 68),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R Z6783 u68 68),(R u65 Z29 65)⟩,⟨(R u18 Z1095 18),(R Z4560 u36 36),(R (R Z7498 u24 24) u88 88),(R u18 Z1095 18)⟩,⟨Z2028,Z5412,Z2028,Z2028⟩,⟨(R u113 Z2739 113),Z6062,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3773,(R (R Z6932 u24 24) u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1392,Z5069,Z7587,Z1392⟩,⟨Z2168,(R Z5574 u90 90),Z2168,Z2168⟩,⟨(R u113 Z2947 113),Z6314,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4198 u90 90),Z7080,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5184,Z7706,(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2359,Z5748,Z2359,Z2359⟩,⟨(R u63 Z3140 63),Z6468,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4384 u36 36) u90 90),(R (R Z7293 u24 24) u88 88),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1865 u108 108),Z5298,(R Z7826 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2546 49),Z5853,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6612 u108 108),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R Z6808 u68 68),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),(R Z4604 u102 102),(R (R Z7520 u24 24) u88 88),(R Z1154 u24 24)⟩,⟨(R u72 Z2074 72),Z5486,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u126 Z2788 126),Z6094,(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R u1 Z414 1),Z3832,Z6960,(R u1 Z414 1)⟩,⟨Z1429,(R Z5104 u90 90),Z7608,Z1429⟩,⟨Z2193,(R Z5618 u102 102),Z2193,Z2193⟩,⟨(R u126 Z2997 126),(R (R Z6363 u24 24) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z692,Z4242,Z7098,Z692⟩,⟨(R (R Z1657 u80 80) u88 88),Z5204,(R Z7736 u108 108),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5770 u36 36),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u126 Z3214 126),Z6511,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z965,Z4426,Z7340,Z965⟩,⟨Z1897,(R (R Z5331 u90 90) u102 102),Z7852,Z1897⟩,⟨(R u49 Z2608 49),(R Z5956 u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3351,Z6663,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3692,(R Z6837 u68 68),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1285 u90 90),Z4654,(R (R Z7544 u24 24) u88 88),(R Z1285 u90 90)⟩,⟨Z2116,(R (R Z5533 u90 90) u102 102),Z2116,Z2116⟩,⟨(R u127 Z2850 127),Z6148,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z483 u12 12),Z3880,Z6991,(R Z483 u12 12)⟩,⟨Z1482,(R Z5139 u102 102),Z7628,Z1482⟩,⟨Z2254,(R Z5673 u102 102),Z2254,Z2254⟩,⟨(R u127 Z3061 127),(R (R Z6390 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4290,Z7125,(R Z720 u80 80)⟩,⟨Z1752,(R Z5233 u90 90),(R Z7759 u108 108),Z1752⟩,⟨Z2494,(R Z5792 u102 102),Z2494,Z2494⟩,⟨(R u63 Z3232 63),Z6544,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z4478 u102 102),(R (R Z7402 u24 24) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1932,Z5359,Z1932,Z1932⟩,⟨(R Z2672 u36 36),(R Z5990 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3460,Z6695,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3732,(R Z6873 u68 68),(R u65 Z239 65)⟩,⟨Z1307,Z4698,(R (R Z7563 u24 24) u88 88),Z1307⟩,⟨Z2141,(R (R Z5552 u90 90) u102 102),Z2141,Z2141⟩,⟨Z2899,Z6244,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z551 79),Z4146,Z7012,(R u79 Z551 79)⟩,⟨Z1508,(R Z5159 u102 102),Z7665,Z1508⟩,⟨Z2330,(R Z5719 u102 102),Z2330,Z2330⟩,⟨Z3097,Z6420,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z754 79),(R Z4336 u102 102),Z7150,(R u79 Z754 79)⟩,⟨Z1797,(R Z5272 u36 36),Z7795,Z1797⟩,⟨(R u113 Z2529 113),(R Z5814 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),Z6572,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z1064,(R Z4520 u102 102),Z7441,Z1064⟩,⟨Z1977,(R Z5382 u102 102),Z1977,Z1977⟩,⟨Z2693,(R Z6022 u68 68),Z2693,Z2693⟩,⟨Z3528,(R (R (R Z6734 u24 24) u68 68) u88 88),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36314 ok36314)
