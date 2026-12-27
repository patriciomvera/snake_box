import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 6936723459416915230756) (lf 57349)) (node (lf 1826959) (lf 8043744265628499492880) (lf 1826959) (lf 1826959)) (node (lf 1153027620231151800) (lf 9298167921729048674362) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 1004411580903374904) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740061028098481635332) (lf 3277149) (lf 1098968476817227812) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 9150548914451132366872) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906414733) (lf 9150666047623862812768) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541484) (lf 1004418179181199434) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170764) (lf 10940022812) (lf 93464394596394) (lf 87970662170764)) (node (lf 1071961176664227982) (lf 102265856147496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672078421) (lf 122604942458892) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284664) (lf 6936723444023752441864) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720660063086346376) (lf 6420169578360718196752) (lf 1062957271447437380) (lf 720660063086346376)) (node (lf 136902151184567) (lf 1135002771931168814) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 90166933577764) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 7453331359479384997900) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335435) (lf 3350935) (lf 765702101975515172) (lf 1335435)) (node (lf 12953329817) (lf 7600761203478323494936) (lf 12953329817) (lf 12953329817)) (node (lf 11953940565910645915652) (lf 9150593972437638709312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044840) (lf 1004410481660166204) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 2885787659) (lf 3211625) (lf 7453331373773036159014) (lf 2885787659)) (node (lf 828755251310133384) (lf 783712102706954268) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405532717255) (lf 1004400582565707784) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 14966128720) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 13825761358) (lf 846777891995222072) (lf 14161436819)) (node (lf 925713) (lf 7896071247040891846696) (lf 925713) (lf 925713)) (node (lf 135804116066455) (lf 1004403881905946644) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 6124985642184786214924) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 9150341744470226436112) (lf 14698111115) (lf 14698111115)) (node (lf 67623924949019) (lf 131953878499386) (lf 67623924949019) (lf 67623924949019)) (node (lf 106390194929471084095471648) (lf 1004411579695415334) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018049) (lf 8707854071681992327180) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 8707691955289546227748) (lf 9463472261)) (node (lf 125905424130181) (lf 8043564126041450856472) (lf 125905424130181) (lf 125905424130181)) (node (lf 1622212) (lf 8265123242996786741326) (lf 1622212) (lf 1622212)) (node (lf 7584194661) (lf 945863680263340100) (lf 7584194661) (lf 7584194661))) (node (node (lf 86321394720907) (lf 3424633) (lf 1098969576328790054) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 8265006121918684200988) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756624) (lf 1004423672310235144) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1135043461982863588) (lf 14966128728) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83572884127876) (lf 102265520816186) (lf 1062950674377670712) (lf 83572884127876)) (node (lf 1089973376620322978) (lf 9150548923247225389096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12691900407449987498068) (lf 1098959680724262932) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141304224719085) (lf 7748371178268217606156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 9664364560) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 14362001492) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 1098969576328912934) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 9002749779680795328532) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3293521) (lf 882795693897973796) (lf 4764852231)) (node (lf 100616656707719) (lf 8265006119719660945432) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772278987) (lf 1080987063388209236) (lf 15772278987) (lf 15772278987)) (node (lf 16175194343) (lf 122608834707526) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 828755795293700138) (lf 11745222795)) (node (lf 892941) (lf 8265105201110486532124) (lf 892941) (lf 892941)) (node (lf 1089990970954113218) (lf 1004396184787566604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 1099008059235991647) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1080981569252753494) (lf 103359999246396) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 136351119769646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 891817740586237988) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 7231889365801174908940) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 8265006115321614434320) (lf 188431) (lf 188431)) (node (lf 138551150198940) (lf 136355548954736) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 1062972119015325738) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 846758099712180244) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548869) (lf 3277107) (lf 7748380198661611896868) (lf 548869)) (node (lf 4362346525) (lf 8265123208911926280208) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 8855365002464456196160) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 105015709204536) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907719) (lf 3440993) (lf 1098968476817358884) (lf 9731907719)) (node (lf 7046766629) (lf 9150593950447406153752) (lf 7046766629) (lf 7046766629)) (node (lf 129755929673868) (lf 122606552866852) (lf 129755929673868) (lf 129755929673868)) (node (lf 17181843692) (lf 1004423676739420234) (lf 17181843692) (lf 17181843692))) (node (node (lf 3422724115) (lf 11275624488) (lf 93465468403754) (lf 3422724115)) (node (lf 385041) (lf 123156577386536) (lf 385041) (lf 385041)) (node (lf 64327403610133) (lf 122604942589964) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056315) (lf 8707628889501600137224) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 8043483056850111528976) (lf 6980042832) (lf 1269787)) (node (lf 106115288604825) (lf 9298140893534214635566) (lf 106115288604825) (lf 106115288604825)) (node (lf 778331) (lf 1098968476817285156) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 846753702739410956) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 8707628904894762926116) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 92369177608216) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1004423675799896124) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3178861) (lf 8117414160427787976742) (lf 9597722763)) (node (lf 101166412497032) (lf 9297942725255005323292) (lf 101166412497032) (lf 101166412497032)) (node (lf 999912930287337614) (lf 882780300131205128) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 115455096979538) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46730922074131) (lf 15033720928) (lf 882806689014251576) (lf 46730922074131)) (node (lf 7583834129) (lf 9150449844055423057960) (lf 7583834129) (lf 7583834129)) (node (lf 1108007568553853078) (lf 1004411578487455764) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 666609716033650700) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 7084333429808762830864) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399648923) (lf 117660629778496) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 945860936248999974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 6125057704176870785044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 7453331372673524531236) (lf 10000375941)) (node (lf 1026913085091496068) (lf 105563317338136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1622152) (lf 8855446074954330406990) (lf 1622152) (lf 1622152)) (node (lf 16175177963) (lf 990899676537126980) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731940485) (lf 3219847) (lf 91266445148198) (lf 9731940485)) (node (lf 892971) (lf 927827290783072284) (lf 892971) (lf 892971)) (node (lf 63228026200147) (lf 1062924286098661384) (lf 63228026200147) (lf 63228026200147)) (node (lf 138554908754148) (lf 134155384815704) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3691192343) (lf 1008913531800387648) (lf 7305793462074738245692) (lf 3691192343)) (node (lf 31339772796967) (lf 8855446054063609479208) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 1004393987374891044) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664527037) (lf 8707601870102859120652) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 136349106503696) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 16643981396) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 1004410480452206634) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 9002758786880050085908) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 909817291662245924) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 927825091759816728) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772246155) (lf 1135039055815114836) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 990900776048754758) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 9664225296) (lf 9002839863767970807850) (lf 7600842263877932630150)) (node (lf 7315365901) (lf 8855446047466539712540) (lf 7315365901) (lf 7315365901)) (node (lf 8929206034056095482002) (lf 882810539720867852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122665) (lf 6272523563778688778248) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 48932092846101) (lf 1080987068958376032) (lf 1098981670956695612) (lf 48932092846101)) (node (lf 35737953558553) (lf 8855256906177794457646) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 1004413778584485924) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 8707628891700623392780) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 927820693713305616) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 8265006136212335362102) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1004411580500721714) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 9002902902068126203924) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8707610890496253411364) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 9150593946049359642640) (lf 6509830169) (lf 6509830169)) (node (lf 1614019) (lf 1080969471202066496) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 101162049855544) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268778629) (lf 3539297) (lf 8707628905994274553894) (lf 10268778629)) (node (lf 3825541129) (lf 7084306414808068325404) (lf 3825541129) (lf 3825541129)) (node (lf 1695823) (lf 860268901815189512) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 1062960569982378058) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 1116985074618228776) (lf 828760193877082162) (lf 10134659219)) (node (lf 4362461201) (lf 7084369471799921393704) (lf 4362461201) (lf 4362461201)) (node (lf 64327135043605) (lf 1098955282677751820) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 846751502105542664) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 6862945479326081286160) (lf 129749620686928) (lf 6107144219)) (node (lf 864792845495894168) (lf 9298239972726016966702) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827035) (lf 860285396503117862) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 8707745985290935238668) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 801730900605157412) (lf 2483101701)) (node (lf 352291) (lf 756688305919426584) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 1080977167783460942) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846266603) (lf 1062972120223285308) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3457393) (lf 882796792335859750) (lf 11476787339)) (node (lf 102816082649227) (lf 10469670940) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192783) (lf 909832137216704520) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329415253) (lf 115455701016658) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981044251920580612) (lf 16107724912) (lf 909828285704781880) (lf 10182981044251920580612)) (node (lf 11289920813158002606098) (lf 963862685006069800) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106603545) (lf 1004418175557320724) (lf 48934106603545) (lf 48934106603545)) (node (lf 68726792364093) (lf 6125057699778824273932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 8264925050528321617936) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816351084699) (lf 136352327729216) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 990896932522786854) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 7231862348601457147924) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 8117414159328276348964) (lf 13221666949)) (node (lf 30239321546759) (lf 131951596797976) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081278475) (lf 981902372551442516) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517101) (lf 122608700686404) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154255887) (lf 3441021) (lf 8707854085975643488294) (lf 3154255887)) (node (lf 4093992973) (lf 9150512887853136592924) (lf 4093992973) (lf 4093992973)) (node (lf 63228026183699) (lf 1099000913752653832) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 1098999263142862940) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 1008919577168183374) (lf 8117450201319434911804) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 9298239969427482083368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 1004403882979688484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131196) (lf 6936723446222775697420) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6936696433977169445004) (lf 8264961079325340647440) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 131955757547606) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 105014769614890) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 765693307493105684) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 1062939679261327396) (lf 11208351879)) (node (lf 1384489) (lf 963853888913047576) (lf 1384489) (lf 1384489)) (node (lf 14832722117) (lf 9298140915524447191126) (lf 14832722117) (lf 14832722117)) (node (lf 8855513644349823500462) (lf 122608834904134) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957261) (lf 927831143100301328) (lf 846770193803214890) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 7084333443002902364200) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369429) (lf 1004411577950584844) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621024313) (lf 6051198663690790535176) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 84628054252200188107210760) (lf 83572547584016) (lf 1098981670956761148) (lf 84628054252200188107210760)) (node (lf 66524279136281) (lf 8043645202929371578414) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441811996) (lf 1004418176631062564) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056383) (lf 828739302619283468) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 8855364976076177129488) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 8265105215404137693238) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 105015306682418) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 8707809040083765051412) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 6936741473815424745508) (lf 1335429)) (node (lf 10805813393) (lf 6198808653873847435288) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 1098979471933562936) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11342585993) (lf 3260771) (lf 828753597881057318) (lf 11342585993)) (node (lf 101716168335525) (lf 9297915703657241051164) (lf 101716168335525) (lf 101716168335525)) (node (lf 100948774286038799349235726) (lf 860278797419986952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 122609640030288) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 12215148598) (lf 7231970454783723536440) (lf 12013723795)) (node (lf 335889) (lf 8855274917277769089064) (lf 335889) (lf 335889)) (node (lf 103367511432038939215151126) (lf 860278798225293332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 74773770665992) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 7895963147455695224848) (lf 129749620686936) (lf 14698127515)) (node (lf 9150449853405433495704) (lf 119858981978166) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 53332555800657) (lf 860290894061338662) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050849) (lf 1062926485121794060) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 828752496758816804) (lf 4630618117)) (node (lf 1400995) (lf 9150341748868272947224) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 8265105228598277226574) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 1004411581708681284) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3277173) (lf 909818391173873702) (lf 13624500363)) (node (lf 837765199679471754) (lf 9150404801462079504412) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271053890756686) (lf 1004418174752014344) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13724918087124272316500) (lf 1099000918718709842) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321931657349) (lf 16913031292) (lf 945857082723811384) (lf 86321931657349)) (node (lf 133603213631667) (lf 1116985074618368040) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769429) (lf 1004423673115541524) (lf 66526963769429) (lf 66526963769429)) (node (lf 139105067245805) (lf 7231862344203410636812) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663780156267462668) (lf 100065222246416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 119860592590926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843811) (lf 122606687420454) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 738671708655091732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 882795692287361060) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 9150404799263056248856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 1008926169741606996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 1098986069003329604) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3383707) (lf 9003074048749571244070) (lf 9731956875)) (node (lf 303117) (lf 1080949679992766492) (lf 303117) (lf 303117)) (node (lf 102158438020456222074355730) (lf 1004392886252634124) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 129757338239080) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 131948912214051) (lf 891816087292264508) (lf 12282159251)) (node (lf 100617327796375) (lf 11677630510) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1004406082002976804) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 8707610877302113878028) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 7600923328666862616592) (lf 270363) (lf 270363)) (node (lf 139101174472861) (lf 138553095848026) (lf 139101174472861) (lf 139101174472861)) (node (lf 8929278100447367282850) (lf 1004423674591936554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 828743701202665492) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 8707809048879858073636) (lf 13356032135)) (node (lf 3825541159) (lf 1116976278525345816) (lf 3825541159) (lf 3825541159)) (node (lf 14832722061) (lf 8855446081551400173658) (lf 14832722061) (lf 14832722061)) (node (lf 7584194641) (lf 1098987168514957382) (lf 7584194641) (lf 7584194641))) (node (node (lf 88520417976457) (lf 1080943082922860560) (lf 9002857878166480322602) (lf 88520417976457)) (node (lf 131403384938639) (lf 8855220874082240544808) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 105012756348940) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 6789140484234552836104) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88520954912905) (lf 8264825971336519286800) (lf 107758045757508) (lf 88520954912905)) (node (lf 66524279021593) (lf 9298023799943902789678) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 990882084351082532) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 8707691942095406694412) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 1008885487811330064) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 7600923351756606799930) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 1099000916571226162) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 9003074038853966594068) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 7231871364596804927524) (lf 90117)) (node (lf 8191210140627507527822) (lf 8265105194513416765456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 927847081992372288) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986815079) (lf 1004413779926663224) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740061028098951421958) (lf 3318163) (lf 990882084955062308) (lf 9740061028098951421958)) (node (lf 57727112241161) (lf 8265123213309972791320) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611341) (lf 9298240000213807661152) (lf 15906611341) (lf 15906611341)) (node (lf 16175186156) (lf 111057050468426) (lf 16175186156) (lf 16175186156))) (node (node (lf 87970662170760) (lf 837759151358033948) (lf 93465468338218) (lf 87970662170760)) (node (lf 8781505959233624260750) (lf 105564391079976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076821) (lf 990868890211549196) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905708437688) (lf 747672311913824264) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 828750302635278484) (lf 85771570872336) (lf 1062957271447568452) (lf 828750302635278484)) (node (lf 101717107875993) (lf 8855401021365870575662) (lf 101717107875993) (lf 101717107875993)) (node (lf 1135030266232520860) (lf 122606553202724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 846753701128798220) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3375425) (lf 765702102512386084) (lf 1597579)) (node (lf 15100813465) (lf 8855139800492854706200) (lf 15100813465) (lf 15100813465)) (node (lf 11953940565910645915652) (lf 9298167925027583557696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860028456) (lf 1004411581171810364) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5033271307) (lf 3228009) (lf 846767994779959334) (lf 5033271307)) (node (lf 101166412513444) (lf 8043564128240474112028) (lf 101166412513444) (lf 101166412513444)) (node (lf 113813078204559) (lf 860288693024784392) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 129755190755408) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 8707709980683172020280) (lf 7748434236364146507923)) (node (lf 4362412049) (lf 8043645199630836695080) (lf 4362412049) (lf 4362412049)) (node (lf 1108007568553951430) (lf 1004406080929234964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 6789068428839538032652) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 9297915697060171284496) (lf 14698373275) (lf 14698373275)) (node (lf 94902964506261946789871642) (lf 136351925076026) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471083827036192) (lf 1004413778718703654) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248952545) (lf 1062926485121990668) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 9002839860469435924516) (lf 10000343173)) (node (lf 92370051022980) (lf 8264925054926368129048) (lf 92370051022980) (lf 92370051022980)) (node (lf 13289160840) (lf 8855419053356566134862) (lf 13289160840) (lf 13289160840)) (node (lf 8389533805) (lf 1004418178778546244) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731940491) (lf 3449251) (lf 945847188192903206) (lf 9731940491)) (node (lf 352293) (lf 8855301932278463594524) (lf 352293) (lf 352293)) (node (lf 1728595) (lf 105012488110088) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 129749620613208) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771907383428) (lf 1080966176089964602) (lf 1098979471933505592) (lf 85771907383428)) (node (lf 1089971177395601554) (lf 8265123222106065813544) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12691900407449987498008) (lf 1099000914557960212) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141304224719069) (lf 738667310608580620) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914654638229) (lf 119856431841296) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311931) (lf 14630469716) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 1099000915765919782) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 7231871355800711905300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3342673) (lf 8707745998485074772004) (lf 2617434119)) (node (lf 100617059360903) (lf 8855301930079440338968) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893197963) (lf 1117015860944044116) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 878294295977984016) (lf 7748461266753439596586) (lf 13892706443)) (node (lf 4093943821) (lf 8265123215508996046876) (lf 4093943821) (lf 4093943821)) (node (lf 981902380672499858) (lf 1004400582834143244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 1099008066416705644) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 1008926174237950042) (lf 990895278289190972) (lf 1253401)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 1004411579561197604) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 765688907835981836) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 8855301925681393827856) (lf 778263) (lf 778263)) (node (lf 138551351550108) (lf 138554572243056) (lf 138551351550108) (lf 138551351550108)) (node (lf 7047258149) (lf 1099000916034355242) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 8707709960891962720276) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 90119) (lf 3309875) (lf 747687704002871332) (lf 90119)) (node (lf 6509830173) (lf 8855419019271705673744) (lf 6509830173) (lf 6509830173)) (node (lf 581699) (lf 9150512907644345892928) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 122607895248952) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520455) (lf 3473761) (lf 9003074047650059616292) (lf 11342520455)) (node (lf 31338833158153) (lf 9150666008041444212760) (lf 31338833158153) (lf 31338833158153)) (node (lf 129757137682572) (lf 14966128703) (lf 129757137682572) (lf 129757137682572)) (node (lf 1990771) (lf 111063493050442) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 864783498371137576) (lf 1062942977796276266) (lf 5570207763)) (node (lf 925743) (lf 131952670539816) (lf 925743) (lf 925743)) (node (lf 64327672045637) (lf 1062954524816015372) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615731) (lf 828737104132898824) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946378259) (lf 8855139796094808195088) (lf 129749620555856) (lf 1946378259)) (node (lf 136902151184553) (lf 8855446057362144362542) (lf 136902151184553) (lf 136902151184553)) (node (lf 778327) (lf 1099000915631702052) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 8707709956493916209164) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3522881) (lf 9002776810074652622884) (lf 1089541)) (node (lf 8265006124671490523280) (lf 6715371531134182948888) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 56630687883271) (lf 963883575726997582) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266891) (lf 105015977771068) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 3195245) (lf 846767996390572070) (lf 10403029131)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 1004410478170505224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 122609640079442) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 16107044899) (lf 8707746009480191049784) (lf 46731190542357)) (node (lf 11216124835161132302352) (lf 9298023796645367906344) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 9076798001593970114710) (lf 909808494965243924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 666609716570521612) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537050976269) (lf 7600842263873569800208) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 119859653066816) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564941984) (lf 1004418176765280294) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 6272631656766815633428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 846766895268331556) (lf 11074117765)) (node (lf 125355399856260) (lf 10201235480) (lf 125355399856260) (lf 125355399856260)) (node (lf 1605768) (lf 9150593980134220103758) (lf 1605768) (lf 1605768)) (node (lf 16980484331) (lf 1004423676336767044) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537279629) (lf 3375485) (lf 1062940778773020710) (lf 10537279629)) (node (lf 4093992997) (lf 7896134290838605381660) (lf 4093992997) (lf 4093992997)) (node (lf 63227623530515) (lf 1062972116733624328) (lf 63227623530515) (lf 63227623530515)) (node (lf 138555110105316) (lf 122610311299164) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5838675991) (lf 1080969474624847936) (lf 7453367414664683094076) (lf 5838675991)) (node (lf 31339772698647) (lf 9150593959243499175976) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 860280998322323492) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664395965) (lf 9002749775282748817420) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 138548129792016) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 16912449620) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 891817740988891178) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 6789167512429386874900) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 8707773020082839044132) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 7896134288639582126104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 8265123247394833252438) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 1004423676470984774) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 13087408144) (lf 7231970447087142141994) (lf 1187857)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 882782499154460684) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077785) (lf 6936606350433440595976) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846089) (lf 1117024657037197347) (lf 8707809062073997606972) (lf 48932092846089)) (node (lf 66524816023607) (lf 7600923345159537033262) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 105014366961700) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 9002776796880513089548) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 7896134284241535614992) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 8855301946572114755638) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 122607492530226) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 81370840432660) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 9002758795676143108132) (lf 1106053)) (node (lf 6509830161) (lf 9298167898639304491024) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 1116998268757901376) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 122607895380024) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342520453) (lf 3162467) (lf 6936804525309719674918) (lf 11342520453)) (node (lf 7046897705) (lf 8264898035527627112476) (lf 7046897705) (lf 7046897705)) (node (lf 44535523139655) (lf 1004384089891045384) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 1062972121162809418) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 11678277678) (lf 8117414167024857743410) (lf 10403094675)) (node (lf 7583834159) (lf 8855256902879259574312) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726248130400632852) (lf 1099000914021089292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255332411) (lf 846751503716155400) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361555) (lf 7084306408210998558736) (lf 134148204068944) (lf 10537361555)) (node (lf 1116998273120780456) (lf 105565330604086) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 1004400584578973734) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 8707754992490189996044) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 6936804524210208047140) (lf 4630585349)) (node (lf 417827) (lf 7895963151853741735960) (lf 417827) (lf 417827)) (node (lf 14430101703) (lf 1117005965339295822) (lf 14430101703) (lf 14430101703)) (node (lf 15906726091) (lf 1099000917242314812) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3482023) (lf 882796793409601574) (lf 13624270987)) (node (lf 129205167055019) (lf 131951865233436) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412305) (lf 1004413776705437704) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867109) (lf 122609640210514) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981046450943836164) (lf 16644333688) (lf 101160975990840) (lf 10182981046450943836164)) (node (lf 11289920815357025861650) (lf 981877083783987240) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769431) (lf 81370236518420) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658288700) (lf 6272631652368769122316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 8855220860888101011472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 138551351017536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 1004423674323501094) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 7305649324896429572116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 846766896878944292) (lf 13221798021)) (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829174300683) (lf 1008923970718318676) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980484325) (lf 1062957277017636932) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301739535) (lf 3506557) (lf 9003001991155533185062) (lf 5301739535)) (node (lf 7315365931) (lf 963856087936303132) (lf 7315365931) (lf 7315365931)) (node (lf 102158438020456222141603906) (lf 1004384090159480844) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 1099000919389798492) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 1080977167783411747) (lf 882808888037507132) (lf 10268893319)) (node (lf 101717107957927) (lf 100067235512366) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 846766894127480868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 747674509326467084) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117288054694580748428) (lf 8855256889685120040976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 123159932829786) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 122606955659306) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 8707628896098669903892) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 945846087607533604) (lf 13355835527)) (node (lf 2751782949) (lf 981868287690965016) (lf 2751782949) (lf 2751782949)) (node (lf 15906463941) (lf 8855446079352376918102) (lf 15906463941) (lf 15906463941)) (node (lf 1974385) (lf 1062958376529264710) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 1008895936393117712) (lf 8117414162626811232298) (lf 5435957257)) (node (lf 96218744414351) (lf 7600842277067709333544) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 909832137485139980) (lf 51132995625029) (lf 51132995625029)) (node (lf 66527500640313) (lf 8707529810309797806088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107194376) (lf 6715299469142098378768) (lf 8707854098070271393852) (lf 84628054252200188107194376)) (node (lf 35737953443865) (lf 8265006131814288850990) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305051) (lf 90166329540644) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 7748461250260765179916) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 9150512881256066826256) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 8265123229802647207990) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 122607492726834) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 990873288056700948) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 7231889378995314442276) (lf 1138823)) (node (lf 12953329821) (lf 6420169582758764707864) (lf 12953329821) (lf 12953329821)) (node (lf 1459221260487139394) (lf 8855401031261475225664) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860044900) (lf 1099000916973879352) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11342651529) (lf 3309923) (lf 8707691956389057855526) (lf 11342651529)) (node (lf 92919941079177) (lf 95667980976156) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 1004393985495842824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 14965997648) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 13087719478) (lf 846777890384609336) (lf 14161207443)) (node (lf 925737) (lf 9150422822457658785832) (lf 925737) (lf 925737)) (node (lf 103367511432038939215052822) (lf 1004393986301149204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 1062924286098538504) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 8043537100045640073232) (lf 134148204068952) (lf 12550627475)) (node (lf 1116998273120665752) (lf 131953610063926) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 70925010280529) (lf 1004406082137194534) (lf 70925010280529) (lf 70925010280529)) (node (lf 17249050817) (lf 76972793987084) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 7748461263454904713252) (lf 2483200005)) (node (lf 1466531) (lf 9297915701458217795608) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 8855401038958056620110) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 909834883244310596) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3309941) (lf 91265371340838) (lf 1155085)) (node (lf 1053944579064422562) (lf 7084387479601361141788) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513262256791076880) (lf 74773166751752) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13724936101522781798484) (lf 120952655151192) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 702645114753925252) (lf 864791194952532022) (lf 9002956965054864048184) (lf 702645114753925252)) (node (lf 133602945163411) (lf 1134999473396285480) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287332377) (lf 81370840555540) (lf 53332287332377) (lf 53332287332377)) (node (lf 139105067245789) (lf 7305649320498383061004) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736230924) (lf 102264245534736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 123159127523406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1062954526560845862) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 8117306064141126238228) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 7748515306650433257508) (lf 2617319431)) (node (lf 100617059377319) (lf 7084387477402337886232) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328513094792527882) (lf 1080983764853276756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960495) (lf 1099000917779185732) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956871) (lf 3408255) (lf 6936777505910978658346) (lf 9731956871)) (node (lf 892965) (lf 1116978477548601372) (lf 892965) (lf 892965)) (node (lf 133605361377491) (lf 860278797688422412) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 134153237332072) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 131952334995540) (lf 8707755018878469062716) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 119858445107246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 882810541331480612) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007711) (lf 9002758782482003574796) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 864770298930003984) (lf 778273) (lf 778273)) (node (lf 105565801365660) (lf 131956428636256) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876069) (lf 105014769811498) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 8707691946493453205524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3440987) (lf 990882084149723172) (lf 1122313)) (node (lf 2751782921) (lf 8043744270026546003992) (lf 2751782921) (lf 2751782921)) (node (lf 15906463885) (lf 9150593986731289870426) (lf 15906463885) (lf 15906463885)) (node (lf 7584161873) (lf 1099000917913403462) (lf 7584161873) (lf 7584161873))) (node (node (lf 720655664502898824) (lf 10939990040) (lf 882798992432857130) (lf 720655664502898824)) (node (lf 855780147877691534) (lf 9150368779262130241576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 122604942393356) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 6936714436824497684488) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094446217) (lf 8855121781696298680336) (lf 107759119499332) (lf 101715094446217)) (node (lf 11511056563710617518104) (lf 8855364992568851546158) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14832853149) (lf 1004423674189283364) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 9002839847275296391180) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 1080943082922999824) (lf 1564823) (lf 1564823)) (node (lf 106115557171361) (lf 864793388674187322) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369543845) (lf 1004406083345154104) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 6272640672762163413028) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 7453232293481722200100) (lf 155653)) (node (lf 1318945) (lf 8855401004873196158992) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151776) (lf 7896134310629814681664) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274567) (lf 122607895183416) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740061028098951421956) (lf 3375457) (lf 8707854084876131860516) (lf 9740061028098951421956)) (node (lf 3825541157) (lf 8855419023669752184856) (lf 3825541157) (lf 3825541157)) (node (lf 129757137682628) (lf 9298276037806919712880) (lf 129757137682628) (lf 129757137682628)) (node (lf 140753663541484) (lf 122609103208522) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662154376) (lf 864780749122306076) (lf 1062942977796210730) (lf 87970662154376)) (node (lf 385065) (lf 113260972589096) (lf 385065) (lf 385065)) (node (lf 64327403610181) (lf 1004423672578670604) (lf 64327403610181) (lf 64327403610181)) (node (lf 140754200477880) (lf 8707610875103090622472) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 828746454143238280) (lf 7084252365015470014480) (lf 1098987168514900038) (lf 828746454143238280)) (node (lf 136901614297257) (lf 8265123225404600696878) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 1062954526426628132) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 846753701665669132) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335443) (lf 3408193) (lf 8117333094534983532580) (lf 1335443)) (node (lf 12953329809) (lf 9150287705672744402968) (lf 12953329809) (lf 12953329809)) (node (lf 1876165) (lf 9150666030031676768320) (lf 1876165) (lf 1876165)) (node (lf 1925227) (lf 1004413780195098684) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3309929) (lf 7748479278952925855782) (lf 2885804043)) (node (lf 92919873962120) (lf 8264925057125391384604) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405532684431) (lf 1004403881100640264) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 129757338239056) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 688163) (lf 7748515317645549535288) (lf 1220629)) (node (lf 7583834153) (lf 8265006128515753967656) (lf 7583834153) (lf 7583834153)) (node (lf 999917328870719638) (lf 882786897200971796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 6936642381429482881036) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752589668572) (lf 105014501179430) (lf 140752589668572) (lf 140752589668572)) (node (lf 17248952513) (lf 1098955282677825548) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 7231970443788607258660) (lf 11074084997)) (node (lf 125355601207458) (lf 8855220865286147522584) (lf 125355601207458) (lf 125355601207458)) (node (lf 13289160840) (lf 9150566958536455831630) (lf 13289160840) (lf 13289160840)) (node (lf 13429788193594314408036) (lf 107758515585092) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3506553) (lf 8707809049979369701414) (lf 10537246859)) (node (lf 499755) (lf 9150449837458353291292) (lf 499755) (lf 499755)) (node (lf 50033618231379) (lf 122604674154504) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105330) (lf 129757338239064) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85772108734596) (lf 981890282822516800) (lf 1062950674377801784) (lf 85772108734596)) (node (lf 1089973376418857106) (lf 8855419032465845207080) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 747687702325149732) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 8117306059743079727116) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 123154966773776) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094124061) (lf 15033172052) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 1004403883382341674) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 747678907909849108) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 8707755005684329529380) (lf 4764917767)) (node (lf 127005875364007) (lf 9150449835259330035736) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772377291) (lf 1135030259721961556) (lf 15772377291) (lf 15772377291)) (node (lf 16175194287) (lf 108858027212870) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 9663963152) (lf 828755795830571050) (lf 11745222791)) (node (lf 7315365925) (lf 8855419025868775440412) (lf 7315365925) (lf 7315365925)) (node (lf 1089988771729391762) (lf 1004403881369075724) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9150697582724241866934) (lf 5460866824533992112136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759285257) (lf 1080983768276009050) (lf 103361072988220) (lf 31337759285257)) (node (lf 1515577) (lf 7084369475098456277038) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 909832139095752740) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 765688908372852748) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 9150449830861283524624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 532543) (lf 138555109113976) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1004403883919212594) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 9002857866071852417044) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 8117315080136474017828) (lf 155655)) (node (lf 2214797329) (lf 9298140877041540218896) (lf 2214797329) (lf 2214797329)) (node (lf 614467) (lf 9298086860234290741312) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1004423675531460664) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454789) (lf 3490145) (lf 6936741474914936373286) (lf 92918464454789)) (node (lf 57728185999397) (lf 6420223628153316507676) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970471896088716) (lf 860264503768612872) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679251) (lf 122609103339594) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 878307491728326696) (lf 1062942977796407338) (lf 3422773267)) (node (lf 4362461225) (lf 136350717116456) (lf 4362461225) (lf 4362461225)) (node (lf 51132995510293) (lf 1062926485121916940) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615723) (lf 828737105206640648) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378251) (lf 6420223621556246741008) (lf 134148203937872) (lf 1946378251)) (node (lf 136902151184537) (lf 9298167915131978907694) (lf 136902151184537) (lf 136902151184537)) (node (lf 778319) (lf 860280998456541222) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 9002857861673805905932) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3547567) (lf 7748434241857140441124) (lf 872488965)) (node (lf 303139) (lf 6862945483724127797272) (lf 303139) (lf 303139)) (node (lf 12027736550504854511682) (lf 981897974504915022) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 122608163815484) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3244397) (lf 8707709970787567370278) (lf 11476770955)) (node (lf 3959808043) (lf 102265050841116) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998018190) (lf 891817738707189768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867123) (lf 990907373118521426) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182728842672787832836) (lf 16107462768) (lf 9002893914660080746552) (lf 10182728842672787832836)) (node (lf 1466419) (lf 8265069178910537269288) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1004413777510744084) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329366077) (lf 666609717644263436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237020685) (lf 783705505637187600) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 123158187999296) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589668512) (lf 105014501244966) (lf 140752589668512) (lf 140752589668512)) (node (lf 3219847) (lf 6789140490831622602772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 7748479277853414228004) (lf 13221601413)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9298167932724164952142) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 107764958167108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537246853) (lf 3391869) (lf 1098969576328855590) (lf 10537246853)) (node (lf 2885984269) (lf 8043708243428550230044) (lf 2885984269) (lf 2885984269)) (node (lf 63228026216531) (lf 1098983321566609416) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 1062970465587028060) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175955) (lf 1135012670153392192) (lf 882808886426894396) (lf 3691175955)) (node (lf 65424633258023) (lf 9298167911833444024360) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 1004396186398179364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 6272640659568023879692) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 7084369458605781860368) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389140541) (lf 119861129461846) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 1004411579963850794) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 765693305882492948) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 90165859713060) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 8043708241229526974488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314768011) (lf 8855419057754612645974) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 108864469794886) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 837759150552727568) (lf 7305757423382114566186) (lf 1140957193)) (node (lf 3154468903) (lf 9298239962830412316700) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 1004410478438940684) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077753) (lf 630578720528236552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054144109948558278664) (lf 6198790635077291409424) (lf 103361073053756) (lf 84628054144109948558278664)) (node (lf 31339772715033) (lf 864786791604420654) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556701) (lf 122606553006116) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 6936804511016068513804) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 8043708236831480463376) (lf 1564833) (lf 1564833)) (node (lf 1581247) (lf 9150449851752004452406) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 1004418177570586674) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 1062930883168305172) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 6567806592340562624548) (lf 1138821)) (node (lf 6510092321) (lf 9150666003643397701648) (lf 6510092321) (lf 6510092321)) (node (lf 1663171) (lf 1135012667535818816) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 1062954527768805432) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 92919001391241) (lf 3195235) (lf 828753596270444582) (lf 92919001391241)) (node (lf 7046766601) (lf 8855193845887406506012) (lf 7046766601) (lf 7046766601)) (node (lf 61028331806795) (lf 860277697908342792) (lf 61028331806795) (lf 61028331806795)) (node (lf 7718199347) (lf 1098989367538212938) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 13087653934) (lf 8707709977384637136946) (lf 12013707411)) (node (lf 7583686673) (lf 9150404808059149271080) (lf 7583686673) (lf 7583686673)) (node (lf 1761367) (lf 860277698713649172) (lf 1761367) (lf 1761367)) (node (lf 8255266875) (lf 8707709954294892953608) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361547) (lf 7600815242275805528080) (lf 1099008059235991632) (lf 10537361547)) (node (lf 1116998273120780440) (lf 12214501430) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827023) (lf 860288695038050342) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 76971720179724) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 7231952429390097743908) (lf 1409392645)) (node (lf 1351843) (lf 8264898033328603856920) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 1135020364117213262) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 891820491177246788) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3178869) (lf 8707745999584586399782) (lf 11476885643)) (node (lf 129204361715851) (lf 136349911810076) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 105012487913480) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867093) (lf 1062972121699680338) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046451145187332) (lf 16644595832) (lf 101162049732664) (lf 10182981046451145187332)) (node (lf 92487031319406406267060242) (lf 1008898681950863400) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53332287348761) (lf 122605479329812) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672121417788) (lf 6789140486433576091660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 9150368766067990708240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 13825114190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 105014501376038) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 738671708118220820) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3490127) (lf 8707709969688055742500) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 7084369463003828371480) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829979607051) (lf 1080981565829988436) (lf 58829979607051) (lf 58829979607051)) (node (lf 1135039063399416036) (lf 1062957271447494724) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154239499) (lf 3539325) (lf 1062940778773151782) (lf 3154239499)) (node (lf 7315218445) (lf 981870486714220572) (lf 7315218445) (lf 7315218445)) (node (lf 102158438002440724053245970) (lf 860277698176778252) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 129755190755432) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 1080977171206242382) (lf 8707746011679214305340) (lf 12282175639)) (node (lf 101717107859607) (lf 105564793733166) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 860290893927120932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513899808129212) (lf 747674509863337996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615939732) (lf 9150404794865009737744) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 131956025983066) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 93464864423978) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 7231952420594004721684) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 8117513238520078680100) (lf 11208417415)) (node (lf 22542605918217) (lf 1008889885857841176) (lf 22542605918217) (lf 22542605918217)) (node (lf 13624713357) (lf 9150593984532266614870) (lf 13624713357) (lf 13624713357)) (node (lf 62129722695761) (lf 1062958370959122502) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907356971112272592904) (lf 1080943082922598416) (lf 846770195413827626) (lf 82209907356971112272592904)) (node (lf 131403384971431) (lf 783718699776720936) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 909804096918732812) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950812216) (lf 6125057697579801018376) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84122774184073) (lf 7084234350616960499728) (lf 1062952873401057340) (lf 84122774184073)) (node (lf 66524816023593) (lf 8855301942174068244526) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 122606553071652) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 828739303156154380) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 963849490866536464) (lf 1564827) (lf 1564827)) (node (lf 1581121) (lf 8855446061760190873654) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1062972119552196658) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 1062930883168370708) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 7305676355290286866468) (lf 1204359)) (node (lf 15100813469) (lf 6715317487938654404632) (lf 15100813469) (lf 15100813469)) (node (lf 1459212463387459588) (lf 8855419045659984740416) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282160193960349040680) (lf 882810542942093372) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 6198790635083801870468) (lf 3342691) (lf 9002839861568947552294) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 6715398554930970476572) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929432590) (lf 860280996443275272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 122610311200848) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 12886237248) (lf 846777890921480248) (lf 12013756563)) (node (lf 532497) (lf 7600923341861002149928) (lf 532497) (lf 532497)) (node (lf 135804116164807) (lf 1004396185324437524) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 1062924286098735112) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 8264898028930557345808) (lf 1099008059235991656) (lf 14698111123)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 882810541465698342) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249018097) (lf 1062926485121859596) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 828752497295687716) (lf 4630683653)) (node (lf 1351717) (lf 95667712540696) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 9150548944137946316878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 1004413780731969604) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 3342709) (lf 91266445082662) (lf 1946296333)) (node (lf 1053937981793255562) (lf 8264979100320919928860) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052884099088) (lf 122604674023432) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104933028083) (lf 122610311200856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702645114753925252) (lf 1080963977066709046) (lf 990893079266000952) (lf 702645114753925252)) (node (lf 133603213598867) (lf 8265105207707556298792) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426865689) (lf 122605479460884) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067245757) (lf 7453223273088327909388) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 105562780467216) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 131955220676686) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1062972118746890278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 738671709728833556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 882795692824231972) (lf 4764803079)) (node (lf 96218610196615) (lf 7600923333064909127704) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519691862294538) (lf 1117012562409111636) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 909835982755938374) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 3506559) (lf 6936804527508742930474) (lf 11745239183)) (node (lf 499725) (lf 1134992876326518812) (lf 499725) (lf 499725)) (node (lf 120410953375891) (lf 1004393985764278284) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 134148204068959) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 1008923975214694486) (lf 909830485801779260) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 123156980039726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 882795693293994020) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 6789167508031340363788) (lf 974943) (lf 974943))) (node (node (lf 221207) (lf 7896071233846752313360) (lf 221207) (lf 221207)) (node (lf 138551351550138) (lf 136354475212896) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315726437) (lf 122606955855914) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 9002839851673342902292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 90166933520420) (lf 9739988966106397196292)) (node (lf 7046766631) (lf 8265105198911463276568) (lf 7046766631) (lf 7046766631)) (node (lf 15906611397) (lf 9298167939321234718810) (lf 15906611397) (lf 15906611397)) (node (lf 111225898279995991999184976) (lf 122609103142986) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 720655664502898824) (lf 1080953530968047640) (lf 8707746001783609655338) (lf 720655664502898824)) (node (lf 1071961176664260774) (lf 9297942731852075089960) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 1004418175020449804) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200477940) (lf 738665112659066888) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 101715631349897) (lf 9150269686876188377104) (lf 1062957271447371844) (lf 101715631349897)) (node (lf 106115288719529) (lf 1008901980485746734) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980386013) (lf 90166933315620) (lf 16980386013) (lf 16980386013)) (node (lf 1827007) (lf 7231970430594467725324) (lf 1827007) (lf 1827007))) (node (node (lf 1826967) (lf 1116971880478834704) (lf 1826967) (lf 1826967)) (node (lf 141300197728441) (lf 8265006138411358617658) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099008066820014244) (lf 882810542673657912) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408175) (lf 6567788577942053109796) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286725) (lf 3195187) (lf 747687703466000420) (lf 286725)) (node (lf 2214830105) (lf 9150548910053085855760) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 8043708263219759530048) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 1004418177973239864) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454791) (lf 3408225) (lf 1062939679261524004) (lf 92918464454791)) (node (lf 2751766537) (lf 8855446045267516456984) (lf 2751766537) (lf 2751766537)) (node (lf 120959836651660) (lf 122605479125012) (lf 120959836651660) (lf 120959836651660)) (node (lf 17181843694) (lf 990902975072010314) (lf 17181843694) (lf 17181843694))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 1098971775352045610) (lf 1204243)) (node (lf 532527) (lf 11274977320) (lf 532527) (lf 532527)) (node (lf 48933972254741) (lf 105012756545548) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200461496) (lf 6936741458422261956616) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828750302635278472) (lf 702640712344371216) (lf 9003074066341757288518) (lf 828750302635278472)) (node (lf 136901614297241) (lf 8855419035764380090414) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 1062972118612672548) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 8117414146134136815628) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3440961) (lf 765702103586127908) (lf 1597587)) (node (lf 15100813457) (lf 6420223625954293252120) (lf 15100813457) (lf 15100813457)) (node (lf 1613957) (lf 9298239982621621616704) (lf 1613957) (lf 1613957)) (node (lf 7315742795) (lf 1004418178241675324) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3342697) (lf 846767995316830246) (lf 5033517067)) (node (lf 101166412513416) (lf 8855220867485170778140) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998051014) (lf 882810539452432392) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 134155384815696) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 688195) (lf 882806687940509752) (lf 15944596496403)) (node (lf 7583637521) (lf 8855301938875533361192) (lf 7583637521) (lf 7583637521)) (node (lf 1108007568553951382) (lf 1004410478975811604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 7231790286609372577804) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 6715398548333900709904) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648939) (lf 12885590080) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709958095008) (lf 122606687223846) (lf 123709958095008) (lf 123709958095008)) (node (lf 17248821441) (lf 9003074034455920082956) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 7305757420083579682852) (lf 13221568645)) (node (lf 1026913085091496068) (lf 100065759117336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13289160840) (lf 9298140911126400680014) (lf 13289160840) (lf 13289160840)) (node (lf 139104396091627) (lf 122608700555332) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720901) (lf 3187075) (lf 9002956955159259398182) (lf 86321394720901)) (node (lf 352269) (lf 9298023790048298139676) (lf 352269) (lf 352269)) (node (lf 63227757764691) (lf 1062954524547579912) (lf 63227757764691) (lf 63227757764691)) (node (lf 136355885498596) (lf 134148203995224) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 9003074058645175894072) (lf 1237015)) (node (lf 1499191) (lf 9150566937645734903848) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 860278799299035172) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 738667311682322444) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682637) (lf 131951059927056) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389107771) (lf 16107044948) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 882810541734133802) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 8707610881700160389140) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 909817290588504100) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 9298023787849274884120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698504331) (lf 1117024657037197396) (lf 14698504331) (lf 14698504331)) (node (lf 16040943823) (lf 122608834773062) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 10939924496) (lf 8707691958588081111082) (lf 13892968591)) (node (lf 7315169293) (lf 9298140883638609985564) (lf 7315169293) (lf 7315169293)) (node (lf 1089990970752647314) (lf 1004406080392364044) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 6051162634893771505672) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 1080987066810892384) (lf 1062952873400860732) (lf 48929945329673)) (node (lf 35737953558569) (lf 8264961095818015064110) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057749) (lf 909817291058266148) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 765688909446594572) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 9298023783451228373008) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 7600923349557583544374) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1004410480989077554) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 8707745989688981749780) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 747687705076613156) (lf 548871)) (node (lf 4362346521) (lf 8855446040869469945872) (lf 4362346521) (lf 4362346521)) (node (lf 680003) (lf 1008911876090396736) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 105015709335608) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907717) (lf 3514795) (lf 765703202024013862) (lf 9731907717)) (node (lf 57727112224777) (lf 92369446043676) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137633420) (lf 1004379691844468744) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679219) (lf 1062960575552520266) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 1080956280485314600) (lf 9003074050948594499626) (lf 5570453523)) (node (lf 7583686697) (lf 138549740404776) (lf 7583686697) (lf 7583686697)) (node (lf 64327672045589) (lf 1062972117002059788) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 7231970428395444469768) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 92368640737296) (lf 1098999263142838352) (lf 3959660571)) (node (lf 136901614182553) (lf 9150666020136072118318) (lf 136901614182553) (lf 136901614182553)) (node (lf 1843423) (lf 1004396186532397094) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 882782498684698636) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 801730899531415588) (lf 1409359877)) (node (lf 319523) (lf 7084306412609045069848) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 1008919572671791182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 1062954528037240892) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3285391) (lf 9002857875967457067046) (lf 13624254603)) (node (lf 7181033515) (lf 105563585773596) (lf 7181033515) (lf 7181033515)) (node (lf 8781650092016033906830) (lf 1004411577682149384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159701) (lf 1004423677276291154) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 83418980732527781374738436) (lf 16107044931) (lf 891813887195267128) (lf 83418980732527781374738436)) (node (lf 11289668611578869858322) (lf 8855364989270316662824) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526426882133) (lf 122605479264276) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329235005) (lf 8707529812508821061644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 7895990169053459496976) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 131954281152576) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 122606687289382) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 6936714443421567451156) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 846766895805202468) (lf 11074183301)) (node (lf 30239724216359) (lf 123155503644696) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 9150666037728258162766) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 107759119622212) (lf 16175177957) (lf 16175177957))) (node (node (lf 702640716170477700) (lf 3416479) (lf 990883184466690086) (lf 702640716170477700)) (node (lf 7315218469) (lf 8265069172313467502620) (lf 7315218469) (lf 7315218469)) (node (lf 50033618214931) (lf 1098953083654496264) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 1062972122370768988) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 113260637093966) (lf 882808886963765308) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 9150666016837537234984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 1004400584444756004) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 6789149493632830849036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730829) (lf 819734302656217104) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 123159664394326) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 909832139498405930) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 765693306419363860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 90166933454884) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 8855364980474223640600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 9150566962934502342742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 108858631249990) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361882121) (lf 864780748316999696) (lf 7453331375972059414570) (lf 44531361882121)) (node (lf 61026049810471) (lf 95668786282536) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610195) (lf 891817738975625228) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 8707493781512778776584) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210772) (lf 6420151563962208682000) (lf 1062952873400926268) (lf 84628054252200188107210772)) (node (lf 66524279136297) (lf 7896071250339426730030) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492374438441861204) (lf 945860936114782244) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056415) (lf 7231952416195958210572) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 8265069165716397735952) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 1080963973643927606) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 1004423675128807474) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 1098959680724140052) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 6789167521225479897124) (lf 1204357)) (node (lf 10805813401) (lf 9298239956233342550032) (lf 10805813401) (lf 10805813401)) (node (lf 1728707) (lf 8043744292016778559552) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 1062972119954849848) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10268844169) (lf 3228003) (lf 828753596807315494) (lf 10268844169)) (node (lf 57728185999369) (lf 9150341751067296202780) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139599) (lf 1004392885984198664) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577896691) (lf 1099000918181838922) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 1062947375842721842) (lf 14161191059)) (node (lf 532521) (lf 8264979106917989695528) (lf 532521) (lf 532521)) (node (lf 48934106587207) (lf 1004392886789505044) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 74772696924168) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 756683907872915472) (lf 1062964968028831826) (lf 12550643867)) (node (lf 1116994424628641944) (lf 117659958689846) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1843297) (lf 1004403883113906214) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 76972793921548) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 7305739405685070168100) (lf 2483134469)) (node (lf 1368227) (lf 8855193843688383250456) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 8043744299713359953998) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 891820484734795844) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3195253) (lf 9002893904764476096550) (lf 13624369291)) (node (lf 129205167022219) (lf 138548935098396) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192721) (lf 122604673957896) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676557187077582389332) (lf 1098993765584724050) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321931657363) (lf 16912769148) (lf 1062950674377605176) (lf 86321931657363)) (node (lf 102816619585683) (lf 1080956277062533160) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 990873288258060308) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792886373586534460) (lf 6936714439023520940044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 9297942718657935556624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 117661569302606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843843) (lf 91266445205542) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 7748371182666264117268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 9002857874867945439268) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 8855256894083166552088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519692063694914) (lf 1117010363385823316) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 1062972120760156228) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3359103) (lf 1098969576328986662) (lf 5301985295)) (node (lf 499749) (lf 1008892084881096732) (lf 499749) (lf 499749)) (node (lf 102158438020455122562727954) (lf 738667311078342668) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 129749620686943) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 123156241842260) (lf 9002893916859104002108) (lf 14429659287)) (node (lf 135802102669479) (lf 113261375242286) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 846766896274964516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 747674510937079820) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615939724) (lf 7084387473004291375120) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 136354072559706) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 122606955724842) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 7748461254658811691028) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3227993) (lf 945846088681275428) (lf 13355901063)) (node (lf 57727112241189) (lf 1080947480969510936) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611403) (lf 9298167937122211463254) (lf 15906611403) (lf 15906611403)) (node (lf 7584194665) (lf 1062972120894373958) (lf 7584194665) (lf 7584194665))) (node (node (lf 79724190736521) (lf 1080953530431176720) (lf 8707709972986590625834) (lf 79724190736521)) (node (lf 131403384971407) (lf 8264925063722461151272) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 1004413776973873164) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445145505848) (lf 6272631650169745866760) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094462601) (lf 7895891089861657165840) (lf 9003074060844199149628) (lf 101715094462601)) (node (lf 66524816023577) (lf 9150449847353957941294) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890977949) (lf 990896932388569124) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 828739304229896204) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 981863889644453904) (lf 1826971) (lf 1826971)) (node (lf 4362575929) (lf 9150666024534118629430) (lf 4362575929) (lf 4362575929)) (node (lf 16443547845) (lf 1098976173398679602) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 1062930883168501780) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 7453250307880231714852) (lf 1204363)) (node (lf 10805780625) (lf 7084252369413516525592) (lf 10805780625) (lf 10805780625)) (node (lf 1459221259480481796) (lf 8855446067257749012544) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196222757368004648) (lf 882808887433527356) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1138699) (lf 3178857) (lf 7231970444888118886438) (lf 1138699)) (node (lf 101716168319113) (lf 7084333436405832597532) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644899552838074382) (lf 1004396184519131144) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 12818645072) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 13087801408) (lf 8117414170323392626744) (lf 14161240211)) (node (lf 925761) (lf 864783493069537320) (lf 925761) (lf 925761)) (node (lf 118211661586583) (lf 1004400583371014164) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 6051198665889813790732) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 8855193839290336739344) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 105565599039546) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537184) (lf 1004410480183771174) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018081) (lf 1098955282677694476) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 828752498369429540) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 7084333434206809341976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13356277897) (lf 9298122896727891165262) (lf 13356277897) (lf 13356277897)) (node (lf 1941613) (lf 122608700489796) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 1062940778772955174) (lf 9887580933094851559428)) (node (lf 1053944578863022218) (lf 7600923335263932383260) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396716473473078771728) (lf 990866691188293640) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028069) (lf 6980100184) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85772108734610) (lf 864793393975787578) (lf 101162049798200) (lf 85772108734610)) (node (lf 837769598262853778) (lf 8855401018067335692328) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769369) (lf 1062972117538930708) (lf 66526963769369) (lf 66526963769369)) (node (lf 139105067180221) (lf 738667310071709708) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 113259361976336) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362575931) (lf 136353267253326) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 1098983323579875366) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 8707601874500905631764) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3260753) (lf 8117450188125295378468) (lf 2617368583)) (node (lf 127005338443943) (lf 864774696976515096) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698537163) (lf 1135026961187029076) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 1004413780866187334) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3539327) (lf 7231952432688632627242) (lf 13892722831)) (node (lf 892989) (lf 8043744272225569259548) (lf 892989) (lf 892989)) (node (lf 133605092909203) (lf 860280996711710732) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 134155384815720) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 8707773033276978577468) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 1004410480049553444) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 6936741460621285212172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 8043645186436697161744) (lf 778267) (lf 778267)) (node (lf 1135012671898730652) (lf 138553498501216) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 1062954526829281322) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 7231970434992514236436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061023700435124228) (lf 3244381) (lf 1062939679261392932) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 8855401009271242670104) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832672909) (lf 9298239996915272777818) (lf 14832672909) (lf 14832672909)) (node (lf 140753663541484) (lf 945866978798223434) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724123619464) (lf 878294296783290396) (lf 9002893906963499352106) (lf 79724123619464)) (node (lf 1071961176664260750) (lf 100066832859176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076869) (lf 76972190007308) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284664) (lf 8707601867903835865096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6789122479188201341064) (lf 6198808649475800924176) (lf 8707809066472044118084) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 1080959575597416494) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101304989) (lf 105014367158308) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 7305757406889440149516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 1134986279256752144) (lf 1564815) (lf 1564815)) (node (lf 869299194305118368) (lf 8855301948771138011194) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 1004410481391730744) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 6789149506826970382372) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p36140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa40a9833b06bd48be0258246a45b164c8e4922b8052064c101522583da07fc07e5223910e1f6e46787da8e331c6c38c85d8a443089490dc0dd0205091e11a824684d708dc13551c7846e471a90ac3ed0f420e04203520d87da101a905c413044a040c03980df087947ae2ca80e723d512ae20983010956481e03c843ca40720a4446c88f111944f60248113005144e632f877ea26308a4203511d8d4e04841a151118a22042409950e58bc608fa785c60900ce10c2450c07f108b1fac3ddc8c90f751fce33286848e0f1c1c89f47b1809207240a147078e0e40f43d885f324151eae11687e9047d1c1e3d585fb08951c0e38387630e051ece116828f047d1ec63d5844a8f5b21bc46c87d48f571eb43d58f75015a439490d85f5058640f23d5d20d22861eac34791110f5a007c3d891410f660b5487247b3a40e0ba488e47ab8f5645043d8c5db241a450c3d685f3224e1ec441b87b30fde17d481e822d244248523d5c7ad0f5644c405c80af21ca0b547ba47b18812107c01c8f7501563c2a3d5c7b1207a17ec8998675108a1eac3f98440908b1eb400a85db0b8e227c91247f3a41a450c31387ad0f6240f42fd91270812027c00f801b0b8a170c2df884510ca117422d8545092210f427385150bf6449c20485c70b86382c89c91fd09f21354087834322211ec690187ada41a450c3f985c70b8a1eb481e88a1224e011c014913d05121ec289ec68d0d1e44e409091108f631eb481e92231fb200ec9069143045a176c11f87ed0f6222e445091270be6450489e92298e56143c35d522781e244ca911c7ad207a1fcc45091270be645042e385c5008e00a47048e0b05ce3dd4172921d223944f689e847f05ce3dd2450c7ad207a00fc204822d241a450c2ed88a100863f64911920091431eb481e803f045a1fcc90691430bb6171c2e280291142488e41b87b30fde4856144823e8f5b1fcc2e385c5008a00a490a8f7524521eb2450c4092402108c7ec84f9022e44e23d6c5fb224e00e42048045241a450c2ed85c70f5a3f6408b913909f2108c91388308f5b17ec8938409241a450c2ed85c7240220c43d688a12446011412152298bea19dc8a05215a452485488e52299c16382402287f30b8e1714014921d1fb217ec89384090bea450490691430bb648044188677244f1eb445092258486488e138829b0c3a181c84b521da432072408980f7019d1fce2e385c5002600743f9921d223a488c2fd9127007200f47ba8fd90392033c3658242a4471fcc90e911d0b8e17047048e0b207a00dc7ba922321ca44bc15f52238fe6486c910c5f50be640f401f9126a43b1fcc90a903d007e449c2f982e5228148562fa82df2281484606781bd0382080a897c06b00d2004c90c883b875a080a3f9d21d21ca20ec0369097242a449c908903d00de44bc302840b00aa004c2ed841f105e1eac3f9822f0b8e170415e82eb04ae09c4121521f906622b645f88aca43b20ec908903d0bea486e1649140a433071407c80cea42f06fc101521180da425c11785db2421485611785db0bf640f4908c277047d20ee037912f00aa007441d9127242217ec81e521180aa01bc89787e90f561fcc0369097045e181413b82572422484e17690e490771fbc3d988370fd21eac41d8605081648348a185db0b8a170c21884210a2a13e42729138a42301bc897860500da425c3f487ab0fe60154117827704ae0bac2e385c10579483e33b861ca41b17e481e85f124170b6c8a052098dc605841af52078b8e170c1d38344a40b2114463882ea4070b3c17390e5015a3dd2785c40924023f6400f80151c12382c20d841f0a1600e4019913d1eea3c2c0e580a9027a05d60bc8175040548062f5803d0a22108a8ffc4fd021604ca8fec6e302c2149a8fdc20b03ca167c3f088d9110947e63f687cf915e1f3a8fbc7d9111e23128fac6630d0947ce0f581e906021dcc1b041458cca0c0209fc145002e04fa8f8c0ad019d1a262c785ac8d071a0c3b28688a3df448c14c90aca1ff437c37690fe8227044c0888202a3db08d414c82428a43148437251dda3ba1fca8f5c66f095547a61f9866f0601479e1f982fea36708ec8d951d18012000c8e847fb8b2a12aa3dbc7b70ff547963fc8841910621028f1c8c7108947863d5883aa3bf001c000860704ad4776463889ea3b7120483851d9907a211a435c7b110d5475e004800123ab181421751d38f5a2282404c7b1101120f63d6883ca3a3189c22d48a9908a231c45447f591921fd217dc3f305f521363d9884ca39f231c3f951cd846a092a8e5c6070c3d47260ad815f0051054e0ae8159005105460a98151005110161f68404a38f01e413651c58b22117c25551c387a6086c20248cb9032236446551c1822a0d0a365c087011a00a2362c6cb0b861b128dfc2db05b20b0c7b451bda0fe0b847a1508ba1160b847a551bb85c20b1c87b51b98a7614e42968a80a36f27f44fc853313e946d633d8679228946ce08a869d068546c611b85cb067209ba8d7c7690ec2065c1db51ad822a00a42ea8344a35719e433d9174a3530c4c19489b4830b0e0c0aa8184a34f469c29c852f18d5469e63d852d18dd46960248142a3471024283841c9de3468c778802d00623c7a778d1a31de200dc77251a3805e00d401d8ee6a343175c2ea808b012600a28cfc21507f1) (ReplayFast.packedGroup 6 0x20843f847c790421f1a3e1c8210f852036410880c90c3220c43048b1916622c2429c8b310a521b6461886c90e3230c43848b9919e233240dc8cf1035226646c88988f6b23643da486f91b221ba428c8d910a1206646c8818901f236440748af915e22e2440c8af110121e64578878902f22bc40b487f917e21fa42ec8bf10b9212645f8848900322fc40047c5917e1f1243ac8c910e9216e464885a9127231c44947a9918e1ea2432c8c710c91d7e46f875e913b236c3af489b91ba1d7a44cc8d70ebd16f644c85bc912f225c2de4895912a16f2449c8930b791f9e44e85bc8fcb226c2de41e58fca07923f1c7e703c91f863f181e48f6b1f840f240118f6a00423d7c7af00211ea63d4801087470f9c1d143a587ce0e922a6c5890a9914662c585188a37162c28d44998b1a126224fc58d093d12762c6849c88b3103422c445d881a117222bc40d08ad135e20784d68b3f161c2cf52b3842a4aca956c29b25594a961f792a48b5b163c2d64b1585362c52203c229080d0dce2c78372a51b08dc94652678b26499a5f6c23917d94a061f79280a52b105c94a52318c2648c2930c23524c1491e1099246a5d30894926523b8d4e48ea900c40924013c2e2058f0a828b0fcc0a251ed809e47b217ec3f305f90c0e1f98302848708d41214245846a0912257c595095d0ae611c82b8857b08e415e42bb84720aea237c41508dd470611d91c08953165425444a78b2a129a256c59509590d761f8835c86c30fc41b0436387e20d8a270c41709c10eee1f783ba876b0fbc1da43b387de0eca136c23704d909a611b826884df08dc13742bf84720afa19fc23b067d0d0e11d834289d3105c27444e3882e138a133c23704cd14ae2c9852a8a53164c29445278b26149a1adc3f106b50d7e1f8835ea3870fbc8e1434184760d021a2c23b06890b0611c82c0887b104c21e44e7882e139a291c5930a4514962c9852488030fb4200440387da100a1ffc3ed07fd155e2c885568aa716442a945518b2215422aac5910aa9169e2c785a68b4b163c2d245ab8b1e16aa95bc413256d4b9e2fa922ea517105c9455277847249da91fc5f9247d492e10d924aa3fb164c8fe511d84764472904c3f124114b96586830506362f84971cb6125c3199434352df82064b76038826aa5b7010404e52d982de4b5e44487d791861f5a17fc26704da183417f52d597620c5c58652d38fe62d82968c2fb01ca037404e52cf82f6112a966c1170226499c91952cb807a1082408c8c310214b2604b92c781ba4b1610f81028493099c13480130b7e092245dc6b9084220dc45d52c382122962960c21b08094afe1e68bb0a57b088420252bb80e24ad413552b98c8e19342ec42f98efe0be410152b780f2184c21e52b581ca0384014442188121082959c5870f26167a858c3190636278a272c41709c93f0e7e190b10a223f127e1c5090a0a3f0a958c3f301ba0512957c15725354ab611a8045251a4aae2df8246a5531e3429c856914aa082c44881b50fbf20b43ef52a7863a0c7c4cf52a58e3e0ed2286c50d20b63ec427b905e8b47161c2d152a38a7214bc59e52a18a7a14e42978a7ca53f198432f85d8a53b2224460c8c3118129562c3820b0ad2167a515ca55253a28bc1b58a2aa53b0ddc1b88b1094ab0de41b7837514a930766088c1b098a307292bc06d0086027292ac5fb24a92966204803d0262495c21044e58d4e13921b6c36d14b14a6e2c986df087214a294cc2230305139609084e4a2731e5c89c92890bb12fb620a863d0bb10ede1f783b6962b0114036809c8b53139c270815b0a510dce11185a886db0db41b9836916290db6594836d17d94a5e0f781fd02fd296652c8a3906ce29928d3d1b9234e131463a5295822e139a949d28925194a462788d74a51f4a3c27984eb20b94a3e83984ff20b54a36036826ca51716442c984e0a5131844306877e866308cc1985287842e05fa942c31516ed4a0e20b811709c94a0638f83b68a1b14347db84f31f75143628684fb20e944e63cb9138a4ff105c272527d8c0a017493dc61f010242de45287c191061f027add0b700723d6a1dcc3ef077149e61f7871f077149de31e80b9057d0c061f98300a4eb0fb410d83fe849708d42fc824aa4e749cc7af82c91f1549ce16f82c51ed146ee16e91baa4e3178430f526f931a264c189899e8f4f19b433485d8883b102420e45ad8f4616b2203c7a7080d2e762f08420948f291c9378b9306ee2e72937c36906e22ec2523ca53148e0dac524526d809e04ea935c76b0ec21c12934c7850e65499e0ab8526a4cb0fbc34c869d0775108e01c8422a4bf08d492f44238bce108a41bc883106d498e2fc86c28fa3220c3e852618096090a92fc04b049549762f887490d85496e3a586c4a4b310240d692012222495e41c87d390421f4a92ac053048d471e30991c6a4a714e42cf52518f4e16aa927c7a704521012926c0dd0201492e1ec92498f3610123c4c78907f1491e2c38791096e1682922c2250809490e20485e7083d1c6638c87950efd490620985950b2610f290dc227243520163d3923c820b231c40240ff820a07ac07f523f846a013c124523d8b1e08a42d6523b824213a21a7c3e9069d48e6019841f00fa48de3dd8830a46b00cc20f5233882601cc073843ca40f104c2ca92071b4d48c61a991c68677)) (q (ReplayFast.packedGroup 6 0x40c12d829d012a3c9652386830906447a5e4ca53139224cc5df8be1248a4e645d84bbfa6a24d9a529d33b177e294c55a832117c224cc3d2924f17ba458c1e88be4977f0c845f0893327024cea529c93306422f845298be50f2e0c745d8924f22c62f72529cab514a64cec1908be1274607ac88d80f112661e949278bdd0ad612cc7c38bbf23ea198c98e4a5386422f849d281eb14a62efc33187fb26761e9423b868494a72ad41908be1223603c449984b317ba088c529813f179204ac79284830d054e961908be1274724cc9bf933aa74310cc256538387de4e0a9cfc433094d45c68b88fe10a22453a9cec17b00864e6e975809ca70f4bdc2cf52e383e6040a0b9c20b0a7604ac0b98a54a2c7446c2598bbf0cc6194433f511b92664b8c8b18219270e2ec418b8b0d060e0c7c5b08be101ba0514081825b053a0a6c04a8a4722360b5c81c5399a49a0c1c5b05387a5c6458c10c8933248a0ffc2028be10eca0c6c1858b0d16c203749c39220a2c74b8c499916324922ec4183831f16c22f849cbc66524231e5c343516397ca2ad4971893324220f448b1856b17ba493c9818bb10f460c7c5f05211956a4b8c49983d1272e120c9089166a72f03fc7c182d905c2412c8b39395808a4e4e2fa91cca72305440a9839697af19445eb52e393924cec4e4939125c62f829c8c32113914e3e1318337005149163d29244a71b0304063922ca48f063c923538b8326065401453898336080a9c3c29d0601491e1e49246a493089492452d786b20d0a0b9d2d702e54e1636d877ea7071c8c1db86a18d421dfa9c0c21b26ff1e94202537d809e092a9bdc04f23994de630f9377a3a61faa9bac88d0b454dce42687e4a5db24cc2ac855d25da075a9b8c6970d8d4dbe2b587870b414af63cd92bc97af24cc2ac855f0eaa1c745eb5369831e491e38883a4974718d415d49339266491c5d1536585b23d8a9a2c7a50d0d22e63d192f0904b22e44124ba393922e8c99dc31d17614c8609c813700512e8e5d192e38f4a4b8a97cc82111354b560659336974724cc5d1857f043a2f8496a89c9019623649a28bb0a5ab0c845f04ba397c224cc5d183d926cd49460cc932097472e8c499924781964cdc96a4ba397ca2f845ee89c9267624cc1de83d31746190c3889251248d4b4e2d192d702e1491e3c892f9248d24ce499936525aa0c7c5d8936925a60894906893307aa0c2c5b080dd02064ba414e80c326db0bec1808669057d4dae03d8102a6d324cc3cd9367863e2ec29b2cbe126c71944341531f8afa1e6498f52d3939224cc1908be10f2e194418492d2a6c317bc9afc03f083608fc9aec7f110714d6e04a821f26924d660fc817ea64f1e64993535787f24bfc0b8493582a60d82499c3e307c24d445f087a525aa4b8c4e487a5044a24d449980990d061a1c081922101fe193c324866101b2036c06485d9057a4d0401453558e4e155a971c30925c54d4e110838924194d4619089c925aa0c2c5b0934f813248829a6c15306b54d2e0a7851aa693025410f80faa68f05541af5345820203741898b60a687005c1a153418e46066c19e83baa67f44741dd533d8346155299dc32917614ce6237848891ab1f7c46a5337813203fa99ac0df02054cce04b839aa5cb051c10152d5a5ca4b52998c33706b54cbe04b92c4a65b01b4135532b857a0eea994c101263b11ec3fd52e5a63a1e949725327844e4c02992c5f504894c8e0f980fca643117c2aa531f845216aa98ecbe106362c3298dc45f23d54c660658100a62f068c3938554a62b04ac0da531381be0402988c3f30b2a47ac3bf84610d2e1762987c0dd23cd4c360228246a617488c0db530981ba4bf2983d2030b414c160c781b6a607089c2d553018afa16aa97fc7d910511f2642887c8a5fb19948f352fb8cde479a44ec8b911394be639a92f79172221a97ad255089548463219210880f0fb420352f384461a22978c21d0d114bbe41b87e4a5db06645eb52eb80d201ac10152cd8442483295dc1e511354a4e33184aca4b3033c929c01b013922ee2f588ba8b7b22bc2de52518ace2f2291cc4330a5148d62b5859ea45347c406780e105f548760228242a43300f445d52118d062f82903c66505f947ee09086a7068947ce05d80fea3ab0fcc9665139846e44e2255c3f309551eae2f587aa85f30fcc17c51ad809248422d4c4170b510cee1f8833aa34f161c8fd512f803644ba8d1c04924390bfe11b82fea33f4a848d35131846e4a4a888c4092471439611b92baa1631e349294b9d8bca48a246fc23b2359237618b90b091b700cc5ce436d94560db246cc58f24a11e261f2878891af164c90348cf881248d2466c03d24b123263d28684918f07b48f948c38f4644c245fc40b23a922ce11690e4911f010490c4883807a4442197c233065d16862c385a0885b102c2164431881610c21a8c3e906a10966117825884ab08bc12a4257845e095a22dc40d08b50bc61f582f0847f08b411f433584660cd2199c233066521561f2919e87f30f941fc441f8812107a416c03d2345106e204841a89ab103c26a442f881610ba269c40f09a5136620784d88937163424d47e3905a1f8a415c82d1055207e416881e902b20b440a47cb905a1f2a0f2c88f03c91f7644787dc9043223c42a47d9911e1f62008c8210021200e41088028fe3) (q (ReplayFast.packedGroup 6 0x497c1ed85f9039e1d3a0fdcaad1b761dec3b483f307da07ec6da86810cee0c365d7831116bd07ee5568cdb1b2a36ec186877b0ed20fc41f681fb1b6a1a0433b8b9b175e271c1b48c99812a29420fdcaad19b6365468c81fb03fe07b464c817f01f605944b84cdb99b636ec1b78d47061a1dec0ff876903da0a7c64c80fb1b6a1a040768677138d36461f783ed07b92ab61f783ed155a0f74556836f1a8e363466d8d1907de07b40fa83ed28263662556c36f1a8e363466d8d191b2236640d581ed03ea07441f68aad155d36466c683ef03da07d41f6874d28292ab61b78d471b1a0fbc0f681f51b320f2c0e883bf155936362fa925e974b0dbc6a3804f174a4e4c6dd4ba59b1a505c6df83ef0ee21da41f6863f1b2236643a8872d17662adc1e08ba49b2336341f783ed07b53636a0b83f107de4d446c8836f1a8e013c3b8876907e60fb48e685c10bea0aec6dd8d8d283607343a783dca83718fc6df877107de1da46cc87510e5a0e7c5d2541786de4df46a34b9f87ee2e7a6ced417047d0dbe18682711b6a178c1b78d9d007e506645994178fde502e41b841ea34b072c8d24da58d361d1c364436f9b6a0dbc186877b07e20fcc1f6940b1b76369464c809b01320e5435286771b5b2ebc5af8311138d3696a058dbb1b6a178c18682710ef61da40f6803111661fac8e994171b5a3694344867f0cea2f6c29c8bc6a82f188c33a8da4a82b074c1ed541383a206ac5578aad07862adaa08c6eb1265503e05682b8a81736d43bd81ff0ed207b42408cdb1b4a040434380f10cf6271a8fcc13123f208faa04c60524e136c637789329b53026c0c3477d8d2a043c26a45a98086045c0a0436f847a0a8c186436781de25c2186c36707e20fcc1f68b9315fe0c345a9436787e20fb41b38d4706de0e446d6940902f634642d4940b0bc636d22d4c77d0eee141c28184f10a1236746d88da91b7e17dc34d86c9087e15e42d4540b87e20fb41b78391281205ec68c940b06ce351c01d816302621f3c3f6823f06ce351c1448db4a81b1d241ee540b87de0fc40838109067e3642a04cc991b6a0d9c6a3803107e20fb41b7839102c60fcc14788b316062bbc3f787c1062202121b7c36f0ed21ddc38254078d364a521b3c1fb03da0fb4a03923f0bf234641238045193250241b38d94a81307ec0f683f107da06041c8540786de1da43bb86fc86cf05fc0b28a2906ce29221b7c3f107da24cc1c98d9506d60dbc5815405808a17e4123540387e20fcc0368266a803203c41153ff847208dc17e46a58f3a1a02350c6a50d414ff63888734a7f71e8c98153f9844e16b29fbc045005102ce05980a909114d9e10980d326ce168a9fac0cb0432075a9f9c22107fd21160408845047d4fc602d8033010248dc20e53ef83461c9c2a953ed81b2036c01453018f324c0246cc22911b14fae3708362a7d3089c34453e78da2053c1a853e5844a4f661c593d8a7c70c049b6876523854f861e882ad26d106de2b581b6a7bf41541438f148f57224c3d553dd86f23be29edc5ef08414f663d0920c9e1b0a4c14290869df33be414a8287207d3be678682891df144f6056823922794c2e10581910abe4c2c2cf471784161c5a9e0c37127814f5e1b881490d9e0d429eac2e105b63d1a9e9c2e105b63cd29e8cf7905b241029e7d08705b23e8a9e6d3cd228a1bbc8ce53cd8dd61bcc8a353cb8a6e14f462943a5831e0f2438883a4a37b46f416d82d91f394f263218736a78f058429553c5842205c29e1c6cd0de94f060a492d2823f047c08d8202a5a71e34108853f25a549a6387856124d1230e1f8837d11854efe1f7819704054ef60cb83b8a7771d8434352d7986612cc4fe4c4ba3624b5a4f9c9f3190228542598c4e93e727cc25b84b5189527ce50884b113e54ee633780e70959458e0a79162a76f00548e641c38386044a9dac0ad27614ece04c8102a76318d415e53af857a02c40568100874b20641d2481b8d3a1b1a38bc18f0e2e157c1d2881b036d0396072826306014eb602080cea757016c12c51f58cde47d29d4c2fb03f20d8a9d3c63b057d4e9638787348fb31f6440953a385f60ac40a95399866e4ad29b3c49b10a7214c44552fb8ace084497d5351822a0cfa99dc1610a514c760ab8528a5f714ec2cf92f70e654bb61a78815902a1d7a95fd2b5060147d60738300a2c71b441a7511fa3d649dc55a41a188ce06842aa4be588be2f92792c19d04052f963b087650aaa07cc3fd4be186fa48343b1876516c1206e3ee881c8ffb206c3fe4bdd8bc2107a5ebc8d50e652f2602480ce977f07cc2aa4bb1a3a622525b0c25b060207e41b04ab581ce4bea529d1d31061272603d824d054d24ce52989c9177e2f8455a8bdd044e1e8c2d58b0d126615f45f24b0d977e2f8455a8bdd0f46294c4e482270b5615645e44ab5956a2efc5f08b0d1267294c4e48933177e2f8492292be956b2efc5f08ab5161b4d8c5f24ab594a627245868ab504322f2406592ec961b2d845f28b0d177e2f843cb8bd696c315ac586cbc914a6272410f81eb12662efc5f092451762447c183831716c22c340a2825b072a3c9288fca531392087c0f58933177e2f849228bb101fe0c1c18b8b61161a051412d829d0536291c88dcf6d05b240ca5e4ca53139224cc5df8be1248a2ec45e48307062e2d8458680dd028a) (ReplayFast.packedGroup 6 0x7ee03f90b70c39002620c82c10011028600481fb01422e7c3bb82c319bd1dde16c8008861b19ec30e40a1861a07ec3bb8c8d280609c400480a10bc65062646c30d0eee07ec5cf80090142178c9c9841f105e478c6468cad193a0b3c663847b196232d4053862d0926116a646c8390fe20c3400480a116f70a3c459477783f63b6c004430d801200fc160c2db287d09260b48130814307ec00482c3014107fe240844481432e7c6ed40098012374412440098142002416081ff006600f46618c9103f647b465141ff84920b0400481ff03da0c32218c49323a247648eb42c18012028400081fb272635fc6b0940d1ab651146e540098492028400181fb27260fc41f9940300da50e4138826f1afe35842ff80091ab611d46b58d650c4e124c6e7845b1092228a004c1fb2872500c1248d7f0cee17741f883f300da09bc2ff85cb2726358413880a100120004003803d1a2a187444f88a523a6478441b8431083614549418d6f098e13cc44a8d770c4e11e46b24249814207ec9c982491afe35846c28605058233e423d940d0bc235946b59403092609c48eb867b23c2227c30e42c1814209246c281fb272635846bf877b03fe1da40f68cd500720b046ad424983f650e4124877716f63234019802d19d13236653803919192dee0fd943927261dec3b48473244a1a1c5bd8cc31c5632325bdc1fb272600b467747779a1600b46634249800607ec9c9824908ea12047518e8f1daa39cc24991d7107e212422d862d173e377a124c1fb2872510a050c1fb272650c40508271192a2dec67c94390532012c6838ca71c6a39341248dfd114a1f043bb4d0783f650e43bd81ff0ed207b4240867f1d46040c76a8cc70cf603cc4e34cf99ab612046c24b7b992a50c40fd81ff03da2deca1c830d82060c325bdc77b0ed218fc3408c95286207ec9c981ff07e60fb46bf8d611ab619dc23a84ad1ad635942498b7b060e3022186c1fb28720c347268cf908ea3a2a186c77b0ed218fc3408677138e0fcc1f6830c99f31dec0fd939303fe113425787690c7e1a047368cc31d3e19e424980f313e1325605081fb0ef607fc3b481ed192a33e4a1c80fb0d0238546618ed51a0e03b44e386791d3d38560fd9439053209c46e8877b0ed21a040ff81ed01f607ec9c98e73198e3854685860500ba03b403f87c3114e49bc33d8ea2a4df0fc41f6862113c60dac4e94dd183f60b241708b9f19bd373e2ee920e9a97181430e4cf9992a33546c28cf905aa352a67ccb9f03f53256a1881fb192a33e46e5cb9f1a9533e60fd93930ef607fc3b481ed28720dbc07d8dc71bb632746e58cdf01da11cc2568dd10d0e503c6e74c95a8623254a1d847303f650e40ff81ed01f607ec9c982c7191a33be67c80f319dd38ae0ff877b095a32b465a8cb10cf603c46ddc49313e13256a1881fb27261dec0ff876903da35fc6b08d5b19aa0b0623984ad1ad6359424982698d0e040433d80f113e10286a1881fb27260fbc1f883f304ce09a402a801b0b920b046dd8d7f1ac2352c6ad944519aa028464a84731ad63594249862d286d32561f783f303f60fc413485c904ce006c16094311b76352c02a8d7f272635846ad9403288a32546bf877b03fe1da40f68e2b01f61a04937544588ea12046b58d651b0a189c24980a7286f22fc8ec845a9b7736ec0fd526f87e60fb414a926ea86310640fd9445287250dc6bf841f1062474ca1c9430a88b07ec20c9443a7261112a20c315065228faa1fc1fb173e0b641618edb19be12046ef527f8d3649faa1ec10b0261508e04081630281503601f803319294aae34d85d89db70b0c5cf8dc69c5703b466a4e0f8066108491b807e9be3058c52c4297852e00cc41c88310f86474c040837124e134663e1808084934e4c71a860504e2092430e867728791dde3b4877700ba333403f8d1904961bfa68cc16307e60fb418e83091a322dda6ddc3f107e6099c0098dba9947328c2fc91cd28722e7c64e804b058e3232651d4390ed21ddc37f8ca3126536ee1f883f3255609a25cfc3ef07e20fcc15d8dbb05710926a1f8e4d0bce3b541248b9f06de376a124c23707e20fcc14c8248973f50fc72685e71daa17ac76d83ef07da383ca118df1173e5034715543f8bba1784a1ece5306de371c6c6943b858e33a2a1cc29b280550dea1b85e30bc2356aa1bce4d0bde35faa1ad1f702dd50ce194831516d950c69c98d610c0a500c138861d0cf635aaa17c54f09c150b628892c2999b01740404ca3999a1bb4651542b8dda24ca5cfc3ef07da0e7c5cf54298ba21b0aa13c69b250550963a486c8a8470fbc1f883f306820cfc2e5801d04dd508601888b2a83f2ec430f541d8c52224a9bac62d08b5204e9ba8812a83714fc63553798bc64de445954178a6a31eaa0ac5370a7e280aa09ca0712fa14d4508527d8bbe1bac93e4cf38b1a035c0f2497392e60dac4ba4cef8ef61da434381ff095a341c6778cf3281f124c33d89f0a7270fc41f98dbf8c2601e41374dbb8b9236d600d826e9b3307243a94d958c0a10b26c8c0a70c5a11726a3c6eb0a121ae268cc3f107e60fb45b28371147d336e23f81d4974b1a6c3604ba3984a0dc45f54aad93ca0c245bb477187de0fcca07436f87de0fcc5d141fb974a2ab46dd81fb05be36620fdcba5155a0dbc6a38d9103f61dc41f7876907da)))) (q (q (ReplayFast.packedGroup 6 0x14c8e65445a4de34f20d5c5930b2206ac7598595288a11bc00f84e2a88b06ac75985d1251506ae32085950b2206ac6848475015e11bc2e491d18b261654760880123a12b762c7859115ba317c2af8c64835751446ee81ab1a7a511416a8ed8a8a74df43a754518b22165405c863d08dd513e08a869d068951162c885950c6611bc05c8ddd12bf0b344af41ab821600d40d58ed908e611dc7288ecb09f606b409784238f9e20d420e41ab835600d40858125081e2a0c32081fd03de3b040c0851709e239c409787cf087e20d42118e508357163c2c881a5035a06ac7658e2d288a3b7ca26c74b0b0551160d68ecb034a13f4a2681ad1d9611c4a228e50a89b163c2c894498e52160a541ca831d81467e2498ea09507467ca0c8641289229ce2c78591150614b45395449898a292a8cfc7670eea512437e8d3d233e512e9378eb2a88f10fc07e4a698b1e165453a8a69096229da8cfc6410b1e164c2c88ec1233e511aa24cedf0c821d9c2c787751d821bf4284944794f214cc53a54458b26164401e85eb240220e441a87d3115e04c435d810702161a2c2748eb2a88717e492f54158b261644912541380a205028e8c5171ce129c62f58a5892bf3b546c14641a3a21de43b3858f0b261644538895f1d96504ca0a8c6b288649bc759854709e63a3472884730cfe1902a21c1fd03de060aa0ac5931d96156c2c88bcca827163c2c9859114f6156c53e495f92be4764a1f8ea097e3163c2c882e705c63b6471687472361257e53894131ca247443bc87670b1e164c2c885951d42190433f86510c9e120c23b85831a123a344af8bb7014600e40d281fd03de12cc05f87c71072107c2f78d8326f6060a4afce1303fa163c2c987750b2216544af8c39092639c495b8db906c22fc41a48df324763acc27d84f91a7a46cc76f46419d4219049edc5930b2a4f6aa09c7790ece164c2ca847f08fa3a8433f943f27b7504ca0a8c3b27b612cc502543f8b1e164c2ca8a6b14fa12c453f4a718b2629c4a1f8ecb0b261644628858f18a6157c569820103de3a844fa80cb222150fe2c9858f18a61654615943f18aa12c4750543f8b26163c629877904021d9c0f78ea10cfe27d42419110a86f50dca188d3ca86f49bca1b8ec0a87721d441851d1a3b247424fac5930b2a30ac25989f4a8731de43b38680a86f13b475954318a2213ec76f9419a5063aca9edc20103de44428e8d1d10b1e164c9ed8c7306360c7c59e838918314f6e8e894191d4216542c98c3b040207bc25993db02022812a0cd1d11d424f6ca0ac2010b2607bc2ca84b1096e44444f554138402163c2c981ef0b2a30e463984b51406444604b80fc8c833a84991858f0b2616549ed8c3918e612d45018097019633146298ae10ac63b2c241847f1db23944222864122214f6e75085930b2a4f6c765848308fe11e476c8e511d1a179ca0a84b1096e27ac04b94130889444695b9110a82b164c2ca8c3b0966124c5028e71012e504e95b8cc5222336e402d9110a7b74c8c2c9855b18aa164c2ca84b118554c8e2c785930b2216546358c6d096230da8ecc7790ece1a1a8e8c593149942c64128732901b10642c985951a12178468091d926464744a07880d0dce1bcc6729413084220bc41c91cf0f8650549ed9419191e42c467892b719ba341c02d83470102058c1cb541983fa164c3ba859502f60e5ca0c8363256e1102a0cc5f110354f6e66c883123a634243798ce50be2506414e8cdd05860b5c3038ce119ce187431a874927b5506668485930b2a323c15292b7216233c2a0ac5f126f5504e01f803319b2323c751c29f247d203668091d9281e4c8c8e88d090bc22034751540f89da49bc67e51d19a1209c491f91d0a647340468487670eea4c8aa06c5930b221a2c3468cfd2817045c27453239a261bf4a0851d999a63424680850726461b9c01e85e1084220c48e991d91d454f6e3398654a64724cc669803d0bc23404283842110721f4c6808cd32646163c2c98131278f14fc9e553238b261644083810b021233f467186a709d14bb6a0588a4a4df164c2c8926ea53b045493652958fe208fa941c69b251549be08b84e2a44b105c91d520f8bea4c328ecc271264a47461448cd8a3971d348d8c1cd0b05329e30e8ca700fd42c641891d310721f0c302805d0c3a0c8403f4edb99e24adc66e4ed58bea4dea751c5e10b261654a048cf1256e472c66e4e8f8f0e1cda388c6930e220cca745c221071a4832739c237046a0a8a736c5870ace1ad4858929d0de93936529861c9c6b1784715c6f30502187a70ac295241d37f60f393229bb70d4c8d883429ba35054a094dcf8bbe351a6e5c39d057d369603382568cb7095c12c865b0d9e4bb26c2c353076d35de37585409adf06ac8ff4d6b8dd6186a6b2c2bd0b9209aa68ac0a31a293586302805d085d3456313845a9a170d4c1364d078c0e4eaa67cc353068533be37193c6900310f4037844a8fef20043fb4cdf8a9e4a5266ac837007e4f6a663c5ed0d1e08fc19881050fd1330e087869509ad32d63a38cb18be21b22656c1670101329e18a8256994717bc01f841e993b17c46d2480d914a20dc20d40a5866620343f3405f845e029402f8010992b04141984c918b8250a2646c7cf106a48025cfc83724011dde0838a58858319d430e40a18c0a0c32004c0090141) (ReplayFast.packedGroup 6 0x58c02f813f039234249418eb30402163c0f784eb12be14d475080fd14e303bc4fc495f80be4a0c75984eb0b1e164c4af48838c82394402f92831d66163c2c9843f1d8239c475084eb0a2e220a4f4c05f0c8239449418eb3025e163c2c984f71d82059c662843f1ce2145c4afcea111071664629487d8c82394402f92831d6604bc2c785930b2216543a58583039a11c469e8ea11d1a3b042788167198a10fc738887b8a2e124c615464180be4a0c759858f0b221904a1884f31a7a3b2c43d8e2d0e9646c243dc87b1b0621f41728ed890fb21ec6c1805f25063acc32084f31d9650c469e848317e2342243dc05f0c8250c49be8d3c90930a7c225481f80ce182421746418c821dde2c78bc48c833b0409785350857164c5e0405f80be3944320847f1d9610ac76f87790ede1d9c2c785951d42120476c874f0cfe1cac6328c35096231a2320c42b025e1d9c2c787751d821bf432085370e2314d463146419dbe017c728842b0c823b043ba87670dfa1c44746876f0b1e164c23884731d963a8476c874f0b321cac63b4711887e39c409785930b2a3a842498c330a6e30aa320cd0900be39442158edf0ede08043b381ef198a19047468ea101fa11c423980ef1d963b643a7872b13fd19063208cc51a12017c728842b040207bc75080fd01de1ddc3888ecb0ef21d9c2c789f9096211f433f89fa8f5f164c2c884e3251600742e592408e2315642a38eb31d9634240f781f724de34f40e981ad130d19062158cc51a1208040f785951d4203f407789e888573b7c2158d3d0a123b022a6c8491a2910ae76f926f196a3aca02fcedf0f5e3b0402f8edf0ece1dd437e842b1b62384a215c033198a00fc6c180391a120a7c930405f9dbe17ac2108835115e017c34686b9025e3b7c02f868d0bd6108441788650a9a042c21584d48a9b04bc2c785930a9a4f1c760454d9a7a3b7c02f868d0c8217ac2108835115e20e43e3812f02c61adc2a68ecb0e223b643968e2d0fc7073409f47119a7a3b2c09781630e22069409f4711890611dc6848ea11d1a028c07880be8a9b151c3958e8d1db2514423d8ddd12be342202fc6411dbe17ac2108835115e20bc0828839025e322c2c985850b223acc20b923b1be6511434787d30bd6102444181090d761ae410381910e220ccc19885650a9a0f240a4887b10fa204440f87e327ae017c9b447e190e21f823bbc12f0ece163c2c987750b223b0437e8777282e31ba3bbc58f0b26164429b941a8c83164c2c88c8d18a110ae29b8ec0835701bc920412f825e10ac72885e70c7e1de43b385930b223a8433f8a71173a2a0c0d58eb324de138c3bb8d3c835704bc2158e510bce190426784cd1a3233140d5882f083506ae097842b1ca2179c0d58e8d0c4e10342c9859523c6116c2498e71256e01bc6dc9241045e17fc4494d19825e10ac72885e703563a34313840d0b26165401988cf105e478c22d84931ce24adc6dc822f00b61ea2541ca71025e06ac746859508a219e46184a71885650dc72847af8a2213e4a258d3c88571ebc23f8779025e18fc3b3867f1d4210ac759864114e213140d58e8d0402163c0f78595150630bc6308493096a39c4a2389f895071de4097863f0ece19fc750842b1d66190453884c503563a34541820103de346424984b1096639c4a2389fa9a3308040f78595186212dc88889e894e310ac7598a711dbe04bc31f8b9d196b13bc7604b9d8b2a1644616858f18b21de43b38ea10cfe32d23d7c42b1d6629c476f812f0c7e06ac746876f0ece1644765874f09ea151c3958c5e885749bc69e81ab1d1a164c2c884e3251600742e592411ce210ac8cf8a711dbe04bc31f81ab1d1a1dbc3b385951a2a342423f8ecb0e9e143c3958c34885716442c984e3003a4a2c2e592411ce229c476f926f1a7a104491d8df302121a3c119812f0bca06ac7468627081a1904425884d109222bc3f28b9d08563b2c23f8d09014600d43d74a71a8323b042fb8a830c8207f42c981ef0b2a145c73892b71b7210fc6628181030e01445389241003a050c097937d1b060b9c1728d09039238b2538c05b045e06ac746812f0c4e103454185cb0bfe1b1c1c78387247e46cc6c18df30bd200c413a8695026b34643f3412f825e342476c85930b2204d4759926f09c64a0c69e81071dbe120c765850f090229c47284cb58962316a09ac12f1a123b640d58e8d0b1e16442418ecb0a8e3b042758c590b323a82097ced9025e04d476581ab25063acca2b84eb1d81233605d81ef03ee164409281ad03a6151c27b8ad4826b51644668d3d0e8e00d42c785910b0650c40d2842302692336320847d24de3acc65a85cb23a104be76c8edf119a3b2c097926f1d6611f472884f91daa360c2f68037084217b49378eb30d1a163c2c88835115e1aec1718729236238b2646c58f0b2231643b387751d821bf42998c5c825f3b7c69e8035191a3acc09787cf106a5172097c10b28be00d42c78591025e35bc0d28e2d0e9a160a646d45f0b261644271810708fa04c46468e50a8bf1444a2c545da402516623e8e50919b3b64466803528b234f2466cedf28b22332a2dc0bb090d51660d58edf24de3acc27a94579d1a151c2c7859118b23a842cc8ec0919b34f44668e510be6515416c8d82919b143c0d688cd240237cc41c94150fa63acc085812ea8ab)) (q (ReplayFast.packedGroup 6 0x207a62fc7790ece1a1c01b814d05c2317c16e8c870cb64df46ac4c879daa362a62fd26f00be1d9c0f78eb51b0e3b8c32d923f1c62101462f8c7b8cf63a9262fc0bb0402164c0f78591183a0fdc70b829f199603ec0768ada98bb0694a244bf18c0e016c141825695b727ec50584c514092a0e37989f28dd339dc95b8dbc8cb707342c785912899196675c86ed1c0d161631a82be89a318b444944c98c0e1814134cd49256e358a0a6cd2d029a34bc2498d2f0176017c3bc82010ece07bc2ca8268829b34b401b805f1a5205342648d2709a211f469f44d18b2a164c95b8d1b087e324c02d8283005a1ebc698822f014610344c485dd0c4e134444f82c11a5d13463d484d11125152e375941e899300dc696814d0b2a164c69492b71a3608bc051840d00be26242f08039083e20dc32c8d3f0c4e16143f287290d164a2c69884c90a95196601c85e1083e20c48e988390f8e16542c992b71a3626242c7859104fa187c30e86590b06069405f8d2f096e12d461c8c2f0a5e34d232cc5e10072107c41891d3131216542c992b71a3609f430f87471a861bac69a4585906622b42f086270cee19122a5cd2d00be16542c98d29256e346c1178989007217842108837081a1f943458833115a20c48e986770c8a186c35682e70dce350c9318d16829b34a40f781f70176152c0e886e91a4e017c0a68c9300de19649208d430b7e172c267c74b0d91053601c85e10b2a164c69492b71a3608bc051840d1312321c2c2828300b6133c20f8d43105e20c494191cf23c61ea48e98d3104b211740a6810f0c3e187414b862b0f16196a2a5cd290a96349c374c43f192602ec02f877904021d9c0f7859108fa34bc07e8d3f0cfe03bc33a8a0a8a97017c05185e10072107c41791e308ba189c2a58d3e8cb3028c01c805f0bc234d420f882f23c6116441891d313121d9c2c787750b221aac37586fd0c3631ec2588d2e8a9734d402f87670b1e1dd42c885830e8e350c37e86eb0a0a3172267c5df00b60a0c01680a3083e20bc41c8831239e478c3e191d304b2095c22e845900fe187c30e86cf01ae196431580ef0dd24be424e4037817607bc0fb8037099e34e40e9854a9313164c2ca86070c0a346c43dd2b71a51152e6a1805f0ece163c3ba8d350dfa1bac280854b18c6157c56d44cf806e133ca2d8a83131249bc3b387750b221bf443d8bf10a8e13ac62e4bf18b1e3ae42808c630b323a625ceccb9087e398a43dc5911d923aac27a887a9313133c01b945b150649bc2c785930b222e747648eb909d626225cec0bb00be1bac75584f514e52cce59986ed0dd6382a599cec90de6386a56ac6eb1d092a0e9378a8290df164c2ca86070c0a368c95b8e5e8fab1f54437851a94e3164c2ca86070c0a367c95b8e38940f49bc721454b8b2231722a4c54b0a924aea501c277116527d62c985951b5e4adc73349898a8e31642998c5092ef164c2ca8dc3256e39ea43dc54718b91f162c985912815133e01b8ed300be49bc7578e890f8a392c75e84ef099d1f1605d8419090d1ef62c985950c0e18140d8cdb3256e39aa01bc1b1006e516a245c6350ca900de94180bb00be163c2c9859509162a0c01b8ebd1d5e3a7426787bd0f8a10fc7358517092630e23e2ce9d017608042c7859303de164407e8cc101de28242628a028f7b3a7475e80bb00be08040fe859303de165429d852d0a721ef473592b7087e36cc07e8cc1050603bc4cc8977140e0e3c0c347bd8ece164c3ba85950852124c2248a6b187a05ec38244cf9d3a028c20685930b2a1ef4267887b1cd5133e74e80bb0402164c0f785910b2a4adc21f8db301fa3304117805b050627d401680ef00fe27dc3dc84cf0f511ef674e80bb0402163c2c981ef18a6145c735843f01fa29c46604037a50602ec02f82010b1e07bc2ca80371d563a642cc87bd185e124c731843f01fa29c465c47bd9d32028c05d82010b2607bc2ca8ad50926398c95b843f1b5603f465c805b050600b4077807f13121ef42b187c5017d2b562c781ef03ee16442ca8c410ac615845678c4d0e92075a01bc0bb0b1e16442ca854714e613ac74d803701de32f421f8e67092631042b384b7188e194462140379d36028c05d82010b1e07bc2c88595131203f404c843f247e399c6ba8493006e310422c8569109e1f1c05f49898b1e16444c48569141129ce2a382010b1e07bc2c88595185a31645398599092612cc733944713ed29ce2c7859118b2164c628805f0ece1dd42ca8e9b0a2e14cc29a8e6118ba29cc95b843f0e0a369c65b838f05062cca541c0bb0402163c2c981ef1d023a147448e7d09d6166462985171cbe10fc07e8a71196526262c781ef03ee16444c48a0903ae159c3a48a0c83634a0c05d81ef03ee164469c8d2d03a634c42a381b115062b520d8cd2d1a724a0c69885470176163c2c881b11a462e7462c856b18be1d242454b9da50634c4541c4eb1a6927a62a38cc290fb474c30d46418bf201148e6412f899a224a02fcea11d8221f43208e5100be4a0c759812f02c6163c0f781f70b222a0c76589e909d6166469e8c590a8e3a3409f847503ad2a0e43e8e2d0c82394423f8d0908fa0ba476c48838a2e124c441471192be163c2c9871118ad257e2c78593278d220e2c785930b2a30e429d8c2a90fb3b0443e8ecb110633144f48d3d025e) (q (ReplayFast.packedGroup 6 0x201e018805b24f51fd6246926f006e017c3fa8b8910fa1cc46768cfd1a0a11cc4038cf690fb1b9c937847b0902120c71e8e431c96151c43e847b1c7a151c53885e30b26165471f84931c724adc6cf82770c3e227c45391e310ca1fc411f8003000a11742dd84d7112f13ac723487d8b2216545dc4845985a159c6234809851226223facb89112e21f4246926f006e017c3fa847d08e612046828cf719fa201e68084eb14e51fd62f1926f03fa1dd45388e431b3e21141b08dff2366379c34a810f06920cc440388090fea1fb412c8001047d21164998e471852058c0bd8cab0062016c4224c298b1e164c60ecc1d2796293a60ec5330a7e293244bc5950b264adc5c480371732225c6764b99890211025c4c87d00be26262f1896b807e36724acc80d19d9225e24680370b221654937847d08e6120467e8d0519f633dc678854709262ee243ec28900bd12360a6803700be334c4c48d170bc6123469f84811a4e00fc20f883123a634bc43dc5e305120c32397c5910b2a02bc237448d829a0b6c68b414d829a012c12586591a861964397805f0bbe26240a6848d0ef21d9c23c847f090634b46938d3f0cfe34bc20686270cea21ec44a889710f921ee2c98595045e254c68d849310f5225e44b87e5115a20dc32286b508351cbe2c985910d1a1a3c69892251a3d19660a6848d0906017c246814d17121cbc937804b08fe2e644b5865912b2385c75a8ee30dda13e420d883123a634a4938496b88fe072c91f813f0b26165404d8445256e0a9a32cc05f029a12345c4872f17321de43b3867f08fe11e493787750dfe256432c896b0ece1dd437f814d091a11fc025805f0b1e164c2ca8b330882112c40085bf13e60264123496b9d321a3475349598b2616542ff88010881196620486591d4e3a5c33a862712b222548e98b330c352566599896a8cb319dc204926f12b213e432c8e8112d6186c3138bb092b3102420d882f1062474c30d86ed1c0625646144b998ef21d9c33f847f08f2017c5c4926f0eea395c5388dff1c8638f471f8675081e189c9be86ff1cb61bb4346896b11262e5e44f861a971317742f0847f1cad1cbe246814d039604fc23f92ce829b123401b8cd326fa344c02f814d19e249bc67e87670b261dd437e8d010dd6145c2778c56829b2e243988d0f24de33f402f877904021d9c2c981ef0b22165495b872f1a2648fc32d829f080a1a0418080fb0cee30740a6831117062dfc2628b868e5f16542c992b719ba17749378cfd081e50345cc872f116a2e5c35b86eb1a012e5e2c785910e521cb42c181cd19cd1cbe303822f0bba1cba5c4c05f03fa1d9c3ba8ce517120d8466e8b970dfe50ac689472f91261cbc3138c7b99c2514467b4b9989de34025cbd26f19fa164c2c891b319c60d245cc8b97098a2e52614c62711252e2667287311a1e017c3bc876703de1dd490682930d0219dc5c4829b247e1bfc68986ed169d2e2633b926f19fa08042c981ef0b2203ec60e831d02991cc6406847d19d91cbe11885dd283912363b787671a3a34e4a298d391a3a00dc2468b89185231ec027876703de092c39884050e5d31ee3bc876f04021d9c0fb81c924be49848f6830107c60f842e085c326a60df493691c1003e4caa614cd051a1e1cac9be8d128e633b8c76987311c652e269be8b890ece07bc6898ee31da61cc471981c9241a0f8a5c4c76703de4834397cc290e561cbc6878b891c6130a66828ecf0e5a38a45c4c1c907c5123669c8d1d006e1232576c16f25fe0fe2246c7790ece1a04027805f0eea092c24686ff03de1d9c9068aed0cee3b8c70b86ed063e30a2576caed0b1e164463f8c830ab631a2576cecf1da6383433b86ed19091236027824b0ef208048f6937b04860c042ed85c10b8617ec138829f0f8a12347678ed31b66392c6608eaf0cee016c27c8b910612383a246c2010ef20c042c78591091a2e24576867718f52bb66618aec891b08043bc83010b2216545c4848d28a211bc0578d0f05923382246c76703de123469e81c9019619dc2028a17063a309a69ece930a8e3ad25c4cc7f06162e2269ccd391a3a34fc69e8d430e561dbc3b3874f006e334c6d88ddd0abe37cc0658d3f00be1de4100876703de1a0433b8a17063a0c2418c8c2717222d449068299060137ce69f805f0ef21d9c340867715d9377669f805f0ef21d9c2c886810cee31fa6d8cd3f00be1de43b3858f0d0219dc6414d3d806e510c6694d1d806e3b546c68cd28fbf043c34a80a4806f00dca2882d90fbe34741638ed51a9934761638d1c9a6b19d4077814c8fbf00dca288d350fbe347269acd3d05b200dc69a8db09ba716646304db1a8a235be16a8d4c9a6b34f401b94511a6a36c402f80371a7a35bc3ef945126fa378c2ee8039083e20c48e9804f28a21bac6e986751a52188a3efc2d51a791d7e3ef875e9b630b546e44d6fa8a235ba6c1c72b0d6d35be16a8dd69a7b00dca2882c71bc134d62fd937a9a5309c41214d238b26165430386050dd134662628c2e9a1305ec0a04cc583ae04ea661c55f190532d617382cd1bc132360bd813a991719441f1403785b200da62fc1cd15b705ec09f414d8b26164456d4037829a49bc02f87790ece1dd41708c5f0d5600dc3408eb51d8a1bf437584ef18f6319a01bc037029a163c2c88ed505ba472c6ac4c878926) (ReplayFast.packedGroup 6 0x41445a8d4713e921be3f3880d80760154403ce610fdf178c144887b26ee08fa3f3c037029a09546b1812f05b639da268c1ab09a11f4614d94048f9b0eec1ee47c18b26165440340558c0a181c02a89f48f7b368430ac29924a9132626489768a970d1c1a98de902120cc202ac6050c0e01542a5897689a3368414e806d1a150156302860700aa132694187de80ab20342c7859300aa2f1429a8bc080ab13442fb880d0fce181430385ff0c2a1eac3de84c9029a014c1238299021600bc1388da1026201543dd87cc8f7b181c30287ab0b5e17fc018828f047e1fbc3e08055089118563f386050c0e16d42ff843f1b421cc414e806d1a160d1c92a8de90992043c198880b0fa216e401b848d04aa05ec92b80cb027d16e601d813089a329c440687e70c0a181c2d785b50b66163c2c8886f0f7a22540a684d10992348c01f935f178a2f0c2dc86150aba20cc4568644912b16bc2da858f112921be2c7886f112b042c01e8a59084220bc43284d50a6a2f12437c037091a09540e592cf027d20363028607101a25dc941886f0fbe13b4538480d8c0a181c2778509101a1f7a437c6050c0e4a0c3ef84f109d600dc3de847f04a91f9e302860713ea1f9c01b825510de1f7c44a84eb09da1ef423f8a70912b181c302839f0fce0534264828d13ea1bcc3ba87670e0a07f40f7871114f236a459c486f8fce2036937848c900f37a495b8d928fcf07f40f781250306181430389f5073e05a43ba87670e0a1bcc2c78a890b262a042968a788fbf164c2ca8dab256e398a3d8c59517690156920805501011eae2c98595195e4adc64d45b98b5e107a2a5c6ab0c0a181c3b387750dfa50444fa439f8b26165470092b71b2d04be23d84d1025e1fd40a6805f0ef208042c9859512ee177c1cf8635015a0af4240854b256e0c022a5cd631cc238e401f841f14a621ea1cfc05f12ee177c0a685930b2a0e7c95b8d631cbe37a46e6822d081a1a3c316889523a621ec730439f80be05344bb854b0bbe12343b387751a92368c6d08d931b1e08b420692410c5a172c3e28dab0fbe0e7c37e89f50dd62c322dbc28f2841152e2ef85930b2a16dc95b806d1ac6397c6f48dcd195e08b4206868f0c5a0a3c2a545b78bbe35246d18da11b26363c116840d00de1a3c31681351936152e3f387f128411346097848d029a00dc02f85ff0b7216dc30386050992095423d886f09a236846c9924100aa006c0378135193600c4a1087e90fde1f0403f80eb0a96363c05387a9021e49bc6d5454b80921dbc0fb8635057e47c40e483b689a3012402f86050ef21dbc10087670b2607bc0fb8595256e134431a80ad057e0edc14481c923e2040c3438e61053a19ec58544d18c0a0b0c6e642558b26165476d412f806e017c2c98595025e181c3028edb00be04bc30387f5121a123408a82550f621dbc0fb83b926a20d4c6c782cb1b350956024805f0c0e18142ff85e3022a152c6d0924100aa01bc09a8c9b006208fc3f787c1284504be02f890d091a04543fa8037025e344c02482551b86050413b847b1d2e505475c840f0bc608b40b1817b19a200c402d80810f72473c12b8d0705d60d1c8e093b50d1613446f1425588f63a5ca0a8eb9081e012402f85e3045a04543b781f7049a0d4c2a5897723824d446f183b90b961a2c31681c90e62224c09d8cd10f72058c1478031199904be486848d0fea1d9c3ba812f06a647042e587310dfa0952398c29d25190956246835326a216542c992b7022a1dbc0fb825507721ec4246803700be1d9c4068ced191e33c4028828f00621cc40b187aa8e634d4408a8395238604ea12ac48d06a64d442ca8593256e045401b805f03de07dc1d3854b0e6220346768cf103ae014409d816304aa0a3c01887aba4fa34022a5c353238217444f493b4825f243424687f5006e017c3b387750f56058c0bd86fd100e04d409793b505d629cc12a803100b6020412b82afa39e1ee212ad411197904d613b828f193504be23d805f0bc608b4a0a812f1b56368c6c78daf081e1a34316854a825f11ec0bd816300be178c1169415025e1bac6eb8e851d5632f4206862d0d1a00c402d8134825f05eca0a805f0b26164430f889f239e2d841a383831a0e09545a08b471222327c65c82af025d2d8608a876f03ee4d443d883b8900f178c66e8d01191e09dc375880694e750446d747ab921a29cc2468115190a017c01b8b610f5631fa642c48d006e2034a098cec8f570454a0a876f03ee012423d813b03920ee41a2868b09020b2c713840f0bc608b46cd8e251c4209dc316803f0f5531fe670804902812d862468115006e07bc0fb8635276a0aec15e8731074e0054662490d891a1fd40a680370ef2080466c890d0c6a4ed418089e9815a0afc1d38049022a08ec3b381ef0eea0d4c8e084050baa00a412e86fd072513262c985950991243608a87b11a9a0b146ac47f5891a053401b805f24de1fd46b88cd908f612042418d691abe35ec2f084f3083620bc43289e91a9e513c34e91b3121a2d843b781ef03ee4ed41dc87490392497490a83e2971302b415e4b61a3660d4c539c77904020c02486c48d23661a74a27823b006e053466c804900be1de43b781fd0ece07bc0fb87751aa20d845398d5908060ee431a80ad057a4e3c5b0829307ee2432539c5f1284921f601b87311a09))))) (q (q (q (ReplayFast.packedGroup 6 0x3a62403c5930a2e13ac2a38c550cea39f23f3c7d10ef21d9c33f858f0b223ad474c86750b3231e23e8c5930b22145c3e0c4eb18a11ef6229847f08ea4a0c09785910b2a3a1475e8eab0a8e1204a1c8ec51d3619d42498c428f672cc42998b348f574a0c72146e9874e0d7a2e6c78d261513260e5813e845b36bc1168453825e10a4220422d845a3374229847f1b65114e1168cdd08a6368c097858f0b2a12046de94391b4e09a62cc867509263122116c4531b4604bc01b8129045a09a46d9422d845a11f46de422d806e04a42298da3025e164c31f822d250636aca1c85171b4e19d462a422d825e1d9c3ba85950dfa08b461984931b4d114e097842908a611c42204453825e10a42648cdd08a600da264c4750881114e0978429025211040928db30b1e07bc0fb847519ba074c0d68da7088f166456b42698b1e16546d384930b3230ba116cdc30dd636ba094c22d250604a428384fb1d5504a611692830252390c2788e46845b09a401d8129025e01542c985910b2a111c6cf8e5b09fa390c20b923b09c64a2c6f38107003e172c34585d108de38f41168cab08a61cc41a38289198d114e72d87670eea1bfca158dfe845b178c116840b00ba1ecc3f491e10f52224c2298d6084d304a413484471cb6142472344478a22141c764426984d204a49418e430a0e3aaa134c129025e13ec27e8d5f1b3e396c3e88429088904a609485c30bee17ec94582691b1613f46b842698252170c94585f7099217cc23f85cd09fa1ba2094c44708fa11fc09482690c2a142427885cd25061ba668982e71dc5185668082e71d89173667e82e71d6904a63bc81290ece111c23e867f08e2049409781fd0b1e164c0f787750b2a173494186e909e236ac74c861503061c149508e810926313c33a8eb48dd31f446d745cd8ef204a43b3844708fa19fc238847f025e102c02a87750b2a1bf42e685df0a123a146808e9b1d8a124c33a86271a2a313c357895326e517366e184e985364952134d2911aea35c428492831b1504a6092812f040207bc2ca9455088e11fc2388ef108fa50e407e84e9025233646b48d8704d235b2274cc97051e323a268cc8f08fa0a3e1738cca8253017420585e3051e04a466687bb0fd61eca094c28f0bc608b40b38129047e1fa43d48e8501463402264c4c91da613f475744c98a1e13dc75c4447888e4a0c2648ed30a123af2264c50f0a063b22223c447098f140c27b8eaa888f3abc2788ebc84d303bc249867513e104be097825504d213240a6426984d204bc12a814d09a21eac092844723b2131c3de9296898f398453481650f7a0e7a223c26909a2111a134c12f04aa053426484d1089616542c992b7024a1eac3bc81fd0ece163c0f789f50302369c0b38a750b3229a46d9847d0cfd09562c9859504d104be26887ab0ece1dd411e85e3051e17343ef87e712ee0b6c37484e9006e131c12a812f073e1bfc15486ed167113a601884e909fa1f02374c5930b2a1ba23f3c7e709a21eac14784c70fea08f42c98595100e203695b8448900f1de43b38681054a36f433b8b368fcf1f9c264c4c913e91f9e26887ab051e13a401885e30f8327d40b391f88b9b164c2c884d10f5600c402a84e3251600742e59241100d152e08a8142898f12342c9859524de1f7c2e692b7098e1f0471c44c7806e0954246926f0fbe16542c985e30b9a4adc20784d10f560a3c11680550832120423a854b1cee397ca1c85471cc2189c99182c1098e2ec22e6c48d24de1f7c01b82550b9a367c3e0c4ed13e9173623f8db309d627d22a5ce391cd611fc23e825505ce39da274c10b021213a43ef86a70f81132628484f1099113462e68e610b9a13447118da10a961f4416b8d6289a3173433d87670ef21a1c2a584d10b9216443f38037091a0954937865b0e5e1f7c7358e5f0a8e2f523f3c5cd0a9636843e88d630f8b00ec2e7c0550fdd13a62c98591020e042c27487de8b9b164c2ca92b71b4e19ec2ca8593256e173c6a4843f1b3e27d42e6848d0a0e178401e84211062474c26885bf00aa1874138930c8b9f16542c992b7087e367c4fa85cd091a141c2f0803d084220c48e98da700aa21ea2e6c5950b264adc2a58125029a1fd46a482db1b79152e26885cd0ece164c3ba859512ee173c2a592b7087e27d437e8d9f0dd614146d387118b1e16543888c6314f2025c96b45cf8b261644346868f0fbe48ec3e0454b8a96358c1168da100da25dc2ef84d10b9e17342e585c900aa1f9c4068037091a095402187c50e5e1f7c72f840f112618b46e680ad0052041c08a890d0f8120362a5880d1ac51f9e44f82890bbe01544fa86eb0c3d152e6d084d10b7e0a6c98644d18ece1dd40d58da10a961f04268839f0fce358c3e8886e8fcf152c3e084d1073e06ac3b387750fce38e440d886f90de25da40dc7670eea17dc382881a8fcf152c3e084d1073e0a344c44249821613c4124454b8356368403680550ef208040fe8775065a152c1af826d04de09c414d8d6323ce178c44a89770fce042401d823f0fd24a0c3ef8695121a0b6412a490da8a2397c20680ad116b04141198893066618946e547e79b420a6c6b18037091a095405687e705ae388a44ac39f0ece1dd4355886f8dda1bfc49947e7839202649d6454b8356368439887e710de358c6d087d112ee177c6d0868f0a96) (ReplayFast.packedGroup 6 0x2ebc18e830716be38b464cc2a71266271c1bb8c989c5b09c414d82f51e0e43e487586ed0c46229441b8c749c4f17ec712827105920b7c17086770b82176c88c8f6d21ba02b415e82eb05ea38348494e258ee61d9437f82c905be19dc2008e2505262c9c5a7836b06ee1bb45898a3721f205546cd83609c4b0b2416f82e10cee17042ed91191eda43740568d9b057a424c1758e0384fa3832700c76514a610042e08e010bf241546de9041058a0a4c1fb9029015a0af417a82a31c262c9a700ca530ee61d9437f876d0ea2100470182c51c0237cc18f8321061638945aa82f5054e02644de4e25a1ce50ac8874e019c060b143b687650ea210047128da3052638046cd90e69c4b1d942008e23863e388618d8b029c071dcc3b286ff1c0538565a7831f1651384e33d90709c0745dca1591229c0309f4149909a9bc7037410c81029b4304641a14d8f806631a602d8bf1055f0abc03f4a538b82176c3b6876514a619ec6c782711bc636846de82df0592406405682bd05d60bd48008e0d208a17dc23f875120ae41443958c690a02413a6d0c2710b82176c2fd85f905320a7c17082df0592380c70986071b423c3c8758d23015a227c70082bc9b4319ec2e085db1b42383478382eb1711384e33d85db213e42bc7808c751062474c31186eb214d378e138867b0b82176c6f19055058a36f481480ad057a0bac17a90111c1a10948314e0d8c0e383a6f1c3650bb61db43b285fb0bf20a7c3a88df31bc5363e5298d8f1c1a0b7c6d4c67b0b82176c6de82c92032366c0569001057a181c13e82eb1b524114707c61d113e22948e7883723be107a6d4cdbd08fe11d46d44e0d85be0b847068e0f04fa49847a84e0f85c217ec2ed9261243a380a706cd9b24c249ca6c7c67b1b1e415416290291b36404413e8b0a9b1f19ec3b687650bf21d446f98d8e9b472d441e68b269b1f368c2fc85fb0cf645548bb8fe30a22363c59b4e039efa3d446d08eea9c030bac8e78bf09be72f8c1e683d115664b045d74de9a23a149a6f1c27122aa47bc6d08f149bbb00e46e6ce4d083d36863038da09b971b9c3624dc38c0e18726decdbd05be0b747a44dbd9e6e0b8482a4d9b8b8216fc6cd4db987a22a526d9c31f0642369c20282251b63268c1e8897e9b531db43b2875520a2415433b82c9203202b443782bd05ea400413e8d6116a22a542b2933d1689369e59583d11521368e02782429b3b086407d4d8f852a487478a4a538b82363c52982df1b0636746d182f51711368e13885db217e41c430385fb053e45f478d8da18066367e63a8ca780b620bc41c8831239e1f0c8e98ca694a7176c82591670bf60a6414f914d21463c4430388cf14a6348a6c7cd8f1b3b367416f82dd1f3136767c182e122cd366e17a826b00360af26cbc0b50579364e17a82ba9b1f363c16f92612095363e93090709b07360c16f82c52209360e8b382c921e1358606592a725822c9c6acc321132512ae91984aa9a931db49dd4d4784764e3a19dc5d5067534fe00f91a29a7317946c14d2d8bc24d7a160c5dd058134a601c841e968f1e0c5a34d238bba385268fc4b326cd312e03a8c4a9a3b4f549e747858f0a4f220dbc20b036d346e3c392fa9a0f500c8984911a5422442679c03b047d339e2f092ca99c7181c71a4a7987d633ca0aec15d14f133761418d06999b082c9b74cc78af6494246dc40911b521563c988548cb3049432c4cc581be4a4a661c22d1b7132be88182ed2179326e0f381f30201321616b82c321e1242e1838305121531fe1f18197077531d62f088ce98c717ec92f4c4f9df20a141498efc986702b4034806d225e4db415c41cd809e07340a14bb188c6038c2544b618dc64cea5a3c5391cd90d3e367834e961b02b405491e68b431684429849c95af1e543824ad3843a169a544c46f09092a060f881e903a518de31b846e80e701cc1014a7984c20d8253ac2911df1126606984b30931127e06b865d093d29ce53980f301e23bb2539cf1701da3e52538c21901b6080a534c60704ad27a6350834490ff165406f820290d321fc43449898a7615a47f94977955e2e9c0958a48922346e454491b90a6231d2486c687054a198413748cd9b1a1a0a44ac4850ff617dc333c6670bb1220e2b9845f17ca16ac0f381eb0aaa1db43fd486f815a0afa40dc7950df9201e2c88f248f7b1e8474547ab844e0402229c15102fd111e27885090a0e1eac72d442b9d2e51446f1426985324c920d6c12f03de07dc229928304d210ac6808eab006e0494094844703a600dc75e81ad0ef21d9c2c78595119a2b5c5648e8508e63a6c33f84b115b1111e3bc87670b2a11c423e8e851d8a19fc3de8e9a885709a42299283025e1de43b38595088e10ac67e8eaf006e11c423e81291d023ad433f8e990f7b124c33a8c308857111c097826908a6145c2158125006e1fd4682943908e233dc67d888327b650fa215c12f0a2e1234094842a888f04bc134844709d6145c2ac858f0b2607bc0fb87bd15a6074c092803718a61f462cc8cfa8f7b13ac28b858f0b261f442af8c52888f156413492830b1e07bc0fb8cfd006e06b4092812903a6111c74c426988a64a0c097847f0f7a11d43bc87670b261654240867f04d23a747578e891d9e1f9e33a84930a2e30ea134c7790ece19fc2c785950fce34f44038e8104d2)) (q (ReplayFast.packedGroup 6 0x47e4023925b1d160a742ed87650ee636b417591031a3a380c2fb908b0dfa46f43758a15063a3092881c425048247e4023925b1d1636b4049829d1ca2440c736866f013617142e087650ee617f41ca8b9f232643c43a591cb10de16ac8d182fb13f607e4286923ba3f60d8a881c29d1cda19bc049808b0b8a16fc3bd876d0eca1dcc1c2923b0dfa17dc35f844107ba200488181f905ee4cfc293510385f602b49164edf832a067c1f04c67a222319a709ca37169e14dc59f4db39a3a19dc7094d5991ba44ba619ca37166e14ec5a448dd86420c6c4c74895a2060c84185831b13190ea66d988dd063e3562023c24123f217142e085bf008e30cc1fd8edb0ce24cb406f810100822e2404b808907520e5c0618ede87530fec06f85c50b8616fc3b2877307021bf440283a90bee1afc22084a124c606fc0cc85831129498e3b683bb01960f8276dc3fb0b8a1dec3bc80dd25d2010404b9263072e49b410183551db64e42936c08925d2010406e866f0b8a16fc3bd8779015600a4212811f088247f44005263a5d2010406e866f07f617142df877b0eda1de43b2877307021bf468385f71cda22c42208203015a47244004c33808e09048fc8dfd01ba025c619810104320e6c91dc7650ee648ec37e4c33812e03743378c3307353b6e05688b0986703e4044808f0b8a16fc3bd87650ee61bf42fb86bf08820f8c40080c12459011e12091f924b63a2c6d9910305d6176c9318c331a3a011c2128e02808f3a2c6d9910324c649b40238edb0bf930ce1fd925b0ef61de4020926d1cda30cc0bb82031d8303849d683d9084a3b02936c76d0ef21d94683806d06fe0272931c2eb1d16176c3b687790eca1dcc1c0838d0dfa341c61985f71a3a380e93182e11e72380c7985263a0c6380c808525da0e20b8479f525b853e4872928c2c920353fae2b58e329bfb3fac18f830b06362bc2609cdfd0d7e0e52532ca65184214ec60951d1a3a2421a7f5cfeb164e0c1c57c4efd80f209aa77acef504fa3bf291bd23701093a3603a8e8ca4771afc1f152038a7e25ea8fcc425089547be83f82c9204547b629c8996a3bb016c6d451d9a0520b1c7a451d18592409a8e5d071233e0b844378f3e9cbf038472f51b9966e0c644fd51b38c0e2fc48ee861ca3630b841648f329ce31e3c1078e70a3470c7460484b3183d467e83882c92041464e736839521e20f72315c62b22232f6c887c53f14a118ae6408a8b0a76319a1d0c31d0cae44446128c1f0a723042086c3650eca195c4978baf126624ac5ed8bbd26a60df42c382130f1a034c5288b9b1a3e168c88783e902921b3c444888510221ed444c93d7069e043431583a0a2631b3c5a3510f92662f6c5de878d042612cc887512f938e0c645855111863a307c6048c250426034c259878d221f127442985a29cdb07cc73682fa8333068c0cc83e0a207440c4cf83051365440e184831915f143e64bd830914893fb67f689c6a1e343c40fc93a2a1e31dec3bc877304064e641b150af975e0c744e350a7983e0c1c5c54ff3975e0c1c5af4fed86122d7a7f5c317060a2dd26d9cdb311ba267a792c9b912e2271449981490d9e4f043c8853f0422168c44487d7102223040b793d70dee31a60178c689d4319bc3bd8779087a48cc00d8ea09df319dc8be4ef19df23bc278bc53f0b993c468c4867723153be633d86791fed3bc67f686771fd53bb60788f429dbf1dec3b9939100520d8c08e887e98671dec3bc8041013a30cc9684edba4b6123a76cd07d04fa402a765c4250bf93b0636285fc9d6706fc0674b9f80922e7a750c07726da20ec17d484180d24f8a3fcc7f910823c2a746c35504d937f62e183e314a637f2745ce130cf23a2a709ce13210d3a2e33b906e9ce34f5ca0083f89933089c2e085bf24363262736c3ad016a4db21d4c77b0ef20d0c1a083a90232080a1d0c6930c120e840524e6b81be4b1272fc0ad05f539460f581c523e20bea6fec2191bf938f696c85a29c73044c09d4dfd9bfa07e407d4e3581be19c2719d2b324062152718d0b700fd090e0228099048538b6112920c94a70bd43b687790eca1dcc1ee83e3032e071452982f89b4317042df922119334cd43384b9f839204ec00f80ce94a736841dd488b81960f8a120ca530482222c16f905305920b7c1708765080217043b985f90dfe44847c490f5015a0af417a8b9f175e0c7464c92609c4f0b7c8294dfd8b8216fc3bd8dfd01f621fc06e867091170b7c4454e258d9e1bda445c88b20a536a60198da89c0303cc8254df3a5de48026d9c31d06322c9a445c5fb111609c414c829f05be454c8558f1300b600cc16f85db22ca03cc6d4c07f246e233a5cfc2df173d358633c9192973f19e48b2488b85c20b7c9308f888483294c12085f9210d090652991751116090484348b181ba0bea120c76d0eca1d4412082dd058a37cc7d1910d063e0c844588405258208948f848b197660f4455780cb1379222e3b687650ea2294c8ba888b1be636f43b2831b1ac236ca445c2dd24c23e8a33ec88b116219f2405c39d06662e7c4054a538b82294c70082df059238942fc8dbd203202b415e82f5054636a48254e259c02294c16482df0cee17043b287730dfe38946de90572066406405686ed05260af45a782f5054538963b987650dfe0b2416f86770802176c2fd8e251c4e) (q (ReplayFast.packedGroup 6 0xbd40f4920d23953a8616d82d904e217f411e8d1d237e36d404d85db053a3d64303861d113e22948e788371d423c161758fec9d434b5c16c82db047a18248ef8f93087e3e448de842109fe141c7d087e31e5d36d62e085bf054a0aa417a91cb057a0df46da4da582e247dc37a4d9b82c20d822fec2db05b20e867d1867b1f310dce38b8271008e17042df876506e64d4c2fe8da505ae0b6c16183a10ce22e2487c910d0922176c6cd91051062474c42d8623097214fc8854da5847a16fc15482a506fa09346d2826f05ea0b6c1618b23138e03cc88245fd8e2e011c1b985c10bfa010416b82db05863a848b3919322093a8633d91ab232644322fec23d0b7e0aa4152837d1b4a09bc16d82c30bf936963bd87790eca004c00d807100ea033c960821b242d2c8e78482f51e0917f615282f516450dce1b987172206472c02382c305b60b5c1d0c271084a0e8417585db0bfa0bdc7508a53a71e42b22fed091221a383487e43a1884a09c42ed82f51b3643f441c803f25290dce88191cb008e0b6c161823d0e2e0a9417a8f0900620b5c87b910d04b60aa433782710b86176c3b284251b3617f441c88310f86474c5298d4b0e961afc1ca816306e60e840424d9b884a328c87e46098c12369238bcd590e2e366c1128e349b371c5c0238d9b04e64d426cdc0471bfa0b6c38b8d59008e08f42ed82eb237e0b646cd8f59222e10947c88e0d1a39445e16c80dd0cde04047cc822724f53b6e10c81008e2f1c5c6ac804705860b6c88b8edaa3f31d941128405018206fc9b94edb81d617042df8edb0ce22e242489105084a12f487e885b1062328a88bcd590e2e011c16182db0b823b6c5c48b23a20a19ec8864807862e0c6c5d747179ab24d7c6fe80471ab24dbc9bb8b230e2e0c5c5d74717808e35646fe936f26ee2c8c16182d7152a445c5938b490f2603742e2877b0ef2030c06487171cda4db48788203028e47240a88b3f146e46c429a936b24c51c5e06480c3017617143bd876d0ef21d940818d0700da054c0148203100e066c5a287171631445e07c91f8964719bc16182db05ae0c7c18d927b164a2a443c891170416037405d85c50ef61db43bc80c301924e441268e6d26da43c41018b11028e05448e48a2f164214d4368930b0b462c8c44488710a32130c2ab847927dd4e468828d9b217d445e2e0877303d2087c8828d9b10de0e9c85f8363222e2c441a48391226d4dde6fe866f05d60b0c16d82d721ee366c856827326ee2d2454a93910eda1d943aa91730ad62d429c8c5db08fe4e3e8aa8e0d22e94dde8b3927b863e49ea76dd3770eca08942028edb1c594dde1128da0833306642aa5373844a1d9471680dd05f24f8a9b7c0cb1ab14d7e11381d98eca1a220dcc1b903b206ea3afc5870ebe06da131c77b0ef2054c9df820326da064c1318028a6a30b6c8df82d91b363d62728c31b1ca14bde0ee81b4a5af0b5c16d82d91f150be63b687790eca1dcc74682f8999b15ac66692f70f0939465858db38642263a6c9c31b064225fa120d2b724660bea023c7650482011c8fc8db326be48340f48e5125ae380c15186e98b8216fc3b9806d05ea364c374826ea5af39443b2920d084a17f444780af090a1d2c3628f718eca1dcc3824e518eca48340f493531c5a101c3b985fb0bf2011414d86ff06c239449b392d70b8246d47b893510cde4da65de89c709662f6a9b3d32b06424a82728c7730eca48340f4836103d638b420385c10b7e223c72880af0ce24aec25492a10866319c383535fa3f236cc9abc09925fd4d4615e933f817212227b8cf7105c244da99ec31f0642276a97cc31f064227928d1c19b0d953a863bd87791cda010472892eb0cde17142e0876d05f602b48f891a30052073c237811f0aa536ce8fc80470eca3a8499e84071c5a487444a92f90cde34746d98293165e267c5a484b324b94cf66fe83a9243a380c68e92f91b360a4c06e8e8b0202087c46391b0a4a72c9c1b58b12a06f02e42374ea1a3f2011c12087651d4201049068e2d0442494c4474ea18482011c8fc9261008217142e0877b0ef20ea46fe80f701f23a2c7509037116239b443780ad040643c40a891b123a30a4c13c900ea06f3a2c6cd91d105262c2a750c2eb008217142ed85bf0ef61de4820903f0592405c6cd80ad1cda3ffc101827d0c0e472475090370c3a019c44f91cf14d14cee3c79262a66b2e3c1848a14a65724cc4b8837113714c8e4d08321169d4bfe88190aea5af4b5c7bc82c721cd4bee7bd82e1228d4be69e99040a5af0b841648f5ca5973fb495dc321254f0c2c4d252a192662e6c1b88a50a52f0c8418d8996932b2654258899ca5233fcc93ec31f06162d528dad1b5226e19dc89a527b963a12c45925271a4da0c5c1bc8a62a4db28dc1bb8b26a3b301d41364feb964e2d2454a8feb16a146c651b8b2706d22c4a70ace15062e0c6c6124e03a3624762023d1f9008e026470147f794d21fdc1954e358b8216fc9748e350201498e1079356a4a3494483151cba20636b2633c91118cd440e18f8ec1864226f2759c0ab1d65380e8fc8047053a496c2ed8e8b0136440c1c58ec11a3a109470182eb061243e450a8805237a14fc5074ec1848247e492d9103008e0e2c0498e8b053a3b047f651a3a75a073c2424ec18b82464c76082faa32721bc1e991f0a207) (ReplayFast.packedGroup 6 0x8dc11d835ca89f18e45c4544d840e167c44488870fae1f6c97bd2f702dd512e04c82a8a8930df471646678cd6199a28cc5191111511e3fc849ca88b1e0c35a86f49fe33fc42768fe6a87f15fc981522b82a248aaa1bc0992435146646085190d564f0aa18c25b06c622c419c886ea857026412d816111620d8c19c886f01fd509620b84130a45508e0b1839491bb0dcc46e8e24a8430a9492f80fea83f08ec20b86a70bb12f861be8be104b6231a4e4c37313924f0228cc6d1029e1db43b9887110221462a0ec339076d4b6629d821102564b6452a519b847208dc4584ed9a3363b628fcd1c90a51466e144919aa2c747e497445198a32458c261832d0d51466e13990c8989f466c144908094eb29d4627540da81a2de2a05c2230b5947bea058305060e2c7a8cfd1ef233d4f2e9e5830916e54d265c482bd01624d22a0dc0e90405506604b80fea4db14a49368522a82f02c415e5403a8060c1c1828b2aa8072de418b8afca3df0b6ca01510ba21647baa09c70f0322504639988d591aa06d2a06cb770d6a2db2a05cb6d062e2bd29d2d3a51265500e88282c320e1500635a8b06a74b1ad45ac489d8e1e22749d253dba8020c149ed540196e60c5c57b53e792662d549f1c3cd06ee1e22486c10301b62432513ca27062e0c1451f4a27944e0c1c51753db860e2c929ead3d5062e0c145bb53d595f60c1c59453cf86ee2c0a885c2c305b6442a781c28904e63c0a8dfc70d014b094c05247178e1e1c5a85ed1bf20de09cc85e52dfa65a4b7a8dfc28904fa401a701c29504f60a1c8074d1ba37e380a3acc211168e1ad43ac8d1aa79727849e4c30713614f1e4b7830712e94e8ea1a86f4a7330e9c15d53918372235439b53878a7e1e342d147c98f9203d29b7c64f0d054c16982936f062e0c144d4536fa60a26341838992a60b0c6418e830915e13a3e0b08362808f011c341864f008d39467288319060a2692728c98f06122bba6d0c2070f0615ac29f81e1a70e3a3a023c1e1008e39441108da0a25f025c7354da1812e3682728ce5103c2011c3b29353225d011e0238e5114a148f618d830b144d39460f08e51247a0894982533b829e146291ec32103c239443b29353008e25c2728ce51063648f2969ce5f26d948f60f08225008e368404b8a289f6b4cec54a4a1796a20c6450b40478eca078491e80469e532acc0958bc69c7b1d943b986fc9c6b38d433d8fbd05b23cb271acf2905b23ed2634c371162523766348e3c808f38d4965936f1c6a058c0f083f5008e17d42f885db0cde23749b48bdb225e2e6c40a8149254224cc88892d3021a01ec154538f86324dde2598b2e91bb19bc175936f1c6a078402385f111ba20549bb938d864227129bbc27102c60c849b389bf09623c929b9c07b05493e9616c8fa4a6df38d4965804703c238d42fa936f11ba44ba9b7c37d04b60a8a46ece3511b94d461c086fea05740ac1638f4aa6770c644c55323842208344ce531986364c8a911d2230b3d38d60f08225260a07843b28e2d02c6011c2f887731c6a1bf41cb4e3583c238d402353058132368271ac6531c69429e1858aee9c6b1d9411284050b8e17143bd87791b4238d4044808f01ee030c065815300524e241f04feb969e0c6450a410d821a271a7aecfeb1e6a0b0c7ae4feb85b20b1c80b4e1586122e2a40ac7650ee60e2c37f481386160c844da47f98ff2182238bc3e90da220549f341e18e2e078498283a91026025c51b831714c5204e9828dfd075203740238765242e011c2f887650ee61bf44094da384324c62409d351260a0ea438b808902c637f406e81e100f6011c2f8877b062e38548538b490a7e368c0a58b3f10262a541e58fea9b4714fc99d86531b454dae59b817315294d460f08baea60f25ec18e8a62a60b078438b8099215d4b962b985a4a3ef079c2a9518d86ee0da45fb4c1385ae0b747a147ad8f5a05c233ec56b079e38ca0f0c31f23ee0ea46fe80dd0cde1c5c02385f10eca1dcc90b86fd06362c9404b8a2f165214fc18d8b29012e28bc58e85f30be218fc32b8b2524f6084433e8c13110a2144220807b0cae10a424e918d03c21bb496948138432204c080467d842219f296bc2d91f294a563bd8779077a39b49729262a4db056c27352178f56120c98151f7a206026438b4feb8ca63faa853c7650ee60d9493686ff1c293e4e0f883629d9705241a74c9984160f1498246cd8f264c1c42a451b8d9a146a1b9c21106e5304e3c885a2964716f435d48138b8e17149c64717808e17cc2254373a7ae14fc40940478b8e1c5c1b980991826171c02382c305b60dcc075871704e208f4152824d19320bd4591910d006202143dd87eb16f532662e38047047a1c5c15282a918260b0c16d83730b8216fc3388f931cd603fc5c4910d220a19ec53183071489304e2e383730e2e026464c92210b8e011c16d823d0e2e0dcc04c82a50586326417a82d721ee096c154816318263b2a64cc5c7008e08f438b837301320a941548c9905860b6c2e085bf0ce23e4c07f8b89221a441433d910b0892429c29d8433222f14d462a50f99c62352a7d0c0c902a50ec61d882029f27089414e8da08cfb1e4433e85a29d43054c1af811d823a080a6dac4b12781114e2e385c508a51ba60d1819b09cd0dce38b8047047a1d941b991bf25ae36d475082a30dd2)))) (q (q (ReplayFast.packedGroup 6 0x11c6408c1f062e2d2404c83770f1e466c33289690f4e19a43b98c612222083c06e810310a208645fa8ae902920f2c0958aec8a27144c9af85d58cca05bc32190ae8a2705bc321810d0cca19a40238773190225a44b38c83183e1e0c3d383cd063a0c5c1bb820f141e2d241fc882711821e0c63091110d6a51149e186cf18e650ac5fa416f82de144c993831f0c8604345d645138c86440a261d4350ded05be18f831b0c8604343b2816f098650fc592821901ba4eca261c643063e0c840b7810d0baa27820b7c047021a190c18d831f09864d7c0b741b5a356459a0b7d19b0cd21dcc6108ac112922c946118c0f040e1e9c1e8853d02561ad42b6878511a2234c3eb87dd036a07740b7816d06e201ec4288be889870c8418f8643021a4be44f089e7130a4cf410383d10a7a04ac35a856d0f0a2344469886d0fba144c0da84c3031e06444eb89df0ae64fba321c6650c862944086864314be293c18d94371451297e321866514a2190c19089708c8724cc321810d100a297a542cb9b15662f8c5e388718f0621c252fc66517b524c616d82d91e5d21c6103853d02561ad49d146438eca190c716893110e219b43b2944922c524c63b286431c5a21c43b2864301ba0c6c0869449126204fc90b8ef1151e04ac58349318eca512418d8b088c870c8408687650c864bc44e24643821a4e343328321130608a49808321008e51544e586431396270409f86c502561ad47fc45d58eca4bc21b9c04b23e10436332837314a2043449942f985f20b7c16290e685f34374164912284c746ec939410d8a7e1e34131821106e604344988665008e1db43bc876505f20264044808f261a49c41cd8a851a0e22c403d80dd0bae175433286690ef61db43bc877314be2c0407c80c310de032c014833d023e066c1db86a9252a1aac5f5897727452c0606e85d70baa19943b687730202288c10c8b0122360f6c1d3874905621aa401481171e523f62580c2d705ba3cd252fc0dd0bae175433280470eda515452f8a2326da00a4065833d03360f8c1db4a858bae1dcc19d80c301ba04047ae88c785ea231a52fc665008e51540618a23a7a64f4217cc263021a24c433480470ee60be442880ff072a497c15442f984c60dcc33280470736091453a8b0a84c724cc3b2810d044a101471680dd1262175c2ea86690cda011c3bd876d0ef21dcc29f826307aa0be404c8089011e4c3497480c310de4db40148d0b023e1aa43a4910a85f3488408642638eca38b4112840501ba175c2ea86690cda488404c8089011e0e5c13182f9116243c443792e884c7175c2ea8e6d1dbe0bd4131802926820f823a9c76d0eca1d44241875286e70dcc49949c985b60b0c7e9437386e6288c18f8a4891bb14e452f437386e61e4418f831b021a03742cb866f0a7e288c46e867b096249ec5f3809906e2389408188c50432223455f8a551805237608682eb0cde03ac18d831f06e6288c4e488dc94574b640ee851893930e544e48b9291bb08449c38889118214fc3c88b1d162228ac6da814911b9288e1b9810d0eca38b4438d34f072d0dce18f831b021a24c4334877306e6288c4388a2e94471d94a248a2886e7043449886690ee60dcc438c09910a3037408180ff03d250c21b9ce23021a19b43b2944922c61d940868225080a0ef4a24831b0cde2c1454784b106e60f54580818f160e146609592a886e72a3c1de8b0f28023332086c93310a2043449886650cde1db43b286570f1a14641b9897b14ae29bc18e86cf14c6483420081e704360ef451180bd221e168c68f85cd1112113454288710aae130c26d933b14fd0dce4288665215e14643c68851021a24c43328765241a086c1b989d313160dc40a492d913f50dce2cb86650cde4d9c1b98b9b26d227221b9c6650cde0dcca36451990a2199428c90ae90a33c9433293671e4a0c6c4284f25a20614663328be11ab104364998519072a3c9433289c71f6a3c9428c866514a2165c332866f26d214fc10983f50f1a0d942cb86650cde4e1c44488c117361b3c71286f50bbe0432792c5191f6a09c41b28851864219bc42884b1137d2146190859705d63c9228ccfb517c2440c33290ae86e714fc3c686650cde0bac32b83190b460dcc28c8b1286e714fc3c6938f0632168c0698b13110a0dcc4289446a8db2cbc18c89f0926351b44988099008e466c3d384110826110a498c665008e51cc3d3866512620c844755473925a51c619088e6a8df0e5c90653a9847208dc11d93a8a8db011c7da919b28d71e9ca34c413082211027dac6651ab1364e6c98fb4a6334c647f54a17942e0c6c19089a2a3734a5c8dc537b81321a0c9adc0ff0fb31204225435186a21f649e2490da4be24320c2c383030a4dec15452f7812a4d6c15451bf8896203e24086828b47084c25985a283171bd42ef818a8f6b15cc2a947898256083c1e7856d0f12209c41487d70fba4bda0c5c6cf02920fac3c18207101e1ed444c93d7069e062c8df53a382921b3c9d1546783d2149aa32d22f048e011407f54578ef61db43bc8773253e44e411c823b28ad518e19c929e9b2f0ce41da8d97076d51860fc8102a8bf07e40805457a8ae0d8aa2ec16106c6507c29349c98f1a2722a2dc1e7080950462b69410a6b7497c9bd935aa8b306248d3545783e20eeaa2ac62f0ca9514e305844486bb) (ReplayFast.packedGroup 6 0x6e60b78643021a06e45c880d7264e190c086816f171e144c37b837716e906e60b78643021a2dfc1e88643021a05bc5c78783040e035c3b2856d037204ac35a8b75282602945c38573260505be49980d702de4fe4052416fa6c605bc49941b383d2517a0b7c16f01ae04340d993fb117215642b98aa9153e2a845518783041e0f349f186b50e1e42c20d9c0d702de04342d181b3104e500a2d1c0d7021a2a9496a93da836705bc06b810d16aa0c5c1bb83cd03661d642ea416f81ae04340b793f916e62e345be81b986ee168a0b7c10d03722de41bb816f170106e6103878d0a7e15ac2cf889110564f8c44387db07a250345b68da102560b840dc40d78b5a035c184897085e315ac9f082f1103a0b843ee8c988b5b043406b8a3c87474f1c184831d147d0bc61e893e10317232c9fe40d7821a062c17880d712650bc612991cb04520bc44d489b706ee0f341d189b1117226044d685a38a7a1e221d1c3770eb226b2178d1cb04520c745bc878305e22dcc45c8a9f07a202f4341863f16f250345b6812b0ada4e42178c229063a2de43c191cb0cc62dac106853f0b46224441593e6831704340c582f107460c745aa43a385e204344d242f18316094e1838309137908a611489b5063a2dda114c309060e27920c5c933263e029206bc0a50c8604347f682290b59029608680470eca144c1828127014a089406b818b1611035e01180a50eca38b41b28225024e492c2898305021a011c06b818ba8920d3a06bca8f02de2c1a052c5130612271409386630046492c39485130612043432b858704221e3429f818b01ae0f544c1932b02de029206bd24b0612260c3b2840106ca062c29f878d0422161c33187290612195c0b780d7014b239447489bf137626e4156818f0292029206bc765080a079c331865f07d61db41dc9281137e26e415e80b9223a035c0a485570322270a0c5c66324960c2418280470eca195c3b9818b04a6483420081e9077a0d7c1b089bf130626ec196824d01ae0ab40c782f10ffa0e8a129c37d1ca1062e32f876d0eca0f542008d9706fa238ca2b41278046190c0868fed17b61d94716836524962acc0b78bc6814b1b3c1f580d714f21ffc462889b05e2389437a87130e2a094c2ef8b228047029408685130046049c3b28e2d044a011c0c58397069f026448680fe83171d9418294491611049e18489c4814b008c3218bda8047008c2898643021a1d9405281271c5a49140c583e1069e4b541cb434f821a190c2898023014a049c182876528922c3c3b29449248a0ef471683650eb22c1a0c5c10d0c8602940939245077a1d94716836523862adc3ac8ab0824f0c243b2812703160d94728837d1396084418489b9226227020c5d20d0802086c1f0412786121d948e18982814b1d947f682251c5a10141b283bd17c61d645e34023834a14fc3c68513060a190c08680470eca17341128e2d080a0d941f0816f014a198c09380230d16062c5e541918abe06448d3418b834a0f841ce816f0cae08443c6853f0ad6167c44488c1110a161c5ca8925124e2ed43678e2501ae062a011c76d0cc60d3c32f8023253d0d3e1f582390476246449b834f1241008e1f58023004e24e448d8923057a0d0c1a7c56b0292035ca2c83ba824f0df458340a5834a1d94112840507c20e741de8e2d06ca14fc3c682110b0e0fac32b892f12562f8c585856b2892167ca268b9b1112221409386cf0292204446088990dea4f5c1a7870b0e1a1acc05245cd834a0c24321810d008e1d943b98fed0f160d94995840106ba394447583e10b9a4a7a3c5c6630a7e1e3410885870612011c32b89cb1ca2239c47589bf11ca23a42b5929f01ae167c3458889110a230440c93e1137617344dc86cf031638922e6c7650ee60df419c920d03d20d7a289c10d16ba144c925810d1536190c08685cd0f160dc45a9478b821a1e2a2e6c7650b9a38b41b2878a90db3eac1648fbe8b9b14fc3c680470eda1d9432b877316be197c33186610f160d949068401134a2d5c0f381e9077a02f468f835f0b9a1134a0f855716b5144e086851316b9209e96a8aa88bab4b545504513821a144c3b28225080a0ef471683650ba91e2e0b78b588a27190c086851306ca0dc43b28401241a086c0f480471fda2d4c3b9835d06be2454a3183e0836f15ac91181b68a2704343b2878b104e2d6443692c1077a144c5ae486d93022aa454e8aa510a3084c898482796b205bc5c6887116cd1e2e08687650f16209c728837d241a100410d83bd15521d6455241b383662bda413c9ad15420c6410d8af506fa48323c5c10d034a2d64095810d027e1b143c5837d1fba4e945b1478b821a394237bcb8b16fe05be3c6816e8c87043493e89330c86043495d93270c86043495d9249077a1d94925830b1c5a0d9454d878b16b228ac5ae464392661bdc185810d063e1d9495d864316f24c0ca1f85590ae62db4a068a9f16e2081c1e8812b24d2064446a47858c720aea37bc8050c8719cc086929106162d7495d8765044a10141de8e2d06ca0c2c2eacb590a271d645b141b395ea1d6457e416f8a7e08442b48a2b0256295496c82dd110e07743ed81b2821b1994086864302de144c5318a87063a0c5c4bd9437146d144e0b78643021a0c6c18f8321145e2984a1b897482df144c2ea93270baa05bc321810d0cca)) (q (ReplayFast.packedGroup 6 0x11ba189c60f0efd06560ca8329062626320cacaf1062a264a09cc139026e0fcc95a8203032a4c8254dd3ff00524ad40368300951f2ca44d08329169d2a1e139828521310c0e11b8302950b05540bf4a798be250a432a4a658d36138252fc31d1429295e97c8c2494ab16fc2e48654947f05845b091fd136e48ea512c1ad00bd287611189d78f3e1a22426c79d0d0d1f9699e8bc68e1b017433b85dd052a43e2265c40f08b6213c426801109961f921e4cabf17f20f2460643c187821c324eac2f5125527362b4855b15c926fe08c8c4a925f17bc4974921839624824ddc79f27d126e63718d9a936f184c77e49b58cde4c422a4c5890a9125ce322921f0835237616988dc85d300fc3f742d392e60ba416982e51e6525ce4b98f37059e3d7a4b9c2e712e526be0bb82029313262463049a984ee34b2495c06d125525ae2f7896a85a33cc41688ffa934f28bc0b98b1e848f17d412349a58a6a306a4c4c98914ee14b453f49898a76445a4c2c535167d26062988b3c92fb24445188b390a7e2cd24bcc2e31ed125ce16a82e92031082e10a820b1521029e053937485970b8c1658f4c855f2fc4016805b055d25a67018f031de9259e7ea8fdd09f23f5a4a4c10b09f6296249cc76d0eca11fc3a7492f8bce178484345e98bc617a42f7918292571834135492784ee4de2492c51f0aad248e1418d8e89fb13f428884fb227513f689684fd224923ae13a88ea92430124196491b8d1a1aea48ad20508b524361838af291ff494c5a748eb80b6228601888a1047d23a64678033246d1dee11d877a91cb00f428888ba91c700c404248d59e2a45d482a9155006631d49ae8b7a918b497416d8f9905b249723c2c785118906e653281b911a923767c590f7059a41523c2c3770f09173653185cd1585235646e8a6091a32fd41b48a86919704ac4c443c381863e821e0c3c107860f3c55e43c198020f0457548c595720da451248c3a3f633ba460c56d26291e0e3c1853f2469062e0c5924690574a6c2ec48279056209a44ccfc505da3f3a448c7d3114d221e33d8679233920eea19883b182122163fc90d890770c445bf482b90760ca4415477b8ef600a2438c933137a0ddc4b8483b90762faa429c9bd12660dac4dc4827939a209c4e9485190a225cc1bb8371139921464f2897d06d2275241dc31516c920ae1888b68904f0c4c4d347ff904e1ffc4d74827904e0c541888c1a904f2dbc1948b82903b26b44ed831313f51ffe4ee831314091e3e3c787ff184a0c445c747ffa3524a123c7c78f14291ff63fe944112ea0c4c4b747fd94c625ec1888a448fb7290c543831512f11e3e8d489e48f17058c6e847899eaa0bb47b24785943e0dac50e477b8ef61de408c811c8e6f067c8d14715844e4c4a1d2c3a510451c4e1af829d06c51c3e3c783f88e1b2b045fe83c918451c2e29f853718e51bde305843c8deb459c33b91648ce319c433d86771e3519c678c86791e39197e52b836b14c5190e8c68ba28bab3c4433d8679233117360958c1082bb057419d45ada84a47e22d1c1e928c1144e42992b2869f179c6d4416d8ef61db43bc876502d906163bd8779011b02ac0548202804702340118fb50046023472840d78ef61de43c294171075008e011876525e6008c06b92c9008e008c0468673012e0914897831b061603fc57b8af309624b1406c816f030a467a06bc023011a025c06b92c71616094e1828b5e830b18bc24094530ce105be31c82bc81af008ca0c8097237d023606b808d02de0c7418f89c682df1d940119353011a3b0406b876500464d4c857808d80461d94979808c82db4a24137408d80460254963808d063e0c1c06b8b5e824f13ec46d408d8046023404a92c6811b05b401180950eca4d4c5b98e6b0eca008c9a980d716d6049c338862f008e008c0b780d70eca4d4c5ba84b10119049e0118095008e049a0b7c639269105b63b2802326a6035c18582eb1fe5049e306942081af008ca0593630cca1d940119353024e08a402380d70136061206bc0d70cc21994023809b054e0aa4086c26f0026473206bc38306ca19943b2935302da043406b416d8eca4d4c12941278046011c97b8765008e1994011821f07060d3a086c127063a0854086412793522de45b2885116d904364db89a7226226b206bc9b1063a4f2a011c0d70046043451e830b14a1035e011810d01ae28a41828a3c81af4dec06b40a583ce4b8a046c08d233d008e052810d2522008c05281271265008e0b680a502de0c143218b0b014a190c0868ff30a26008c49945138eca144ca1f80d68a2724cc3b280d71c5a0d94a2480a50c862a12196c1170275009e013802526824a7a052c0a5126506ee642904b058a4082052d363014902368e6925f011a03fa0b6d32701ad02960b6816f060a035c08681bb014a22e455b87830eca38b492293fb0ab2089432f93af077a0d94023876d07c2144c341863f0e6e2344408832d242e14660f983ba865b08ec1968ecb1556230c19c88ff253d144e35a8ab0837705b40b78307060a035c55792d5160506e629f853d181d05b606b93f902de0c1c011816d07a22eca0b6c0d7004605bc1838bad060e2e9c29f878d040e04ac52a85690a32222444381dd0fae1f6c0b685a3037505be06b816f021a190c0dc8aa7171e1d94a1f851325aa37f22d1c07b23e5) (q (ReplayFast.packedGroup 6 0x11dc25f8af31c8a142c75d4af38bbe2e8c2808e489097177c2c58587090e2df43758ba319d638ec5b3884b108e21e441e885b16d2150c5bd8b770a1213bc0b18e37195234947208043065a15ec2bf8b9490ef177c241847b10ee2e8c724850115e521de7228b731d0512fe25d80050bbe12fc7228cff01e22de225fc4bb000a177c5d18b6919d612fc43b4b7d9c8a33fc5cb8e82897712ec5fc848108e633fc7418b67108e20f442d8b77197610fc5be4b778b1a161c5bb4bf99d8612ee002858d0b0e2fe45fa85011d9a11fc2388d0d1d222d9c423883d10b62dec25d8e7501de10fc6644bf9890211f423980050b1a161c5fa85011a063a1c5b38847107a216c5bd84bb1cd203bc21f8cbe97eb0014579c58d0b0e2bcc5b44beb90ba21da5f4cebb1d5a2da4148c29109a52ede69b85091d752ed6280850f1a6518ce31985d896ef03bc25d4b738bbe16342c38b770b1a16242c3800308b22dcc4234b9780722d9c902841e897f21742c685870cf603c425f4b958b1a16242c5858718d610cc6204b6381823b6a454c62716c622a43224b918cea16342c384b910c61fc42db4b878b1a161c5b184b910b6211a5c0c79d0dae1bf25becb7b1cc92dd62c6858708ea12e4741885923c62d8a5b4c58b0b0e35da435c60516f61bac8f08b9688af109422b45fba3c617ea22bcb6910d62dd422b84771c75115e2fa8d5d08ae393a5bacb6910d616342c38e5516ea2e0442c8b7c9703478c5b184791c752dd64358e5516d200142e1858d0b0e122472786750972217c43c8e450b16161c37585410a1213bc6928cdf1c812da64358e4f10d60014724858d0b16161c72286eb0a021504579c87710ba2da222bc58d0b12161c33d84b910b221848f188a508ae16cc43d486b800a176c579886b16ea2e1c2858ba31702106a5c3c5db17463aea5c0c83110b63b0c3e0c58d0b0e1f025bac5f50bb616342c38b751946106c2858d7890d72bcc00285db0b1a161c5c8886b00722e8c20f883110b612e433a8ec30bea35ca435c0050bb62e0427c84d310d620d420d4b81800a2bcc5c88b95090600145798b91172a176c2c6858717462e045c392009747162c2c385050dd6106ca1d85409703176c2c685871702106c5c3c83110b62e1a5c0c58d0b0e2e045c3c4b90cea3b0a5c0c5c30bb616342c4885910b6478c418841f000611645c38b80972b176c2c6858719ae17d468686750972216c418841b0a0a33fa5c8caf30cf613625b3c58d0b122d9a5c0c4791a552bce00285db15e62e042828ebe970316342c38b8108352e1e282850b1d763aa466f8e82970320c442d8b7d8cf212e2160c5890b0e0b02579caf31dae17d46c044d38b12162c34684d296f316342c384bb15e2106a434c0f910fd15be2c4858b0d1a13d42b7886909a515be2c485870e5613d42b74b6f815e00a2439c0ad00510b06395856e8523219443940059dba00145be8cce800b16342c38b87058238640028d4102ca218c3e180f30522020a160cb791cb216342c48b6f10b20b048f18b811a222e445b38e94972311cc77082e724aa36225c0c4811dc22d8c23a8e9496c716342c4862708ad0b061388edd1702333c43187f10582370414c85b71b110b0676e8861114a218c3e180051a822e04667802f16f2396402d860700fe0b040778b62971b01fc3e18862970f03cc25d4b819dba2df65b7885923c22de472c8b7b087e39e25bdc58d0b1636525b7cb6f1db92de60028d41007a16342c38edd0bc22dde20f8b7590622dce42d8b6896e30a346794b6781461162002c0051db91f0633a84b8800b001472c87c11d2a2d9c42c8b6f8b1a161c5b4c67b09712d9e2c6858923c6115c22c862701462d8e77084811a211f060028e5908e21f02415c11700511f0676880051cb20144208858d0b16161c3e0846708ca117c5b18951185e30e48e48ec709d63adc26d8411084a20aa5b1c0051cb201442d28b2315a6169c3b0832d23ed1f0676880051cb201442c4858b16c63b1c2d28b2315a6169c3b1832d03d23adc29387c096c72d8c77085890b0e3b7433a868318f12d963d185a496c700142398e5896bb21744514005800a3624579c58d0b0e328c26c883110b60c8425d44d98b1a161c57940058b1a16242c58587046a013c5b18d111dba17845ae8ccf0cf612e442c885b23c2478c4328831083e000c00291d708b239e474a841300de02bc0148117022a3adc6fb869509b12d8e01c858d0b0e03c425d885b10622f7476e4b5d81e616342c384bb10b620c463a8edc86631a541984b5b8f3610022fdc62708b90a5e303805b105e0a5c8e793aa80a7014c2fd91cc96af4c342df932c8d9b12dc25a8bba842b08543664b5387e21b643bf4b3d8cca2132591c2230b4d2c7e182830716052c460238686961f40ac16c82c31ed51b7e36f852896130ebc9d34b058d420d02351c6b512651a7e351869f0efd2c063d292e095fb03848f34af3994612e4578c85d10652bb634c86970efd2b9638f83ba957b0edc09187270e46138255cc5930b2216545db8bb9098a2ed255bce0b1c12080a555c6d50da61762554c79d25721b4c35e86fe954f10cc91c8aa583f212b2551c7a30d0d146e0a585370a352a863a681d290771af440d40858dae14a2041c0850002020a0cac19515f2267c1888b26903b20ec40e4a9d8c66) (ReplayFast.packedGroup 6 0x15d42d24417800a0b04360879f25c910462a987610b490b062c3858d01c62eea0afc04116dd038e0af846b086e105c208815f0eca1d8400286ab0eb6077c0ed87570b16161c0718be508be331c3a187fb05822b843608c7718a607ac0fc94270f421bec0c18c19052229f2232c79d0f2e1b02071c41702be00142fb85f108961d943b0845f198e1fec24480df01c64eb221bc883082d10d611283fe882f16242c38bd30b16057c3d18589086a31b433c8005086e17c420b443782be1e6421b86e708221b04002443782be10d42c4858b0b0e31ac3cf8c6e886b11ac0af4411886a104421b44578e66209438744378b1616245e6441182be001434d87650ec610cc2084435800a1a6c0af87650ec2117c160c4a705821fea208c52b0959057e0af84110b12162c4418bcc882f19ec76b441182be1042148c3cf0521057e20b854302be07ac3444417882e117c9cf441782be07e43b984a50a5110564688c1e852315b45eb88c082bf00140af93a105221a6c219852285231dcc219926c834310542f8863282bf47143b6815f03e2117c49284a882bf1dcc91c400582be068497284170342057c1488457000a16343b18761284a10d42698b2315a6169c0f381e90aaa154c94d852909b610ec232852508da12fc21b4465929e1192269c15f0ae60682235c7650ec62a9a20bc1a102be16342c5841708d61e7c4418c3c88d70684972815e882f06840af80050b1a162c20b846b0d6a134c2d286890aea07ac8e28c3e89a7001423586b50342057c2c6858b0f321c92235c58d0b1630ac21ac1a11106057a20bc1a102be1d9497244118b16161c5e741a18b16161c39581a108662f3a0d0c72b000a057c0d084110a4a162c2c384a709521dcc0fc9239179d1046395858b0b0e134c208872b0b16161c2bd44118e56057c22b858b0b0e105c235872b0b16161c26941a18e56057c22b858b0b0e068421a84d30822162c2c3846b98a6136c4ab846a886b1cac14881a1000a10d42a0457b8a46314a2a0c58b0b0e1124269c43318a510d62c6858b0b0e10fc9dc8ebf1cde3ac42698867107a21d42168f0b0a8217fc6db86ef265a0a7470841a18cce001422b815f0e5610d414881a1086f3afc2848d3a8343117c208858b0b0e014408b857b0f8210cc21b895d00521c840d0457b822e01442bd81428ccf0014148866705223afa21ac72b02be10d4335845f094d199e2778eb088cb11942ec446d89ba136c2a785d908da00a40288bb5176d149629285050a0213bc724854f1c81149672284f90a163aa42a78eba88d7199c25384ad08d607e436f85d8858307cc251855682bf16342c4858b0b0e057c1608c6b18822e54291c5250a4607e43b984ac858316242c5846105821cd463844c393ae1b5ca33415f8b12162c0af84c30fba118463847dd82be162c2c484c30e6b001439a879f18de1ad46284735900a162c2c48c170eb61d5c2d293e925e215645008adf079e21ac3ee88d30e6a0ca431f868318d921ae2c4858b25e629ec0ef81db11823142261c15f05830a44002858d0b120b042198bb888c31e642be85a4858320142c68589058207a40f58223043a14a40428773095a30b46038c4514da2b34095853d09850b064eb86890ec61d943cc8529154a16342c482c11859057e2c3858918b2115c00285870b1216346208b9527722e142c58c6b16c22fcc4b18417176211840fc811b2392057c25684e7084e05b422191a100862d0c1278fc288c31b7c91c87730db6129c23085d88a5707e429547c1894e12a43b68bbe8e5b068c9aa472b8b0e16345dd4725910630fa160c58d0b120b02390c7210e4a17622b7c6630ff5130e1bb875d03b6078c3ab84c28a8716242c38bd289b3037c25644bf8032009409e44bb8f2e1a12160cc450d6a311a148c005097612fc33a858d0b0e0a445c382c109b2150c5bd872b107d150e71b84711cb90b0633a858d0b0e12e442c885f23c222045bd82c10a02399226cc5df1d7621ac7344291800a12ec25f86750b1a162c2c384d905221cb42a1856f1d521bac28084b917d61502148c58b0b0e391472086eb09de0a442a0472d89b212ec33a8b870e5a11c4741472d897619d45c3800517ea13bc2388e7e8e57217425c45439d763ab42778be889b3001425d84bf0cea177c2c6858709b21bac25c885f10b6218443c88ab114a2da430d86230a0216cc13886450e5a150c21f92550e5632fc5c88d788e5700142ef84bb0cea13642c685870972216c45586eb10c2229430d85b30c4609c425f8b8710be21e4322872d0a86495423f84711ace0b9c67a45438dd6162c2c3854302c62da428485011c9234943f18e1e89b3001425d84bf1c8a136467f872b08fe3aea395c005097612fc72286750bbe1cac45484751d05136626c8005097612fc72287c1087e32ea3e0c005097612fc722867516ee2e1c42f8e8311021f042388eba8f832ed416044d9800a12ec25f8e45082619d42c6858b0b0e014408b843f19762e1c5ba8b911d0633fc6b982d501de08d46ea863d017200a421d8437057a49544f59437187112fe33a85df0f8213645c38ba310b2216c8f0883116f6480420d9243119e13e4015803919fe3a0c20a80af1ae639946998cbb1d5208d408b806f005112ee00285df097612fc72a8ba31d85212e02580ce897f12ec00288771096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x474c41a88af10721f1c41791e3217a19ec6a280050c7e0c6425e84c10b2e166c2cc900d0e9a120c23b8f3110d600e40518495017e069422e9013193a0f84396858288bb1bac30d85b30b6a180c22e889d0d6d21de21f8875217a3b641448273194620c442d831b06320b642608f570b32120c86747218c6a1c8243ac875200609f48304875851209cc859486b90d60a2413990b890d741a413e900490cf17aca16482b94c614fc60f482584fa3d1a408c9e10a662772405c1eb06011f769018a0e8f9b484c84b475d882610e40ad875c8f83187430390970dd64272199c68f06651ed689f90970f0b178470647718cca104c0a282fd03f248cc31a875d8a4e137c2ec475b807217843038dcc8eaf267429f896c8e871cd47ff827d207d1cd61448a868e6740ec2368fac8e5f40fc375904283431a6c0d0472ba312370c85d472581e23e6a390c585057602c418046df89060752358c31b12d51abe5868a9a8d3319e47458f0d12d51a464db91c7156a482495b4685a0da19ec83e466b85260a1483e46679eea0b6481e4633a3f6482230bcb0b0f4a008c34345c58a6e052c3d6851a8b1b26ec50e809c8adf198c37b430f81360502174c683175e0c9c18789bd05d22d522a0c0dd06010de606f856e82af055c1a8c6d70a4d0ba61748baf01323882174d2b10cca2cf4269824d12662eb42c6807b0132025c5818a4906f214fc1748b9302921b3c1a842e9967a24cc33284d3175a163404b8a490a7e026458183790736023c03d92e10f2e2ecc341920f227e185c2a0843f224e40f417491328a8324cc33284d3175a292429f821125624c2406e891f0a822ea40a593c50fae22246d18783155d150625f85410562351a2c6d2e10f2e2ecc33284d3175a2cf449992b1049a037408192c501fe081410c8a49119a2abc3c1888910224f5c5c9857316060e6c9ee458b8c6a21ba0aac15523b116261de82d71b7915f63718e8e8af71d841fe87450f9910de8a384371ef50a4614892b68aef42dc30f45758d36153c273457384b60c022a1c38927e5150646192088a5717042e886c88a4b149404d8097131d14964b880991451148e5128aec89fb164c9c244db81ba368a269c0dd0f561e8c9fd84830d0912fe0b086e324120d8c12d839a894b190c545446d808620aa19fc01f00360d1419f91fb0b9647f48f5843c88d71e9420044578f4a38b221dc0dd1162479c101866d23b110de16a90e8882f0e0436c8704866313f44b3410f821e0cc2208c487153a123a1f7c06f2716147c10143cf860237f2181c23906050a468fe91c682b31e741c28704823b0fc40ac811d048f1b641af41f5a71607420f6c6911135078e0f18e5303da1dc41708ce883db078c72982c91b8d078e0f1836f058a371a0f1ce1d06de371c1618d5b07de07b40fa83ed1daa0f741ed8d8d154107860f08ff5230213ec8cb41e19fe2141c278917e83bf16ec2da81df0c361ab4357897283bf16ec45288a3106e22b420d86b10c8906c60d88cc103c235ec3bc82010ece07bc34381e3048e077c0f08d7b24aa48bc2e0872f0909091e3bc87670d0e07846bd81b11982011410081ef048e078e14d829f0602483404c91ca83bf3a7402f867b0ef21d9c34382010b1e164c0f78d05020203c45078a05052227ea0d8c1e11af6053401781b100f6077c02f80551d3a1de4100876703de16442ca8687020619ec14a80f313e223d447c807f14161ee43e187a91072229c2288c751a46078c74442c18176123a148c52d1d79078e72584731d9d06c62c9859500b601740d841e183c2289402f827703c625ac72541e3852212040f141e183c20b0c6ec4223922a328a0f0c1e103c70b6468241e183c20b6c2408ece83c302b40f18e4b03c237bc1d38585052107861118ed303be0784148880b0b09088e02f80371a0a088c148c2db1d9d088e02a84811c960ba474e41e385ae38a20efc10b0212077a0f0c68f0d1a077e6f794151d5d076e3c381e082bf0fcc336877e81c74a7c3434005858200140af80e30ae610dc2fb85a70b4a079c3cf8ba50821038e002815f0bee0b04071875b0b1a16240ef81db0eae162c61b81e3185a201460386ab0afa15fc6238acd04460a4434489d714da1d8c360869b24cd057e160880501c60014355875b0b1a16240ef81db0eae162c0af8c37180e078c2ac8417188e088c4eb8c45185a15fc56683cf0522504422b8a6d024a0d940ab9298882f15f41604223844629b410e8acd052230b20f1c58d01c616241608805180e169c2d282270f4627b41948c4282bf0b0400284170b8a171c2f881e308da079c0f48223094a169420887630ec2155423584dd0a52123c225843b02bd12962b982c088db11b416041e38582078c236c5730b4d078e00280e30b1a0b04252844b00f6201455f858b15961aac3ae81db03c61d5c0f38223144211b48fe84c30f0a2b446d2853d159111b62c582c1094a038c2c68acb09ba15cc002841705821104225806f0be2171c2e285a50ec215540af848e88d70b0421b880501c60014355875b0b1a077c0ed87570b16301461f8a6b052230aa20bc2c1094a10dc40280e3000a1d6c2c681df03b61d5c2c5841708d630142368aca894b15dc569446d987e30ac355829114d62874362446b800a1a5c34d86990582149c0f887b4882f0b0420b84378f32) (ReplayFast.packedGroup 6 0x178400286070c3a229441b8d29061e02b405580a91c1a107c176803d1bbe3f4c6f0817502810c3e2f086070c3a229441b8f9d008a106c41685051e5e3e9c187923e84a310fc0378413071a094487e823906663e4416c833520c5094621f838d04a20b0c8314251887e0e3485a82ed016e45f433d800504a20b1c7c84251882601bc11a8045005210fc8c086831cbe2be404d829f148a44ac0b486f31fce09445c7438d816e1a0c002843f00de104c33b82db05c20b241c692511ec208d4022944324b600a438190ff1cbe2d3c04c9334871b10fc037841304720ccc79c8335808a4cfc0144333847201bc209804110e508f614f94048277031409d40b7816e08f468e80b700de104c0208335005208e41994335815a0cce16d824f8586443205bc005087e093c199833500c602dc05683ef08ba0e348c182c921f5117634184518136025c44a43ef815a46641649108871b02b400a850702823f441648ff684f305d4490406380de104c031823527ed02de02f8015071a17541f78489017202dc228917b1d3e09e428381751de1114633c82c7221909e68bd850704f10fbe7d186791f2d0e363418489091e02e41c6809701321eac6198af921920bb4884438d871a26cc57c822d0136291429e85310a762e3c5c18b8b0f3e1b5c26185750df90e36657838d01e2271a1c6cf5705da3d9a19ac063087e01bc2098235008a02cc014433388260ccc0318235008a4ad2199c30100c60114197c0472399093e127806284a34df4381424f84a2093a13cc1411de1094612183210616011411a8413252e26b414f92b506023dc4011424f8d062f1a116c7252311069e04c8b3680c7421c03784130592347481380410665001621f827100c6069c76c90bd10ea07b4002832f04f209cc3a1822d049e0942199c0ad047200a2128c6790d0601bc209895b2372023c01480c31a39093e21f81a710ea0ccc031892f1db20014197827304f21d0c11681071be2007c0838017087e069c43a8333007a42f403181ed125e3b64002832f04e609e43a1822d083620c442d8839045e19e4204868304e201bc04e80eb098212f42cb8491131218ac0ad8351024213742be8c5b17de093c1288b7f0022037422883010c6e21aa199c43f034e21d485e806303da24bc76c8005065e09cc13c8743045a106c418885b105e21946bf805f0cf21a0c138806f08263ef4021817b013a03ac2608597066641dc19a811520621df428a8988866b3ef44ad813d00524fb45b143338086104c08b832d12b6262410c93ed07dd08b6276850720ee08b47de432f800a069c807806305b607b2002c27d034e0a2403181ed000a0b7c800422d822e077e0218d08800b069c1498743051209f421f88751db2001428384ff1f52317c8064005887e069c43a90bd00c607b4497841b106622b441891d304fa0a2476c81df202619e400285bb0b6a191430d87291b95001621f81a710ea42f403181ed125e106c41988ad1062216c4178865020a09f41448ed903be404c004822d052619e4002806f08260c6417082c9098212f47988ffb0b36166402080ad04724034014888f0e96073c08391f108f20f8407b886b073a0e9c08f8627092a3ff48048645066a135438b84d683bf09f4004822d051219e403784130a0a1bac0ef841b106a20c445791d310b634e435b861b05be403439485ff20020c6417082c9097a3cc47fd84910082073c0568239087a47c41f08029111e056c07b938883db07b413e8289202107b6843827321a9069e138921c80c710fc03181a71db221d427684ff0a0a07b413e827320ee420c64e908883db07b414490c3219e327486b41eda026402464e900c834f09c4907406384e2483c03141098f3a038a031c27100de3b6485e887708ba09e413e874300c60104084902705da069c18d831903da0cbc04e80f90906104c84185a70b32245c9ed8b8b07fa030c9b786490d0e00a43b9875d0add0cbe04b848321062c8c2cc89b083db22c496882fd0cca008c1c683a8834f117443b827d04e23b6485e82790e86018c0849027058a414a084c0411afe017c037841304724ed4056858b0052066c084889b03361a4c1809281008e0cf43d34109815a223c24190830b4e16645e2406388ba09f443b843f10ea42f476c8f47007203c420e883110b6018c841859906361302031c45d04fa21dc21f88751e8e00e420e882f05ba414c1639027047204143a68063002a010c2c293b11f7a0e741d3869320620bdc084887906664222031c45d04fa21dc85e843f10ea3d1c01c841d105e20e43e382dd20a61d34418885b01e209e43a18409000a3b640378413065e00a404f80bf06360b1c0d284bd0982409c2cd859d0c6a02e4058886b092e12543498063191a3ef2031d399206204146be822f034e04243d4806304a207940f6469386020514023945483db35f49cc82bb20620e7419a869303d90cbe22e827d10ee10fc43a8f4700721074417883905ba414c0828409020e007c13e822f058e409c2c2839d074e40c419782510022028c44e445d90ee10fc43a900f0bc2106c418885b08ba400485e900f0cf63b6418c82dd1105227623b886a913707ac06e939d0dbe47c2441c4c11e621664241900c88bb10fc43a887708ba3b6243cc6350be21d2432a86870f3a1b1222ec3bd201e178420d883110b6)) (q (ReplayFast.packedGroup 6 0x130c90e809b24b6011434192a10a361c1c8e6451ba43a026c34184c3031e0a6c001801f008a472c24a91cd00460bf418085bf0b8207cc0f581f924660afc28986890b4e1d8c3b087990a4e44741db857f07c5144e3ee831d1055130e92d8045099d0f9e5ed853514a1063e92d8045099e011492d921d01360a6c00184c3031e201434191cd0c561c1a0c7c683138e2944402801f046a1a0c214841317b6161c26792a113722f840598935066e1d8c906821b041a2acc4998ba117a22d7c1f3818f0296146c06887e08987130c267c24b0e05130e8e685f9093f24cc24bc5d5236a1bcc9e686ef1ac10c8e1918a8e864b085c09c818286470c8c193832513c90c8e50a83231849125652b92f914bd107e4fd841f166d118e8b884631fbe14147f244638a0e14248ab445d860247a43b992670ded107e1918c10874310cc8fe848f0912153c81b430f9f0a45848a7916d097a17845788d2884f3047c128c3330201078e8d586f4839b1f540b8413b8a7214b45a040b78d062c2a059c025003e005c9a640a9a24a13bc89640078006001421f80b3016e001c09d8d28800f02dc054841f007a0734003907f1f7e13b408b9078800f00f40008007003e078c276850504a2045c7d48fc11c1a1a6c17582ed1f560b7c15e8faf0b82133a12cc099012e28da128d0091f6e3d0430381cb022a1874816889f239e09641a48adb2075078e204900b1e863ee43038117022a1874839902f113e1a54449862708f2419a0e6c1751f7241ec08b928e82eb13b427f9075022e3eea05bd06320ba0b8479c80b720be140c94781171f6102de6af81e3003e0b7c822888f1a7e073c7d893ad09e203dc08f905a8167001421f80b7016605d4170906282eb106c09dc2e1106240448e98dc2816f4164803841b0c0e3932059c003003e1a0c002843f0152106c831905d20063ce4303861d114a2184164901b0166417c2cc84c1016e18f424240b781d60b7c18e93ad10de411456983d3183d02ce21f801f166e026416f93ad039e4112054c8311066474c456861d0c4616cc30386e720164044375864520261ca43624003800a02dc12885e1015204ec33d817505b60b840e6841b000a02dc128813b02ea0b842f082db0cf602cc05484ff00063d1480683331c1a0bb4812400384a202cc282850709da04ec0ba8005016e1784054867b05b60b840e69243000609e47988f4b1e823c7c3038575280e187479e85450bf6227a13cc2510166141c0ba82db01520ccc16491a51f55073641891d3059218743038f3106663fea0bac0b7027619ec05482510bc200140ba90110c0e187445288371a523d24199902905da38320bac0b7027619ec12885e1000a328c41891d305b20b0c30e86071eb20ccc848413b815202dc12885e1000a04ec83890bf0c0e073430e82d902ea0e820e6c8a5106e09e40bac333233d04ee2f080050cee0b6c80386070c3a229441b82c920420ccc6948f3e8167175405480b704a202cc83f82d91f3a0ccc88540b38bc2001416d82e120163d0c70682ed0666408a054c0b3013605d4054841300de08d4022802904a202dc002843f066a0b8433b85e1039a490c01e830f1c1a3d5409d8fc4861f1e24062813d1131073633b883123a60b2430e8607211d02ce0ba80a9016e19dc209806f046a01140148683000a10fc21480b3039a02740618489091e04043d5844d0172118c2ac822516920bec5978b2715f2144c24f41cd887e104c0378235008a00a434180b3012e0e3417d889482eb02a41288175016e19dc209806f046a01140148683000a10fc0e6830f169e02cc22e80970f7a0e3417d819488bb02744dd8c32861f178433b80050c46229441b841b0a0a13fc276882d2486218421f809b01320c3c706845d0a7614b44bd8a7f096610cc537445d861213021f7c60f0dae10f2187c6411eb63f24863892121a507360548251016e19dc02286f30dd6487414f824b0bc2001484e87c11c1a2294176883721d234a41998f7a82eb02dc0ba81cd21761bcc3759095047a43020e6c175016e02a433b841300de08d4022802904a2178400286070c3a229418788370592073437986eb0a0e0e347e691071d4643821c6c43f066b0ccc99f4175816e02a433b82510bc2001431188a5106e05d416481cda2020ccc6948f9482eb02dc054800504a2104c0378235008a00a421f81cd288619dc2f08623114a20dc0ba8d291ea505d633b85e10c46229441b889f239e122405c841f007205d48ef41cd84a202dc0548677000a1784311830f0a0a13fc283918f1fde073416f9168861f229441b80b704a2178420d417585da3d8a054c41300de08d40228029016e09442f08005015242fc8c5860702ea0c3c30f889f114a473c41b8279015a441417691df288610842829194861f1bcc37591b5047a46520bac0b7015242fc303918b082601bc11a8045005209442f08683000a1874452883704f202b472f8175220a1bcc1769137053e2be213cc5e11a523e620bac005015242fc209806f046a01140148683015a397c88282ed15f22e3ca21829f0e0502a6209806f046a011401480b704a21784002867b02ea330c865830f0c46229441b8d291eb202ac0548278861f1bcc375909b047a436213cc009083620b427684ff1f8e431413c90d082eb02dc33d841300de08d4022802904a2) (q (ReplayFast.packedGroup 6 0x90c52341c78156090c0598a470a49056e04c8243026f1a0c8e541179d1617542ba83cf1de102ae12880ab0132090c34187e4815702ac08b843f01661c0c128809b0126026422f8137049a28949c98f7104860094341806f082636b412d8b0d00524eb49c5821d0f2a0784219815b094213741238485038e073c10182f303860be2123c52b08dd078630992b709564c6c23c8a6503c10876381824d144a184c9c98f710e0a2bb436b92b709564c6c23c84e103c3078416d850c82831e7c97840ab8166288c128843f0166026c04c845f026e090c34181410f3e02ac0e1825b10390506381824d144a3dc49358b53038502ae1218f7104a2026c04c843f0166024c22f80ab082601bc0128029028204dc3418dad04b60f9c20a41418d061ff41c68afc8157045c21f80b30e06094404d80930132117c09b8243004a01bc209801f01564e2c0a081210236091c10e84330dae1374382879506810f9e29d91bc868314ac99c421d9b7e1c0c1268a250c264e4c3419233040608745e381c3068214920e1cb9b14a20da45d7414188be1a0c8e584a10e060934512861327263dc4341825b24660504576879f038505067b891e709421a0c0a081e913ae070e0e18bef182229dc4c483690a49070e0e181e086830f9c53f853b18e5070e16d82e1237a3d042768f388157045c21f80b30e06094404c8137049a289430993931ee249ac12186830156275c3cf81e703d207ac3828aed16a6169436b8dbf0956479ca17814182461f940f082db06820e9c6de411784a2024c04d8703026e093451293931ee249ac012806f082604fc0a0938b003e045c08a81110942091c95b8dbf01ce1fec55a81c30c7a0edc15f445f9d161ac42ba43cf8a0e4d82128c2430d06119c0ab8137238e26dc381824d144a3dc4037809d01ba4c3c1e78219023a09421e7c137136e3dc40378157013a0374381824d144a49ac8e38b530f3e117a0abc2430d06025c1d44137804a02cc037841300060a8c00b801f0b1a055c1e78151042e04dc0c143cf81660a8c7b882430d060f3c05982430546000c00b806f013a1a0c23441578006005c05982a304861a0c037845f03d608040fc8157013a11a606e8dfc82af000c00f80b305460014935870304860094341806f0826025c0c1819508da47d40ab843d0b7e172c307849f02bd117e22f8025846e0094001445f9ee202ac22f8469091e3dc405582430d060f3a272c6830baa46c429244a182b60d42247cf7104861a0c20989b7238e479c31e83a9057e023c6a38153048d11a67b880ab08be090c2478468893f1e54364448f8d06184c1e744699ee21fec1218683079e01bc21e8413238e0a4490481210052119e04783a888bf10fc2098015003e000c30989b721ca0576586933f23cd02ae38180b30546093451286132726090c04d8099045639cc935843f082605740558795015e1c1423487730db21b5c2558dbe82bb02cc15186131ce649ac381841302ba170429587950e0a1b6436b8dbf136a4ada0bacd29083620b47a384ed1f7a05d4490907682bb026c0ae419d8bd224bc83185dd20c102be35e86bf0bb102ae00f819d015e023405584850b06155c28f927e833b123c24484670b05057605982a30c2639cc04c8093087e01bc2098029033a1764555883b02ba117c6df931b093d0676209806f012639cc014870301660a8c1218099087e1afc0ce845e893f160c9d6848e88bf104c95b86d72392149c26e85831511067693584130866117c24291eb0b0636fc0ce81530aae1394123445f8e060934512822b0942128c22f811d0b0636fc2478417a3e2479a121c0b300de104c24f809b012639cc15186132482090c38193d90f4207ac20084170e0a36fc3b986d70da612ac8f392b701722fb401486bf043604fc0f481e707c20e9c091845f09c1161e0f591e68aeb15d433d8ef8848702cc21f82431d1617548da89330de615d416d8699232115d68bd86792305090e24f8243100a02cc151809b0d0615d431585248aeb4a8412d8fec8a9f41f437690808a4b450416d903c89872c349d6449f848601bc26180050006005c04e82210f7a48343cd86c50d06127c58544c3a38e130c3d084168987471c121880501661a0c03784c30ec61b8c9068221013a01042678524898701bc3099241238e090c1f680b30986100490681e904420d7c04e80170082346c4ea83a713d1130e0378613248226dc12183ed0f36130c00a80e1013a4fcc11081551dbe080a292cc670cce146e3358b0a89871a0c05988050486130c0488041099e2c2c511862b0cd5133e021809101663a2c2ea91b51de20a140b48a28898701bc3099241238e26dc11b8413013a00a40a9822123aa060a121c80507da104c0478099044a38b43b187650ece1e6c3d08243046e26dc8e380dd25d24c3c5868ea10665090e04c808f012e03ac0598683087e104c0028003003e009449a82430baa46d44be815b0a4e045c77881690a49090e04c8259169e2d245a88b130a7e08443678371168e40f49b091268167090c059418f8a7a2cda059d25b008a08d4037921d01360a6c001818f098617548da80b3099e291a059d1b5003e1a0c20989b9016624d408a860f1de210f40b491f50ff9130e0c7921d0536000c00f925b008a08d4341806f0826130c4dc89350c1e10f48fa91ca8987) (ReplayFast.packedGroup 6 0x309c2e68c1100c614ec465874d1fc103a63c3856b031502ce0598c1f06362c92059c317063e2d22055d2e1167a1e043cb83df01660c5c07483c115262d340558b1681d30c5c0748a9914322a5c1e6853f0293413c16c8f8481d30f2c1fc88291046223440c80e9147605cc59d40e9a48e28b43c18b1a816718fc07480b314ce287c52d856b07a2062a074c3c118462b045fe818b0ab2121a059c0b315222b1c55d8ac5078e14fc8b68289209d02ce0b98c150c7e15ac1e8818b17f502ae1d283f880c700a45b1813c804b072c569400796120ff43bf40038d06001c6ac80b3004a467c4628333000e02ac1f9806301ba03e4001824d0c263a3446b8203023e066c05bd11f0521009600380ab07e6018c01280b30d0601bc20980b7012e023c06e80030c263a3407484330cde447c3fd8ab5017200a40cd886925d21c548de8d1d0cf6052418b8a63134a307a0a4c259130a2d22074c0ab016e0374001861300c6001c746808f004a02cc21f806f082603a40148335261e346c07c818481eb0ad4334930e81d3001c05580b701ba000c14892b700de184c92080630e620fcc059843f023e03e468d83a10c7a1222001c0ab004a01bc00191f506021dcc37b8669008e1d7205bc0070156018c341806f075220140748041013a0dfc8e3800523ea02dc190899481d31a0c00383a9100a018c05991bd1a3a19ec05b86130e620dfc1c0931918ce1f742198319165e12cc5a440b781561a0c00291f516924ddc4cf40078156018c059843f01320a7400180f5029602dc00388c4816f007c14e93ad039e02dc24240078156018c14e91f501ea0e2c4028683013227cc21f80b3000603a404d827105d606748de8d1d0fba001c0788148829702ac031829d01ea0e2c402843f0166026400180e9013609c4175819d0d06055c003862b20f903d621f80b300c602ac04c829d000603a48fa809b04e20bac1b2819d0d0610a40a580f502ae0264031829d0006052c214843f0d060d9404d80ab23ea02cc07480f5033a001c713908682af0b5c16d8a52829710fc05980630156026414e800301d209c4175819d1a3a001c16c814985b63e447068f5881eb0ef400f807b01764eb444781cf0b4e12142268157141e25ec4f1879301ea498c0a58149140a045c4e94157863a298c6048c1f02ae034c25987c9093103d6507897b0a7627ea074c01f053a3a2c2ea85750bfa0b5c9d681e3039e07242428ef10a0e4cf405bc38b07a6008c93b82fc8157018c01280b30d0601bc05580050006005c00f80b71d16175418583210bfa0b5c0f1888f08a203d404c91cb12de4eb41f68805071603a43c540f58d0603d40adc30b1bfa201457b40f58baa1a0c44a8097061648f429d8af4816f018c05580050d0602dc04d8b0a81a314e459b40b780c602ac00286831616018c341843f085201ec04c80b702b629fc52287fd12f610cc0688805071629bc3ed8a8b0cba12cc109878d093a168442b85590f960b0407a415b816e026403180ab0006007c00b80250d0601bc0ad83ed02ba086c5e880e9882610cc074922c82bb018c0ad838b100a1a0c04c80ab0006007c0599335275a46f43ee853f1c29056e04c8136816f026405b806306ca1a0c214807b02b60e2c3fe882702ae0574298881c82bb1b440a587ad2695056e04c80b700c60d94341842900f6294428a814b02ae17143c78bf7100a1b4463381cc82af083c108820d141e20144f140b780c602ac00183650d0610a403d8117016e02641be83850ffe1e3c3fe85c5041e08344f140b780c602ac00280b6822f15f409091fc81570a744db40638d06090c0318099239602cc03182a30136096c05581e1236902ae03180b30546096c04d80ab0486291c0598a2302ae045c00f8063013602cc151825b038e026405582430d0611e424a93ad15a6144a0abc117003e018c04d80b30546096c0e3809901561a0c21f8489090a4eb42bf862a822f018c04980ab004a10fc037841300524ad4011815c80c7018c21981170522471c9048121136e02ac12180250d0601bc20991fb0752023c01482b100464c3a08bc0630156090c059868300de001400189b9002e055c1918195013a045c22e926703d61d8c344815b11fe107c5a485390a49056e8da885306522c0a08bc41300de00943418005087e02cc001801f08da045c58541578d06025c1b684e5236a2d3c0c7825880c702ac121802501661a0c037841300c6001400182a3002e007c0ad809702ae24d4307843d23ea37f20adc06301660a8c00280ab04861a0c0378323032a47d421e85bf0b961b1c24b8b0a82af1a0c1b684e5236a384a031d2b700c647ac0ad89b680c702cc341821d00c6175428d852480c74adc10e89b7156a02e425184910156009421f80b3033a1a0c037841302f2018c8da815718ce165c0ba9035207212e442d8831083620b4276873282eb46d41449129226a451401f84b915e2490a031c0ab04861a0c149828500c6025c191837505d1018e0598e8b20de10fc830819d0d06319c2cb84b910b620c40ba806282f3471c037861324824e4c055802501661a0c21f8413048e3a2c26785750052054c1e78ef1022604540bc835f12fa02743b193e8848f2d3c59f852f166d087605586830136056c12d81c703c246d4499821d14fe14bc53b421d8a6e14f462a41e18156)))) (q (q (ReplayFast.packedGroup 6 0xc11280050f4203a40bc83ed016e05ca0bcc7730c1e10f406fc0df265105ce00180050f421bf42f8865481d3000c00283ed0f42164c068c6d70dfa17c432a80b78c5e18c43bf400580c6001405b8b0b00c6034495880e900c6001457740e980464d1458f40d181d202dc0318005087e03440488045030a008c34393450f461e5c982817305d606543ab8178832b06840db853f0329068618e8a2e832b08b40ca85e3039a03c47c78e0d1ea9061651b8b4f133e0ea444a880523ea2d24597853f09660612068c0b700c600140d080d1169220141d440d180c6001405b81a101d210fc0e3899f169e03440e6c22d1f2a45e42f0803925da1caa0e3c063000a02dc0d0899f09662cbc8fa88948343000c031800500de0274a05817301d2104c9b78649241e008c34393450ec64c148fa93ff257e1d744c781a1036f0c7459241a1863a2c7459084b30a66061696b819482e7268401193450309056e046941a81d3056c037804101d2027403180030826008c34393450ec61d9c3cb93050d26397c17e93ff257e07cc0f581f9275a162c09c832526de071c3b883a727d60e4a0adc063000a02dc58540e98006018c07b8173276a025c05b80050046056c6fe93f90d0e1e5ca0193db27aa289c29f8da303420d9407483070cfa2a32074c063000a2a446d380e88343018c002843f279e1f343da912682b702dc03180050c2d03a629f82110f1a000c97380bb0c7e01ec3c18da1036e222435581dd0fae4f142a786ed0586442205bc06301d202dc0ad417380460c020adc0e9012e19cc03180050006483c91e830b02b62bec29f868505860b640b9867b1f2a4ed488041739f364ed4884415590161012074c063000a36ca05bc0230a8102ae21c86e328b9018e05589b7016e1994343879d0f4619cc0378063013a0104001920f02e603a205bc0631ab102ae8e380b7070e05f40bd837f2462104c03780ab046e0244014861302aa49044db80632726000c1d480230d0e067497e81f30af606840e3c6df03e9068621f80ab00c64eb44db8003272601bc309924102aa104c11b8091005202dc0be819d156a0a4495b84dd238e0e1c011837f07521a1c3cb940b0b0610420cec2f32712161205bc61302aa471c03180b70d220d7c4ea87630d0e4b341d440b7882601bc11b89b70156024401491c702420cdc05b41959dda41b2055c61300de018c00a809d02aa26dc070801f2482471c9c980ab23ce0ac405c80b5032a0d14255820302fa4822055c413000608dc4db86130ee618bc05541958dba038415880b9016a0cfc101817d268d062e3d385d90c6a479a0b9c9b702e618fc0c58b01249629e47f591b9142e065435a8c4f133d06568dc8319142e304c35a8b49146e4c8c2b381da8317008c4db817307521a1c3cb839b0d8a24cc0bc822d03161bb42a782d91f3d062e9138f74830b0c6418e8b2882f3304c0bc89e112ea279c4c989db0cd61d620bcc317132e26744b689a306ee1d620b9c62b160206e40b98933062e03d44ce4173863a06e2074c06f00c626dc309924102e605e488f89b700f610fc03786132482018c0b98179156a039c21984910cca1a1c3b187610f022c041158797238e4e4c0c2818b07c603a20c7c9e5062e26820c5c359076103a61db81f106be0d940c58319063a03a4592418b98260c3a0c2c91112fa0c648db4179936e19943438761160208ac3cb91c727260a4495b851f097e1a9c8fd86e907c6080c17983b881eb14e407a41738c56018c92b817302eb3ca452841739e560b647dc40b396922cdc51b88cb1529018e209806f046e4e4c3099241011e02648e389b701ba052c00180630166089471692e90eca11ec98791eb04f20a420a5d38b0432080c08080c102a502ce04c89b701ba000c05982270b4e120c08040b3812e04fc03180030132471c047806f0166052c0aec6d915ad052e0378003011e02649078063016626dc0ab80dd238e025c3099241272608dc2098023261e052c01481530b0a066c6a39281040648241af874501f21b7434385d902e60574383417382ba19ac585831f12ee38d20aecc67063625f20a5d1c7136e184c15880b9223e12ac31982908167471c4db82370826052c3818023261e02cc90491fd0d4e048401482b10689052e4db815701ba471c3098237082617c42ec86550dba1a6c97e833b052202e41bc40b3a61e184c920823708264adc255911f017211ec6a3802902a6326c0ae4063800602644db815701ba471c04b806f0c2649049c98237082648c4746835700c6007c055930f0b0a066c10182250432052c255813f02460684059815d87c62af20a5c06f0c26490404c8e8d136e03749c980630006007c2098237238e0d5c0ab80ab261e16140cd8203043203e41138225012e10fc0a541578c5e18d4987414b803e10cc8e391fd09ba2a741ab82370eba17c40598583090d03d6518853f167102ce40d839a80c702648e38357136e023c0378613248208dc0018413005203d4055930f161a02e425592e900c502ae3b286650046011ca2a80af0df9018e04c91c723fa26dc209806f011e08dc014861306ca000c90780dd012e49049c9843f00f64c3c58682ab056202e413c8205044e086405580b300c60c5c18f879326d628da031c06306361e44074c9a71521018e31f84131586298c5ff83c501d2) (ReplayFast.packedGroup 6 0x31821e7c041273503d61e780f5167214ec51c43cf946a2d2c29e8b34878707148f843c1821613ec26a42bd91ce0c24069407799621bf2039c07700e502e605c863d05790efe1dd820305e64b72098c2890bc600c402e80f31c620282000c001001a04c21d9c10b09ad0ec69f784790e590e962f5921887431dcc3b286fe873b188c2d78620872700bc65643138c160c4a1c6d1e50c110426a348108831751a40c5414ba8d2052a05bd469016d02bea3480ae86eb51a495f4369a8d211b2071d46901c50d66a348a9a86a351a49c5434da8d22aa21a2d469155504e6a348138868351a43bd433fa8d20f0a19dd4690e6d0cd6a3493ec865351a49904325a8d244f2191d46925710c56a34929e862351a489c430fa8d21c62181d4692459054ea34815282a351a40a842f1a8d24722177d4690d9500a6a34802885d351a42ec42d390264cd2168c2d105864d92168d021058e3cfa14bc29721150b06a3483f3161a48ac9d642b5983a24ca156d469011e1abc08042ab85ea346a14bc2d905b63e9a13fc85b097909661cc836d1eb909060048522847309fc14b42378336096211ac6650ae5085e2f18b70842b0a6c5ab4213815a2c220ecd46905d6034c95a41cd84fa1fda06bc63901ad06263c68a2a829f1e1c17840e786d239c2010cab50481006601080e704260062073c01901ce492c10b40218032008406580210032039c2c08c9b27e900860a783bf004224720a7c23b0472039c95288ed029e24fc18880d2829f51cc9c080188043039c925801980320b1416182e8803308ec11c80e7254a006401082c1127d008611d823901ce4a9406981d9061223b200cc0e70032492411c823500420f1480c80e701a60c1c18582db1296194487b40218032034c010830b120d00860699245060e241200cc23901ce034c11a80210032033c169814f11c20c5448381890ca208d411c89792051062607382350472194446e414f878a0aaa073c0210032073411b80e7046e08542ac8189126e034c0a793fb056a0ab41688902856b171c2e98655039a08d411c82b4829f08dc10a8937029e0b04482856b128d0b0618380d2846f0734109814f042f034c183830911dd08560c4814f01a60854183893e842b07340698239055a43cc10b821521ed085e11c8235039a034c15682db2031085624182aa8313034c1838239039a08d411b82c1031208540e682350472085c15ad01905b643da10bc2ed01a5062611d82390766065c05d814f120a24dc10b89450aca0ad449d81e703120ed43b08709039a034c1f58237090616ac88990f32152251c1a682ef0f0e1d7a160c2ab039b24dc0a7823b04720f341e882c1039a2412174c0d3046a08dc11c901905da4002168c56d12810b2e48580d2856b08ec11b8239076a0ecc3b58f92842b423480082cf2159053e0a781d9a48a0764496421381960aaa0ecc30b01a5053e49b9471125a4e0448083d1004200649c080e7819e0aaa069c91303b2034c8cd82cb01ce12cc17488f681a7244c069919b11cd034e168890912264ffc3b993a91232244c0ec80d3123a4ffc11c823705f607ac3b2823526a64f6447d893326e64f02069c1d905a2244c1818329073a0fd407382e9121e0ad40698213046a08dc11c93ff05f61dcc32b876d03e607e49d4893d029e0d941b482a1013623f20a7c79307ca215410a88290ab2208424e849b08521134294855512c22594368814f0a910c0e4898329047608dc11c93ff240e0bec3b685191285039e07382370472481c4aa41d983b224a2174c2370472481a168c913046e08e49038913233624b419388e68597076448980e705a20b2c47942d183b2244c07384b7096a2542165c4b111e10b064a683c7127d0ad64a583bf1285039e073866f0605076648993ff046e08e417d81eb03b10aae11a823904f20a4679b82c7203109e616182d91ebd085e0d1821684b30cdc1dd425193422664299899c848f17bc4754243876e0ecc31d8b88845b51a41a8879d17021a1c34d86830be24a7a115d2a30f65089e30385e304ee187a10ec5630ada15a463e4217847608e439383ba841f1e7437e420d8f3a1bfa053d1e3014d081635986ad1be507d616582d083e3177c8d941e18bc2339c30292ee815302a428284ed2275077616182d91ec907360cb83b2838f0fa41f2837a83231e1c0c841b78f4210020acc6d902b106ae33284d2830b0f4c0c241a184364f620cac79b07aa516c9404185a35e4b020bcc3810db20d7c0f4921482bf304c82740e9842e4efa06fc71d09cd034633b9088816f17c40c540aba0a609f480040638e6a47443a14005800a09cc41240059eae0a24798400380060014031879d0d0e1dcc37e85f10c5e104c328806f0ade199405581731ca2023c0d980c3239102ae2eb86c880c7018c6fe8063016e0014001806f112a0894924874910361dcc06f83ee80c7001405b879500c6000c037841323ea0fbc40d883b0be21ce43a480ab0f7a4924202809d03d607bc00c815f031502ae001800500de018c8fa83a9012e03740558300816f018c06880b701d20ea2055c7730eca18bc7b886f70dfa17c4055839081d3000c06e869281a337f405bc00500c6000c1f687a1016e03a40684173882610e4955835081a3225452a869301a248ca074c0e9000502de00180b701d329540d540b780de)) (q (ReplayFast.packedGroup 6 0x8040b280811c8611fc67e80fd06ce3a62040c1ad050605340b283e7005e02043dc91cf19ba0d243df87cf049a01440d8858f0b22042c124812d01aa06942ee85830e8e117c6fa40d58216103c0b281ad05060f9c017822f00aa01440d887670b1e07bc2c880810f721efc3e191cf0f521f3c40b88a719ba2fc406a812d038e187c1a5836b034a06343788583234e1d2c2018a60824f027c0a6865901f601440d8820103de32ac23f847d287203f465b83df199503ee0d6928301f617841418393040207f40f781f7156e3aac11c812681f700f46528cb9197a338c4488248813f027c94192f504e2053414c8cc301f6017c2f0803d081208bc02a82010ef20c042c98591040e32e427d8ab917862f045ac84cd05da327ca288cb3089e4bbc21042078bc200f402a8d9e813f4bd4138814d0532330c07d805f0bc200f402a8d9f04e20d946688511013e33442f081e10d1e50b4472895f1979027e346810b0bc200f402a83b30842027c52c88e5105e20e443287d3078247fc10385c481f7014c07d43df8cea0fa207dd2f504021de414c83011986017c3b380fb1b1a1a041f58b5f05da37245c485c124bd03ee97a82010ef20a64180876703de03ec71f868707bd119e028847d0361115665588bb19a10ece13e846683c3164c2c88ca1244a32e204fc067045e042c02a840b0b22165467381e1105e329c31288650f520ecc04f845508de32ca1c9c05f07ce01540fe858f0b2607bc2468181072630742bb44698062016c13a808088cf329c46d422b88fe339209dc05103624a0c02f814d091a00dc5128d7119b235d423f81cb1abe04fc276816302f6325c05e93f0826b163c2c98135045604ec5a5445f8bf21dd40fe83610d3a0d0c00b91cc84ab35c428b825488bb2ccc49944519ae250f468b44238196472a209c6a907c90fbe02a8d6a87d719dc72b4133807a108c09943e98b1e16549b443df9fda163c2ca86cd254d075e346868f03ae35c21ecc6270c5235a4a288d4c871f164c2c88df5244a3ad20ebd4151a9d050e0b38169194904d62c7859304562ce205ec24d026a0a0c64b405187b202f40a1805109d613dc1ef81d72506163c2c8805f006e50e47628d0108ea3a6c1f58675043b273463c414380a213cc44b4051817a4a0c02883e91c85014605e9283043a075c1f787671a623aac09f87790b1e1dd42ca8e9900a2025c0bd805f24221c145418e0680a302f494181d707de0f7c69885f700a2050c7558e990b32007409f8eb503fa163c2c981ef0b2a32e40c384131cc61f7ca1c843d00be172c33a82830d8e0e3c5a44413885211221f7c0bd2506131a1efc0bd25060f7c1f78e43090233f4263803687df02f494183df07d313fc75543df89ee1fd405ec21d0ab21dbc3b385930b2216543a783e9153a11cc00f84e3017a0f7c75c84f31cb50f7e27a8412817b1d9c3b78559043a1d3c1f4847b0ca208040f78591017a316c190810113ed02f60eb87670ede156410e874f0ca20fa42ca847b07de08042c781ef0abe30bc05e83df08a102f6100858f03de33ec05e8451820227e21f7c20103de2b641908101130d08760eb821d08a22b7210ec58f0b2208741f7855b0ac22baa1f7c5910b1e0874573856715c50fa60eb83d907d20fbc22f845d0ac6119a1f7ce9709ea0fba233c58f0b22165456685691881117e249845f09ea13ac76443ef9d0249bc1f7445f88be14041f7926f1d55117e75c87af1cf511762c785910b2a2b3c2ad8acc87d30fa474c926f1d4e0fbe287848c87d313d475343d983ae163c2c88bc51786157c55841d78b1e164422e81d70ace0fa20ebc55903ee07bc1f781d30196075c2c7845f08ce2f7c2c783d91759119e2c7831d1389117e22e855903ee07bc1f781d3019616442ad89c3063a156c0eb859117b20f645d5445d88a215640fb81ef07de074c06581d708ba2e9c1ec8bca88bb0c744e044518b1e2f142c8855d178510e601d89268867164c2c881070216138c75c441f8d161a34347928b1bd910561848b6c88231c0415a43ef83ae0fbc0e48125006e1f4468043ef8b1e2f1493781d7039204942c785910822196401b8cfd09ea344c3a483ef17a510462c7841117bd104e2858e428823163c2c883e98ac22f4a0ebc3e903ae10442b3855b0b222f62208c3e903ae10442ae8bca882316445e141d787d2075c209858f086615845e241d783ae15640f781f703aa49bc74c41d787d215640f781f703aa49bc09281d727ea163c20884150866107c5e244338b1e16445e9441f8b1e16542b08c4d142612d464194390902390c28587f51d7110560fb855927ea0fa4208858f0b2616442ca84151882346461c441587d207dc2ac93f5082207bc0eb81d50eee104420981250b1e16442b084f509e6282425a8c79287212043fa8e5a8827163c2c9859118ee31f42628c6488231654208855b0aba30d425989fe882316442ca83f9096621121fcc9f70ace28321f4c55903de07dc0ea81d70ede1d9c3aa848107d10fbe1fc83ef28a232d46b78d8687df34f417383ee87f3343c66c8cfd059e151c63d43ef9ad2151c6b843eb9d0a151c75543e98ede1d9c09280370fea36644ac43e780b6017409742cd8d1a1a3c72194151bcd07d60fa908d1ea20b3480043e58c92193c174417d802a006c05a809d02fa26ba1efc4b3096a) (q (ReplayFast.packedGroup 6 0x20e43e985e100aa03bc09284190812163c2c9806501f6186c000812f045e09dc6c383d90c8a08146ba8d8b088e1c2c94184508003018403280fb0102004401e805f17ba20c442d88390fa620bc8f0805501de09c420c807d190e124c6618129085e12f40368001091203ac0b192da81f70204008803d00be2f7441891d3105e478402a80ef0cea18646c38227025e289409484931dc610bc1d2800b0b76088a032c081002200f402f8bdd1062216c41c87d3105e478402a80ef00fa19ec13e812f198604a4249842f097a0004075816316290186077827100fa03f490780fb00be03bc13e8c890102004401e805f17ba20c442d8835115e20bc8f191e10bc20154077812f144a04a42498d8b085e075c005800d00ca01846e788e50d7611640998619032212e207ec0ef04e203f407d8d6881fb483c03e40fb80be1f1404040ef802200f40778bdd00bd03be41891d30102004402f80550bc20c32040c0811d35035600884f90bc2339c41c88350fa622bc05ec0110a2200f402881b10b1e16448ff8c5d123502060408e6100be04bc00885e100fa03540778d6d029a02f40b48003053e3812077c9a900210356008841901de13b49418e9881030044214803588321102008c0510362035423e80d500fa10fc02881b108fe11c407e80111cce3b146808e850c2a124c6ba8d15108e20f401a881f1b5d00d6274807c8023004401a84ef01fa020403e87670eea017c37e86eb0e2100d600880fd01aa01440d8847100fa10fc04087790ece164c2ca8e7b1dc63a5c28b849300be19fc33a8c3a802303f406a8051036211c423f807d087e020407d8e7b1dc6344c74b8eb90816124c051926f282a34543d88d431bf210cc42780350466017c0088067025103ee07e808100fa1d9c3ba80fb24de017c24686fd0dd6142438840fb81aa01440d8847108fe01f475a8cfd05ce35c407d84e91b5503f606a8051036211c40408ea71d4a39f474d85e50c4e042c07e8e988217020406a8ea700fa10fc730851709de017c0408ea70ece164c3ba86eb0dfa315a07ec07d087e3984205926f282a34bc20f8deb1d3608cc02f80550b7a373a06ace47010203bc72d82cd00fa1d9c2c785930eea017c37e85df0dd60ad435c88b7012e026c8e991b7026a0c9c1f740818102035407e8dff00be28941408e4700fa1d9c3ba8705013604d207ec0d502c64a0c0408e4300fa08f40bd8d5f1c8e349c0858447007616e43e787ed01f903562c9858f010201f409d8e47047a357c02881b101aa33b42648d2700be289402a81268277020472387670eea30a43828932824f307421c40fd80be280c51240d5806e04940408e4700fa07f42c7859303de017c51280d5056a060c04d823d026a09dc6af40d58102017c02a8a2500fa1d9c3ba86e70e0a10e411e8d5e810301440d8928300fa165421f847f08fa11c402f8a25287201541178081006e00d407d80d51cce3b147428e9b00ce189c2ee86750146124c2658c3081f701f403d8b9d1d023a6475a8c870926153441f40d580fa01440d89283087e11fc23e847100be50e40408037024a07f42c7859303de13c406a8e611cee0b9c33a8d63131208f40c140d580fa01440d89283087e11fc23e847100be50e4040803709e2164c28b8bc08103164c2ca8d011a1e33dc67d8cfd0fce33c203ec051036203ec03e8cab010211fc647407d81f632f403e836503fa07bc0c387670b1e164c3ba841101f601f465e836503fa07bc0c39283197213b406a408181f6049c04040fb80fa02041458051036203ec4b58e4708fe11f430a40fb80fa05ac1b281fd03de061c07d408180fa0d9404081fd03de325c0c380fd1ae9049e233828e817b252474c9283282a3a9c4338dea813f014423c81b080fb01f404f8e47010235d405e8d0100a206c4173847d1d8902f604f81271c8d027e65e80811aea1064221842913ea09d44b5407d80fa02f466881430102325c373805f013e01549bc803f02fe32aa05ec081192e07f42c7859303de1dd435580bd19260604284803b056a3074107898902761a3c34681e08277020464b85ed0d7222f43f8831b047d02f6355926f19721a3427780bd027605fe0408c9700a206c423f84d08277020464b8cab007e115205ed26f197213bc09d409f8102017c05e8a2480fb01f404f8143926604ec2c785930a7214bc5e7413b8b1e164c5e28533178104b66b8926f1a2d049e028847f036103be22380ef1cb6350c276926f1d7103be223850509de281c69340d58b1e164c5e28bc10a6a03ea04fc6e7010207f43b381ef0eea017c37e8055035a4a0c05e809f1ae204ec09281670302035204fc03126f101f60f781fd013e32940408d51040207dc03e8143156d01f60938dff00fa1eec3f585b700bd01f60188051036211a41cf805d00fa3814077822a824f17bc4a48e072506505470d88671bc9027e10081fd03de07dc6908ab700a206c40408d5103fa1d9c2c7859303de1dd40c382b50e02196c6fd805103620b8c1728ce50906385a040c081013e1d9c3ba805f0dfe1172040c08100bd03f60b580fb8b1e164c5258a4f0a5a293206ac4f11495020604f814d0cb203ec02881b125061de4100876703de049c0408e071bfe11fc23e8ce51c0a03f433f8d351c2d02060f781fd013e19640bf814d01f6049c02881b12506) (ReplayFast.packedGroup 6 0x67c2c48f0d289e01ac0de843503621a946fe406b8b1202b415c8b890b92513c0cf82d705be3c3405c83f7023a06dc0758435010e0a8477f81cb002601241378fbf068e059403541cb85be0b5c835858907ee025406d826100f212bc8328103043e41c42498c0b17ce0dc452e4095803200a4137819b066e090a043c0ad05722e2400c8041012a021c19d8243031a291a0dbc1b7033e0fdc4de81c786122d520dbc589015a0b7c16b819f27e649d45e493ad1f7e3bfc0b28971061228f208ec6a5023a06dc8e5411d8d4a0b5c2c4819f086a006415480f901ee02541778e8b023a070a0ded30508d622520d8c19f07ee10d40b58dfd0976369a0cfc19f05ae0b1416f82dd202e41049da8f3482d710d40b581bd0361052660981488363006421a93d507e208640e380c70182054c1ad81b10206022409741b181ee0cd408a8a850361071e10c8019036603fc64d810106b6022404781d101b2045401441bd843210d49ea80231bfa4b7c2df85c90b9648440658da32806505c8f786c10d6a2c3a0daca91060e2a320d8d3cf144d06b60cf82850526414a0cfd03305860b6c16c90dd22464ed47b6419d938225c4095898283233d1c79f8f451e86166433d84c0831b0cdc15b802883170c741908bae8307190c32f84a48303007c1ba417b862e0c145b5417782160d0a0b9c19b005105760f59358827731fc1da4121870e057208dc38b041a205436a86d307ca1a92088c5f30315043e8d5861c820b01d4038805481bf04843538cf880d7020c1bd88170f7d00ee01d805320a900ee8ad917505b23e2c23f917300762294430916708ea46ac2cc915f092612e201dc60510f6459a01bc5e10c0a502418d861a804b10fc012915522de45dc282800304e20a7c01b905519aa229201bd05522ea01ac8ad916f22ce00948bb86eb23560e72012d16722de10fc8aa833322ea0104717803b1fc64b3c2648111006e45cc8f884ff0b3200948d5868318c101ae8ba85e3036a352a034c5e3015a01047178019113e229c3f882171fc601a40148369020e04548b591150d2a22d2034c06b011201a4054403d8136025c9f98683075100ee11e90550bde141c01e90ad01be00ec8b5403d8a0e08f482a85ef007a108441891d304ee181c0da861c81bf00f4210882f020a06341a38353021e445201dc03b02f604ec7f1403b807616a47f1403b830606040c19175047a1b9c37d86f922de037c08d905500761a6c71780190d921cec02e946b125642b413b8b070a0e455421f819122b5037e37c86fb02361a6c06f86c8823745bc11e91750bee05da06fc69b00321afc3aa80df0e3a1c6c00b801f023629940b985ac830308f409d9175072e0e6c499924f22de30745b0843f02ef06048aa413ba2ea45bc0bb813b22aa141c0b1823d20aa1a6c0ce9115024233e44b58277215906762f792c282771a6c2fb843f0d921b1c09d879514ca1c742bc875483070a7485691750c0e0a7c82a803b03050646302937920a9063682a803b22ea1cc42ff81838fde459a0c0d0550a0e0a249b0413b8a5202149b84043808604ea0bfc3ed06ae0d5400380b500a905f636c9350806f03e407b803700a905863718161147e045c0148335033e01520b5caff12660dac581400180020efa039c00100e505a600083ce82b70004189414d800205f20a5c0011609050e00082c08277000471c41398002067209ac00102b503a600080e8800f0004003412f8002052a096c00108750476000811c8253000409c408d80020232093c0010d3d04960008aec823f00045a94113800229c2085c0010d4103f600093be81f7000419240ef8002047a06ac001270502f600092ea815300048d6409f80020c42040c001251101f60008d0680c30004187405f8002044a02ec0010efd0156000820280a3014402a8b350a6a2cc202ac53b130101465188a330a5a28d201bc001037a38e2008c49300ba2e3425e4001800200dc000801100aa0144669940f1a010146000814d00fa018402881b10b22163c000848d0396120c2c1801100be1dbc3b3896b04ee28943f1875080fb0004246926f0022017c0a6841900fa08040fe81ef03ee05ec030896b04ee0a3451280a9156d01860008011025a13b46ba405580c2017c02a8011010200fc2e74055802201542f0805e80ab027c00080810022017c246814d00aa49bc6b4841b105e478405e812f092610b412a8d74817b004402f8001029a106c41891d300aa123403e8051036235d47158d5102f61322030c00119a6018432c8cd880c30004028806110fa343a030c011083218fc167806119c101962dd85b508b6002c2174061a8a21222000c0ef002200f402881b100be17845ee8839106a1f4c4578001089a514423b809f00ca0a0413b80d50a2202f403040d580fa035407d82d51dc6385c11e8d8681f701f466c8ce5047a344a06ac07d0856371411e8d4c80cb000404f8051036211dc2268a2500ca3b8c68982d50855019602f81290002027c02881b108ee514406a806180c21bac7628dd705aa3402030c0510362000423b8081002200f402f8bdd1062474c2f080550c360e9433a868f071d00060408011007a017c5ee883123a6178402a806100023a4c33a861b00ca289456a8e9680cb017c13e80ee80031de43b380610cfe004401e805f17ba20cc456883123a6))))) (q (q (q (ReplayFast.packedGroup 6 0x106422286131b7e0e141c1802307461a1c3c080870bc2102407991cb0ce64c141388031276a40641188d53003218b44678da907ca120c417883100b2015c345905123c6216c4498d910982180c30082110a9106b6138829d08f6400482482ed0f0a411421f9047071a321a0cac195035a01ac9a28023071639420d6c19500623cdc16390190c6a0aec9d880b501624c143398031058e406405c905300d6412c07881ad036a0a946df8d491b0906d6138829d087e40043ad9044835b00c48259049208e12a424989d9060e26aa0cfc5e11bb906560188f37058e4064829806b23962254098838b0be20b4c82b86eb02bd04c631a82bb2762007c44a81310915053e4ce856b12fd04c61c5837d0046043e1f6879b02ee0652046d1b30c3a0c247184031833e0b6c16b806b00620df4046810f054a36fc0a793b51e2a459c8ba813122b5053e16182d7037643d4783813121d9043e046806b033e00c41c5802307da0b6c16b80190082026414e808b021e02e49da80ad23e2009415c8029030a086c1a884a7023204d2087c2db05860b5c87b81bb21ea423423d860721de06d443d408d833e01ac018837d05b20b5c13c8f831f1202e47c0808d054a3bac6df81311efd023614e8f510c0e06b443d4031833e0fb416d82d700d606dc0fd814f01d6168c0528225248a023443f805501b607dc9da8d651e2a459c8ba93df215a00c42f1860700b638c408741f785b60b0c16b90f71e0e07dc4db8481211a091c875414f83f6493c16182d7112a1a0c9bf9381268a4ed40f3876d037643d478383b90ca20a240798991134626344ce814f12fd07ee16d82d70006072c07c924501ee10143b284ad03ee02e49da808122be459c8ad81ed092646ac59741f785b60b0c16b90f7037643d4876847b0cf60a2487781e189262cba0e5c041112a4dfc9c0822124b106de1f682d905b60b5c00c82791f163e0c7c493b1003602c40d8814d112a3bac9bf9345026207a401186630cc23dfc116843c83630894080419f85b60b0c16b806b033e06c40db82a5039603ac05281e121ee3c548b39175015a04c415c915b048607be1a98dbe83c30a9413882c305ae01ac9da81bb21ea3c1c2f18031026243b46df834706a6436c45987ef11421fa42da800d1929072e0d8819f036e0a9413882c305ae01ac1b291cb0d064ed40dd90f51e0e04c407990ed1b7e0e141c1802304520e8c34387970f46072c0ebc48121d5072e9b089c50eb2272a0dbc2c305ae4c146fe80eb0ce61a0c9da81bb21ea3c1c14485e3006204c487689b7211a016c30381fa8363067c16182d700d606c41388099053a472c3398683276a11ec0dd90f5211a43bc2f186070c3a06d644f88a523c220dc64390ed087e328c87541b185860b5c9828dfd00061a0c66293b508f606ec87a90ed21de0a240db419f85b20b6c16b806b04f23e2c7c18f89276218d400d80b50576067c07f8eeb260a472c09882a502da3dfc3438dbf0ec236120cfc2d705b209e405c8f810bc60a2433d819f260a0a747a886070c3a06b644f88a523c220dc6438f7f087e04766518f7c81030104036809480d7020403582a8810301ac040811d086a06c2035c081017201ac0da9049023a10d40d680991bfa000c1bc9047209606de2498158836b047421a808100d606b40cf82a900d606b4040811d086a067c0d8cdfd01fe4ed4341419f85b20b6c05c80991bfa000c1bc815902d64ed48af915b0926459a0b5cf811efe124c7c14159921a2c7208ec1bd055206f40458093023a0204035819f20a60a8c04a8dbd02b211ac2008b5b0f42122c16985f10dda415a0acc081023a06f4049808b054602546de863505764ec405a806b20a6067c8e581b702da08a437690570d0e1e5c362411d837a0aa40de808b01260b6416d808100d6067c15180951f123e2c08e863508d610045ad87a10caa0b4c2f886ed1f1902565c480ad0b92025415c411d837a472c04082d905b601ac0cf8f891f164ec431a80b5057606dc11486f30291021e23d90488103021ca25811d00d6021c0cf905305520a8c045904f01021bcc23584010f420b4a040d1cb00d604746aa8087033e02040ac904e814f17840508493014e227a0acc6f30451021e08e806b203201ac82982c9037a10d46fe81b1010d0476161806b05b643dc13c81ad090225ac8754087837a10d46fe806b035a067c01193d502d61a1c37986ed036a1e5c3d1940327b615ac10581da80d701aca25808680d7021c21a82c505ae01ac0cf83f7204e0a4c5814087823a06c404340818f3a49ac0ac808104dd06c67b8884c810f067c1fb811d08d62ab416282d700d6021a08ec2c505ae01ac0cf91cb08021e841698087a04e1bcc811406b833e0fdc00c806b27620dbc31a801b016202d415d8087086a04740eb81e10362072a0f0c79d0e3e19341a2805d0cc20d320ebc087023a10d403593b10162067ca25802307ee48440e5d40307a2368c54f830503690476043843500d64ed499b8dfc810f01ac31a82bb276202d41b78019037a021c0db8023023a1e5c38f864d0546035404082e8836f006c0d8c2a3109a05b600c876d008e0c54a0e816c823b021c235806b276a0b740cf83f705ae2ab47a386ed0d8a3d2a043c06b0c6a4ed416e82d7033e472c2008b5b0f42195416985f11e8e1bb47a5406b85be) (ReplayFast.packedGroup 6 0xa747b68851063a06e40a4416b85ae0b647c48289001a01bc33286871f061e743d1816b1dd603cc4d0899d23da05220b5c2d705b23e0c2f1828900063dfc05088a5106e04c6006800327720b5c16c8f8319463df423e84731f0e05ac0a485991659047600c813080df003403780dd0032075c3498301008e008ca3586bd0ea604720ebc06f023a075c04c87d883af00c408e800d03ae01ba0f0cb03063e2c2a0ebc1510fb105b68e3844482b30a241438f1282a302b42c582f501ba0fcc00c804101f20ab40cd813902a604648ec928114a9047603782d905ae00347c480ff0132178c1448f8301fe19ec00193b91efe2cbc050816b114a11cc41b811c82631a4c1808653004651ac35e875280c30d14030412582a203a208bc741024901be0988481089604c401880ad09020b5c0b6914d22a619ec2c58635001a006402093ad08f6065c24191eb2296454408b909f031a181c04d808b054621ec014889f114a47844308c87229201bc8a78ad30caa16649258c1f063a130208bc0ad090211ec8a5858b275a065c1f9806d02b2045c8a4829d092649d44f8831d181105b60b68d58839704540ea418da75a0fcc1d48841022d05b6138896a822f4eb41d4821b010101be0378197003216fc02388010602045c0f581d506d20454250818507290566199806f0006010405693ad090218d41f9801905e6184c95b829d060649d40e081590be202dc34b875c82b3118c3f2413185ae0b647c480310c6a00347c1867b02623df42f9865508fa11cc7c391eb02b23bac21f816b029211840afc5991891056616b82d91f0619ec079814908c2053e2cc8a0e826320247c440a7a84623a2040c019275a05a419486de80e74c3c458806b808e008ca2a860d006702bc3a9403185ae0b0c87a82791012075a017c05b006601fc3dc87c3239e20e412b85af119d00360408031001a36f403586831d1604c40528073058a0b7c8148eff210e41c405c8b89015a0ae414a906b0ba2090c01782a51bfa49245a880cb1b7100be075835303de47048328fbf005e0042039c081026202942d18031001a1a0c6de806b0032355482a80a7059240645c480ad0572172412181ef054a37f4112920b01921014039818d0ec637a2098c031001a3a2c341806b23962254152838b06fa008c6df80a7058a0b7c8148eff20e2419405c80f320d6129c6dd40a7801a00c48298efb20aa412c82380f305921c3480c843102b102060538031001a36f43418e8b0262026407c8003080a1d9426c814f058a0b7c814907120ca02e4040906b03da07820a7c0030062003474586831b7a415482582c9203202e404081b701562cba098c031001a3a2c34180a71b7a01040358019039609c414e838b06fa022c1698131058a0b7c8149087202241c45c480ad057247c42e8821b030a0d440b691c119b6418a098c031001a36f4829905520021774164822f0c0e406430e80b9171247c444f88a3209218942e085d1249622b420686c30c8a224c3569056814f0034341805fa39602646fe400d801a1f640af400d82be4ed400680310032026407c808901ee023c00181bb029e0fb4922924914aa032c2418481018611ec99681310052017c05382c5204e40947fd8fab0cf606bc13e8a94814f414c80c9049208e02ac053414fa76a00c46fe929308f6053c0db82c5203a124c80f41b7a092124c82341ad8bc237320afc031011a00340af80fe832b0a4416282dd1e65057e04c8003032a08949229249080a29543b08765265a06c464d84d901b24ec416881f5077219ec13e8b19165e2d441e3815e832b026400180311bfa33140a7815f058a0b747998f3f1e7602e40bdc4931e79057e018904b1e6e411c16384932032056605c9048829f05ec0ac4131a08a0b1480d408da0a60b747a3408780b6181c14a80330bc20232006c00d010e0b14018806b02be04c49da90271dee408414a80f3029e0a9444a93810ca236c20a7c14f06fa06da0a7c9b703fd04c60af8131054a3942098c08705ba0b140188f332762006c006806b029e2254098837d0b7e09ba0afc00d010e0b14018806b032a4ed40e59027204209c41c5829d00463fec9a2815f02db19ec0b6419587da0b741628f471e663cfc9d8867b01620534138838b053a008c7989345026217cc79c816d9e0a1e12033c6eb1e95003698291cb010e0b74162803100d6006403382a5029e4ed40af82c5276a408477b80f3204e4c1415284190bc211143098dbf068e0d4c80a930504e2472c4678da907ca20bc006868b1929053e79993b10c6a006c00f80b5057605b434387611bb60eda033d305010e0b14018806b053a019c9da902720423fec0a7815f8902406a0a7c607276a472c339930504e217843c2861d06120c1c452883710c21944241841b0982279c2b3902480cf4c1404d83a300d60a748e5867304e2021c16e82c500623d1c7998f3f1e6202e49d88f3d0162053c79c843f1e7612a40338493190e210c3db8a6906120c1c4ec414f8c0e3cfc2f087850c3a0c24452883710c2106c260853b02bd021e018806b20a606549da9019010e412c33d814f06fa06b415281b79b7e07fa0a7d24f006222540e593811df61944241829501e6268c0a79050810f00c40ca8087036b120482240878062412c0359053032a4ed480c9305239619cc0d68efb054a)) (q (ReplayFast.packedGroup 6 0xfcc2ee805901d603e404c80ef000641349dc9047081e18140339049036e189c4a984bd10b247848f180651125019e056863d24ee0ec4237405980160064007803720aa0b2480c80ad00da003417a82f3209619e49d6803f0136096c14e903300af49d40e1403f80820ea404e821b028500de007800b001a00dc829403b990e210c41f87b710ba182418c831b097900de02083f3003200ec01b8665268a2c3434383590ec21e7401f930901f2026407481390b7e054c8ec403f8cca2c34020806d07e600649d683510c9e03a48f381eb0102026c12d829d148e40ca01dd04b0cf60bac05590010f0a06d201bc019006e055c04c815100e500de8258041006a0a7401b840107fe49d43b281eb082d00de0208035053a40cc12d809b0cf6070a01ac06d075202749f992bd06fe2954136402d90060caa005c00f011a002c00680dd0202086407f81b1013200b433293970d0e4ac459e8761006a3cdc01b8da707960f3454c4037801e002c07f80031e763cfc79b800d27720374080821f0432326c0d88195062e0a4c79a839906a60edc93b817b079100d6006802d0cca1a1c3b1800b167a03fc04c8003001e0374080821f03661eac16e904f0a520ad2016c00d001603fc04c800f011a03740808219036200b479b8f3f0cf62ebc1e58317152900b6006800b01fe026400193b9001e023406e87ab1b7a0b74825867b005a4114827847308fa06dc0af9050805b003c00580ff0132000c16e90470c0a412c33d800d01ba040410f821903621eac2f0819f1a520c5c1498831183e298c56191d3006e0624608401187e600b2005c00f001a004416e800b1dce36f401d80351e7100ee16e8f3f01e63d1c14a867b05d63d0c23e8f4503221664431885f10c21f0c4018881114a020c195839d07960f3429e8570806b1064225400b801e004416e803b1e763d1c79f867b1b7a002c01a8f3880173d1c3028f3f1e8611cc23e8f3d1e8a124c2cc84b910b221848f091e3114a22fc216800b0a2a145c22d84591e8216c42a2861b14ca019a01ac0350077003c00882dd032a36f4006800304e23d1c79f867b05d610fc79c803b0f0a3cc201dc00301363d1c79f867b0c6a006417982f50c26096c14e8f3500764d1459e8a4680770fcc0168f350e064a82016c5f1016e045c32a4011801e004480080ab001a47d479b8dbd20a6181c175904b0cf603c40cf9045007e0abc77d4011801e065400682f31e6e36f431a803b1df6015c82285f3005a03b482982950032412c33d847d08e641448f59049014600448238613256e044421386db209e1d742cc84c110c61f0c3e38083017e058c0b381a5027a3eba02bcefb20a60bac6ab8d532096178401680ed052a19ec69488e91b5220e4418800b00b2015c3e3880323a6216c05f832b073a130410483770a7e1c3c71988290352079201dc00f1e6e36f4006803b208a414c825867b01e211cc8f5803f887e413c825847d08e641440db859913e22d944f7403b801e414c0ca8dbd001a3cdc82585e105e60fcc175867b01e234a441c88311006474c42d84bd0076352c1ce832b208e1b9c1fa800304b60a7404d8851206500ee24882710526000c81981b7029a2a7493b847703461c9c2a980df076d00c61a083b6801f00c416d82d7007642b400682eb001d009604383211245003e16b82db22ea181c2f18289058643dc16c8f8b22ce19ec43d91b3113e3c548e78a690c12003c8ad8069087e00943c29118807700ec16d82d7058600c487b800d05e645d414482d91f1601fc01f915501d645d48b38683258a486c33d847f22e645bc2cc911109822d741ce403f807e01fe17a82f322ea0a2405683f3008201b41ac868301f2459c07d80ef0cf63f8c8b5807f22aa11fc8b984f7034d01fe27d9360807700c4341803a807f106446a403d815a02a40e0807501f500ee018800d05ae0b6c8ba91670cf60b0c87b82d91f1600f48aa804d08fe47c48b9803b1e2a03cc8b78ad3029d00ee21f803b22dd00f633d824d05120b6c16b82c321ee0b647c582eb007e328c0d68839106218143e1880323a6456c1ce803d1e2a03cc4cf80830656096c037c0e713a500f605693ad0006096c14e912324ea00f40e14031801a01bc33286870ec200c4050858b026205140f983b708f607ac05692b1090219cc31a82d705d6193c24180a7262e0524152807f213e454c78785e3236501fe01f8ca310721f0c0ac8f1321564594079805b00fd05660d685ff0c0e507c78090a32152428485280f30a8e266a0a4c01900824eb40e58374826301bc00686650d0e1d8401880a10c9e120422580e985e602b42c5863507e60064020806d0052066c1db833d02320ba409c825f01f2033c074809c814f0b5c1388319051205648a9916522ba000c65191591062124c13f40a185ae0b647c48f830bc60b5c16c80a11ea209cc006806f0ce60bac3c28f7d08e63e047a886070ce60bac30e91b3113e3bac8f08c87087e3dfa050c0a701fe026416b82d91f12178c7c18289014e03fc0018f7f0142229441b800d00de06ac09840a785ae0b647c48031001a0bcc126806f0cca1a1c7c1934502d61e743d1823503723bac15482d905ae178c14480f300de19cc0538f7d08fa3e1c0a4859913c2130450889d110c6039c3e188e283730034037803105e608d416c82d70136) (q (ReplayFast.packedGroup 6 0x150c004800b009601fc8f8805324be36349b78033053e0ffc20082f903d21d8c3d0836126cd00ce00480a700f201ac019802521ea0b248ba407f801600b4138800901324f94011805324be3634a21854100fd029e16282df21224434784802521f9028e0c58870813b0cc43f2406b9e2a0b247834033a1d60b248aa402d8012002c00c802d0066011414f809b239a17042fa804700d6098c017805b013a0286180837503f202c499882be80d701ac04ed36f00bd025678a82e11dd50236025922881073e240128f7c81030b1416e8f4d1ece3ba40128f60805b09c404c802d0102020c99b408785be0b747778fa31eb23e44012c0250616021a041c00b00a6497ca21807f8bb617045c480eb0012020c03c81e300fe3c1c8ee90ea81070b1416f90911e12477487e4081801600242a08037266d00b6016800a80ff0b2417691751e2a07c48bb4079a11a0b2485640779ea20b848564073a11a0b1c7a840598cda0162035ce5f275901a678382c71dd5016e03286a5148d00f60f981eb1daa0742004c0690012002c02d806b112a06f4982932504c6232401e801b02dd01ae02d800900d62c046ac406d8bea122a035c05b00120ea4341800b00b64c92017c02f05be0b747bc40698016016c9304065a206070a024c049063e4c1a02dc00b00af014c14d844a809325d41908a62807f060c1908850805f3db4170912280130024005803f013200bc07f403fa4aa51944db85bf265a1112017c00b00a600fc017800b0096002404c844500f202546c191ab05321a0c21a8ff2807f3634005403d853209ac6b285bf276d00de023925e805f002c00482150016014c01740358ce20594778402f801603fc02580a5001200bc34182df058a11144db80790532025421a8d83221a0be433d83f7006a108c561403587a20f14613927917fd0026005800901fe0a6c90e400981ba0934004800b0032012c019829b255a03e4a3285c1008e2c341ac930f02a621bc0cd80548067002c018c053089500be00585f528ca00b604c8d8d01fd0076136835102a60152006c01d06b1002e005800d101e00da007c00f063a0c645928b290a662c82007c18f04a20c5c408400d801a002c016802f090200c400782eb00663bec82a9001209609ec33c90530bba46ca019c47f09020bac16f8eff2022476c842805b04f603cc84382a51d1641fc0e6899f0b320f2c065921b15d100be01680330062003c00682eb005e0b7c77d90452002016c13d8e01069d00be8318eff202209ec01780f320e100ce0168031001e003417580331df64114800904b01e609ec01740338016120c006802d006a18fc018800f058a00cc08e81f303d60bdc01e81d5054a0ea46c9815507a21e6c50b403d823a162c01a8e5f00922f240ec8115030a0a941d4403581ba0472016c00d005a0374018800b0192032c052921b265e00dc240847508fe003c745803f2096414401e832d006a413c2818dd2807b4144824803d209900fe0078e8b05be41c4842803f065a00d40d78ae90b3241fa01fd08520d641e401ec5510a8e087462d4035801e3efc16f8fae805b00fc018800b001e00341f9802d006a0b1416f90291dfe0bcc8f8803d1f7e00dc23f908520e203cc74589fb0a0641fa01ac02d007e00c4005800f001a0fcc77d904b20aa03cc164867920320bcc8f8803d1f5e00dc23f89fb20a2140c827402d807e00c4005800f001a0bac024804d019a00d416f8eff20c60b7c83880f3210e3a2c14a8c75131620e41e5802c806b3bec82590451f5e415407985e70cf2262c8258efb01e641148298035052a04ac474403f8016120401bc031089500d68258efb01e6414c33d89fa8063002c0068031006a1a0c9588041240e05140f581f323e21994586858b090605248d78686806b00d498480f90d061994586804106b20fcc2c58139033604649dd83b6806b4dbc3418665161a01041ac93ad032600741f980190906194434387630ec21e7407493bd25fa07ac0ea808111be0da412f86c5082500c60058041001a006401a8e5f0062002c0068035006e0b7c00782eb007e41c48088d5904e2015c83190871d161e1202bc43f08ea4194835803b892600ea01fc00d001e002c01b82c505be00d472f8033275a162c241811d032e07ac0fc82f7031a052404d91af25020edc0c280d50ed60d8c1518077072900ce00c902905fa011c011862f0cda00ca01ac03705be002c020800f001a0fcc00c806d006a037407c809900064ee401f80ad02a200a4838906501de019c83584931d162ef201fc00d006a00dc16f82c50016003c00c9029261e055c03540338066515201ac06d006e0b7c0058041001e00341f98019006a02b48f882f305ea00a401f803d020e026c12f825b053a49d402b8e8b0386410202bc00b23e249d40d2800f001a006431a84810022015c1fb8ec10385015e81a8fad208614440994035806e0b7c162800b0082003c0068019205206ec01a90270136097c12d829d0cf6405c02c8b0d00ae4eb202cc7730eca011c011862f28aa02bc37f4037806e1a0c02c403181ba03e404492d3060200a40cd876d006101660078059200200dc82a904b001a0bac82986790bba09f4303861d0f0a227c82291cf087e18248234059801e414c00580410032003c01b905505924064056806d00520034179904b0cf2) (ReplayFast.packedGroup 6 0x15c0034015a6ce006400a4025807e0e2c0118007053215041c4925b002201b4170837300a604fc00c805901063bcc0128fe680db001c008803f24b60a641c583890046150409f837300a600640368058810f2acc5ed8f1717a9020e79682e11fed01e617580d3239a17040238181057d01b67728f27004a3cb201fc03f25fd0186030925e80cb25dc18f817480b33c841708fc6807f001c06e80310017011414d800b2399005679182e11fb5004601f8007272a17d417580d30012004499b91cd002a01b4032874500ee01642c3920c80ef0a641c5802305f9019600485f5239a00540368be11daa515432a82fd23ce174413481eb02ba4f649b386c300d20192036c06d07aa1612037cf6f058e437a032cf7b058e43a2026cf23058e3f2a01fc011266e4bfa019c6e10dba0ba2008cd8d000f001c1548065007e004404d8033009a0684024404d800e00440198a230552026c0328be1007e4d9a019c0070552026c04982a304ba01945f0803f0022002401993d903420f0c09f806e8067008c261924b26ce01343628032809b008c58682eb01a60024261924b0436101c1f982f323260c0c64882b500d2450a003c271002200fc0328be100120ff41c583890046013414e83f305fa0c04070800700ee01e41388011007e01945f0800907fa0e2c1c48023009a0a741f982fd06020384003804900ef008c18081f905fa002473683f305d601045cf84c303b2464c1e9924b0b921744978814b19221b9409185150a3a01a403b862b01060b6c0684083910a461a03bd0cd0ff24612026c065071600fc008804d00f2004403b804d80ca0e2c0118b0d054a097c1c48be1007e0044004804d2496073c362806911b21124041910b233e221c315408387a606fc1fd83f305e6001c43780550ba21482026c0650716008c586803f019e01342254079a4961b14034829680ef01941c4803f0093006409f804880df0064035c9c910d9019697f803f8132488401f40618b8221ba01fc2a504ba097c06e801105d6034c004803f0eda008c17a86690556112c026806507ba0f8c09d821900c10196057893880c303041a0404992623c7c1708fbe807f0374962844b05520a9412d825f072a002498782eb01a60fcc6f183e307b610941598060805b0bac06982f305620492008c2eb01a60044024838b27b21e8415180590e0607ac126825f048202da008c0770136004401f84810012008c0358749005a2f841ea936700ca097c398808280cb1c8417e402d8046002400885f3007e1204035873f07e61d1402e874900ee026c24a80a3005a0bac069829d072a0bf437086dd0c6a0ba201fc09900ed00b603c8666802301dc17580d30132026c016806f007e0a8c02c825f04b6021c03293d903d6479c31a8010810f0bac06980591eba18d4179801180221c0a037c02d00ee026c04c82eb01a6008c03782a304be096c97f93671eba18d417980110107020c034924b003204fc7d682d91e45020e7bd82d92085020681382c71e8d01e603c86f30dde3e94844407f83ba3d0c163902280f31cbc16c8f770dd63dea037c02300ee026c04c809304e20bac06983f300120a74736830105fa0dd439081f901c20e9c0248be107a6001c1ea8a550916170c2f886e50a2a04fc091851d003201a47f487f91f9101269ab8076805b01dc04c809305d6034c016803f00b22c3406781a125fd00fe04c8078805b01dc049809900123acc241809b00462c341ac80cf111e072403f82a3049a097c12d8081005a492c3629367006701a482182c321d100b601191e703f20fcc0048049007e00b43a283d70066052c091402d892a169c037802d0fc902060048023161a033c0e482eb01a60fcc31a82f323260044077803f013901fe0048077012602640118b0d019e07241ac847b1d66120c04d829d06020bf439081f907a60f5c1d39317072a122c091857d0b86138203bc44b0fb20aa499b807700f30e2c97f4077a66e0a9412d825f05520fcc004802300d61cfc3a2807923ce4bfc1c483d52496052c09f807680f317cc17580d307e618d4174847323d613f4406406b8be6122c035406f80120ef418e831f00dd01de0fc81f30066109c09181d880d729e4587806980be27041908bc6807b0bac06983f3057e0bc401e405f8d462f8c19089ca80b70eb405a8584807b0eb402a403385d6034c1f987450c96194c09382e8805b00241de802d0642307c3ac8c26805b279c3ac89e08033067419081748017011c18040098016002492a9261048a48742fa806a80130064016803324ea002400582a7008a017c017d1cd0bea1a0a00cc069005a00cc93a800900160064153803d008a026404d8263005e47342e080470142016a034c02d006649d4004800b1b1a0a9c04c8137001200cc005925f054e026c04c80470b82176c6c6804b00a600b493a827100320bac17e80a126de019403482df2242424c88c80738c0e19dc707403d803200f4180814500b101a68a2909b225646d43c240338016014c424402d805a150c004800b00664cdc03482a708d60ffc200804503d21d8c3d091cd06c217d49b3802e80d3002c029800906fa0e2c14f802300d601dc040807300d2020c16390f5004a43aa03bc5f5239a005c00a87212762043c0aa87a500d901ae0048087012a01dc04182e122ea00948aa4033805a)))) (q (q (ReplayFast.packedGroup 6 0xea498787650eda011c011866d0cd251ac0088013015e1d3c09080090002001c1d4930f008e091468d81cf027e0194035401387ba0ce409d4011800e4d6c1d4400d801a00443de8023268a001c006800100423562008c0070002003401082eb01a60ea490392fd00e209b42df85cb02120024003800d000200841d492fd240e01c413685bf048a18442e583f30036346c00e80070012000400680210022006c1d4920725fa01c413692af0cca2a8c00785cb0b7e07cc1de816d24aa11f423982d10d0e11940098761161e063c2aa86b50032009200dc00d0002001c01083a9240e471c00d402187e6087c010400d801a2c040038001001a35641f9822500430294096400d8002001c17580d3001a0ea490392fd00e209b42df85cb02120004003800d0752481c8e3839906da00840178f5c8043001c00d83a8803b1cfc04f401b83fe1a0a006c001000e0bac06983f30012037498788b105fe1dcc3b28047004601d4a35800d07b6044c0df8d9c801b029493283910dfd00060228001012e00fc3de8023000e00840274001800e011401f80210012006c029805b0046003417580d307e6002406e8225011e0c040258e2d0ec21e6c000812f07c1000613282eb01a60fcc1d382b1075a054c000401b8012001c0228039007e086c1e9801d243a008401d805f00ad003600d800c80770024003803f008a00e410d83d3249a007617580d307e602b40df886f02d202f42e4863901ba00741804039800e011490e8039007e008401d8049007600e4010803f000e015a01dc03925d200fa01cc007008a000c05693ad277200fc90e8009111e03741f9804300820084341821305d6034c044802901de019c01e87a10b1a01f4736805505e2110423f8039063642f40f6886b05b605d47d9803b1f5100f60038045000602b49d693b907e6002444780dd05d6034c0208089005203bc033803f0086008434180bb009a0e5c1f0840705661cb401e806100d211fc01c40698b061212030c009077a0c6c52880871265014e3d0817902fa485402983a704361cf41f0405f8f421fcc6ac40498f421fcc024405b8046013a02bc02311924d9c1cb8a2280a71e8490a8381118e047a025c3fb02fd0076063801c808b001c022803f0042012c17b804f91923562026c79b28dd012e0258007008a05146ac404b807e008400382f511923564022d221007d004600883170632279a01fc02b00421a0a015c007005500e602885d5016500de51b8b45152a3c5c5a7402fa4aa1112010c00900421d2439f87450c6a001c329802f07aa161400d80e1006e38f4011403785d6034c1f9805d060200cc308826c805f001c01086510057201c0f0402180562c04010402b8056001c6ac402b8042037434982f5268a0374349800900b60fcc010822500aa001c17580d324422954946833f0201008600483e309b6008418b831913790086003800907c6136c581831d131d0046595831d1345001e0038665268a001c34180070022002432883dc802703c40798ee705863ba2008c0070022481c12f92fd03e6199417580d307e6004c3cb8ae50fe6042c1914013800e1a0c00386650022004c903825f25fa038417580d301260d649a083e48027004c003801125fa481c03880e105d6034c00483e3065207ac0f9844b090211f40e940179a9204ea009c0070022481c12d801305522cf41ca4013800e0044903825b04be4bf40f9866505d6034c1f985f51daa0a6400983bb223a015c0298d8d239a005c015834302ee1a2c3ce8a47088a0cc4037804d0042107428a882f10ca0f0487182c71ee5004e318872305d10046003939700210036009800c8023001c5808011000e00dc022802e806f001c341803705460bcc12d825f0022001c332809300120f741588359075e0e9c1f18aa301360bac06983f307ca4b8459e8763148e1b1435480ef09be071415a8666806f0044003800907ba0e9c04d829d028a07e4970802d8ec61e743898394803300644ed401180620042012c9db001627e200cc9fd06d6273a00ac9e713c2277c2ae81da8023001c3329345000e4e5c00482a50552096c0038b3d072a0f8c1ee802d084e112a005ce3307f2156c2ae89fe800f001c008800b004a005401b803f17c201dc0d0821b24960a9c12e803900961b1401191e702ba0062025c02323ce038417580d326fa0ca40349367086d00e601191e701c20024025944324be0724229936700d243a41649146806f009406e930f006e3672012c04505360cbc17e40158016004400382eb01a600240128be100ee0a9c12f801527b2079c0f591e7008e0e84a35803924ca0f8200ac0590012008c8f381f303d60384906884b0ec21e6c1f083bb002a0574027854a802b4a7400a4059a61e1d947164025801600241f18025054e097c01c930f25fd015e9329343049500e617580d3004619a405783a0804b00241f183db0e3e001c029800b156a004417580d3053222c417e82fb011a1d94011866d0cd20384057874f0af218dc244400b800e00fc005800907a6018493b801100a6122200cd36700d24bea005c03f17c2004400382eb0012014c0128019054e011400591cd00f207ac06e85db0bf20f549ec8373054e09c404d936725f6017c02b82e1213644ac8a286070072108441891d3236a187202bcf4f1ede3ddc0398f788033) (ReplayFast.packedGroup 5 0x9f41638ffa804b174c2e386548037001c04c9332801f21c418e81c6800f001c341800f0002006c728400f800e009400d82bd0002193c3d280e30d0e172c011838b0236003c34e8178804b00c4012402b81020b0c16c8f66804b009400d80070002002432883e31a9222e4010844b08e611f40cc844905520a9400d80011b7e0e141c18229074614fc0158a73137900ae1bb800b80120ef418e800a804b001c3288001000e00241ee8d8d054a0aa49da8d49027607bc0ff4021a7960c749e4401b81fe032c003868301fe001c3288007003600049da800907c208949b780c3019202946a4934502060eec01380db047600a200dc0091916001e003801380024b2a007c2a9054e17d4086400781fe004c0008007001e225400d8c63089500760b983e0802703240658007044a003c00485a3020600741be92610025007671687630f360d741af83e1066e0cd2009c00f000e00241fe801b044a040c06d80cb014a0fb42d1887f000200744b48021089210f42e493eb02b62e241d583e10e7e004c5854021844a040c06d80c907da15f411d8160803b003c003837f0036089408180db0196030c0008d65136e11142408013027e05d4035401b86fa0aa2007c00f000222542258c630039003e003800f0896318c11285a3000e000422481871b7e0e2400d4013a33e3a2c33c867b049d003e2258c63000e08941f68001014a003c9f280130035003e2258007044a318c000800f003a0132007c44b0196001c09f847f11b211d4240800918c602ec1de83e1262e008471682a914ea1e0407a800f006e2d22010c44b18c600041cb801d854a36fc224400f800200241de830b001e286c520930b1485006e4b48010803348f451b4013820a099a008d0a71615003e01a91b4801b08dc0144007a5220006003800d000200240088665240e004c00c9345001d00663cb801b0e7e01f2009c6830021003e00380110cca2a8c000930925fa03840fc9207001a000c17580d30012483c00c801d04ca0f74426801301220d6411b876b263a003a00ec019000e0034907800100224c243328aa3240e0bac069928d0b7e172c0848259255e003e007807e80330034003801780062e62008c001001a001c0158d59261e22c41128059004619b490a8730801b00345808007001a48846ac400d8022199442680110d06000400892fd03f207ac00692070cca039417580d30012006c00c83dd07c604a49438353002d006e33282eb01a60fcc32387970c9a1cfc019805c8033001c008800125fa07e4006920704ca0bac069801380120e6c1ee80130ed60eac1af401380260f92008c00d0002001c17580d30012)) (q (ReplayFast.packedGroup 4 0x149a283dd07c6001c0008003260a496c04d83a30116024c55180210d0e352415e800d00fe19241b2821101361e0403d93b12732007c016814702e21f5c444859f0ab2077c540400da76a0314006400580024b2c001c0030d060042001c0030ca20042001c0171376001c04c920f0006025c000800900221e74343892b0032089400d81b301ae0014042805100fd006e00b80110f3a1a1c58880070132023c044800100124ed406580c307c2009c01480d3060a242200cc0070002026400880170f3a1a1c3b989bb0c7e025c00483bd2806289c9ed821123de14ec2b381db0d561bf2008c00701320004008831b04a5005e00380990012008c00b874500324d140118009002e001c04c874500321cfc1f6805d012e0894026801b0ca6192c019401b81a60c2c182890e803300043438dfc802f001c04c920f012e000400d801d08ae38b452a8763265a018c00c8017036606c41b080d9276200ac1688f5d0cf631a45a74017800e026400b401d800e0264907808f012e00040048dfd0596352400e81b307c60f7410c80fd01b20cd49d8823704b1007644580088037008c00d93450012006c11280070132483c0478089012e000452a932d004a0e5c00e810101b24ec40028010803b08941f680f7067e030c065801d00a9001601580050512) (q (ReplayFast.packedGroup 3 0x400186510025000600180011ca20014006879d0d0e3dc4003808b0126026c0028003057a00343ce864f01c61a1c9ca863f000200241b2838b07c60f741d181410042003c008853b1c7a01fc355869b01721cb4005401180220c7418389ac802310544de400b8042084400483bd0016071c00a400f8c9e4ed406280270051003600280231546000c0038001268a4c14114802101360e8c29f8011001e00040018005268a4c1400393950546022c04986870ed235240048667057a0f8c1a883dd276a11ec0e2800d027636fc4df84a7026900460018001000a008c9a2822915460084003930501360e8c29f83950012) (ReplayFast.packedGroup 0 0x434180048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36140 : (runProg 6 (evenMask 217) (s36140,get4 s36140 0) p36140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7177,(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4889,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),Z5704,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2595 49),Z6460,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3746,(R Z7286 u108 108),(R Z165 u36 36)⟩,⟨Z979,Z5045,Z979,Z979⟩,⟨(R u102 Z1969 102),Z5869,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6608,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4134 u26 26) u90 90),(R (R Z7469 u104 104) u108 108),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1180 u88 88),(R (R Z5223 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2148,(R Z6084 u108 108),Z2148,Z2148⟩,⟨(R Z3120 u108 108),Z6768,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),Z4753,(R Z7761 u108 108),(R Z613 u108 108)⟩,⟨Z1427,(R Z5493 u106 106),Z1427,Z1427⟩,⟨(R u102 Z2394 102),(R Z6223 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3264,Z6984,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7195 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z790 79),Z4913,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1736 u36 36),Z5748,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2672 u36 36),Z6496,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,Z7345,(R u1 Z200 1)⟩,⟨(R Z1017 u88 88),(R Z5095 u106 106),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2015,Z5980,Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4390 u26 26) u90 90),(R Z7640 u116 116),(R u65 Z452 65)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5262,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨(R u127 Z3162 127),Z6885,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4782,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1466,(R (R Z5529 u26 26) u90 90),Z1466,Z1466⟩,⟨Z2478,Z6260,Z2478,Z2478⟩,⟨(R u127 Z3297 127),Z7032,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7236,(R u65 Z62 65)⟩,⟨Z906,Z4961,Z906,Z906⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5828,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u22 Z2766 22),Z6547,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z275,Z3860,(R Z7382 u104 104),Z275⟩,⟨Z1075,Z5144,Z1075,Z1075⟩,⟨(R (R Z2056 u36 36) u38 38),Z6016,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z3012 u106 106),(R (R Z6680 u108 108) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4486 u106 106),(R Z7680 u108 108),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1283 u90 90),Z5301,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2263 u36 36),Z6167,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3214,Z6911,Z3214,Z3214⟩⟩,⟨⟨Z708,(R (R (R Z4819 u26 26) u90 90) u106 106),Z708,Z708⟩,⟨Z1503,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2526 113),Z6291,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7052,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,(R Z7254 u116 116),(R u1 Z101 1)⟩,⟨Z951,Z5008,Z951,Z951⟩,⟨(R u102 Z1900 102),(R Z5847 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2837 127),(R Z6576 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,(R Z7427 u104 104),(R u79 Z340 79)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5179,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R Z2130 u106 106),Z6044,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),Z6711,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4682,(R (R Z7713 u104 104) u108 108),(R u79 Z557 79)⟩,⟨Z1392,(R (R Z5429 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2354,Z6198,Z2354,Z2354⟩,⟨(R u127 Z3248 127),Z6936,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4855,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5584 u26 26) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z6344,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R Z7123 u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3559,Z7182,(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4894,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5729,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6474 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3760,(R Z7291 u116 116),(R u100 Z174 100)⟩,⟨(R u24 Z983 24),Z5052,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5886,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6616,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4198 u26 26) u90 90),(R (R Z7480 u108 108) u116 116),(R u1 Z414 1)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R (R Z5231 u26 26) u90 90),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2152,(R Z6092 u116 116),Z2152,Z2152⟩,⟨Z3124,Z6791,Z3124,Z3124⟩⟩,⟨⟨Z618,Z4763,(R (R (R Z7824 u104 104) u108 108) u116 116),Z618⟩,⟨Z1437,Z5502,Z1437,Z1437⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6231,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6989 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z7200,(R u65 Z34 65)⟩,⟨(R u79 Z794 79),(R (R Z4923 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6520,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,Z7349,(R u65 Z221 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5101,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z2025 u104 104),Z5991,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,(R Z6655 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z463,(R (R Z4406 u26 26) u90 90),(R Z7649 u116 116),Z463⟩,⟨(R u24 Z1202 24),Z5266,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2240 u108 108),Z6136,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R Z6894 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z680,Z4802,Z680,Z680⟩,⟨Z1479,(R (R Z5536 u26 26) u90 90),Z1479,Z1479⟩,⟨(R Z2503 u108 108),Z6270,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3317,Z7037,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z7240,(R u65 Z66 65)⟩,⟨(R Z914 u90 90),(R (R Z4968 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5832,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u102 Z2782 102),Z6555,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3868,(R (R Z7389 u108 108) u116 116),(R u102 Z286 102)⟩,⟨(R u24 (R u22 Z1080 22) 24),(R Z5165 u106 106),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2089,Z6023,Z2089,Z2089⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6688 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z518 15),Z4540,Z7688,(R u15 Z518 15)⟩,⟨Z1343,Z5307,Z1343,Z1343⟩,⟨Z2303,Z6172,Z2303,Z2303⟩,⟨Z3221,Z6915,Z3221,Z3221⟩⟩,⟨⟨Z714,(R (R Z4824 u26 26) u90 90),Z714,Z714⟩,⟨Z1510,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6312,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7067,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R Z7269 u116 116),(R u65 Z115 65)⟩,⟨Z965,(R Z5029 u106 106),Z965,Z965⟩,⟨(R u102 Z1907 102),(R Z5851 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2847 127),Z6587,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,(R (R Z3995 u26 26) u90 90),Z7433,Z349⟩,⟨(R u22 Z1096 22),Z5187,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2135,Z6062,Z2135,Z2135⟩,⟨Z3082,Z6716,Z3082,Z3082⟩⟩,⟨⟨Z581,Z4712,(R Z7717 u104 104),Z581⟩,⟨Z1400,Z5440,Z1400,Z1400⟩,⟨Z2361,Z6204,Z2361,Z2361⟩,⟨(R u127 Z3252 127),Z6944,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4876 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5604,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6416,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,Z7144,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7186,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z4899,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5735 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6483 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3764,Z7305,(R u100 Z182 100)⟩,⟨(R u24 Z987 24),Z5062,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z6623,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4247,(R Z7573 u108 108),(R u65 Z434 65)⟩,⟨(R u24 Z1190 24),Z5236,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2156,Z6099,Z2156,Z2156⟩,⟨(R u63 Z3128 63),(R Z6832 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4772,(R (R Z7830 u104 104) u116 116),(R u15 Z622 15)⟩,⟨(R Z1441 u90 90),Z5507,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6242,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z6999,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7224 u116 116),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4930 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5820 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2731 113),Z6528,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R Z7357 u108 108),(R u65 Z232 65)⟩,⟨Z1063,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1063,Z1063⟩,⟨Z2038,Z5998,Z2038,Z2038⟩,⟨Z2971,(R Z6663 u116 116),Z2971,Z2971⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4412 u26 26) u90 90),(R Z7662 u108 108),(R Z483 u26 26)⟩,⟨(R Z1259 u26 26),(R Z5292 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2246,Z6148,Z2246,Z2246⟩,⟨Z3197,Z6901,Z3197,Z3197⟩⟩,⟨⟨Z691,Z4809,Z691,Z691⟩,⟨Z1490,(R (R Z5540 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z6278,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,Z7043,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7244,(R u65 Z70 65)⟩,⟨Z925,(R (R Z4976 u26 26) u90 90),Z925,Z925⟩,⟨Z1886,(R Z5838 u106 106),Z1886,Z1886⟩,⟨(R u102 Z2793 102),(R Z6560 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,Z7393,(R u15 Z308 15)⟩,⟨(R u22 Z1084 22),Z5170,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2102,Z6028,Z2102,Z2102⟩,⟨(R u63 Z3037 63),Z6699,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4634,Z7693,(R u79 Z539 79)⟩,⟨Z1366,Z5311,Z1366,Z1366⟩,⟨Z2343,Z6188,Z2343,Z2343⟩,⟨Z3225,Z6921,Z3225,Z3225⟩⟩,⟨⟨Z718,Z4834,Z718,Z718⟩,⟨(R u22 Z1520 22),(R (R Z5574 u26 26) u90 90),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2534 113),(R Z6322 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7079 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7276 u104 104),(R u65 Z126 65)⟩,⟨Z970,(R Z5036 u106 106),Z970,Z970⟩,⟨(R u102 Z1955 102),Z5856,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2855,(R Z6592 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u24 Z369 24),Z4018,(R Z7437 u104 104),(R u24 Z369 24)⟩,⟨Z1155,Z5211,Z1155,Z1155⟩,⟨Z2140,Z6068,Z2140,Z2140⟩,⟨Z3089,Z6731,Z3089,Z3089⟩⟩,⟨⟨Z590,(R (R Z4737 u26 26) u90 90),(R Z7726 u108 108),Z590⟩,⟨Z1404,Z5459,Z1404,Z1404⟩,⟨(R Z2374 u38 38),Z6212,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3256 127),(R Z6975 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4880,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5639,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6438 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,Z7161,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7191,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4904,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,Z5739,Z1712,Z1712⟩,⟨Z2665,Z6491,Z2665,Z2665⟩⟩,⟨⟨(R u100 Z186 100),Z3771,(R Z7340 u116 116),(R u100 Z186 100)⟩,⟨Z998,Z5072,Z998,Z998⟩,⟨Z1999,Z5966,Z1999,Z1999⟩,⟨(R u113 Z2943 113),(R Z6632 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4370 u26 26) u90 90),Z7633,(R u65 Z446 65)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5255,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2212,Z6106,Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4778,(R (R Z7846 u108 108) u116 116),(R u79 Z648 79)⟩,⟨Z1445,(R (R Z5516 u26 26) u90 90),Z1445,Z1445⟩,⟨Z2465,Z6250,Z2465,Z2465⟩,⟨(R u127 Z3293 127),(R Z7020 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7231 u104 104),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4935,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),Z5824,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2739 113),Z6536,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z7374 u116 116),(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),Z5125,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6008,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2989 u26 26),Z6672,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z496,(R (R Z4420 u26 26) u90 90),(R Z7673 u108 108),Z496⟩,⟨Z1274,(R Z5296 u106 106),Z1274,Z1274⟩,⟨Z2254,Z6156,Z2254,Z2254⟩,⟨Z3208,Z6907,Z3208,Z3208⟩⟩,⟨⟨Z696,(R (R Z4813 u26 26) u90 90),Z696,Z696⟩,⟨Z1497,(R (R Z5561 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u49 Z2517 49),(R Z6284 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3351,(R Z7048 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,(R Z7250 u104 104),(R u1 Z90 1)⟩,⟨Z941,Z4989,Z941,Z941⟩,⟨(R Z1893 u38 38),(R Z5843 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),Z6567,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,Z7397,(R u79 Z328 79)⟩,⟨(R u24 (R u22 Z1088 22) 24),(R Z5175 u106 106),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2109,Z6036,Z2109,Z2109⟩,⟨(R u127 Z3051 127),(R Z6704 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4661 u106 106),(R Z7702 u116 116),(R u79 Z550 79)⟩,⟨Z1381,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1381,Z1381⟩,⟨Z2348,Z6192,Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z6930,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4851,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1542,(R (R Z5580 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2540 113),Z6336,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z7113 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,Z7281,(R u65 Z130 65)⟩,⟨(R u24 Z975 24),(R Z5040 u106 106),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1959 102),Z5863,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u24 Z2875 24),Z6599,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z390,Z4039,Z7443,Z390⟩,⟨Z1174,Z5219,Z1174,Z1174⟩,⟨Z2144,(R Z6074 u104 104),Z2144,Z2144⟩,⟨Z3101,Z6752,Z3101,Z3101⟩⟩,⟨⟨Z602,Z4747,(R (R Z7749 u104 104) u108 108),Z602⟩,⟨Z1414,Z5463,Z1414,Z1414⟩,⟨(R u102 Z2382 102),Z6219,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),Z6980,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4885 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1629,Z5655,Z1629,Z1629⟩,⟨(R u113 Z2576 113),Z6448,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3505,Z7172,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7178,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4890,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1655,(R Z5725 u106 106),Z1655,Z1655⟩,⟨(R u49 Z2596 49),Z6464,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3756,(R Z7287 u116 116),(R Z166 u36 36)⟩,⟨Z980,Z5047,Z980,Z980⟩,⟨(R u102 Z1970 102),Z5870,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6611 u108 108),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4142,(R (R Z7471 u104 104) u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨Z1181,(R (R Z5224 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2149,Z6087,Z2149,Z2149⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6776 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4754 u26 26) u90 90),(R Z7766 u116 116),(R Z614 u108 108)⟩,⟨Z1428,Z5496,Z1428,Z1428⟩,⟨(R Z2397 u106 106),(R Z6224 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3265 63),(R Z6985 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R Z7197 u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z791 79),Z4918,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1737 u38 38),Z5749,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2673 u36 36),Z6500,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3795,(R Z7346 u104 104),(R u1 Z201 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5097,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2016,Z5982,Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R Z6646 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,(R (R Z4392 u26 26) u90 90),Z7641,Z455⟩,⟨(R u24 Z1199 24),Z5263,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2236 u108 108),Z6128,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),Z6889,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4783,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1468,(R (R Z5530 u26 26) u90 90),Z1468,Z1468⟩,⟨Z2479,Z6264,Z2479,Z2479⟩,⟨(R u127 Z3298 127),(R Z7034 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7237,(R u65 Z63 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4962,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5829,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u22 Z2768 22),Z6548,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u102 Z277 102),Z3861,(R Z7385 u116 116),(R u102 Z277 102)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z5145,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2083,(R Z6018 u116 116),Z2083,Z2083⟩,⟨(R Z3013 u90 90),(R Z6683 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4502,(R Z7681 u108 108),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1285 u90 90),Z5303,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2267 u36 36),Z6168,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3215,(R Z6912 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z709,(R (R Z4821 u26 26) u90 90),Z709,Z709⟩,⟨Z1504,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2527 113),Z6292,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z7058,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3696,Z7255,(R u1 Z102 1)⟩,⟨Z960,Z5009,Z960,Z960⟩,⟨(R u102 Z1901 102),(R Z5848 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3984,Z7428,(R u79 Z341 79)⟩,⟨(R u22 Z1093 22),Z5183,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2131 u106 106),Z6052,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),Z6712,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z565,Z4694,(R Z7714 u104 104),Z565⟩,⟨Z1393,(R (R Z5430 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2355,Z6200,Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R Z6939 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4856,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5585 u26 26) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),Z6348,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,Z7126,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R Z7183 u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4895,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5730,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6476 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3761,Z7292,(R u100 Z177 100)⟩,⟨Z984,Z5054,Z984,Z984⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5942 u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2912,(R Z6618 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z4210,(R Z7481 u108 108),(R u1 Z415 1)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R (R Z5232 u26 26) u90 90),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2153,Z6094,Z2153,Z2153⟩,⟨(R u63 Z3125 63),(R Z6824 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4765,(R (R Z7825 u104 104) u108 108),(R u15 Z619 15)⟩,⟨Z1438,Z5503,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6232,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z6990,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7201,Z35⟩,⟨Z810,Z4924,Z810,Z810⟩,⟨Z1785,(R Z5817 u106 106),Z1785,Z1785⟩,⟨(R u49 Z2717 49),(R Z6522 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,(R Z7350 u116 116),(R u65 Z225 65)⟩,⟨Z1023,(R (R Z5102 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2027 u104 104),Z5992,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R Z6656 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z472,(R (R Z4409 u26 26) u90 90),Z7650,Z472⟩,⟨(R u24 Z1207 24),Z5267,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2241,Z6139,Z2241,Z2241⟩,⟨Z3194,(R Z6896 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z688,Z4805,Z688,Z688⟩,⟨Z1480,(R (R Z5537 u26 26) u90 90),Z1480,Z1480⟩,⟨(R Z2504 u104 104),Z6272,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3318,Z7038,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R Z7241 u104 104),(R u65 Z67 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4972 u26 26) u90 90) u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5833,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u102 Z2787 102),Z6556,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3873,(R Z7390 u108 108),(R u102 Z288 102)⟩,⟨(R u22 Z1081 22),Z5166,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2093,Z6024,Z2093,Z2093⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6692 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4542,Z7689,(R u15 Z519 15)⟩,⟨Z1349,Z5308,Z1349,Z1349⟩,⟨Z2304,Z6174,Z2304,Z2304⟩,⟨Z3222,Z6916,Z3222,Z3222⟩⟩,⟨⟨Z715,(R (R Z4825 u26 26) u90 90),Z715,Z715⟩,⟨(R u22 Z1514 22),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2531 113),Z6314,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,Z7070,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,Z7270,(R u65 Z116 65)⟩,⟨Z966,Z5030,Z966,Z966⟩,⟨Z1911,Z5853,Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6588,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,(R (R Z3996 u26 26) u90 90),Z7434,Z353⟩,⟨Z1129,Z5189,Z1129,Z1129⟩,⟨Z2137,Z6063,Z2137,Z2137⟩,⟨Z3085,Z6720,Z3085,Z3085⟩⟩,⟨⟨Z585,Z4721,Z7721,Z585⟩,⟨Z1401,Z5456,Z1401,Z1401⟩,⟨Z2364,(R Z6206 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z6945,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4877,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5605,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6424 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R (R Z7155 u104 104) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,Z7187,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4900,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5736 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6484 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3765,Z7332,(R u100 Z183 100)⟩,⟨(R u24 Z988 24),Z5069,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1978,Z5960,Z1978,Z1978⟩,⟨(R u49 Z2930 49),Z6624,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4314 u26 26) u90 90),Z7584,(R u65 Z437 65)⟩,⟨(R u24 Z1191 24),Z5244,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2159,Z6100,Z2159,Z2159⟩,⟨(R u63 Z3137 63),(R Z6836 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4773,(R (R Z7831 u104 104) u116 116),(R u79 Z645 79)⟩,⟨(R Z1442 u90 90),(R (R Z5510 u26 26) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6244,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z7007,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7227,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4931,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5821 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2732 113),Z6532,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7359 u116 116),(R u65 Z233 65)⟩,⟨Z1064,(R (R Z5112 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2039,Z6000,Z2039,Z2039⟩,⟨Z2976,(R Z6664 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4414 u26 26) u90 90),(R (R Z7668 u104 104) u108 108),(R Z484 u26 26)⟩,⟨(R Z1260 u26 26),(R Z5293 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2248,(R Z6151 u108 108),Z2248,Z2248⟩,⟨Z3200,Z6902,Z3200,Z3200⟩⟩,⟨⟨Z693,Z4810,Z693,Z693⟩,⟨Z1494,(R (R Z5541 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2514 49),Z6280,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z7044,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R Z7245 u116 116),(R u65 Z71 65)⟩,⟨Z935,(R (R Z4977 u26 26) u90 90),Z935,Z935⟩,⟨Z1887,(R Z5839 u106 106),Z1887,Z1887⟩,⟨(R u102 Z2796 102),Z6562,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,Z7394,(R u15 Z309 15)⟩,⟨(R u22 Z1085 22),(R Z5172 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2104,Z6032,Z2104,Z2104⟩,⟨(R u127 Z3045 127),Z6700,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4637,(R Z7694 u116 116),(R u79 Z543 79)⟩,⟨Z1369,(R (R Z5418 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2344,Z6189,Z2344,Z2344⟩,⟨Z3226,(R Z6925 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z719,Z4835,Z719,Z719⟩,⟨Z1529,(R (R Z5577 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2536 113),(R Z6324 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z7080,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R Z7278 u108 108),(R u65 Z127 65)⟩,⟨(R u24 Z971 24),(R Z5037 u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1956 102),Z5857,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2859,Z6594,Z2859,Z2859⟩⟩,⟨⟨(R u24 Z372 24),Z4034,Z7440,(R u24 Z372 24)⟩,⟨Z1167,Z5214,Z1167,Z1167⟩,⟨Z2141,Z6070,Z2141,Z2141⟩,⟨Z3091,Z6746,Z3091,Z3091⟩⟩,⟨⟨Z591,Z4738,Z7728,Z591⟩,⟨Z1411,Z5460,Z1411,Z1411⟩,⟨(R u102 Z2376 102),(R Z6215 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3257 127),Z6976,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4881,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5643,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6440 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R Z7163 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7192,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z4906,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5740,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),Z6492,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z187 100),Z3773,Z7341,(R u100 Z187 100)⟩,⟨Z999,(R (R Z5088 u26 26) u90 90),Z999,Z999⟩,⟨Z2001,Z5968,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4372 u26 26) u90 90),(R Z7636 u104 104),(R u65 Z447 65)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5256,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2214,Z6108,Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R Z6867 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4779,(R (R Z7847 u108 108) u116 116),(R u79 Z656 79)⟩,⟨(R Z1446 u90 90),(R (R Z5518 u26 26) u90 90),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2471,Z6252,Z2471,Z2471⟩,⟨(R u127 Z3294 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z7232,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4936,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),Z5825,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),Z6539,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3848,(R (R Z7378 u104 104) u108 108),Z247⟩,⟨(R Z1071 u86 86),Z5127,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6011 u108 108),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2990 u26 26),(R Z6675 u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z506 u90 90),Z4426,Z7677,(R Z506 u90 90)⟩,⟨Z1277,(R Z5297 u106 106),Z1277,Z1277⟩,⟨Z2255,(R Z6159 u116 116),Z2255,Z2255⟩,⟨Z3209,Z6908,Z3209,Z3209⟩⟩,⟨⟨Z697,(R (R Z4814 u26 26) u90 90),Z697,Z697⟩,⟨Z1499,(R (R Z5562 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6286,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z7049,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7251,(R u1 Z91 1)⟩,⟨Z948,Z4991,Z948,Z948⟩,⟨(R Z1894 u38 38),(R Z5844 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2821 63),Z6568,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3882,Z7412,(R u79 Z331 79)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R Z5176 u106 106),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2121,Z6038,Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R Z6706 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4662 u106 106),Z7703,(R u79 Z551 79)⟩,⟨Z1388,(R (R Z5426 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2349,Z6194,Z2349,Z2349⟩,⟨(R u63 Z3239 63),Z6931,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4852 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5581 u26 26) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2541,(R Z6338 u116 116),Z2541,Z2541⟩,⟨Z3452,Z7116,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3737,(R Z7283 u108 108),Z141⟩,⟨(R u24 Z976 24),Z5042,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1960 102),Z5864,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u24 Z2878 24),Z6600,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4066 u26 26) u90 90),(R Z7450 u116 116),(R Z400 u88 88)⟩,⟨(R Z1176 u88 88),Z5220,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,(R Z6076 u104 104),Z2145,Z2145⟩,⟨Z3110,Z6753,Z3110,Z3110⟩⟩,⟨⟨Z605,Z4748,(R (R Z7751 u104 104) u116 116),Z605⟩,⟨(R Z1415 u26 26),Z5485,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u102 Z2383 102),Z6220,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),Z6981,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4886 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1644,(R Z5656 u106 106),Z1644,Z1644⟩,⟨(R u113 Z2577 113),Z6452,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3506,Z7173,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,Z7180,(R u1 Z5 1)⟩,⟨Z758,Z4891,Z758,Z758⟩,⟨(R Z1656 u88 88),Z5726,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2597 49),(R Z6468 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3758,Z7288,(R Z167 u36 36)⟩,⟨(R u24 Z981 24),Z5048,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5872,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6612 u108 108),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4146,(R Z7472 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R (R Z5227 u26 26) u90 90),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2150,Z6088,Z2150,Z2150⟩,⟨(R (R Z3122 u108 108) u116 116),Z6777,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z615 u108 108),Z4757,(R Z7790 u108 108),(R Z615 u108 108)⟩,⟨Z1429,Z5499,Z1429,Z1429⟩,⟨Z2401,Z6226,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z6987 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z7198,(R u65 Z31 65)⟩,⟨(R u79 Z792 79),Z4919,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5750,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2700,Z6504,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3799,Z7347,(R u1 Z206 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5098,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2022,Z5984,Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z6648 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,(R (R (R Z4393 u26 26) u90 90) u106 106),Z7646,Z459⟩,⟨(R u24 Z1200 24),Z5264,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2237 u108 108),Z6131,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),Z6890,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R (R Z4799 u26 26) u90 90),Z671,Z671⟩,⟨Z1471,(R (R Z5531 u26 26) u90 90),Z1471,Z1471⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6266 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3299 127),(R Z7035 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,Z7238,(R u65 Z64 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4963,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5830,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2774 u38 38),(R Z6551 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3863,Z7386,(R u102 Z282 102)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z5146,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2084,(R Z6020 u116 116),Z2084,Z2084⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6684 u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4534,(R Z7685 u116 116),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1286 u90 90),Z5304,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,Z6169,Z2295,Z2295⟩,⟨Z3218,Z6913,Z3218,Z3218⟩⟩,⟨⟨Z711,(R (R Z4822 u26 26) u90 90),Z711,Z711⟩,⟨(R u22 Z1508 22),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2528 113),Z6304,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z7063 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,Z7263,(R u1 Z103 1)⟩,⟨Z961,Z5010,Z961,Z961⟩,⟨(R u102 Z1905 102),(R Z5849 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2841 127),(R Z6583 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3993 u26 26) u90 90),(R Z7429 u108 108),(R u79 Z343 79)⟩,⟨(R u22 Z1094 22),Z5184,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2133 u106 106),Z6056,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3068,Z6713,Z3068,Z3068⟩⟩,⟨⟨Z579,Z4698,(R (R Z7715 u104 104) u116 116),Z579⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨Z2358,Z6202,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z6941 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4857,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5586 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6404,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,Z7127,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,Z7184,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4897,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5731,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6480,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z179,Z3762,Z7296,Z179⟩,⟨Z985,Z5058,Z985,Z985⟩,⟨(R u102 Z1975 102),Z5954,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2920 49),(R Z6620 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),Z4212,(R Z7486 u116 116),(R u1 Z423 1)⟩,⟨(R u24 Z1187 24),(R (R Z5233 u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2154,Z6095,Z2154,Z2154⟩,⟨(R u63 Z3126 63),(R Z6826 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4769,(R (R Z7826 u104 104) u108 108),(R u15 Z620 15)⟩,⟨Z1439,Z5505,Z1439,Z1439⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6234,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z6991,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7221,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4925,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5818 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6524 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,Z7351,(R u65 Z226 65)⟩,⟨(R u22 Z1025 22),(R (R Z5103 u26 26) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2028 u104 104),Z5994,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2966,Z6659,Z2966,Z2966⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4410 u26 26) u90 90),Z7651,(R Z480 u26 26)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨Z2243,Z6140,Z2243,Z2243⟩,⟨Z3195,(R Z6898 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z689,(R Z4806 u106 106),Z689,Z689⟩,⟨Z1481,(R (R Z5538 u26 26) u90 90),Z1481,Z1481⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6274 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3320,Z7041,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,Z7242,(R u65 Z68 65)⟩,⟨Z917,(R (R Z4973 u26 26) u90 90),Z917,Z917⟩,⟨Z1871,Z5834,Z1871,Z1871⟩,⟨Z2790,(R Z6558 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z291 102),Z3874,(R Z7391 u108 108),(R u102 Z291 102)⟩,⟨(R u22 Z1082 22),Z5167,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2095,Z6026,Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z6695,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4550,(R Z7690 u104 104),(R u15 Z524 15)⟩,⟨Z1356,Z5309,Z1356,Z1356⟩,⟨Z2318,Z6176,Z2318,Z2318⟩,⟨Z3223,Z6917,Z3223,Z3223⟩⟩,⟨⟨Z716,Z4827,Z716,Z716⟩,⟨(R u22 Z1515 22),(R (R Z5572 u26 26) u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2532 113),Z6316,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,(R Z7075 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R (R Z7273 u104 104) u108 108),(R u65 Z117 65)⟩,⟨Z967,Z5031,Z967,Z967⟩,⟨Z1917,Z5854,Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R Z6590 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4002,Z7435,(R u24 Z365 24)⟩,⟨(R u24 Z1130 24),Z5191,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2138,Z6064,Z2138,Z2138⟩,⟨Z3086,(R Z6726 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z587,Z4734,(R (R Z7724 u108 108) u116 116),Z587⟩,⟨Z1402,(R Z5457 u106 106),Z1402,Z1402⟩,⟨Z2367,(R Z6208 u104 104),Z2367,Z2367⟩,⟨(R u127 Z3254 127),Z6971,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4878,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5606,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6428,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R Z7156 u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7189,(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4901,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2654,Z6486,Z2654,Z2654⟩⟩,⟨⟨Z184,Z3767,(R Z7336 u104 104),Z184⟩,⟨(R u24 Z989 24),Z5070,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1980,Z5962,Z1980,Z1980⟩,⟨(R u49 Z2932 49),Z6627,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4316 u26 26) u90 90),Z7586,(R u65 Z440 65)⟩,⟨(R u24 Z1192 24),Z5245,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u63 Z3139 63),Z6837,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4776,(R Z7832 u104 104),(R u79 Z646 79)⟩,⟨(R Z1443 u90 90),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6246,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7017 u104 104) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z7228,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4933,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1797 100),(R Z5822 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2733 113),Z6534,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,Z7360,(R u65 Z237 65)⟩,⟨Z1065,(R (R Z5113 u26 26) u90 90),Z1065,Z1065⟩,⟨Z2040,(R Z6002 u104 104),Z2040,Z2040⟩,⟨Z2977,Z6668,Z2977,Z2977⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4416 u26 26) u90 90),(R (R Z7670 u104 104) u116 116),(R Z485 u26 26)⟩,⟨Z1261,(R Z5294 u106 106),Z1261,Z1261⟩,⟨Z2249,(R Z6152 u108 108),Z2249,Z2249⟩,⟨Z3201,Z6905,Z3201,Z3201⟩⟩,⟨⟨Z694,Z4811,Z694,Z694⟩,⟨Z1495,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z6282 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z7046 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z7246,Z88⟩,⟨Z939,Z4980,Z939,Z939⟩,⟨Z1891,(R Z5840 u106 106),Z1891,Z1891⟩,⟨(R Z2801 u86 86),Z6563,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z314 15),Z3879,(R Z7395 u116 116),(R u15 Z314 15)⟩,⟨(R u22 Z1086 22),(R Z5173 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2107,Z6034,Z2107,Z2107⟩,⟨(R u127 Z3049 127),(R Z6702 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4638,Z7695,(R u79 Z544 79)⟩,⟨Z1375,(R (R Z5420 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2345,Z6190,Z2345,Z2345⟩,⟨Z3227,(R Z6927 u108 108),Z3227,Z3227⟩⟩,⟨⟨Z720,Z4836,Z720,Z720⟩,⟨Z1530,(R (R Z5578 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2537 113),(R Z6331 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,Z7108,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,Z7279,(R u65 Z128 65)⟩,⟨Z973,(R Z5038 u106 106),Z973,Z973⟩,⟨(R u102 Z1957 102),Z5858,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2871,Z6595,Z2871,Z2871⟩⟩,⟨⟨Z375,Z4037,(R Z7441 u116 116),Z375⟩,⟨Z1168,(R Z5215 u106 106),Z1168,Z1168⟩,⟨Z2142,Z6071,Z2142,Z2142⟩,⟨Z3094,Z6748,Z3094,Z3094⟩⟩,⟨⟨Z593,Z4740,(R Z7730 u116 116),Z593⟩,⟨Z1412,Z5461,Z1412,Z1412⟩,⟨Z2377,(R Z6216 u108 108),Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z6977 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4883 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1606,Z5647,Z1606,Z1606⟩,⟨(R u113 Z2574 113),Z6444,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3500,(R Z7165 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z7193,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4908,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5744,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),Z6494,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z188,Z3774,Z7342,Z188⟩,⟨Z1004,Z5089,Z1004,Z1004⟩,⟨Z2002,Z5970,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z6640 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4378 u26 26) u90 90),(R Z7638 u108 108),(R u65 Z449 65)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5260,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2229,Z6112,Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R Z6881 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4780,(R Z7852 u116 116),(R u79 Z657 79)⟩,⟨Z1447,(R (R Z5519 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2472,Z6254,Z2472,Z2472⟩,⟨(R u127 Z3295 127),(R Z7029 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7233 u108 108),(R u1 Z44 1)⟩,⟨Z864,(R (R Z4952 u26 26) u90 90),Z864,Z864⟩,⟨Z1817,Z5826,Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6540,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3849,(R (R Z7380 u104 104) u116 116),(R u22 Z261 22)⟩,⟨(R Z1072 u86 86),Z5134,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6012 u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2992,(R Z6676 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z507 u106 106),Z4458,(R Z7678 u108 108),(R Z507 u106 106)⟩,⟨Z1280,Z5299,Z1280,Z1280⟩,⟨Z2258,(R Z6160 u116 116),Z2258,Z2258⟩,⟨Z3210,Z6909,Z3210,Z3210⟩⟩,⟨⟨Z702,(R (R Z4815 u26 26) u90 90),Z702,Z702⟩,⟨Z1500,(R (R Z5563 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6288,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z7050 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R Z7252 u108 108),(R u1 Z92 1)⟩,⟨Z949,Z5004,Z949,Z949⟩,⟨(R Z1896 u38 38),(R Z5845 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6571,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,Z7423,(R u79 Z334 79)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R Z5177 u106 106),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2122,Z6040,Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z6707 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4678,(R Z7709 u116 116),(R u79 Z555 79)⟩,⟨Z1389,(R (R Z5427 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2351,Z6195,Z2351,Z2351⟩,⟨(R u63 Z3242 63),Z6934,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4853,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5582 u26 26) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R Z6340 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,Z7117,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3741,(R (R Z7284 u108 108) u116 116),(R Z163 u36 36)⟩,⟨(R u24 Z977 24),Z5043,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1967 102),Z5865,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2880,(R Z6604 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R Z401 u104 104),Z4110,Z7451,(R Z401 u104 104)⟩,⟨(R Z1177 u88 88),Z5221,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,Z6080,Z2146,Z2146⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6761 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z608,Z4749,(R Z7752 u104 104),Z608⟩,⟨Z1425,(R Z5490 u106 106),Z1425,Z1425⟩,⟨(R u102 Z2388 102),(R Z6221 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3262 127),Z6982,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4887 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1645,Z5659,Z1645,Z1645⟩,⟨(R Z2593 u116 116),Z6454,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3538,Z7175,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3555,(R Z7181 u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),Z4892,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),Z5727,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2598 49),Z6472,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z173,Z3759,(R Z7290 u116 116),Z173⟩,⟨(R u24 Z982 24),Z5051,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5882,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6615,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z406,Z4178,(R Z7473 u104 104),Z406⟩,⟨(R u24 (R u22 Z1184 22) 24),(R (R (R Z5228 u26 26) u90 90) u106 106),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2151,(R Z6090 u116 116),Z2151,Z2151⟩,⟨(R (R Z3123 u108 108) u116 116),Z6782,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4761 u106 106),Z7796,(R Z616 u108 108)⟩,⟨Z1430,Z5500,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6228,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z6988,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R Z7199 u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4922,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5751,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2706 49),Z6512,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R Z7348 u108 108),(R u1 Z213 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5099,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2024 u104 104),Z5990,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6652 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,(R (R (R Z4395 u26 26) u90 90) u106 106),(R Z7647 u108 108),Z460⟩,⟨(R u24 Z1201 24),Z5265,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2238 u108 108),Z6132,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),Z6891,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,Z4800,Z676,Z676⟩,⟨Z1478,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1478,Z1478⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6268 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),Z7036,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,Z7239,(R u65 Z65 65)⟩,⟨(R Z913 u86 86),(R (R Z4966 u26 26) u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5831,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2781,(R Z6552 u108 108),Z2781,Z2781⟩⟩,⟨⟨Z284,Z3866,Z7387,Z284⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5147,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2086,Z6022,Z2086,Z2086⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6687 u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z512,Z4538,Z7687,Z512⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨Z2300,Z6170,Z2300,Z2300⟩,⟨Z3220,(R Z6914 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z712,(R (R Z4823 u26 26) u90 90),Z712,Z712⟩,⟨(R u22 Z1509 22),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2529 113),Z6310,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7066,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R Z7267 u108 108),(R u1 Z104 1)⟩,⟨Z964,Z5011,Z964,Z964⟩,⟨(R u102 Z1906 102),(R Z5850 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2846 127),(R Z6584 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3994 u26 26) u90 90),Z7432,(R u79 Z346 79)⟩,⟨(R u22 Z1095 22),Z5186,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2134 u106 106),Z6060,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3071,Z6714,Z3071,Z3071⟩⟩,⟨⟨Z580,Z4710,(R Z7716 u104 104),Z580⟩,⟨Z1399,Z5439,Z1399,Z1399⟩,⟨Z2360,Z6203,Z2360,Z2360⟩,⟨(R u127 Z3251 127),(R Z6943 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4858,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5600,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6412,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,Z7135,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R Z7185 u116 116),(R u1 Z11 1)⟩,⟨(R u15 Z764 15),Z4898,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5734 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6482 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3763,(R Z7302 u108 108),(R u100 Z180 100)⟩,⟨Z986,(R (R Z5059 u26 26) u90 90),Z986,Z986⟩,⟨(R (R u102 Z1976 102) u104 104),Z5956,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2921 49),Z6622,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4242,Z7488,(R u1 Z426 1)⟩,⟨(R u24 Z1189 24),(R (R Z5234 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2155,Z6096,Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z6829,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4770 u26 26) u90 90),(R Z7829 u104 104),(R u15 Z621 15)⟩,⟨Z1440,Z5506,Z1440,Z1440⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6236,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6996 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z7222 u108 108),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4926,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5819 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),Z6526,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7352,(R u65 Z227 65)⟩,⟨(R u22 Z1027 22),(R (R Z5104 u26 26) u90 90),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨Z2968,Z6660,Z2968,Z2968⟩⟩,⟨⟨Z481,(R (R Z4411 u26 26) u90 90),(R Z7655 u108 108),Z481⟩,⟨(R Z1256 u26 26),Z5289,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2245,(R Z6144 u104 104),Z2245,Z2245⟩,⟨Z3196,Z6899,Z3196,Z3196⟩⟩,⟨⟨Z690,Z4807,Z690,Z690⟩,⟨Z1482,(R (R Z5539 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u49 Z2509 49),(R Z6276 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,Z7042,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R Z7243 u108 108),(R u65 Z69 65)⟩,⟨Z922,(R (R Z4975 u26 26) u90 90),Z922,Z922⟩,⟨Z1885,Z5835,Z1885,Z1885⟩,⟨(R u102 Z2791 102),(R Z6559 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3875,(R Z7392 u116 116),(R Z294 u86 86)⟩,⟨(R u22 Z1083 22),Z5168,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2096,Z6027,Z2096,Z2096⟩,⟨(R u63 Z3025 63),Z6696,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4622 u106 106),(R Z7692 u108 108),(R u15 Z531 15)⟩,⟨Z1364,Z5310,Z1364,Z1364⟩,⟨Z2326,Z6184,Z2326,Z2326⟩,⟨Z3224,Z6920,Z3224,Z3224⟩⟩,⟨⟨Z717,(R Z4831 u106 106),Z717,Z717⟩,⟨Z1516,(R (R Z5573 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z6318,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z7077 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R (R Z7275 u104 104) u116 116),(R u65 Z118 65)⟩,⟨Z969,Z5033,Z969,Z969⟩,⟨Z1923,Z5855,Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6591 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z366,Z4006,Z7436,Z366⟩,⟨Z1142,(R (R Z5208 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2139,Z6066,Z2139,Z2139⟩,⟨Z3087,Z6729,Z3087,Z3087⟩⟩,⟨⟨Z588,Z4736,(R Z7725 u108 108),Z588⟩,⟨Z1403,Z5458,Z1403,Z1403⟩,⟨(R Z2369 u38 38),Z6210,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3255 127),Z6972,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4879,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5635 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6436,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R Z7157 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z7190,(R u65 Z21 65)⟩,⟨(R u79 Z785 79),Z4902,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2656,Z6488,Z2656,Z2656⟩⟩,⟨⟨(R u100 Z185 100),Z3769,(R Z7338 u108 108),(R u100 Z185 100)⟩,⟨Z990,Z5071,Z990,Z990⟩,⟨Z1981,Z5964,Z1981,Z1981⟩,⟨(R u113 Z2940 113),Z6628,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4354,(R Z7616 u104 104),(R u65 Z441 65)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5254,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2191,Z6104,Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R (R Z6864 u104 104) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4777 u106 106),(R Z7835 u108 108),(R u79 Z647 79)⟩,⟨(R Z1444 u90 90),(R (R Z5515 u26 26) u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2454,Z6248,Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7229,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4934,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),Z5823,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2738 113),Z6535,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3843,Z7361,(R u65 Z238 65)⟩,⟨Z1069,(R (R Z5114 u26 26) u90 90),Z1069,Z1069⟩,⟨Z2050,(R Z6004 u104 104),Z2050,Z2050⟩,⟨Z2986,Z6671,Z2986,Z2986⟩⟩,⟨⟨Z486,(R (R Z4418 u26 26) u90 90),(R Z7671 u104 104),Z486⟩,⟨Z1273,(R Z5295 u106 106),Z1273,Z1273⟩,⟨Z2252,Z6155,Z2252,Z2252⟩,⟨Z3203,Z6906,Z3203,Z3203⟩⟩,⟨⟨Z695,Z4812,Z695,Z695⟩,⟨Z1496,(R (R Z5560 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u49 Z2516 49),(R Z6283 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3328,Z7047,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,Z7247,(R u1 Z89 1)⟩,⟨Z940,Z4988,Z940,Z940⟩,⟨(R Z1892 u38 38),(R Z5841 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6564,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R Z7396 u116 116),(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1087 22) 24),(R Z5174 u106 106),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2108,Z6035,Z2108,Z2108⟩,⟨(R u127 Z3050 127),(R Z6703 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4658 u106 106),Z7696,(R u79 Z545 79)⟩,⟨Z1376,(R (R Z5423 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2347,Z6191,Z2347,Z2347⟩,⟨(R u63 Z3235 63),(R Z6929 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z721,Z4838,Z721,Z721⟩,⟨Z1536,(R (R Z5579 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2538 113),(R Z6332 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z7112,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3727,(R Z7280 u116 116),(R u65 Z129 65)⟩,⟨Z974,(R Z5039 u106 106),Z974,Z974⟩,⟨(R u102 Z1958 102),Z5859,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u24 Z2872 24),Z6596,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z380,Z4038,Z7442,Z380⟩,⟨Z1171,Z5218,Z1171,Z1171⟩,⟨Z2143,Z6072,Z2143,Z2143⟩,⟨Z3096,Z6749,Z3096,Z3096⟩⟩,⟨⟨Z599,Z4745,Z7732,Z599⟩,⟨Z1413,Z5462,Z1413,Z1413⟩,⟨Z2378,Z6218,Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R Z6979 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4884 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u24 Z1617 24),Z5650,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2575 113),Z6447,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3501,(R Z7170 u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,Z7194,(R u65 Z28 65)⟩,⟨(R u79 Z789 79),Z4910,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5747,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2671 u36 36),Z6495,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z194,Z3793,Z7343,Z194⟩,⟨Z1010,Z5091,Z1010,Z1010⟩,⟨Z2003,Z5972,Z2003,Z2003⟩,⟨(R u113 Z2952 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4380 u26 26) u90 90),Z7639,(R u65 Z450 65)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5261 u106 106),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2230,Z6120,Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z6884,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4781,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,(R (R Z5521 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2477,Z6256,Z2477,Z2477⟩,⟨(R u127 Z3296 127),(R Z7030 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R Z7235 u116 116),(R u1 Z45 1)⟩,⟨(R Z888 u26 26),Z4955,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u100 Z1848 100),Z5827,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2753,(R Z6544 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z269 u38 38),Z3854,(R Z7381 u104 104),(R Z269 u38 38)⟩,⟨(R Z1074 u86 86),Z5140,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2055 u36 36),Z6015,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3002,(R (R Z6679 u108 108) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4470,(R (R Z7679 u108 108) u116 116),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1282 u90 90),Z5300,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2261,Z6164,Z2261,Z2261⟩,⟨Z3212,(R Z6910 u104 104),Z3212,Z3212⟩⟩,⟨⟨Z705,(R (R Z4818 u26 26) u90 90),Z705,Z705⟩,⟨(R u22 Z1502 22),(R (R Z5564 u26 26) u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2525 113),Z6290,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,Z7051,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3692,Z7253,(R u1 Z100 1)⟩,⟨Z950,(R Z5005 u106 106),Z950,Z950⟩,⟨(R u102 Z1899 102),(R Z5846 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),Z6572,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,Z7424,(R u79 Z335 79)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5178,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2125,Z6042,Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z6708 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4680,Z7710,(R u79 Z556 79)⟩,⟨Z1390,(R (R Z5428 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2352,Z6196,Z2352,Z2352⟩,⟨(R u63 Z3247 63),Z6935,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4854,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1550 u86 86),(R (R Z5583 u26 26) u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2543 49),Z6342,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,Z7118,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3745,(R Z7285 u108 108),(R Z164 u36 36)⟩,⟨Z978,Z5044,Z978,Z978⟩,⟨(R u102 Z1968 102),Z5867,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6607,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4124,Z7452,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1179 u88 88),(R (R Z5222 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2147,(R Z6083 u108 108),Z2147,Z2147⟩,⟨(R Z3119 u116 116),Z6762,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z612,Z4751,Z7757,Z612⟩,⟨Z1426,(R Z5491 u106 106),Z1426,Z1426⟩,⟨(R u102 Z2389 102),(R Z6222 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3263 127),Z6983,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4888 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),Z5660,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6456,Z2594,Z2594⟩,⟨Z3542,Z7176,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36140 ok36140)
