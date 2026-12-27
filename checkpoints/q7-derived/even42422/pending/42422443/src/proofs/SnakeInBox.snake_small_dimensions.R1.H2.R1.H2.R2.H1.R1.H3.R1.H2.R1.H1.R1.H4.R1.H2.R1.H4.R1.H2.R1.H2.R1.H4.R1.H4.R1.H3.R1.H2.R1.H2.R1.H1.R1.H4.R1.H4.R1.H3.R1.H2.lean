import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s26799 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116999921246863400) (lf 9003002003250161090620) (lf 90117)) (node (lf 131403384971431) (lf 8264916049926136627228) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761493) (lf 1117010363385823296) (lf 1761493) (lf 1761493)) (node (lf 9298289549712696230074) (lf 1004418179181199434) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537246859) (lf 954870335600754742) (lf 10537246859) (lf 10537246859)) (node (lf 1499305) (lf 954855485616848936) (lf 1499305) (lf 1499305)) (node (lf 106390194929471084095471648) (lf 122606552645640) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178761) (lf 1098976173398310920) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569877) (lf 1080981571400237142) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 981879282807078956) (lf 680003) (lf 680003)) (node (lf 1080992019110461608) (lf 105015977410580) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260747) (lf 801730896981164052) (lf 3260747) (lf 3260747))) (node (node (lf 127005875314855) (lf 8855220860888101011472) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998050958) (lf 837769590141796404) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 860290894329774122) (lf 2007157) (lf 2007157)) (node (lf 756694357259911184) (lf 7748515306650433257508) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 1335443) (lf 1008900885470511148) (lf 9003056050843736145988) (lf 1335443)) (node (lf 7583834159) (lf 981870486713958428) (lf 7583834159) (lf 7583834159)) (node (lf 138003542139091) (lf 9298113889528636407886) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 990907379560972370) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745239183) (lf 1080966176089964602) (lf 11745239183) (lf 11745239183)) (node (lf 138001260109995) (lf 8043735271623384268840) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 122609103093768) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 115454224498696) (lf 3490077) (lf 3490077))) (node (node (lf 778273) (lf 1117024662070427760) (lf 778273) (lf 778273)) (node (lf 1035945575865442498) (lf 9298113870836938735660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2072811) (lf 120952655151124) (lf 2072811) (lf 2072811)) (node (lf 3539287) (lf 97861903990804) (lf 3539287) (lf 3539287))) (node (node (lf 7046766601) (lf 837748699823554576) (lf 7046766601) (lf 7046766601)) (node (lf 102158438020456222141603906) (lf 1080977167783411764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980628) (lf 1004410480989077554) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 963859940119330832) (lf 7453331373773036159014) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 107763146522757) (lf 954870335063883822) (lf 1099005860212703312) (lf 107763146522757)) (node (lf 92487031301390908245950482) (lf 8265069172313467502620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057693) (lf 9150566961834990714964) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 738667307118723080) (lf 2056383) (lf 2056383))) (node (node (lf 1187980) (lf 136350381572160) (lf 1187980) (lf 1187980)) (node (lf 68723570860061) (lf 7600842279266732589100) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1004392886252634124) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 7305649320498383061004) (lf 3244331) (lf 3244331))) (node (node (lf 6509830161) (lf 6420223621556246741008) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857751433224) (lf 819750793317351470) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 7449731119) (lf 891817740586237988) (lf 7449731119) (lf 7449731119)) (node (lf 3309923) (lf 115454224498708) (lf 3309923) (lf 3309923))) (node (node (lf 129205167055019) (lf 8855364976076177129488) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 1008906378532094006) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515496) (lf 105015977574460) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 89620667072540) (lf 882798990822244394) (lf 89620667072540) (lf 89620667072540)))) (node (node (node (lf 11476770955) (lf 113262784528436) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 774711498374479912) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053717661) (lf 9298167939321234718810) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 765702099425329160) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269787) (lf 1135020368882270286) (lf 1269787) (lf 1269787)) (node (lf 138551150198956) (lf 1135001672419278892) (lf 138551150198956) (lf 138551150198956)) (node (lf 16040911047) (lf 990896930777956364) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 9002857861673805905932) (lf 3522875) (lf 3522875))) (node (node (lf 774711505958748292) (lf 7600833256674315042832) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14832722061) (lf 963865983540789294) (lf 14832722061) (lf 14832722061)) (node (lf 17248952553) (lf 860290894061338662) (lf 17248952553) (lf 17248952553)) (node (lf 3375485) (lf 8560054952304818077732) (lf 3375485) (lf 3375485))) (node (node (lf 95119232770189) (lf 9298167898639304491024) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832804037) (lf 9298239979323086733370) (lf 14832804037) (lf 14832804037)) (node (lf 2105593) (lf 1044942878508122180) (lf 2105593) (lf 2105593)) (node (lf 1080971123422527516) (lf 9003056040948131495986) (lf 1080971123422527516) (lf 1080971123422527516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297596391964716) (lf 8117459212916736180292) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 783712100559470620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711950549) (lf 1117012562409111616) (lf 16711950549) (lf 16711950549)) (node (lf 114852675792889672658288700) (lf 1098989372571549770) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537279629) (lf 1116999922186387510) (lf 10537279629) (lf 10537279629)) (node (lf 16644489384) (lf 837761893963087912) (lf 16644489384) (lf 16644489384)) (node (lf 876645) (lf 122606955347976) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 1044938474622779400) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280076) (lf 1008926174237950042) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1135001672419377196) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 122608700391444) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 90165322481684) (lf 3457359) (lf 3457359))) (node (node (lf 8486322021408760414342) (lf 927820693310439440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965263) (lf 102258876825652) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 891817740988891178) (lf 68727597867061) (lf 68727597867061)) (node (lf 878297594512916496) (lf 891802891542118436) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 1409359877) (lf 1116987276527599660) (lf 1098987168514834502) (lf 1409359877)) (node (lf 7583670313) (lf 819740898383806492) (lf 7583670313) (lf 7583670313)) (node (lf 9224371956933029675162) (lf 9298122896727891165262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 1098993770618060882) (lf 1007727) (lf 1007727))) (node (node (lf 11745222791) (lf 113260637044800) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150619963546) (lf 9298113868637915480104) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 122609640030216) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 990907372917112840) (lf 3522847) (lf 3522847))) (node (node (lf 778263) (lf 6198808649475800924176) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 9150548925446248644652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175112365) (lf 134153237331988) (lf 16175112365) (lf 16175112365)) (node (lf 3178845) (lf 990895278289027092) (lf 3178845) (lf 3178845))) (node (node (lf 15637749925) (lf 8855274904083629555728) (lf 15637749925) (lf 15637749925)) (node (lf 102158438020456222074355730) (lf 1080980466318344244) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 1004418177570586674) (lf 8121147447) (lf 8121147447)) (node (lf 1008895936393117712) (lf 8560172046994641551398) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 4765048839) (lf 1008901984982138926) (lf 4765048839) (lf 4765048839)) (node (lf 133602945163411) (lf 8265096193911231774748) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832853205) (lf 9298167936022699835476) (lf 14832853205) (lf 14832853205)) (node (lf 1958111) (lf 891789696731021320) (lf 1958111) (lf 1958111))) (node (node (lf 5570453523) (lf 954876381639639118) (lf 5570453523) (lf 5570453523)) (node (lf 35738221912093) (lf 8855220876281263800364) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876133) (lf 860285394758287372) (lf 1876133) (lf 1876133)) (node (lf 3162419) (lf 6936723446222775697420) (lf 3162419) (lf 3162419))) (node (node (lf 352291) (lf 7600815242275805528080) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 1008901980485484590) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 105014366961700) (lf 16175194287) (lf 16175194287)) (node (lf 3457393) (lf 990907372917112852) (lf 3457393) (lf 3457393))) (node (node (lf 8633913990596238000266) (lf 8855391997673941401616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158341) (lf 8043735279319965663286) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756623464) (lf 1098983325056270396) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 837759151358033948) (lf 8560181056392919564330) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 13624500363) (lf 119859854393396) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 7600833269868454576168) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 9298276037806919712880) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 891802890870751240) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361555) (lf 1008922875703066708) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 8264961094718503436332) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 1044957718492545036) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 8560172032700990390284) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 8855211853688846254096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1810573) (lf 1135002771931004974) (lf 1810573) (lf 1810573)) (node (lf 7852679219) (lf 1004411579695415334) (lf 7852679219) (lf 7852679219)) (node (lf 3473789) (lf 7305712384087305895972) (lf 3473789) (lf 3473789))) (node (node (lf 11611234445) (lf 6346436651858344083484) (lf 11611234445) (lf 11611234445)) (node (lf 1098999269653364932) (lf 1008919572671742016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615707) (lf 1098986069003329604) (lf 8389615707) (lf 8389615707)) (node (lf 1135014318951071772) (lf 8560172059089269456956) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1335429) (lf 878301994438541356) (lf 945863679390908484) (lf 1335429)) (node (lf 3154485289) (lf 7822203199355556839452) (lf 3154485289) (lf 3154485289)) (node (lf 136354475983060) (lf 1135030259721961536) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980598973) (lf 122609640030288) (lf 16980598973) (lf 16980598973))) (node (node (lf 11611119757) (lf 927843788759089210) (lf 11611119757) (lf 11611119757)) (node (lf 94905178124558541550665770) (lf 963862685005905960) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 122608163454984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 990899676335603720) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730829) (lf 1117012567442522202) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026937276495052932) (lf 8855364991469339918380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925323) (lf 111063492804628) (lf 1925323) (lf 1925323)) (node (lf 3195219) (lf 1098968476816801812) (lf 3195219) (lf 3195219))) (node (node (lf 22542605918217) (lf 1008885487811067920) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 117653516058676) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 990896932791222314) (lf 139104933028083) (lf 139104933028083)) (node (lf 878301992559493136) (lf 1044925280483409956) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 2483134469) (lf 95668450787374) (lf 9003002008747719229510) (lf 2483134469)) (node (lf 4362412049) (lf 9297996768450533867548) (lf 4362412049) (lf 4362412049)) (node (lf 53332555817045) (lf 9150593980134220103758) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 1044956066809110620) (lf 2105595) (lf 2105595))) (node (node (lf 44531361882121) (lf 117658683621440) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738222026797) (lf 8855446054063609479208) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 127550328922120) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 1099005860212703240) (lf 3260709) (lf 3260709))) (node (node (lf 1826971) (lf 6862891436130552741904) (lf 1826971) (lf 1826971)) (node (lf 7047094343) (lf 9150566939844758159404) (lf 7047094343) (lf 7047094343)) (node (lf 2072805) (lf 1004393987374891044) (lf 2072805) (lf 2072805)) (node (lf 3408225) (lf 107757508788244) (lf 3408225) (lf 3408225))) (node (node (lf 90068884532267570048622626) (lf 981863889644290064) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133605361377491) (lf 1135026961187029044) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 1044957721042681906) (lf 16712130775) (lf 16712130775)) (node (lf 1116982327450206224) (lf 9002956955159259398182) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 108862792384647) (lf 1116988376039227438) (lf 108862792384647) (lf 108862792384647)) (node (lf 1089971177395601554) (lf 8043744272225569259548) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832853149) (lf 8855419057754612645974) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 1098955282677071880) (lf 2105473) (lf 2105473))) (node (node (lf 115460667555987) (lf 981897979403911246) (lf 115460667555987) (lf 115460667555987)) (node (lf 68723570810925) (lf 837764092583641132) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 882810539720867852) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 765688907835981836) (lf 3408183) (lf 3408183))) (node (node (lf 1400995) (lf 8855193839290336739344) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 6863008546213539004462) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 990896932388569124) (lf 16040911023) (lf 16040911023)) (node (lf 3375481) (lf 6936723459416915230756) (lf 3375481) (lf 3375481))) (node (node (lf 4094009387) (lf 8265105194513416765456) (lf 4094009387) (lf 4094009387)) (node (lf 51132995510293) (lf 1008908577555349562) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130793) (lf 1004411581708681284) (lf 16712130793) (lf 16712130793)) (node (lf 954852741669879836) (lf 1098971775352045610) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 80999653353768227677749252) (lf 131954482479156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437260579116744491030) (lf 8855211866882985787432) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843423) (lf 120959097626716) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 846767993437601800) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627475) (lf 1117009268907638868) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 837764092986343468) (lf 1564859) (lf 1564859)) (node (lf 8121032745) (lf 105014366601236) (lf 8121032745) (lf 8121032745)) (node (lf 3178821) (lf 945832893065330700) (lf 3178821) (lf 3178821))) (node (node (lf 56628540203047) (lf 6715398548333900709904) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 8043735274921919152174) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 1004418176765280294) (lf 16443662547) (lf 16443662547)) (node (lf 3383707) (lf 7231970443788607258660) (lf 3383707) (lf 3383707))) (node (node (lf 12684992653) (lf 6420241642551826022428) (lf 12684992653) (lf 12684992653)) (node (lf 12617996332616565440534) (lf 981901273039798336) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599019) (lf 1004418178912763974) (lf 16980599019) (lf 16980599019)) (node (lf 819747502097350696) (lf 8560181066288524214332) (lf 819747502097350696) (lf 819747502097350696))))) (node (node (node (node (lf 1335431) (lf 954870334929666092) (lf 8117513256112264724548) (lf 1335431)) (node (lf 4362461225) (lf 819740897712701468) (lf 4362461225) (lf 4362461225)) (node (lf 51133398212635) (lf 7896161339924160348238) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980549853) (lf 127556167467088) (lf 16980549853) (lf 16980549853))) (node (node (lf 5301739535) (lf 963872585778118714) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648923) (lf 1116985074618204200) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 108864469516296) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 945864778902454280) (lf 3326229) (lf 3326229))) (node (node (lf 990895282651873420) (lf 1080987068958376032) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56630687948871) (lf 8043735273822407524396) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 115461539381268) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 1098969576328445972) (lf 3359063) (lf 3359063))) (node (node (lf 57727112241161) (lf 819734301314039824) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192721) (lf 136347495432244) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298276040563618513108) (lf 1099000916034355242) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 927831143100301328) (lf 6936741474914936373286) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 4630814725) (lf 837765199141748782) (lf 9003056054142271029322) (lf 4630814725)) (node (lf 11215908652483279650832) (lf 1080949679992602652) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 51133398294557) (lf 8043744303011894837332) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 1099005865245966440) (lf 2105535) (lf 2105535))) (node (node (lf 9731948684) (lf 123156241842240) (lf 9731948684) (lf 9731948684)) (node (lf 33539064504349) (lf 783720896652492844) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564517) (lf 134155384815624) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 6272631652368769122316) (lf 3211559) (lf 3211559))) (node (node (lf 2214830097) (lf 8264843985735028801552) (lf 2214830097) (lf 2214830097)) (node (lf 5436383241) (lf 9298167914032467279916) (lf 5436383241) (lf 5436383241)) (node (lf 1957999) (lf 860290893927120932) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 945864778902454292) (lf 3514795) (lf 3514795))) (node (node (lf 96218878664843) (lf 1134986279256588304) (lf 96218878664843) (lf 96218878664843)) (node (lf 8043744303020015894674) (lf 1135039055815114804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 1004410481660166204) (lf 16577781943) (lf 16577781943)) (node (lf 756694358065217564) (lf 8117414162626811232298) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 5033271307) (lf 107214597963828) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834773) (lf 8855446047466539712540) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101304989) (lf 9150593984532266614870) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 5368872968) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981059645083369476) (lf 1080977171206242382) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 139100906021037) (lf 981879282806980652) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040927463) (lf 909832137485139980) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 7305757406889440149516) (lf 3359035) (lf 3359035))) (node (node (lf 88253503491431971867082756) (lf 774698304234946576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14832722117) (lf 837765192497971246) (lf 14832722117) (lf 14832722117)) (node (lf 7584211049) (lf 1098983323445657636) (lf 7584211049) (lf 7584211049)) (node (lf 3506553) (lf 6936741473815424745508) (lf 3506553) (lf 3506553))) (node (node (lf 4094009381) (lf 9150566924451595370512) (lf 4094009381) (lf 4094009381)) (node (lf 14832804051) (lf 8043735281518988918842) (lf 14832804051) (lf 14832804051)) (node (lf 16712114409) (lf 945863686705791044) (lf 16712114409) (lf 16712114409)) (node (lf 981870486713819164) (lf 9002893911361545863218) (lf 981870486713819164) (lf 981870486713819164)))) (node (node (node (lf 9887652997286160605188) (lf 100066497396790) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12282388647) (lf 8855220874082240544808) (lf 12282388647) (lf 12282388647)) (node (lf 1843297) (lf 122604941836296) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 882798990016725000) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 981902379597906006) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 9297996777246626889772) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 105014769303572) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424585) (lf 8117513225325939146764) (lf 3424585) (lf 3424585))) (node (node (lf 100617059377319) (lf 7822203192758487072784) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 8855446057362144362542) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 1098983323579875366) (lf 16846315731) (lf 16846315731)) (node (lf 3539327) (lf 8560136017098110894116) (lf 3539327) (lf 3539327))) (node (node (lf 7449468971) (lf 774704902110019612) (lf 7449468971) (lf 7449468971)) (node (lf 16577650887) (lf 1135023662652096576) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 1044957722384859206) (lf 16846315707) (lf 16846315707)) (node (lf 981877088682983464) (lf 990895278289190972) (lf 981877088682983464) (lf 981877088682983464)))))) (node (node (node (node (node (lf 90119) (lf 1134999476013858856) (lf 9003056046445689634876) (lf 90119)) (node (lf 131403384971407) (lf 8855211860285916020764) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950551) (lf 1135024762163740736) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 1044946177043005514) (lf 2072701) (lf 2072701))) (node (node (lf 86321394720901) (lf 963877534855512118) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711606441) (lf 963862685005807656) (lf 16711606441) (lf 16711606441)) (node (lf 12987084341976450596896) (lf 105014500835336) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 882808885621522440) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569869) (lf 1117010368419266646) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 1008900880973955116) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425576) (lf 103360468844564) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293515) (lf 846766893925957652) (lf 3293515) (lf 3293515))) (node (node (lf 6715398561535624495238) (lf 9150368766067990708240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998018190) (lf 100059853537332) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867123) (lf 1004406082405629994) (lf 68727597867123) (lf 68727597867123)) (node (lf 774708755769425936) (lf 8117450188125295378468) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 7158066364012550996100) (lf 1008913530458210348) (lf 945864778902536262) (lf 7158066364012550996100)) (node (lf 7583686673) (lf 1008892084880834588) (lf 7583686673) (lf 7583686673)) (node (lf 138003407855819) (lf 8265105228598277226574) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 990907373118521426) (lf 1056887) (lf 1056887))) (node (node (lf 13892722831) (lf 1116999922454822970) (lf 13892722831) (lf 13892722831)) (node (lf 7010609527555859234970) (lf 8265096200508301541416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 12818448392) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 120952453726216) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 1135039058432458864) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 8043744281021662281772) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925293) (lf 127556167467028) (lf 1925293) (lf 1925293)) (node (lf 3359067) (lf 1044932977064558612) (lf 3359067) (lf 3359067))) (node (node (lf 11342766245) (lf 7822257235954015617040) (lf 11342766245) (lf 11342766245)) (node (lf 102157552558725185994768402) (lf 963886874261880884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982748884) (lf 1004411580500721714) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 963877532305375248) (lf 8117414160427787976742) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 1105927) (lf 963865988708352046) (lf 9003002015344788996178) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 8855364982673246896156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718556701) (lf 9298140914424935563348) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 765688905285599240) (lf 2023663) (lf 2023663))) (node (node (lf 1204243) (lf 136352529055808) (lf 1204243) (lf 1204243)) (node (lf 35738221977645) (lf 7822203208151649861676) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241445) (lf 860278797688422412) (lf 15638241445) (lf 15638241445)) (node (lf 3309867) (lf 738667310071709708) (lf 3309867) (lf 3309867))) (node (node (lf 6510092321) (lf 756683905725431824) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 837765192095268910) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 1004411579561197604) (lf 16175194347) (lf 16175194347)) (node (lf 3342691) (lf 120952453726228) (lf 3342691) (lf 3342691))) (node (node (lf 6862972516324592599178) (lf 9298086833846011674640) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995625029) (lf 1080963973643763766) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515496) (lf 1004418178241675324) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 107212853116956) (lf 8560172049193664806954) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 13624254603) (lf 116561319460916) (lf 13624254603) (lf 13624254603)) (node (lf 33538661720085) (lf 6715389554328785485864) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353181) (lf 9150666044325327929434) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 801730896981164040) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 963886879429279828) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198940) (lf 819749694476828716) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 990868890211549196) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 7305793435686459179020) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284316102818) (lf 7822194185559232315408) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1663117) (lf 1008901980485582894) (lf 1663117) (lf 1663117)) (node (lf 140753663541480) (lf 1004406082137194534) (lf 140753663541480) (lf 140753663541480)) (node (lf 3391869) (lf 9002776810074652622884) (lf 3391869) (lf 3391869))) (node (node (lf 11611234469) (lf 9150666003643397701648) (lf 11611234469) (lf 11611234469)) (node (lf 16443482325) (lf 954876376337989696) (lf 16443482325) (lf 16443482325)) (node (lf 2040041) (lf 1044942872669577284) (lf 2040041) (lf 2040041)) (node (lf 1116982328255512604) (lf 7305793462074738245692) (lf 1116982328255512604) (lf 1116982328255512604))))) (node (node (node (node (lf 1106053) (lf 94568939159596) (lf 8560181070686570725444) (lf 1106053)) (node (lf 1071961176664260750) (lf 6715398554930970476572) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843413) (lf 1135026961187029056) (lf 1843413) (lf 1843413)) (node (lf 14020102025499227422780) (lf 1098989367538212938) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11611021453) (lf 1135014320695902262) (lf 11611021453) (lf 11611021453)) (node (lf 1531963) (lf 8855274917277769089064) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 105015306240008) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 891820483057057800) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663780156267462668) (lf 1008926176385433690) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 7822347323339725979692) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 108864469516308) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 945846087204503572) (lf 3490127) (lf 3490127))) (node (node (lf 8486322024707295297670) (lf 954842291477315600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465169) (lf 954865381221548084) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 909832139498405930) (lf 66528305913909) (lf 66528305913909)) (node (lf 89619861766160) (lf 8560181053094384680996) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 2483101701) (lf 1116999921515298860) (lf 8117513257211776352326) (lf 2483101701)) (node (lf 4362444817) (lf 7822239228152575868956) (lf 4362444817) (lf 4362444817)) (node (lf 9224371956933029609626) (lf 8265123242996786741326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 1098993765584724050) (lf 1007711) (lf 1007711))) (node (node (lf 13892706439) (lf 113262784528448) (lf 13892706439) (lf 13892706439)) (node (lf 9224227823600260169882) (lf 8855401018067335692328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 120952655151112) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1044950569250865160) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 6346382602065745772560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436399685) (lf 9298122878036193493036) (lf 5436399685) (lf 5436399685)) (node (lf 2072817) (lf 134148203995156) (lf 2072817) (lf 2072817)) (node (lf 3277149) (lf 1098981670956531732) (lf 3277149) (lf 3277149))) (node (node (lf 127554691580068) (lf 927820693310537744) (lf 127554691580068) (lf 127554691580068)) (node (lf 120410953392339) (lf 1135023662652096564) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 990896933328093234) (lf 7986667575) (lf 7986667575)) (node (lf 1008913528579162128) (lf 9002893904764476096550) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 11208351879) (lf 1008913530592428078) (lf 11208351879) (lf 11208351879)) (node (lf 133603213598867) (lf 8855392004271011168284) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103053766869) (lf 9150666041026793046100) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 76971182751752) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 954876383787122766) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311917) (lf 9150368781461153497132) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 1004400582834143244) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 6936741460621285212172) (lf 3195187) (lf 3195187))) (node (node (lf 417827) (lf 7822176171160722800656) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 1080959575597154350) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 122606553006116) (lf 16040943823) (lf 16040943823)) (node (lf 3482023) (lf 1098993765584617492) (lf 3482023) (lf 3482023))) (node (node (lf 8633913991695749628042) (lf 9150539902853831098384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 8265096208204882935862) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756607080) (lf 1099000917242314812) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 89620667170844) (lf 9002902914162754109482) (lf 89620667170844) (lf 89620667170844)))) (node (node (node (lf 7453250302387237781643) (lf 123156241842228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 7822194198753371848744) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 12818571284) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 90165322481672) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361547) (lf 1008922877850550356) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 8855256905078282829868) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 1098983321835044876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 9002893890470824935436) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 9150359758868735950864) (lf 1368103) (lf 1368103)) (node (lf 120959836651660) (lf 8855364992568851546158) (lf 120959836651660) (lf 120959836651660)) (node (lf 7718199347) (lf 1004413778718703654) (lf 7718199347) (lf 7718199347)) (node (lf 3506557) (lf 801730898994544676) (lf 3506557) (lf 3506557))) (node (node (lf 103915460010125) (lf 756690503600504860) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426781003847) (lf 1080977167783411776) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 1099000917779185732) (lf 8389615675) (lf 8389615675)) (node (lf 774711505823563816) (lf 9002893916859104002108) (lf 774711505823563816) (lf 774711505823563816))))) (node (node (node (node (lf 1597573) (lf 837764099630121004) (lf 990899676335702084) (lf 1597573)) (node (lf 4362461229) (lf 8264925057125391384604) (lf 4362461229) (lf 4362461229)) (node (lf 1794139) (lf 1117024657037197376) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 120952453726271) (lf 17249050869) (lf 17249050869))) (node (node (lf 6346382602072256233604) (lf 927848738104918074) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94905178124558541550665754) (lf 981877083783823400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 107764957872136) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 1044942872669356040) (lf 3178773) (lf 3178773))) (node (node (lf 103364630364300) (lf 1135026963804553306) (lf 103364630364300) (lf 103364630364300)) (node (lf 1630279) (lf 9150512896649229615148) (lf 1630279) (lf 1630279)) (node (lf 1925291) (lf 122609103093780) (lf 1925291) (lf 1925291)) (node (lf 3227987) (lf 846767993437601812) (lf 3227987) (lf 3227987))) (node (node (lf 57727112241189) (lf 1080943082922737680) (lf 57727112241189) (lf 57727112241189)) (node (lf 7584096337) (lf 119852807749684) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576213) (lf 1044940128319766570) (lf 139104664576213) (lf 139104664576213)) (node (lf 837759150552727568) (lf 1098968476817162276) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 4630618117) (lf 107214061076526) (lf 9003056051943247773766) (lf 4630618117)) (node (lf 7583834153) (lf 927827290380304412) (lf 7583834153) (lf 7583834153)) (node (lf 68725987057755) (lf 9298167932724164952142) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 1044957723861254236) (lf 2105591) (lf 2105591))) (node (node (lf 5435957261) (lf 117660831105088) (lf 5435957261) (lf 5435957261)) (node (lf 35738222026781) (lf 9150666016837537234984) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 127558314950664) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 738667307118788620) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 702640711002193936) (lf 1564815) (lf 1564815)) (node (lf 5436399625) (lf 9298140892434703007788) (lf 5436399625) (lf 5436399625)) (node (lf 1876141) (lf 860280998322323492) (lf 1876141) (lf 1876141)) (node (lf 3440993) (lf 945863679390810132) (lf 3440993) (lf 3440993))) (node (node (lf 90068884478223274941366282) (lf 1008885487811166224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410953375891) (lf 1080987063388209204) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 1098983324385181746) (lf 16577880279) (lf 16577880279)) (node (lf 1116999919636250640) (lf 6936777505910978658346) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 9740061023700435124228) (lf 1116999921649516590) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1089973376418857106) (lf 8265105201110486532124) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103053766813) (lf 9150566962934502342742) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 90162369560584) (lf 8658067577) (lf 8658067577))) (node (node (lf 46732801187861) (lf 981897981551394894) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570810909) (lf 94562295382060) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 1004410478438940684) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 8560054939110678544396) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 9150341744470226436112) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 819750793988456494) (lf 15772377291) (lf 15772377291)) (node (lf 16040714415) (lf 1004423674189283364) (lf 16040714415) (lf 16040714415)) (node (lf 3408249) (lf 747687703466000420) (lf 3408249) (lf 3408249))) (node (node (lf 3020251149) (lf 8855401004873196158992) (lf 3020251149) (lf 3020251149)) (node (lf 64327672045589) (lf 1080966172667019322) (lf 64327672045589) (lf 64327672045589)) (node (lf 2040055) (lf 909834889686761540) (lf 2040055) (lf 2040055)) (node (lf 954870333855924252) (lf 846774591849726002) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 9887652990688889487364) (lf 138549404860468) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578662) (lf 9150359772062875484200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827035) (lf 127558314950719) (lf 1827035) (lf 1827035)) (node (lf 1157563659344281824) (lf 882796790993436680) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14698111123) (lf 1135023665269669972) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 7822257251347178405932) (lf 1564855) (lf 1564855)) (node (lf 136905372803303) (lf 122606552645652) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260741) (lf 990868890010124300) (lf 3260741) (lf 3260741))) (node (node (lf 88859811120685952419553314) (lf 6862972500923845558288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556239) (lf 8855392014166615818286) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662515) (lf 1004423674323501094) (lf 16443662515) (lf 16443662515)) (node (lf 3408255) (lf 7305757420083579682852) (lf 3408255) (lf 3408255))) (node (node (lf 846771849111306380) (lf 774704901304713244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104422856248672278) (lf 1008922871206674496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 1004423676470984774) (lf 16980599003) (lf 16980599003)) (node (lf 837761900606865448) (lf 9002902924058358759484) (lf 837761900606865448) (lf 837761900606865448))))) (node (node (node (node (lf 1597575) (lf 963877534184423468) (lf 9002956971651933814852) (lf 1597575)) (node (lf 3154452497) (lf 837755296490618908) (lf 3154452497) (lf 3154452497)) (node (lf 67626072694859) (lf 8043735292514105196622) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549821) (lf 127558314950736) (lf 16980549821) (lf 16980549821))) (node (node (lf 5301985295) (lf 963877535123947578) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393267) (lf 1134999473396121640) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 122608834625544) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 990900775847247880) (lf 3375389) (lf 3375389))) (node (node (lf 120958896808076) (lf 1117015865977405536) (lf 120958896808076) (lf 120958896808076)) (node (lf 127008023109831) (lf 8265096202707324796972) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 115455096930324) (lf 15772246187) (lf 15772246187)) (node (lf 3408215) (lf 846774590507466772) (lf 3408215) (lf 3408215))) (node (node (lf 2751766537) (lf 7896026197850478526480) (lf 2751766537) (lf 2751766537)) (node (lf 12396716473473078771728) (lf 138546787123252) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1135043461982863588) (lf 860290894866645042) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 927848735286345744) (lf 6936777503711955402790) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 11074117765) (lf 95668450885678) (lf 990907372917112912) (lf 11074117765)) (node (lf 1466419) (lf 1134992876326354972) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 8265105231896812109908) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 1099005860212703327) (lf 2056439) (lf 2056439))) (node (node (lf 9731948684) (lf 123158389325888) (lf 9731948684) (lf 9731948684)) (node (lf 68723570860085) (lf 6715398563727063498796) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778560549) (lf 105012755857420) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 6567779557548658819084) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 8855139796094808195088) (lf 4362346525) (lf 4362346525)) (node (lf 7046995977) (lf 9150666019036560490540) (lf 7046995977) (lf 7046995977)) (node (lf 7584211023) (lf 1004406082002976804) (lf 7584211023) (lf 7584211023)) (node (lf 3539297) (lf 1098987168514752532) (lf 3539297) (lf 3539297))) (node (node (lf 129204361732267) (lf 7896134284241535614992) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929188018558074372242) (lf 837769590544482358) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 1004411581171810364) (lf 16577650871) (lf 16577650871)) (node (lf 774708756574732316) (lf 8560136020396645777450) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 5033517067) (lf 107214866432052) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299827) (lf 9298167905236374257692) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103322218653) (lf 9298167937122211463254) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 115454224007176) (lf 8658034801) (lf 8658034801))) (node (node (lf 83418980840616371454885892) (lf 1080977173353726030) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139100906021021) (lf 1008900880973856812) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 105012756348940) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 7453331359479384997900) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 6715389541134645952528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663173) (lf 8264979110216524578862) (lf 1663173) (lf 1663173)) (node (lf 7584161873) (lf 1099000915631702052) (lf 7584161873) (lf 7584161873)) (node (lf 3539321) (lf 7231889378995314442276) (lf 3539321) (lf 3539321))) (node (node (lf 3020201997) (lf 9298140877041540218896) (lf 3020201997) (lf 3020201997)) (node (lf 14295916741) (lf 8265096210403906191418) (lf 14295916741) (lf 14295916741)) (node (lf 16712114409) (lf 1004418178778546244) (lf 16712114409) (lf 16712114409)) (node (lf 981874339434151964) (lf 9002902918560800620594) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 86321394720907) (lf 107214598045750) (lf 86321394720907) (lf 86321394720907)) (node (lf 16577388723) (lf 9297942731852075089960) (lf 16577388723) (lf 16577388723)) (node (lf 12987084341976450695248) (lf 12817956872) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 891806189405683720) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 1008923975214694486) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 927836086473326636) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 122606955347988) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457353) (lf 9003001976861882023948) (lf 3457353) (lf 3457353))) (node (node (lf 96218610196615) (lf 7895990169053459496976) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 9298167915131978907694) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 1099000915765919782) (lf 16846315699) (lf 16846315699)) (node (lf 116561319460899) (lf 9002857874867945439268) (lf 116561319460899) (lf 116561319460899))) (node (node (lf 3154436111) (lf 7822194192156302082076) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568553951430) (lf 981902372551442496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 1098987168514957382) (lf 16846250203) (lf 16846250203)) (node (lf 1008898686447255592) (lf 1044938474622943292) (lf 1008898686447255592) (lf 1008898686447255592)))))) (node (node (node (node (node (lf 155659) (lf 1135014319756378152) (lf 891820483728162884) (lf 155659)) (node (lf 131403384938639) (lf 9150359765465805717532) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843415) (lf 1008926169741606976) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227619420) (lf 1044946171204460618) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731940485) (lf 1008913531129298998) (lf 9731940485) (lf 9731940485)) (node (lf 2039991) (lf 1080956277062271016) (lf 2039991) (lf 2039991)) (node (lf 140752589668572) (lf 122606686879752) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293449) (lf 891816085010481160) (lf 3293449) (lf 3293449))) (node (node (lf 85835946946058649289785356) (lf 1135024764781297750) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1080958476085624876) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465768) (lf 122608163454996) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359055) (lf 882795691481792532) (lf 3359055) (lf 3359055))) (node (node (lf 8486322024707362447522) (lf 9297942718657935556624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 954863182198259764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 882810541734133802) (lf 68727597867109) (lf 68727597867109)) (node (lf 878296495001272336) (lf 8560172045895129923620) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 1089541) (lf 1080958479508570156) (lf 990900775847329862) (lf 1089541)) (node (lf 4362444841) (lf 1080949679992504348) (lf 4362444841) (lf 4362444841)) (node (lf 9224371956933029675210) (lf 8855401038958056620110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 1044950569250971730) (lf 1056863) (lf 1056863))) (node (node (lf 11745222795) (lf 1135009371618508858) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029098) (lf 8855392010868080934952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 14965932040) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 127550328799240) (lf 3359007) (lf 3359007))) (node (node (lf 778267) (lf 1135039060579942512) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 8265105209906579554348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980517093) (lf 127550328922132) (lf 16980517093) (lf 16980517093)) (node (lf 3391835) (lf 1098976173398310932) (lf 3391835) (lf 3391835))) (node (node (lf 128104447402149) (lf 7896044212248988041232) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438002440724053245970) (lf 981901273039798324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1004413779524010034) (lf 2023543) (lf 2023543)) (node (lf 981874338628845584) (lf 9002857875967457067046) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 2617319431) (lf 963877534318641198) (lf 9003056058540317540434) (lf 2617319431)) (node (lf 102816619585683) (lf 7896161312436369653788) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839366271999406669852) (lf 8855446078252865290324) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023647) (lf 846753699786227720) (lf 2023647) (lf 2023647))) (node (node (lf 3422724115) (lf 138549404860480) (lf 3422724115) (lf 3422724115)) (node (lf 35738221977629) (lf 7895990184446622285868) (lf 35738221977629) (lf 35738221977629)) (node (lf 2007269) (lf 1004393985764278284) (lf 2007269) (lf 2007269)) (node (lf 3326251) (lf 8560027917512914272268) (lf 3326251) (lf 3326251))) (node (node (lf 303139) (lf 6862945479326081286160) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 95661807009838) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 909832139095752740) (lf 16175194343) (lf 16175194343)) (node (lf 3285391) (lf 127550328799252) (lf 3285391) (lf 3285391))) (node (node (lf 8633913991695816810658) (lf 8043735258429244735504) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045651) (lf 1135007169977516086) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693423836756623476) (lf 1044940129527726140) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 819744752848519196) (lf 9002893906963499352106) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 11476787339) (lf 117658683621428) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299813) (lf 6862963506918730334248) (lf 64325524299813) (lf 64325524299813)) (node (lf 9298167940976811344028) (lf 9150666047623862812768) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657838145) (lf 846766893925957640) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 963886881576763476) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429847708) (lf 7822239236948668891180) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577781959) (lf 1044940126306500620) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 882782498147827724) (lf 3375425) (lf 3375425))) (node (node (lf 8412490009117514285188) (lf 7895981161854204739600) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1810629) (lf 1080959575597252654) (lf 1810629) (lf 1810629)) (node (lf 1990771) (lf 882810541465698342) (lf 1990771) (lf 1990771)) (node (lf 3416479) (lf 6936777502612443775012) (lf 3416479) (lf 3416479))) (node (node (lf 103915460059277) (lf 9298239956233342550032) (lf 103915460059277) (lf 103915460059277)) (node (lf 16443416773) (lf 963883575726948416) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 1044957722250641476) (lf 2056315) (lf 2056315)) (node (lf 1116999920441557020) (lf 882808886426894396) (lf 1116999920441557020) (lf 1116999920441557020))))) (node (node (node (node (lf 1138821) (lf 107213926858796) (lf 9002902928456405270596) (lf 1138821)) (node (lf 1071961176664227982) (lf 6862972507520915324956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2040021) (lf 1080987063388209216) (lf 2040021) (lf 2040021)) (node (lf 14020102025498824769596) (lf 1099000918181838922) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 95118293049477) (lf 102265520652346) (lf 95118293049477) (lf 95118293049477)) (node (lf 33539064487979) (lf 927833887450071080) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 122607492284424) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 107757508788232) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736230924) (lf 1080983768276009050) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910645915652) (lf 8043708252224643252268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958123) (lf 108858027065364) (lf 1958123) (lf 1958123)) (node (lf 3211601) (lf 990882084149297172) (lf 3211601) (lf 3211601))) (node (node (lf 1384489) (lf 963849490866274320) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 1135009369000722484) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329169461) (lf 105014769614890) (lf 68727329169461) (lf 68727329169461)) (node (lf 107212047810576) (lf 9002902910864219226148) (lf 107212047810576) (lf 107212047810576)))) (node (node (node (lf 4630585349) (lf 1135001675037114412) (lf 8560235114981610897478) (lf 4630585349)) (node (lf 7583834157) (lf 837755296893321244) (lf 7583834157) (lf 7583834157)) (node (lf 9224371956382669815962) (lf 9298140911126400680014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 1099000918718709842) (lf 974943) (lf 974943))) (node (node (lf 13892968591) (lf 116559171977280) (lf 13892968591) (lf 13892968591)) (node (lf 1548349) (lf 8265123222106065813544) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 122610311200776) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 1098993765584617480) (lf 3195173) (lf 3195173))) (node (node (lf 1269903) (lf 6420169578360718196752) (lf 1269903) (lf 1269903)) (node (lf 7047012421) (lf 8265123224305089069100) (lf 7047012421) (lf 7047012421)) (node (lf 16980517037) (lf 134155384815636) (lf 16980517037) (lf 16980517037)) (node (lf 3318163) (lf 891820483057057812) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 954842291477413904) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 1008923970718318644) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 1044940128856637490) (lf 16712130803) (lf 16712130803)) (node (lf 1080953530431176720) (lf 990883183661285414) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 13355835527) (lf 1080959579020197934) (lf 13355835527) (lf 13355835527)) (node (lf 837769598262853778) (lf 9150539909450900865052) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733455517) (lf 9298239993616737894484) (lf 121510733455517) (lf 121510733455517)) (node (lf 1827007) (lf 990868890009567240) (lf 1827007) (lf 1827007))) (node (node (lf 14161240211) (lf 963883580894396494) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 9297942734051098345516) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 860290892316508172) (lf 16443547813) (lf 16443547813)) (node (lf 3227955) (lf 7231889365801174908940) (lf 3227955) (lf 3227955))) (node (node (lf 1351843) (lf 7895963147455695224848) (lf 1351843) (lf 1351843)) (node (lf 14698537163) (lf 1116988373152989230) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 945860936114782244) (lf 16040943791) (lf 16040943791)) (node (lf 3277173) (lf 1098999263142838292) (lf 3277173) (lf 3277173))) (node (node (lf 1417261) (lf 9298113855443775946768) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 8855401025763917086774) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130805) (lf 891820491177246788) (lf 16712130805) (lf 16712130805)) (node (lf 107212853215260) (lf 990885382684540970) (lf 107212853215260) (lf 107212853215260)))) (node (node (node (lf 1155085) (lf 123158389325876) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 7895981175048344272936) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 107764958093380) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 1044925280483049480) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550643867) (lf 1080980469741125716) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 9150404810258172526636) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 1098955282677751820) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 8560181039900245147660) (lf 3522881) (lf 3522881))) (node (node (lf 30239724216359) (lf 9297933711458680799248) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 122606687223846) (lf 16577896691) (lf 16577896691)) (node (lf 3539325) (lf 8560090981101837107236) (lf 3539325) (lf 3539325))) (node (node (lf 12684992677) (lf 7822176177757792567324) (lf 12684992677) (lf 12684992677)) (node (lf 65426780905495) (lf 1117005965339246656) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255135803) (lf 108864469598278) (lf 8255135803) (lf 8255135803)) (node (lf 783718705078321192) (lf 891816085681651772) (lf 783718705078321192) (lf 783718705078321192))))) (node (node (node (node (lf 1138823) (lf 94568939257900) (lf 1044942872669454404) (lf 1138823)) (node (lf 3154485265) (lf 8855220867485170778140) (lf 3154485265) (lf 3154485265)) (node (lf 51133398278219) (lf 1135039055815114816) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 120959097602128) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1171471) (lf 954865386523361338) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 1008898681950699560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 107758515421192) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 1098986069003108360) (lf 3277077) (lf 3277077))) (node (node (lf 120956816408716) (lf 1135026965952036954) (lf 120956816408716) (lf 120956816408716)) (node (lf 5839118407) (lf 9298086849239174463532) (lf 5839118407) (lf 5839118407)) (node (lf 16040943819) (lf 12818448404) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 882796790993436692) (lf 3277139) (lf 3277139))) (node (node (lf 2751782921) (lf 1116971880478572560) (lf 2751782921) (lf 2751782921)) (node (lf 6510223377) (lf 123151745286196) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028069) (lf 1044928579018416170) (lf 139104933028069) (lf 139104933028069)) (node (lf 89619861864464) (lf 8117513238520078680100) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 2483200005) (lf 819750800632234030) (lf 990902974870585418) (lf 2483200005)) (node (lf 7583637521) (lf 954848888547180572) (lf 7583637521) (lf 7583637521)) (node (lf 53332555816989) (lf 9150666037728258162766) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 1098999268176199772) (lf 2105583) (lf 2105583))) (node (node (lf 5435957257) (lf 119857706909760) (lf 5435957257) (lf 5435957257)) (node (lf 68723839311931) (lf 9298239969427482083368) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 134153237331976) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 765688905285664780) (lf 3326245) (lf 3326245))) (node (node (lf 1826959) (lf 7600761199080276983824) (lf 1826959) (lf 1826959)) (node (lf 7047012361) (lf 8855446056262632734764) (lf 7047012361) (lf 7047012361)) (node (lf 2072749) (lf 860285396368900132) (lf 2072749) (lf 2072749)) (node (lf 3473761) (lf 990899676335603732) (lf 3473761) (lf 3473761))) (node (node (lf 90068884532266470469812234) (lf 1080943082922835984) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092909203) (lf 1135030259721961524) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 1099000916571226162) (lf 16577880247) (lf 16577880247)) (node (lf 1134996725959720976) (lf 7231970447087142141994) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 1138699) (lf 1135002774548742190) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 8265123215508996046876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305045) (lf 9298140915524447191126) (lf 15101305045) (lf 15101305045)) (node (lf 8658067569) (lf 97859890479112) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182836931262867980292) (lf 1008919577168183374) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570745373) (lf 927836086473228332) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 891817738975625228) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 9002776796880513089548) (lf 3506487) (lf 3506487))) (node (node (lf 1351717) (lf 9297915697060171284496) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 8264961095818015064110) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1044940127917113380) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424633) (lf 8560036937906308562980) (lf 3424633) (lf 3424633))) (node (node (lf 33538124898341) (lf 9150548910053085855760) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135043605) (lf 1135009369000771642) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018101) (lf 1004413780731969604) (lf 17249018101) (lf 17249018101)) (node (lf 963859940924637212) (lf 8117414167024857743410) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 9887652997286160605194) (lf 138551552344116) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11437512784544503578646) (lf 9297933724652820332584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827031) (lf 105012755791880) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 1044926379994693640) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 1135023667417153620) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 8264979109117012951084) (lf 1564847) (lf 1564847)) (node (lf 132506789404841) (lf 105014500835348) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293509) (lf 1044912086343876620) (lf 3293509) (lf 3293509))) (node (node (lf 88859811084653856798556166) (lf 783705504295010320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 8265105211006091182126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 1044940128051331110) (lf 16577880275) (lf 16577880275)) (node (lf 3441023) (lf 846766895268331556) (lf 3441023) (lf 3441023))) (node (node (lf 1433647) (lf 6715389547731715719196) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 1080980466318344256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 1044943978019749958) (lf 16980598971) (lf 16980598971)) (node (lf 92369916002344) (lf 8117477222917199183932) (lf 92369916002344) (lf 92369916002344))))) (node (node (node (node (lf 1204363) (lf 981891932693938220) (lf 8560280149878373056580) (lf 1204363)) (node (lf 7583686697) (lf 85766202359836) (lf 7583686697) (lf 7583686697)) (node (lf 104576584825608357357961242) (lf 8265096221399022469198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664395965) (lf 134148203872319) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9731956875) (lf 981886984287633466) (lf 9731956875) (lf 9731956875)) (node (lf 103916399583387) (lf 8265069178910537269288) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 111063492804616) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1044943972181000200) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 1135030262339436640) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 8855392013067104190508) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517099) (lf 122609640030228) (lf 16980517099) (lf 16980517099)) (node (lf 3424599) (lf 882803388063301652) (lf 3424599) (lf 3424599))) (node (node (lf 7046766629) (lf 8264961079325340647440) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 954876376337989684) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863572) (lf 1004406082942500914) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 954852740864573456) (lf 7231970444888118886438) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 13221601413) (lf 107214061174830) (lf 1098993765584617552) (lf 13221601413)) (node (lf 32439284441139) (lf 7822347314543632957468) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057749) (lf 8265123246295321624660) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 1099005867393450088) (lf 2056431) (lf 2056431))) (node (node (lf 9731948684) (lf 131952334995520) (lf 9731948684) (lf 9731948684)) (node (lf 33539064438813) (lf 6862972516317008347180) (lf 33539064438813) (lf 33539064438813)) (node (lf 1908965) (lf 122604941901836) (lf 1908965) (lf 1908965)) (node (lf 3162411) (lf 6936714439023520940044) (lf 3162411) (lf 3162411))) (node (node (lf 6509830173) (lf 9297861653864642740240) (lf 6509830173) (lf 6509830173)) (node (lf 7047094281) (lf 9298239971626505338924) (lf 7047094281) (lf 7047094281)) (node (lf 7584210991) (lf 882810541331480612) (lf 7584210991) (lf 7584210991)) (node (lf 3162467) (lf 945866977925742612) (lf 3162467) (lf 3162467))) (node (node (lf 102815948431499) (lf 8043708236831480463376) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206032956583854226) (lf 954863182198341686) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 909832140706365500) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 878296495806578716) (lf 9002857878166480322602) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 9597722763) (lf 10939269172) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 9298239962830412316700) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353237) (lf 8855446081551400173658) (lf 16980353237) (lf 16980353237)) (node (lf 8658034785) (lf 134148203380744) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981059645553156100) (lf 1117005970372755534) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 139100905906333) (lf 1080958476085526572) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257863) (lf 122604942393356) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 846753701128798220) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 6862963493724590800912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713357) (lf 927837185984954414) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323209296) (lf 860285396503117862) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075))) (node (node (lf 4094009357) (lf 8855446040869469945872) (lf 4094009357) (lf 4094009357)) (node (lf 16443416787) (lf 8043744288718243676218) (lf 16443416787) (lf 16443416787)) (node (lf 2040053) (lf 990899676335603775) (lf 2040053) (lf 2040053)) (node (lf 981891931620196380) (lf 1098976173398556722) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 9731940491) (lf 927841589735833654) (lf 9731940491) (lf 9731940491)) (node (lf 16577388711) (lf 819747494782468136) (lf 16577388711) (lf 16577388711)) (node (lf 12986944728738600452128) (lf 6375505928) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 93463857414152) (lf 3293443) (lf 3293443))) (node (node (lf 33537050976269) (lf 1008923977362178134) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 954857684640202796) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 105015306240020) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162443) (lf 9003056020057410568204) (lf 3162443) (lf 3162443))) (node (node (lf 127005338443943) (lf 8043564121643404345360) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998051014) (lf 9150666020136072118318) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 860285396771553322) (lf 16309182643) (lf 16309182643)) (node (lf 734172510832263184) (lf 7305793448880598712356) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 61026049810471) (lf 7895981168451274506268) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101255893) (lf 1008923970718318656) (lf 15101255893) (lf 15101255893)) (node (lf 16846250171) (lf 1099000917913403462) (lf 16846250171) (lf 16846250171)) (node (lf 1008913530189774888) (lf 1098981670956695612) (lf 1008913530189774888) (lf 1008913530189774888)))))) (node (node (node (node (node (lf 286739) (lf 783720904101576748) (lf 7748524331441874059332) (lf 286739)) (node (lf 855780147877691534) (lf 9297933718055750565916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2040023) (lf 1080983764853276736) (lf 2040023) (lf 2040023)) (node (lf 14020102025499227619388) (lf 1044957722653294666) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 95118293082253) (lf 1080963977066709046) (lf 95118293082253) (lf 95118293082253)) (node (lf 2039977) (lf 1134999473396023336) (lf 2039977) (lf 2039977)) (node (lf 843877) (lf 105014769303560) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 103359462211592) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 1135024766928781398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 1116987273641459756) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449384) (lf 107764957872148) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440975) (lf 891802890870751252) (lf 3440975) (lf 3440975))) (node (node (lf 8486285992611741450374) (lf 79169132593168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223439) (lf 1080963973643681844) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 1004410480452206634) (lf 68727597867093) (lf 68727597867093)) (node (lf 783715955024183312) (lf 9002893903664964468772) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 872488965) (lf 1080971124496269356) (lf 1044943972181082182) (lf 872488965)) (node (lf 3020234769) (lf 1134992876326256668) (lf 3020234769) (lf 3020234769)) (node (lf 8191345281055680184474) (lf 9150548944137946316878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 1044957723190165586) (lf 1007735) (lf 1007735))) (node (node (lf 13892706443) (lf 1135014320964337722) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 9150539916047970631720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 115461539381256) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 134148203872264) (lf 3490079) (lf 3490079))) (node (node (lf 188431) (lf 1135043458626453624) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 8855401020266358947884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974501) (lf 127558314950676) (lf 1974501) (lf 1974501)) (node (lf 3490139) (lf 103359462211604) (lf 3490139) (lf 3490139))) (node (node (lf 15637749927) (lf 8264979093723850162192) (lf 15637749927) (lf 15637749927)) (node (lf 102158438020455122562727954) (lf 1008922871206674484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 945860937054306354) (lf 8121147479) (lf 8121147479)) (node (lf 981891930814890000) (lf 7748515307749944885286) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 4764803079) (lf 981880387217866798) (lf 9003056064037875679324) (lf 4764803079)) (node (lf 133603213631667) (lf 8043735265026314502172) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101305051) (lf 9150593983432754987092) (lf 15101305051) (lf 15101305051)) (node (lf 2023615) (lf 882782497342062600) (lf 2023615) (lf 2023615))) (node (node (lf 5570207763) (lf 138551552344128) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311925) (lf 8264925065921484406828) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876165) (lf 860280996711710732) (lf 1876165) (lf 1876165)) (node (lf 3244337) (lf 9002749775282748817420) (lf 3244337) (lf 3244337))) (node (node (lf 319523) (lf 756683906530738192) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 954858784151732270) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 1004413778584485924) (lf 16175194319) (lf 16175194319)) (node (lf 3441009) (lf 134148203872276) (lf 3441009) (lf 3441009))) (node (node (lf 8633859947400709554314) (lf 8265096187314162008080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995624981) (lf 8265069186607118663734) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988264583272) (lf 1044957721713770556) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 878301993364799516) (lf 891806190077001770) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 11476885643) (lf 117660831105076) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 774711499179786280) (lf 64325524299797) (lf 64325524299797)) (node (lf 1826911) (lf 9298240000213807661152) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 882795691481792520) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107389979) (lf 981901280086278228) (lf 6107389979) (lf 6107389979)) (node (lf 138551150084252) (lf 7896026213243641315372) (lf 138551150084252) (lf 138551150084252)) (node (lf 16577781927) (lf 1044912086343999500) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 8117450174931155845132) (lf 3408193) (lf 3408193))) (node (node (lf 1026913085091496068) (lf 8264916043329066860560) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1613965) (lf 1116988373153087534) (lf 1613965) (lf 1613965)) (node (lf 7852679251) (lf 1004410480183771174) (lf 7852679251) (lf 7852679251)) (node (lf 3441021) (lf 7231925407792333471780) (lf 3441021) (lf 3441021))) (node (node (lf 12684992683) (lf 9298275985030361579536) (lf 12684992683) (lf 12684992683)) (node (lf 134705007206597) (lf 981897974504865856) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615723) (lf 1098986074036666436) (lf 8389615723) (lf 8389615723)) (node (lf 1134996726765027356) (lf 8117450201319434911804) (lf 1134996726765027356) (lf 1134996726765027356))))) (node (node (node (node (lf 1204357) (lf 819749701120606252) (lf 9002920942854914785348) (lf 1204357)) (node (lf 8781505959233624260750) (lf 783712101364776988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2040033) (lf 1117015860944044096) (lf 2040033) (lf 2040033)) (node (lf 16980599029) (lf 115461539381328) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537246853) (lf 107214866481210) (lf 10537246853) (lf 10537246853)) (node (lf 67623924949035) (lf 954855485616947240) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 105015977410568) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 945863679390810120) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 1080983770423492698) (lf 103914386186381) (lf 103914386186381)) (node (lf 14295801989) (lf 8265069181109560524844) (lf 14295801989) (lf 14295801989)) (node (lf 2056427) (lf 122608834625556) (lf 2056427) (lf 2056427)) (node (lf 3162451) (lf 1044925280483049492) (lf 3162451) (lf 3162451))) (node (node (lf 2751782949) (lf 981863889644191760) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412305) (lf 116553870213172) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676543674628493180980) (lf 945860936517435434) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 819744752043212816) (lf 990882084149657636) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 1409392645) (lf 1135014320024813612) (lf 9002956972751445442630) (lf 1409392645)) (node (lf 7583670289) (lf 8855274910680699322396) (lf 7583670289) (lf 7583670289)) (node (lf 1810525) (lf 8855446074954330406990) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 1044956072647655516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140957193) (lf 116561319460928) (lf 1140957193) (lf 1140957193)) (node (lf 35738222026805) (lf 8855419032465845207080) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 127556167467016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 1098999263142838280) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 702640710196887568) (lf 1564827) (lf 1564827)) (node (lf 4765294601) (lf 8855419034664868462636) (lf 4765294601) (lf 4765294601)) (node (lf 1974445) (lf 860278799299035172) (lf 1974445) (lf 1974445)) (node (lf 3375457) (lf 909834881834975252) (lf 3375457) (lf 3375457))) (node (node (lf 32438747504683) (lf 963849490866372624) (lf 32438747504683) (lf 32438747504683)) (node (lf 133604958691475) (lf 1008926169741606964) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130791) (lf 1044932977064927282) (lf 16712130791) (lf 16712130791)) (node (lf 1080971122617221136) (lf 1044926379995037734) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 13356032135) (lf 1080971124630487086) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322978) (lf 9298113862040845713436) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980353243) (lf 8265123247394833252438) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 1044912086343319560) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161436819) (lf 963883583041880142) (lf 14161436819) (lf 14161436819)) (node (lf 33538661785629) (lf 819749693805723692) (lf 33538661785629) (lf 33538661785629)) (node (lf 15369543845) (lf 1004406080392364044) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 7305676342096147333132) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 8264898028930557345808) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 1135002771930906670) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 1004418176631062564) (lf 16040911055) (lf 16040911055)) (node (lf 3252619) (lf 1099005860212703252) (lf 3252619) (lf 3252619))) (node (node (lf 3020251173) (lf 8043744265628499492880) (lf 3020251173) (lf 3020251173)) (node (lf 64327672045637) (lf 963872580610555962) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130793) (lf 891820484734795844) (lf 16712130793) (lf 16712130793)) (node (lf 927848736091652124) (lf 1044928579018293290) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 24740957921293) (lf 131952334995508) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 8264916056523206393896) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 115461539487826) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 1098968476816801800) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698127515) (lf 1080980471888609364) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 9297978762848117375020) (lf 516143) (lf 516143)) (node (lf 8121098345) (lf 1099000914021089292) (lf 8121098345) (lf 8121098345)) (node (lf 3547567) (lf 9002902897670079692812) (lf 3547567) (lf 3547567))) (node (node (lf 30239724199943) (lf 783705503489703952) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523139655) (lf 9298086850338686091310) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 945860936248999974) (lf 16846332147) (lf 16846332147)) (node (lf 3359103) (lf 9002812838871671652388) (lf 3359103) (lf 3359103))) (node (node (lf 11611185293) (lf 8855193845887406506012) (lf 11611185293) (lf 11611185293)) (node (lf 12618104422856248672326) (lf 963886874261880896) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599027) (lf 122608834707526) (lf 16980599027) (lf 16980599027)) (node (lf 107213658423336) (lf 8117459208518689669180) (lf 107213658423336) (lf 107213658423336))))) (node (node (node (node (lf 1204359) (lf 107213926957100) (lf 1098986069003206724) (lf 1204359)) (node (lf 7583686701) (lf 9297942725255005323292) (lf 7583686701) (lf 7583686701)) (node (lf 51133398278171) (lf 1135043453861691456) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249050813) (lf 122610311200848) (lf 17249050813) (lf 17249050813))) (node (node (lf 3154255887) (lf 954870335869190202) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648939) (lf 1080956277062369320) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 122608700391432) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 108857020432392) (lf 3293461) (lf 3293461))) (node (node (lf 120958896808090) (lf 1080987066810892384) (lf 120958896808090) (lf 120958896808090)) (node (lf 5302181895) (lf 7896161321232462676012) (lf 5302181895) (lf 5302181895)) (node (lf 16846250187) (lf 14965932052) (lf 16846250187) (lf 16846250187)) (node (lf 3391829) (lf 945847186716147732) (lf 3391829) (lf 3391829))) (node (node (lf 7046766631) (lf 1134986279256490000) (lf 7046766631) (lf 7046766631)) (node (lf 7583965201) (lf 131948912050228) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 1098983323848310826) (lf 139104933028053) (lf 139104933028053)) (node (lf 107212047908880) (lf 9003056033251550101540) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 4630683653) (lf 878301994572759086) (lf 1098989367538090058) (lf 4630683653)) (node (lf 7583834129) (lf 1008892084880932892) (lf 7583834129) (lf 7583834129)) (node (lf 68725718605909) (lf 9298276019115222040654) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 1098999263142862940) (lf 2105567) (lf 2105567))) (node (node (lf 82209907356971112272592904) (lf 119859854393408) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33539064504365) (lf 9298275998224501112872) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564549) (lf 134148203995144) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 76971182817292) (lf 3162407) (lf 3162407))) (node (node (lf 122058542629006) (lf 7822122127965194256400) (lf 122058542629006) (lf 122058542629006)) (node (lf 7047094341) (lf 9150593961442522431532) (lf 7047094341) (lf 7047094341)) (node (lf 1135039063198040236) (lf 1004400584444756004) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3490145) (lf 1098986069003108372) (lf 3490145) (lf 3490145))) (node (node (lf 102816082665643) (lf 1116971880478670864) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056162730178) (lf 1117024657037197364) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 882810542942093372) (lf 16577781975) (lf 16577781975)) (node (lf 1135014318145765392) (lf 846770193803214890) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 2885787659) (lf 1135014320159031342) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834789) (lf 9298140883638609985564) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980386013) (lf 8855446079352376918102) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 107756703088648) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182981046450943836164) (lf 1008919579315667022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399599773) (lf 954857684640104492) (lf 103916399599773) (lf 103916399599773)) (node (lf 6912794663) (lf 1004411577950584844) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 7231970430594467725324) (lf 3522871) (lf 3522871))) (node (node (lf 29140078370853) (lf 6420241635954756255760) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 8855256906177794457646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 1044957720103157796) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 6567806592340562624548) (lf 3449251) (lf 3449251))) (node (node (lf 24741897609229) (lf 8265123208911926280208) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879316) (lf 8265069188806141919290) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018101) (lf 122608700489796) (lf 17249018101) (lf 17249018101)) (node (lf 963877533110681628) (lf 9002857882564526833714) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 9887652997285959254020) (lf 837769597188259894) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11437512784544503480342) (lf 783718698434543656) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827023) (lf 76972189384712) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 846770192460890120) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 981902377450422358) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 9150422824656682041388) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803301) (lf 122606686879764) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 1098955282677628940) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120682653817520134) (lf 7600842263873569800208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 8855401021365870575662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 1044957720237375526) (lf 16577880243) (lf 16577880243)) (node (lf 3506559) (lf 8117414159328276348964) (lf 3506559) (lf 3506559))) (node (node (lf 3154468903) (lf 6862963500321660567580) (lf 3154468903) (lf 3154468903)) (node (lf 14430134471) (lf 1117009263874179136) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 1044943972181205062) (lf 16846315739) (lf 16846315739)) (node (lf 963877533915988008) (lf 9002920938456868274236) (lf 963877533915988008) (lf 963877533915988008))))) (node (node (node (node (lf 1597579) (lf 1008900880973791267) (lf 9003002007648207601732) (lf 1597579)) (node (lf 4362461201) (lf 954848888547082268) (lf 4362461201) (lf 4362461201)) (node (lf 121510733439179) (lf 9150539936938691559502) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980353213) (lf 134155384815696) (lf 16980353213) (lf 16980353213))) (node (node (lf 9731956871) (lf 1008913531397734458) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393259) (lf 8855364989270316662824) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 111057050353672) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 1098987168514752520) (lf 3473693) (lf 3473693))) (node (node (lf 270359) (lf 1135030264486920288) (lf 270359) (lf 270359)) (node (lf 127007486173319) (lf 9150539918246993887276) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974507) (lf 120959097602068) (lf 1974507) (lf 1974507)) (node (lf 3490135) (lf 891810587452260372) (lf 3490135) (lf 3490135))) (node (node (lf 57727112224777) (lf 8855256889685120040976) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 1008919572671742004) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498644) (lf 882810542271004722) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 954870333050617872) (lf 7305757421183091310630) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 13221798021) (lf 927848737299611694) (lf 1098999263142838352) (lf 13221798021)) (node (lf 63225878470707) (lf 8043708243428550230044) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555767837) (lf 8855419056655101018196) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 76967156219912) (lf 2056415) (lf 2056415))) (node (node (lf 1187982) (lf 131954482479168) (lf 1187982) (lf 1187982)) (node (lf 68723570860077) (lf 783720897457799212) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 860277698176778252) (lf 16443580645) (lf 16443580645)) (node (lf 3195179) (lf 7231862344203410636812) (lf 3195179) (lf 3195179))) (node (node (lf 4362346513) (lf 6346436645261274316816) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857751449608) (lf 9298276000423524368428) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7449927759) (lf 1004410480049553444) (lf 7449927759) (lf 7449927759)) (node (lf 3260771) (lf 1098989367538040852) (lf 3260771) (lf 3260771))) (node (node (lf 102816082649227) (lf 8265069165716397735952) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 963870381587300406) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1004413780195098684) (lf 2039929) (lf 2039929)) (node (lf 783715955829489692) (lf 7305793452179133595690) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 10403029131) (lf 13086752820) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412517) (lf 6420241649148895789096) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832803997) (lf 9150593986731289870426) (lf 14832803997) (lf 14832803997)) (node (lf 8658034753) (lf 747687700647411720) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838921751) (lf 1135020366734786638) (lf 5838921751) (lf 5838921751)) (node (lf 103916332482716) (lf 1116987273641361452) (lf 103916332482716) (lf 103916332482716)) (node (lf 15638257831) (lf 945860934504169484) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 8560136003903971360780) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414894044026257412) (lf 774698305040252944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1810635) (lf 954858784151830574) (lf 1810635) (lf 1810635)) (node (lf 16175194345) (lf 1004400584578973734) (lf 16175194345) (lf 16175194345)) (node (lf 3219847) (lf 765702101975515172) (lf 3219847) (lf 3219847))) (node (node (lf 103915460059301) (lf 9150593946049359642640) (lf 103915460059301) (lf 103915460059301)) (node (lf 134705007206611) (lf 8265105217603160948794) (lf 134705007206611) (lf 134705007206611)) (node (lf 17249018089) (lf 990899682979577924) (lf 17249018089) (lf 17249018089)) (node (lf 1008913529384468508) (lf 9002956961756329164850) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 95118293049483) (lf 927848737836482614) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107989974220161190) (lf 92363272126504) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12987084341976450695200) (lf 14965440520) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 1044928579017981960) (lf 3318163) (lf 3318163))) (node (node (lf 51129237020685) (lf 1080981569252753494) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 963864884029161516) (lf 614467) (lf 614467)) (node (lf 9150666052579048063144) (lf 122607492284436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244363) (lf 765702099425329172) (lf 3244363) (lf 3244363))) (node (node (lf 100616656707719) (lf 8264925050528321617936) (lf 100616656707719) (lf 100616656707719)) (node (lf 999912930287337614) (lf 9298239972726016966702) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 1004400584847409194) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 878287698908119056) (lf 882795692287361060) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 96218744414351) (lf 8043555121041219354652) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868629) (lf 1080981565829988416) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 122609103142986) (lf 16846119099) (lf 16846119099)) (node (lf 1080956280485314600) (lf 9002956967253887303740) (lf 1080956280485314600) (lf 1080956280485314600)))))))
set_option maxRecDepth 524288 in
private def p26799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9438b46db8eca1b6a39fc7710e7d1c8e3b887228e331dc438c47058ee21c1236cc7710db11b3e3b886ce8e8b1d143a6472b8e8a1caa37fc74f0dfd1b1e3a786c68d131d3c344470d8ebe1c3239ec75d0e7919d63ae86748e1f1d74387462f8ef218ba3b7c7730c5d1d0e3bb862e8e831dd4317473f8ede18ba248c73f09211cf639e84908d531d0c24846a78e821242095c6a7025519f6354812a801319f400446798cf2002233bc677001119d633a80088d3b04f423484810e621d9434e80e3020e1d8c2f586090e5e1dc436c826105270bac149429585d60a5220ec46b08390fbe23683ee87e711b41f943f188da0fc21fac46d07e90dde2378376868f0bfc1a343a786020e9a881c46908fd11ee234847a88fb11a423e4fa782863e9a7c0c2f11f013c361788f0ca12313a484850b5829a42d20b0c14d02c1427e0a0909ea183142c86050938afa424a838c2fb20e1420e1759082a0c30534830508788e6421a831c2f520c5416e229905a84130bd4104420f85ea083a0b3c14d02cd058e0a68162870b11dc1c241c382a2070a0e3c151038d07160a881c4884b11cc2124357860e0d5a1bfc47706fd0df623b837c870711dc1c1427f85e609fa1dbc309076d0aae17882aa854b0bc415242a385e20a8a0c4c14f031106160a781848317053c0c541c982a20722126c153049909460a98250877f0c241df43b986120ee20c1c14f03050c9e182832687f711d41fd425582a60952127c153049d094e0a98252839705440e54329860a0ca2192c30506490c86182832086470c1419143bd86120ef2216c473085910a62398428884f11cc213442b88e610aa242c471090943e618290f882cb13240b250dd86124372867c151219d42f60a690bca0f7054c83d51018a92158a87fc0bf21fb012c0c34f198daa1c7e39c871e8da71d5c3694f159e2a3c6287dc51d0a4a12ba87cc04f09d20ca287bc0a9014a008a00dc4a10036061a7d3c4690cca11fa78bc227045226d21ddc30907753c5678a8f1707aa3e9a78ac3cd07923c5287ac2f50142418a879c13b0566038c08350f1879a4062877c65d08da3e0c1cf87230e4a1dc43b2872f0e3611fc08f83f2a1db12f428146a38dde1a8a7c1c0e70bda0e7c20e4f818bea0a92785cf0b1f023c141e38f82890711a424150eb88ea11c420850e989be140a873c5450a8612ba872c0e90045438e234865d08fe1704870c7330eab1d5c3aa50df88d204f421f847ea1572fd45ff839f180d3ec626790aa9f573d3480f83cb20850eee2be83ba80ff03ac03f81129e333c647d883cb1f553ffe6968e2d079637aa7f5cf2b1ffe0f2c7f543bb819e0eea0b2c03b03de0592153c2f1054d1b1637186c4a1bb11cc23a83b689cf139c271864e8483052c1204f9584462d9a786c5f5054d3c2e7ca8f0b07863c327cac3d107963e5283fc66920fd436e18483ba8d0b1cb434250d9860a137419250d7a01a403c1b79016a1ab053c26f818485530bc415450d385e217d415450d181da0462867c51b00d20722866c6530b121822863c0870179083617a820c82d305342668168836b431c0da50cb841243262a8854d095d06d60a480570369431e35e8686a18b195430450c385e215bc2b982aa8cff0bfc285867f2183052402d81b4a17f05340f590b48deb1cb437a50bd899e00fc0b350bb899a166a85cc0c7006a09a41e6906b216f419c06c46978e5a1a5a0b0c03b02c142d601d8168a167131430d859aa1631874857c3e30b3941de17d80ff20e241dc856c6f70d331b8c34c50ab807e0592754cea91d5e0f2474850a9893a127c300505789d2415a853c0d3020d429625e84df0bdd428e05080bca143196417b509f88d219841cc8480a13b1af435546678bde199c327509b860a11dc23a8328a133016c0d946c98eba1b2284bc21d046625d284ac0a30175424e06783be84eb0bb413a509184f2415a847c13301754236398908b8eca1a722f7c5f10bde12ba844c0a1017d05960a68164830f053c0c35057829e415a1c0c477015a0e02843c5f7075a10a2842c6eb0e6f1ce439b50838bda039c149508185e217f483fc5430c9d41f623982f10bfe193a83dc57d019e094283cc56d095e16bc2cf507784c20f5406280da8d5b12d40ae46838d5a1d7c34150758bea193a34ac19d039e056a33dc6f30cf61a5406b5073833a056a838c4b7006e0f54186506f8ac2157c327506d879a031c06d506b897209a40af46a5827a04ac23f86a50ee21cba834c0db20cf1ac4832c7450d29418e2a4820ca0c3130c0b145cf8b9e177c32743818aa60e02105c2f50415417e23b855307091c5623b83808dfb1d7437e46bd8eba1af2365c67b0e291b0e267905c8d731ae43af86ca8cff0d2433f86c28e071d7c35c420785ea081a33fc67f0e051afe35c875f0d7d1ade3ae86b686230c0c18846c18e9e1b0282ec14d02d11a463a58690a0b717cc0778428a0b312f42b15057809e06222d1c6d90ee21d822cec5a3092e167282ac6370c6a0c141838384a0a704b408c415b828a056a828c14f093e091c0c5504f8c7218c407682a6909f213c45f8797044620f2427d04f109e087c3d74973844208dc4b9504f844208dc3c4504d809604da825c221046e260a71fd04b1c7e009c0158eb29c7f412c72980311c7d412e014802f006a3902824c14305ed) (q (ReplayFast.packedGroup 6 0x1a5c2f18cf51aea03641e583c107aa35bc6bc857123eb12fc2cf51f38c3216728f8c5710c3216828f7c11505bd47b650e8a1b056a289a8f5ca7d02aa06aa8f4c0610385479606c90670d59478e01a8a82968329f40c682f105e6093c126907b0ae6030c6b78cf51af20f34134803509722a0e85b815c94fb479469791e305e62a0c5c18a7d05ea2d028f3c2f105e6093c1268497001e059a5a0c2191681477e24f90eca3bb186c1704d7585e20bcc06180c5049a3572541d1e51a5e477c8ee85e3080e35d4641819f066a2a0c2d580df237a3c641fa51e5a17a35948ef85e31aea0cec64151df85e60a228eed1dd1aba477c6bc826119e9478e8ee8d5d23c3097467a51df85e6177414451dd85e20bcc127824d092e15cc0078cf502ce35e41348d2ea3b70b1c3a751d985d617ac39f51d7825a46328eac2b501be16ac11e82750e9e1b3c37243b5893e0c941da51d382a2053c10443b5876a0fea8abc57b22ad09ce2d4823d04e506e601190f70371474601a81588377082c10681bb02fa12ba8e7c5a70b81456e04d915aa39b10cc2f48657027a45441699188a323050404c91910905472e0448118a317195c8c551c9813a027c01151c781c617ac14951c585b2434a8e1c5b904fd470632b8433090146fe0a08395090546f62d580df04ed0a5616a81af052946ee2208108a373110489551b7a0ee1832895c2c1225546d621d8439189146ce1c983871485442609e80e5086a442488151b18b4e46a43ac87370e3e120c08f83f2a35f46b45998435140d46b6219844113fd46ae2f49122a353169c2e240cd819a04da8d3c2f101da04da8d1c0ed0551443e31885f90bfa41642574c3588b6443c61a91a3071230c28d1c393186b116c2958c65070e30d2887d10f234546962a980ad0705468e295845b2346277c1c989e2a3470e5c1ca8c64a2f3037c8bc51a180c2467e28981c6a2bf071c03280610179303e16d915e97db303c1c38bec96db0e1c5b6519d81da3c328cdc5730b3d141e0728439214d141628284930a0d1b5606f85ab02561b5413a5199898a166a8cbc04502ed45f62a9917ca32b125c85f45198a3207228c9c5e90c1545b68b68106a3230dd4384c7090e69463e04882d721a146360488112a30f037c8c3518ba206462683b8608a30f11b417585ab047a09d48c2c6d70c5d448e32b9122a30743dc106518186120c1c213517f8122046a8bec0ad041945ee2b990b2a2f316ac13a50cf8702433c8505177869a45da8a0d1410e0d45de3188635085645d60968714a2e716348b8c0d31e8d45be8948108a2db1a8436f512b81c617ac89581088d3b110434e41b98372082a8acc12d0855444e274804f064d428605690a0976f0bc48ac4b99a0ee440a5a6c12d017d2b7e2f99112932b26545cc8bb715be084c8448b4ca2d7132482e51698e3a1cca8b3c36909094596392873088b719ac22d516381d203ac011516181e204da8afc0ed21a545762d9864ea2b715041ba51598bf20a9c8abc5770c9d455637587370905454e07182b3021141fe160907ea2a3110432b8480a29f06dc3188635055204b4896429581c617ac14a514d8ce212128a5c5130389452604480c0a28f076c768514588ea04da8a1c67120d51bee37d8734932b26545cc822b176e2b7a8a0c71d07e944fe0779112a27b023c08a511d8cd6447289dc207041a15340e451398d6a1bda89bc669223944d604d8376a26317fc2164bb7a2622eda899c3150b56037c1fa507f8bd6110432b907ea2632e6411b899501162e6411b89950442428c5a6512f801e0942125c5f901e2092c155512d836e082a34dc7230d3544ae30591298d461db2893c0a3017d44962a380a3017a0d8c38a5123a0fe1202890c4df030d116e22d8484a23f187c242511d88ae121284cc5470146158c82c90990705446e2648162a23303bc2155117825a02ea88ac6e30ed5444e1a6842aa223024408a510f81124252886c0f90bfe10aa885c0a1041544268468108a20f02848525105a10a1202877c53b062a0dda865c315067d42e607285e9073e1072852c549041542862a9820a976f14bc5db509989ba140a34fc5eb0c151a46348869ea12f17a420e507f8c1641de3a68730a0d7116424250498dea1a9a362c6c50d513e0e39f872e9e2f151c1c144918e8a12423bcc6570882440a3bbc54904111dd6067857d04a51dce3a6860c8d4b11a435247718b4e43ba3b2c2f5219511fe32e847e8ec7089478b475f88d63e0a2f8c5f120fd19fe02d867e8ebb08d484b4757829e42923a7c2e921411d2e0a290b88e7300dc83b472d8a164262393c03520d51ab60a286ac8d2b12d434a4159828a05620d8c149036106ce0a481b286970bfc1a5448188d2120213bc2ed04ed05de0a3817682e7051c0b94175828e05d21a4c2ff069109ce176827284e30bb4138429185d60a420aec14502b9057e0a2815e8487052c12146ef85d2412217bc2e905ed0c3617d830c874b0c041d243a186020e821d4c30107510e8e18083a286eb11bc1ba467d8dde19f2376c6ef0dd91b8637786e08daf1bbc36b412b8e7204aa350c7390d411c2e39c870a8dc71ce439346b58dc61ad2347c6e30d1d002639680088d1b1cb434647498e961d22384c74b0e111bee3a586fa8e3b1d5c38e46f98eae1be23a6c7650ec51c963b287248e2f) (ReplayFast.packedGroup 6 0x2e045c182b314312dc620a83a68c9b186c5b8448f82e6123c120425584aa31d465f8d6505e20bcc17a824d049e00742528573039634cc653864d16e307c4170464d9a9a34f467883cb05e2193417a81f105be044482d8d5107d20d8c6a2841517b22dc40d78b18994f0bc425282f5039634cc6ac8d4d1a7a33c41e580031a72099c0fb82f105ea2d1c5a18b4507d20ad41598b4f08c2282263acc75242d32760f08d5c98eb35bc8f381a918ea0cec672474b8d6e05d2356d0650de641c212ac23b04aa12ec25c920684ab1ab43a582551b161d2c35682551976359466f80391b9a336a12ac003193a0954653818f04d200e46c44ca79a8238e212acca70072000c12a826920e21bdc35a8cd484ab00e46b280031bc20c3437b86990d6a35040c7825505e205740ad8263039a372416f80fb01ad37861e585d91c51329e6b28ca707960f546a08e289b9b063c0014ca785e6329c1448d4100720634657815b039a073c6ae8d96994f0bcc14480391aca063466d8ca70672383a64ec2f105e6093c6b28d191a8234a41e484a5193a33e401c8003031e073c6bc4255818609526c5cd4119d536260ae86b30dea41c26bcccaf02b5336e1348cdb02b9350617882f323c11d2e668874b1a0d336e1e680c7216d1d2e3a581c31b091d2e001818f006a08ec6b28dd90e9607340ad86b10e8a1acc34b86ab0e1e1af4063814703ee1cb46e98cdb04d20f342b3906d0b1e0e9c21d83611bbd336e11d92068e9735746c281cf0e96481a66ac18f02b9327617882f5240931ee657815c8d5b3274356833b18f51ab664e80390006064c66a86ad0d661bd483880390006064c3568d6505e20bcc66d91e11c51336e35986f519b30f2c1864cd5993a00e46b282f105e60bd4134824d049e007425285730396365c71483cb0d2a32be6bc86b2993b08ec64e920704d2341a64ecd651bb20c04668800309aa064c0a382f105e60bd4126824f003a341c2b284a5006a072c3568d850d561cf428583631ba52dae0fb8d8483870bc417a85132409000e6c583671b1632bc915800323d6192c099863905ea0d6c1c180bd0ac6070c66a8cdb19b247ec2ad836f17d6087c5b541c38c9648ac31c8d8b0ac604cc05e835b1b9a35040e18caf096a000c8f582f105ea32740cf80af02b61acc346920300e6362402a921e9b1332bc00191eb1b120cd46434dcd9b160c2c91281c29b1732bc00191eb24163732657d22b195e48ac00191eb1bea0ccc70c41c3838635066a08d8b004f3784016802719a13786649803318e9362e001922b23d6192c31c835b211e158c6c58caf193a31d26c5d22b000647ac01392309a830d9c001922b1a8200b48a58cae9a83000c9158d40838748ac001920b03860d9c6a0d2191bc1290e17a8349842a08ac5b241c3a41648ac00191eb0c9604cc09783491b1635546a08d331a7a32fc90081c306ca0e146a281e70a5e35446a4836f1a7204642ad81031485362e915800323d6192c0998639243602e46c28d93190e362466380af06b60e0c6c6856323de362a1a4d20b2456000c8f58ded1bc237d46578ce506b602bc0e980571c32380c901836f0a161a1c37e83489bdb000c09980b9245647ac325863924660d6c2b19235193a0cd419e8deca46b31d419a8cd4a4674864001523199b602d48fd4c9d8266192c1c18c99194632742ad80b306de2702905d22b000647ac905922b000647ac19d832f1be9489600181cd0386076c0e7922506ce331a917c1cf190d48b625f83e5062148ae179800305ea069c86a522985e20bd49105227865e0ce46f65225839a073c0e18d84a447176427e4255818e0bc41798d6504aa15cc714522183e6487e28981caa43347ac6e6d2191b9948764ac8ab9043e2b4a8a5d1eb065a0cec64c41c385e20bcc17a81c52296070a90dc1e319e9486619a8c92a42f35bc668521594be087c5335213846e088c5af5211898a18642cc520f894a166a906c0af0cea1a1c038520b995e0cb464c5209849e093424f80170315481e17882f31bce47846cf520580c2072a901c05700e5480617882f523ff146c03481caa3fb11bc04d812aa3cb031412e91e4a3f7192c31c856302660e0c6728cd519b247be1b7855b138147ae17982f523d313a4027818aa297127400a818a9af31bd41864d7581f6180c1724d6585e20bcc067857d04a935860ac868500e5357617882f523d134be01f84cf062133d617882f52295330e5cb821f1695000e0018d2f05e2359466181ed05c1330e6b280031a5e35bc6618cf505e204bc6b0811301fa47b417882f31ab9359667a80031a5e0bc41798d751ac235946aec26704b235e46ae91e18ae6093a6b2c0031a5e35bc6618cf51aea358407e812f0226359450e4d759ade0bc409781ed0c3e47ba6b2c0031a5e35bc67a82f1025e0bd46b08d650226282450d82b113e614b41108a249adf13240f790b49acb000c69782f101fa0acc1648cc303de2b42641c2b317192d0602b807694fb1334344c1ed20b91a1634486ae80072d046ae91e114fa06348f58c83005635bc6b284c119ea35d48fd86b30d2e1a1434680d907820c4401e8cc303b602bc039800300a547ee8f585e31ade359453e8c83005606340ae8159097207646bc8d6107ca47da8fcc4c1062147de30d859c9adf29f48f58c830056063425d815d0d66))) (q (q (ReplayFast.packedGroup 6 0x41c4063867a979f1d542e44bbf82622e466b7811496d7133485a4a9188ea11cc50c49d59bf226ee23a847308ee0c84191849d002a0d5a4d2c0391af1266e6b78d56931b0e1c70d427384e6253632486370ac509ce2388475184a09cc5b58c5684e731cc09a847504e626344cd823318f625324cdc47518e609cc4c6813518f626ba4c6c235046e2a42139cc8b0cc2192409a847508ce11cc23b8287050231ec4c68223046e2d845f28bfb18022e445df820d225a14ec2d4816b04e62f3a4c6c475131a08844d7498d8c9204d423a846708e611dc4dd898d139e25ec4cd89d50a76083489685a902d62694139c2730bda4612645c13508e211d45fe823713a231ee04580b8984b11c423a8b6b164a315c1168bfc9707047c2414b6b9c360e4c23a8477070e3092364c6c919d12d1e2b890dc94330c24849470383da446a366ccd721f23312364c33b18f11b062198a468d7317fc07c82a888ff11a421e858708fe1ac687085c48d5319a483a46778cde12122cbc6db052515ae2b5825f04c2394a2b5ce5504d2398a26bc26701fa41b220fc5f30849090e077842c84831c0c33b423f84f209420eac5bb07f5057e01c815e838700c40158e468363063c0ad41738d661bd40b8c03909760c3206dcb8304aa05c406d8173038606c412b825d1a01070e25d8039078233f46cd8263083d06c625d80390782107a0b9cb8301b612ec01c8171078209540b98cc91976031412e81b119d6070c83381d4836315a412e80c5097600e469a81b1000505ce5c180db097600e40b883c104aa000c0f88173047e09041218c8b032231ea121c1f102e62e2c25d803900060bd41218d97039e07dc55c448f8cbe122e17b8cdf0b89090e06281f11716000c2b484d70d620644917815e848308fc5c584bb00721aa467c423f943233f41348db283ab0bc4179815f02ba07340c682e10b2e0a220e1c3c101b1036e0b883c1170609546cf8cd11a0e036c062825d000607c40b98de70ad206c60c784d682e70bc48ee40db9b3e000c68380db018a097401a8db702e63624244848b038636140ea828d23a2090c0b686cd0d8206c20b9cd9f1a0e031412e8035078242da06dc003031e031412e8035091e379c0b98db701b6362c0ac40db818a0f0435586b30d921a5c12080db0ad604046ec83df1bbd05ce01a825d018a000c5b5817282e305c411f8b471a0d123e25c856902ba090436486aa82e7123c355815d0916121c12086b902e5123e35b86c9091d2d1e5c18b4719a2329c6578de70bba47da657c003171636140a383d31bbe044465781cd0e4e1aac35e872d06c2374a657c2f105bd329e0018cd116d72e2c5b54b4799a2329c12a8d9f04ba0bd45a34ca7971619366c281f70005135e01a84b90d62057211fc1711706095411f8cbb09ae0f441ea8ce119d618746a644d784aa332412e84bb0072107e0018caf19a9104e2ee90b0847f19342098cfd07a20f546d5823f1b65104e3268ccd194e104c1e883cf0786348c69484d71a31104e3268ccd194e104c1e583d5083e38d47178e2109af12fc2b885d90b3d107e1ea80c504ba333425d803905f6000c0a38dcd02ba1aac11f8cb5008a19d402d83611c11104e0018d1f047e2864694818f0792346425d8039000605746ae86ab091a134426b86fd1a160fdc190832706da005c1dc8413083e344402d834a994f000c0c984d5194e336c68f8d5d047e34a26aec4bb00720bec00181470ad2097c0ae86ab0e7a142c1b08d1099b70f3c1e18d291a3215c42ee90b2994f000c0c984bb00720974062815d0d661a5c65380fb01a9329e1788ca6999b2e2c67c83d107aa364411f8d968c9b2e2c3268cf9171635f412e8ccd19b51ac617886b30d621a5c3a280db1aea163a66dc2f5171e2d1c1098ad6999b2e2c6be825d097600e469a4b8b83ca3572326cb8b0006193467e8db304d20bd40fb8b469717193450c84bb00721aa250cc25f04ba34a2354ccaf039e057a11fc2f1022218741714171970609540b88db7199a340401c84bb1b3609746c486ab0386360435e8003028e073c0fb872d06c636f20b8cb8304aa04bc5c58cd1199232ec08980390976095c66d815f0d561acc35a8697018a0bec50c8d8f1b4e08fc1468171198d08fe17d8003028e0bc417a8b4302de19d402a922882e3000c0a382f105ea08fc1598b4502e205bc35486750a1201540e54da7818a03526c7c2f115a22b4c15989f299b707340ea8cf5198d2e2e5c182551716336a6c5c1cd03aa35746c24cdb84aa367c12b800305e20bd40e18cdb1b09362666a80029a6b0734678ccaf02bd2e2e1788cf11b1233f412b8b8b051a34d26c4c2f104c62e2c5c782b105662b5c0488a1e99e333c467e83d51b660f2c6d3857107a236ac30c8d59898a1682678ccf11a6a0f2c1ea83d11ab1359615a8ad29ab3070c6cb8d8f1b2213148f84d518bba167a6a6c5dd0b3935162f184fc9a6b070c67c4cf184ae000c17882f519b5337e376875a9707095469a8cbf170633c469c825900060bc417a81c31a66336e14681f716852e0e12a8d351a7a2e0c6784ca783e20b7a5c1ccbf1706329a326c2f10c99329e1788ca70c9a3562653c261096e00dc65386f70619329e0628c758d3203625c1c2f11706354408882e30c3a35641ea8cf097070f446784b81894a166250cc2f105e6) (ReplayFast.packedGroup 6 0x27026b8c4e10649357602681369aaf0e2c5f44d539ae2354c6ae83351aad354e6b88d531d1a0cc47494d719ae635746b88d569ae7354c7454d719aba0cf48024d579aae40526aec3391ab935ae6b5832d065641026b5d033066e40a26b3cd6704ba09a47ee4d679e8e097c7904d639ac6097c12e8f3a9ac73c7c1348fda9abf357c7f082691e45357e12f825d1e9d357619d832f204d355e19e83332015354e6a98ea5065a3a5a6a9c33706563a726a8c477014604da69ac0df0b5608f41f98f1922f134c621a910298b311a42368c589a4f158c0d585450315347e7a18f8f04d240fa68cc54b095d34462238d0ba2ee121267ec099072214ec1bb4cf1807233c267cc061039132ce3af916508f932160a0838f23812dc609d9152950708b411b8966933719748d4498d9c1a31cc6cc472784d2098469b470f8eaa17121dfc03520d2057206ec0dd1a520efa366ccc101fe354a349c65d2211134e06183311ad905160a28727213a1cb2267c1b72389067e196819e877f030c0cfc3311bad037619680c281af13346a840c39506266c1ed8cf907c20c0c1df898d09a60f0464284ed01ba067c6238029217a068c01f84cf018635a46b980d713761a4c6b5870f16e10efe4cd83e51505035e06180d7020203fc82e83bf03d61b32657c1a30e052a0e06e819f1a5e266e68886968d1311d4239868884e70a1c85e419f88ea11dc65740dd84e6263406e8cf9190a00ac0cf84b509da311c0618269079a2a0a139c4ed188e09cc1e0807284e73214015819f13364794139499b990a067c06185dd005612d4541826322f60efa06ecc850056067c23a847309da0c24849827301ba26345a383c123ca311a06ec47508e60c24849827317ca266c1e083d50772437406e8696933732140cf802b23c91a5e23a847713351356191800b0621030e06380c5018633e42be8272877f11d423b8d0a81ab1acc34b80d4818711d423980c3018e0efc67c44d388ea11cc2b3856919f2424c13940d989aa134c06c8c8493ab005c128427388ea11dc67e40d981b20cec4ea40d989da311c2688ceb01b2134c26a8cb3131a0f942ee84cb0b3e15cc6d1825d04e532ce06c84d309aa09a4139cd271965036626984d509da321462384d309aa34c44c68d1913aa121c23a8473005234d46598d1f0d661a5c06c827319f1036606383cd01b134d626a84d31a3227542688ceb1a4f349c6b44d319a322754694c3e500e5349e0d190bc9a3f067c0ae4d1989a61354688c33b1909342e6dd90f91ac533f66d190f91abd33e623a84771ae243e46f84c8588ea11dc64d90f9190933ae23a847706411b3623a84770d991a0635b868099d3064c0cf8c8499b7180c66d4cb388ea11dc6594ce180c2071a616cc1b087a30b2364c6c919a5018e239847700c60d5a66dc5630a6d32d665a8d8699ab32d46eb43df87be2d1a351c6a30c5d33362c58c4c965f2cbc5014cc98a560b9a597c47108e62cd421a8b2e998b00c425a81db20e52d665e9822316b132ee28981c8996b0cec19b8ca4996713542698caf9a6243e46a14a4d949a3102623cbe5000d2936623843514992f9668b833d18fd2dae23a847304e70f6c13949d588ea11dc26a84d31337359c87c8dd0931b11d423b8d7b21f237f23ecc4c706211ab6289853682bf12ec0af46998b821d543a0468f88c6045a345c47308ee0dbc20a8a3e8cf31b2c33c46898772437400b849f213519ee87085c8874f07ac5b542738772437406ec00f092e0c42039c5dd21d5001e0038ce901ba01cc1e0800719d2349c01b8273061a12ec4cd427380e609cc1ee8e2713aa381c1f18e33082a349c01b80c7081a0f0437886f70e1e1a641d380d70aca04048598dc684e7001c6748273085e01cc0038ce906ce379471e83c108ea11cc69383e9006e41c418490930dee36c434c80c504c20362039c00719d211d423980731c4e0ee486e8017093e426c6fc83671bca0cac70d427386d238ca039c00719d20da4719800719d22754703841500e60f0c06ec3671bc901ce238847308ee30f44c68c1a800f2754703800700e638cc06e827307ba389a139c0730cf638cc4ea8e07082a01b4098811507823794019805905fe09cc23a847308ee349c07f80c70fb228fc06b8693062a19d45f28df88cf70f940398e3313aa381c06ecb471c4e349c036813108e603fc08a8415078e291a039c61907c63532003c0071c6638f406e8d2700e6073433d80fb01fa371c22e82e681bb349c017868b1c4e037483286f30d11037606380dd005e11c423980d709ae03ec6e3861f08c91a2e06e847508e60c2484983b91b62030c130836501b21ab46f240dd87aa0372039cd27005e38f44ea8e0700b21a2437b868f1c3601cc0588cb28d1341c406ec3651bc9001e71e89d51c0e016465786891a4e03fc1e980770d161a3c34690650dee1acc06b800701b932be0178d268d131a2471e4ca7893e0942344c1cd1a4e329c6f284c70d12076c6ab4ca787a603fc39c90711b621bdc54886991c4e031c06b4689807e417206ec02f01fe41c41e980dd0e4e37941338d57098e371c01f868898eb31d437b4c8b88e211cc5278c43086a3122639c47308ee01a428d8356984b15cc12949d586b6386c6f2832b13a9300600a809297cb010c191467b87820f841ec83e31a4e37947138e3d006e)) (q (ReplayFast.packedGroup 6 0x16242c38a80a44b0b2c8024b9997321a7a693c0bf013e349a8fec7550e9a16248fe5141862a16ac8a0521f858e3f8290cca73160e08645655217958e08645814e75833a063c73a5215858e46d27c8c2cd140135ae6b59021066240327a9cf531f213ebe1c38a689f233e440c78fae9ea706740cb8f529eab06840ca819b1ea9362e220843d086624cc4d68d8b1361482e4d99205842625fa88cc453223146ee57d821f15813f3e566821f1611255e581821f158d0a4632e848284e31b3c36c827103ee0a4249fcfcf127e255c112821112e9255e4af821912ad24fe7e7893f1282084c4a34fcf9f9e089c118821b157d3f3e90a822b042a29da7e0cfcf06763f028dbc52723753b8677081db1ef53db632e85891ed944ee6af8d63066a15aa816c0df07e53db62208dd905a646da7b5c3931ca93d8e816913a96972d2c56e4e999ec6074c7634e979d2e25a2737c1a1033639ba6afcd5f1cdf3a647b68f969acf359c7c98f0904c23daa2b5c56b1cdd48067a783371e6d47f630386270b893bd60e98ebe9cab13bc72a4e4b9c963bd419d8ee48e8f15743a385ca9edb09841348f6ca3c30e4c8f051fb8cae10f48815141a2820dda8fbc441059a3f828f8c393158e154c1c48b0ea3a335ac80b51bba3764744752d0891c5139ae75281a1033a39aa8f7c42b084a03cc86d4ea59f22066c75251e7933e08ac5e151e585864012882c665220a1bba787c66109053a666af8f0e9ac7358c74c44918922163a8f0c4ef0e6947762c585c4824f049c1bb51d1a376132425e81ab02f6154c26391c79ae2354a8ddd1bb202b0d24755896915f32be458246858d0a08a480a8b0504322b228e2c33b066a3df28ddc493092a449c2aa4f7f9cd63dfc19d8f90a0cb419409b51b5870e40128d5c039061946861c48be88e6b198439a8482a323032c09b5185858a3f82769cb0304422b1a767ce431d9e0cd4769517b8726259a8b7c03902b91d2e3a586aaa2ab2bec11b8960a2a708dc57d915315fd2e864c9838b1741454e18a8cfca2a30e5c1c489609f8f3f047e3832f1cf9452e571823712b509de3678276a137032c84d513f82760b343a7513d88be0452342c229202a29c2000c03100021a140ad4e8181ca45bc8c9456b82aa15ac72e825d1d0141b62f18504823b034c085410d80fa41b2085c10b023a0432351c4690d463822746c2691d1944b63b086069d1b0f546784e298ec63a345388e2912d11a7632b869ca21f0c9405482069c6743840278e32a2132e844c9838f17653e36116822f13593da6116822f136d3c1e08882e686930d24116822f042e25d277fc2611dfd3a667c68f0704c23da23b1ce990ec608b41178946a0eb16a432e867a845341d41168217045229da87cc3351d8143be07c82aaa0eb41d454b821314f1438602781869cbf397c0cb8e6ca1bb2fac1c38c0ca05b02948164e6f8ad639ba85cd0b905ed3e267358f891efd42e666f85c88d6316243588482999b162466650b78b5211fa858c22b181a2fac609814101320e3c32e83770e12120a832c12d20ca081a5a5c993042a2d2a84dc29904a5301e5fa8c07086e3052849cb97210b08ac4c94349869226d41098980a0eb08941088b649d333a643b18950a0e7194c2c485c49803002c600506d810a008a35fc6bf02e93e261978f88a0d32c1c1108acaa0b7416c53446fb8df6120a72ac65b1ca9419e3a8875b0d9e1bb413b811f05ed419614e80672275416e18a8a6c9dfb3bf40578eb0a093050c33d502d80c2081a813c31507e9405680a82210466297a80aca67043a2afa805c5a90b8940160a18fda9fc33e9c84286ee9fb719948aa86ee9e472c1c78fc23712d53c662f68f829e2f2b5c5908589163d3aae75582230442257a755cabf046e255a5e7c23712d919ee33d848280f316a42e440758b522f3a000c079000201d274ed04920e13a661158227152d3a5e1c78b109d1b3a344af8233127d3a3611a823714cd3a2e87084829cc7022405c4e558b5215742e487478eaa1d1a729c0a1040d1cd639a87490ab92be610f8ac895e32bc416382af15f12bc657882bb161138f64f8822113f138d62c6858b167d38ce2a98d70800b001403b4e2984622c12713c067038d06e68e981b8837743240dd46d588da1b52710c63d221d32ce2188cb299b300dc66c447f8ca611fa70dc4332355386601a91e49c1f0e3c8c84e09827a46ea34ec2bb0d3934c609e8d3099e312ec67846a985e21aa226bc02f09ad381e019830c9bf30bbc8fe4df5886a46d26f6c45f227937961c490ee9bc310e485c41c38072070a6efc2c1238d290e1178a429bb304f48a84adf889e2b7a6e6c451227d1cb60a4872c8ddf19943774dc783d246826bbc0a31e2d134e2698d769b7b36f46e388a505661f9a6e3c2b5059a1f226dec88d118a0b043e54db383b2073c7db4db19b62084c10c87ea9b631fd410888149b570b846d3c2e701da0aaa6cdc4bb07a233c26cbc4d909b6193a6c5c44d1b1536462d482748d730b5c0db86b89b1f120438483769b170eac6be4d8986ce03026bec0ef085126f64de8395071630aa4dec9d7070e26f26bcc6430c7a15fc8734d758942126427e4d739ae60cf41988e989ae740b41998eaa876b005c1da4c2f9ae635d41c58397185d35d66b989bf0712277228ac51506ad35ce1ca8393070e) (ReplayFast.packedGroup 6 0x2b2459a868515f225a41408aeb1022100459348118a7211fc8938b1088ff026c1c39140823b043403e847f10222cec7879219018201b42028b29229a10bc58385471626150c58f863d132a0a0457685ab0a9a1c6c8459143223a28148d1811c902346ec4088d6b018201f48db8635216a0a042af8d26a48f359c2b583331ac546ee4088d6b08fe14e403e854722da48742c58405050246ec918cafb12be0e2c7e751bb8cbe49242d485c50eb21c7c91891bb043e1534562523192c215344b251d182760b1417b4fcf957e2bec57f923115c535ae23f88110a8a151c03e91b7127e140c2028c35864229ea57bcd6b23a129ee06083671aa5204623f810d00fa18d43428b05163a2b74408858b0cbe04ec16282f70dd21d542e285a905022baa23fd24708fe2cdc58f807d0a863c3c53d8a0522be2c1c4ca921f1f9e30d46079005055e2bda53dc995160e10fc8c24a6395760864531447fa48e492c2a285470a8601f48db863d0a72190c23f8ac7161e495c56d89571606485c177846f0b16197c1408ae90b5217143ac87510eb61c7c367873f0dda14ac2d48adb1606197c2ce91a316720bdc2f4811f0a9a2cb46c88b2504760ec42bf447fa48e492c03e8a7b15a62ae40a1821914c20a0456785a90a5611fc5704a7b94f6491c925925f243e14ac7e752499576087c4ad4fcf8a8e150c03e863d162a49247e7525f8b1619742a38afb05022b8c2d485c50eb21cdc295925ea4c705041c78482a4bf1974584843d1c4f0e1c23d4a7ba48e0a2403e924b14f6487c295821094f701f42a285470a8646dc31e8815102e299c2578b7b0a56084421e9237055a389c5784a5f93d2299c52f843f058a29ea925c07d163645b42a185470c7a2b5c585852b15fa49268d191b4a48f043403e8b35163a2be44b492472292280a90fc43d243d491e582843f230a2b72917c13b059a1d3c66f8a828aab127c2528554a3e315142a1807d236e492c8f8821f100d47c62a2854300fa46dc92590e7043e2022834d06914d545b657e8ac3043e258a7e7cfcf12d935c66b883fa93ef27dc4f982b315a127de16282af13ed389e12382a51c4e0a9a834d24915f93c3e9238b069da747dc4b64e3d888648ba68cc65323e1043603e85570d0a0a1c31a8ed3021a46dc2ab86351da601f474b906b20d213bc88e8d1920d22bd42c58e3d1e1e0b9c2ce82d320053b4e03e85570d0a0a1c03e85570d0a3b4c834853905023dac8b6525d850e1a12921d1b722c147c609e8626a393038c15c90a6a2db2aec1108ae2a2c3143429b515588be046a313c2d3088216243139102a2a711b46f085e922971c943b745c989de1722791d1c9026d3c3e584822115993a966ef82c101c645b274bc4d909f93466561822115f92bd6569822115712b9e2a78d1880fb422403e48238286208a408d06b140501f62a9854900fa46dc412882721923a944088281160a2bac2008b27050e2cec573840b16692b9e4b4813f1d2e208e3328483019a1cca408c54900fa25a441188109507194c2c385c4904701f475285530a922c4404c8539050210145758b2707164502408c07d1d4a0a1c2a98549166a3a5c4b48b1d1676050432e84830e661d541408aeb0b5217142c58adc80fb3a94143807c8b970b4c4fc410d88aa121203ed08900fa3a942a98f230502452c2d4865b09de455403c87590e3e1c2c086854d080a25922a6c0df204d04362029152819b1d542e58581235101f675291b7019a2c0c541828700f901460bd805080fb15242a884fd166e028433188231042192c32480b9050249745748e6302d605ec93085a9140201f404290670566008c8b08af4819b3a9414392430c46028433081f523e23a942a4854d0aa2154c8db864b0c7a192432184fd24be050c78787330e3a1d540669261162620ac92c80b922664974594817b076a0432066c4fd0c46028440884ab05022bb405c84ef00fa021409b925d02f6008c1da80cd01962b9c2bf8581239d20462578281102149862778078a4bf490c0508539160e02e404489f9027a4782921cea5050e07d48f8924302863c3c39987550cc23a9479184ef00f20a048a552438aa64554330895f237e1cbc3828cfd2486257c29c814123c23c8a92ed0b50355496e157895ca4b320a441584aea4af208441184ae9d4b152475252558e163792737ce6f0ad5494e22384248b9716ac06f863d0c861c7436985ca9f173e2c1978f84a4a31c643a885c8a49f0e2c926c0992281188e0a8814f1ca5172e1f99179073a08ec2bf45c78b96188c2e3524b8f0a1e0c257524984322b0a90bd21714dd491e4b5821f1595255e4ab8966a48b482c10a8b62a4870c542038afea4830e1c5ae523f81de04525bdc47916f60e1c10c8afaa3470ab41638af1058a281c8af91a2a47b019405c515b8e6e1c2c23d90df22b610c44998343223226c291bc5890cba48da91dc13d126547763aa91dc87af163406983d6a47316a403c823d0cf61d4408f86cf1b212aa62c58589155148de313847aa46b0e1c4b046278e661cc43aa874d0b8a189c866523380ca071a53dc2191fc229ba108d23314f6084c1088a9a94f72da41128a7aa4672b3453a821916112dee5608387158d2dbe5b7838716f548c604d914181be4502917c609225344a40834ee19ef63b840e78ce11f7948ae2c68994a453)))) (q (q (ReplayFast.packedGroup 6 0x2d8a5b0cb61046e2dda4bfc97f13b92dbe4d7822113a52db6606821f16f126de4db8b6d1826087c5be4b6da0963e524dbc9b713c52d9e4da899323a224ea5b1c22316c52d760a1923a93870e1c4e14b5b9aae26ca5aac2c514c525fe4bf8221136526de82589b696a3190c1fd4b4f847a3a925a4c65318212ca62208b9895d7192c3249190837b06f403546fb8df60cfa562c65f05ed1d1e277865b0e8d2996051837e94c7197c85c4a338b4e16a45e64a3189c20c82509cc1514720b045e94a0b9e9e0cd472e498390be230c2c488c692ef0abc16282c714611d0625e8e968e43027438cc08b01811c1e0fb8f148b47168c11082c5058e285a2d1c2c5058e29722a6c64b0c7a192431a854c819b15cc85d405f862a0ddc38387050e3a1cbc5c1902680bb017c02e8136813b027406687190b45080e32586490402080c832471980fa15243b145a3813a033449f4545929e0e1c4a4429981960a6412643f5809a0c92093c5a7062a049c1fa447f86d24532066c0cd2112027434240cda36e02742a285030a8e151405f8a7b013e0c9204ec09d00fa1c6411685a30456278c1a48281133e11fc8db88231022432432f8635132610144e980cd0dd24744835893a8e3311fc03e809d0b460a0438c822f1ed2266411785a90cb60d242a989ab080a13bc57589ae8e3311fc03e809d0b460a048f389b50692154c5f580990a7210141c5914117fd11fe03e809d0b460d242a9847f045608b44c989c11426298a23fc09d00fa168c1a482810aa614e4617847f045e3da472a899888ff027403e85a306920a042a98539182630348f39093136a2fac32e85a9216246fc18a873323ba11fa2d1d089236e027474b82810c9618f4324863516ce02fc0d5809f0a9b139c0c5447f97ea10045ff409d80fa46dc2a4809d0b46260c140847e8a8714ac170447f880a15242a185450a8e14e423f82e90456084c32f89711e3225dc3c3897b0b5212bc23780df0a9a033439087190e821b5c3a88275235208ec2c08d790a5626142f48a8312fa0eb44bc447f8a92151c29c847f12ea2d4c5ae924f16c111fe31a853905de08544cc89af0b52447424289b90816450c2238653135a24cc8a989b0813b152403e809d0b46260c140807d08fe15246b58547141608ac4b7897714270e1c8f24a0b8cba15242a3853912ea2d145a98a0b237e16a4200873323ba2d7a23fc54900fa0854109920b130e26642d4865d0a8e26ac31e8539070e11fc4d78401135a162c8ad87590b89168e1408635236e1524325863d0c92190c5b3906f1a4d02762a4807d013a260c140807d142615246b58a650a8e14e42008a0b0456168c1c3897694270a042a4854700fa0854109920b137226ac4c3899905a218f429c838708fe48dc6c589ae941725d45ae8b53146636ca2d1d1e5244a2d3a04ec635236e1524140809d0a86457c2a3807d0c7a168c5b380bf01820b84693812d00da02240428b7b09da2dbc51982cb1426282c5b64a138a92284c424884b16b62d545a4813b165247545ba4a0b8ca61bbc37486eb0eaa1a8403c8a0b16a211045b84a33a4822d8a04ec07d042615242a1915f0a8e46dc31e809d132a305c5f682d10b460b84698409d8a92150c8af863d013a168e05f80c1025a022417382a8813b18d417091b70a920a0403e82130a86457c2a3853916ce02fc0608d2716f604b404f809d011202142768a330b46304445d8bc1172a22e45e88653165217ac8c38bfc8b4746dc03e854904262b1417085430a8e197409e85a318062eec2ce8c351dc242dc2c58b9a977704f42a185450a8e14e42008bc51775300e1c388aa978b1974458870911512eee2578023075e034411d8c028b47084c5e285a31775300e09e865d00f21d643a887370d9e440c8bc8441180536ce9268b6094cb299411581431b6529964ba8b6916a629945af4f19907a08ac3c44db3930a25c485b89789ad725fc11592449a632d9c5bd8f7519c2076c76e4c3597c60e1c5f94a3394660e1c51b4b7b9b663dd40e88f5e96cf42d40604b298a8e192c324864321ce0ed47914af9825a0aaa576c15102a622d4877888c959711242124ac5859e0b545cd45a388820b5414a85a30d3d260e562898304562d9a562c215042626da536c4691e3234c2352c43501ca1a92532c141216d298e606822b13b9297e31e863506d218824abccdf0ddd208e41187ad045622f2411c22d045e1e52408c811117e08ac3d74811845a08bc3cb410d829e054c13f407d821a0a1c086807d10221034834481180fa04342079217021a01f440882850a8e14e457c8823080e29b45628a630432050c33285ab1582120c8b4854c904701f4408893f0a86151c57c8a67028611e45338a6114be487c7ed8211055e457c6078a649023043403e925c8e130e1c18a87090905047626c8500821b043403e8539023a20445658b3b0a8e2c4c2008b2924320a04576840b08fe2cda408c11d0816047440884011046157c4ab4aeba4a21532562cafb070e3f3a4abc5450a8e30d2411c8110a8e04742008aeb00fa255c58f828110451c263849134904701f456285470a72208c9184b1f872a48d2411d1f110464922562caff12ca087c5624aeb90222bac200811c95f32dec7d74aeb80fa46dc2a38545127e0c842818a7a94db2bfc53682191589204608e810d00fa) (q (ReplayFast.packedGroup 6 0x2c7459d858b17a60bda1ddc2f5234e04dc1dd8f62809b0134408c0951d5a103c04880890102023c8a18471013a0fbc4af8b051d56026457b8afa87df208c408834905ea083409b83bb82f64392026d14308b20224048840f0816304c202808108e20eec2768a431e32162c4d78bff160a473c1a487590e3e2bdc0268beb062a40c479d83c707dd2bde2388af6935f1014048808908e226bc57f8eab239e1d643858de515ee2bea4d7c405012202248a18471069208bc4d791cf0eb21c2c6f289ab15ef02b48d390ce9487450c7b543bba2860224048840b1ed6450c22c80890122103c2058c13080a02042388f190b16290c1dd8f49216a125c86d83b7002e34441918af694873c642c58d8b09de2c144da8a431e323d547b5cafd1f1a2fd27aac58b1fd63eac08781371b1613bc5ff8b05069202b45f5804d062a3cec1e3902e9b17362c8104f49a286359c78c4c13960e3da46094f358b4e409a78ccf191e473c8c5cb822f130d3c8e11690849e332b4c4ac823715b93bb624f83f49dc3124c24e85369d5b450c04880891c512e165ce8b8517462ea44c5853b249d0136518911306420c8c24e804d234e07241074ea5864e013438a4d6595e22b446b28ae09d1f04e416a806f1d010a4e287853684eb1ba437286d30db20a4c13a4e8b89ea13e42f74e7d81ba001a73ac4fb1cbf19b42b14683815e076c34180529cbb2ea45c782371315396e26e85009b67069c83644d989b2488a544c3051b6527ae4f58a9b05822a2252ec2b514b91dc62188770969319745a44e578a8244d21dac5b3076939562f991189c9f13a48704e4985b64672719c4e31c6536ce27084ae9b1f2fcc51a843517e1362e82283cb1e9d1cb68018fa503263dea0c2c4e303091b1628586c50e592f5e52082b317ad35e6724832d1c9d2c2e58e8b1b071a2c2a6b5cf551cea397a341c68302b1358625b8f96843b0874119883a9aaf138c0c34b6796ce395c72d83c91cb92d9e5b383d507963ab25b3ce95079a3a3a5b1cb4d017e35441fa4b5d87f610424b9c9731cf239fc19b8e7c92e73f0419e897296b32d647448e83066e3a1a5accb59067a0cec7f24b599fd20ce47fd4a6380ae075c6b04a398cbe28cc2e2497f9e920f2479a497da1ba0e4c8d0497b865e3bb24b9c3391f8524c67da8e7706723eda3b9c34d06fd0fbe2d383ee8e4306dc07682d705511b8603681f28c4f44a430545978502027429785970c4e2d74390809d136e25c429a8b45133e162432985a90a7210145b0846d23522fb43a886e123b22dfc5ac46e1933e194c2c491a90ea61d345f685a314721834221840b0dc1165e140809d0a5e189c5ae8721013a18f44db8b7112e216a45b6840516c2037c2cb840b12f2162c2e287590ea21d6c38f86cf0dda0fcc8bc839f047608f44988b7f05b20a9c5b380f912e5165e3908627013a2db44db89710b522dc45ae8539130a16242cb840b126225e45bf9073125a1d4c53184430ee5165e5b685eb0576165a313c09d0a5e1c8404e85390c4e25ec29a8b45133e26dc4bf81410cba46fc8f087330e6225f48fe497b8c4e1c8404e897b1aad189e1408721136e25fc5ae809d16c62d145bf862696c71c845b189709aaf14d44c24b638e4225fc4db8b5d013a14e47b589b513022dfc29a8b628d63197435842718dca1b6414982709a631974745899a8b47267c2d182d31471165e4db8b7116da25c411e86d7025204942cb8d908dc3484c5fa46d785d616a411e862f0dae1b84693cd910527048c1494b7f81da0b5c089499f96fe08dc4cf497b8e4225fc4db8d2716da24c42f582bb0cba11a431e8539050225c42d4918723b225ec3b08d8b2199349e4988b6d0cba11a429c814323b61b948ec85a9050225c2496c92d1275337e2c3843d231524c649889a899870fec4594c0d99be171a5e1ccdf20e52d5e0a8814d03e5298e49e89a193720b4c4c3497d858e2d5a4b9c9b1044225f2496c92d126524c64b989a08da324c449982c11341165e2cb86d092e3298c4b84b5d97862d7215cc2b9057628ea5a4c65f169124c615a82cd12612d763908b5d0c6a459c4bf4bed8b12194c09f91db17a7337c8d44bcd84c63d1a5b9d21316e62fd25bfc99f043e2dfa5b9c21f16e525e64d689c9044225e25e2c14309052d765ae8bc38a5e02725aecbc3013a2d745a280910c4f0e5429a8141179a189a5aec721013a2d7404883930a6a2f125aec09d01222d724c2c98513712d765e1872116ba0a044b8865d09061cec5e986ed16cd2f4e399875524c12d5e15d8bd294c7298c11b8b568c4f197451c8627133d2f362d18fda978b26d45b1898097870274390852f136d2eee32586490d2341340c540b78d2202da5ccc65d0b4e19ea496c22112592da680b9029065e3a9a5a9d11d0b39298e5a98bc2947328e41118a0e933f30541118b68933316a45314971933225c44cf4b5384462d4a5c1c6571b1d2df62c4858b13992dde0a08b7696f3197c8244b778cba0e5433d493d927a0b1c166892e927b24f4162899696e3197c32d89b496df1eb4110879496af087c5ab4971844225c25b6cb6d12dd2d16661823704462d125b6c9930442261a5b1c985044247dc49d4985930a08844f24b5582762d523a0c55f0e812d865b0897b96de25ea4bfcb6312fd2d865b08223043e2ffa5b1cb6d046e) (ReplayFast.packedGroup 6 0x19dc202835f0cee11141cd846b08d232ac2008c9f187912de6fb832b1bc50e86222839b07421b2c1ad83630de6378c67384b71c0d32ae237846b08d230ac65586fd073632c4234846b18be14ac6308cb78b122eba658cc5d1d2e13f41cb84dd13ae028c1c14cab86be101c33b4c7d98fa346c19983f71a19327e71883d31a4919de236846b08d2313c1cd867718a6327c2058c38993f11ac234846d189e161c88e8c548cef11ac234846d0cee313a64ac64306f20fea63bc33919611cae6cb84ae8e53136c2d984ae8e2307343614445888a0e8e19b83a28e030cc46e7444586ce0d941ad844507361c041e9833d18f91c0619e8caa888b111419e8c76888b11141a3833d193d1116380872b067a32ac2358469088a03fc63e470d807a0c42288c511095d0d2e237846b00b6142c1a546fd898e1bf21a3c46f08d60d1a1d0c46b08da159c1d046fd897a1bf419c833719611bf625e8de307470cf464a434780b20d1a1cdc39b1bd20ce465b439b9a5632dc19e83331c7637ec26e86fd001600f41938ced07ee02c4715839b07460f1c1b28e368737130423784690e221c341cd85571a890e8e235846d018e0e8a37ec46f08d611a42638367062233b41b2835b078238dc70580ff00b211141a386fd0e513a660f1919e836312ec0d846c3807e1b0a73cc39907222e7a362c1490d8939d60a191049b6716442ca8ae69b17152473a4beb809e2faa60ac4f709e612ba603ce9903b6073c76a4ba1974209a412f8f1c97ff3efc7e183351cf12f4e5e991c51f152fae274832497a739b4733832d1cd1146614f851897433c141308f6696db15248318b6d04112e1e24e84950a052e168ab824e97032e0447a89270b1621d25c0c57911e2162443140a5802a02940c490628af3161c91545758af215d43274b738b66193c2bc83fa96db02940e44b6183be2d121fad0d909ba0fd40279062968b06a48304b3b89be0622564c56f0ada193a55bc1a721d1042609c82d500de0422554c5f5055529e62f484370c0929de32b843d0b1a17ac8c4847a8b5f12f427e45ad8b5e16b42574a438ce2158a51cc66102820e642414a339d66098475d49e39dfe3d5a4e9c61f0229263e08a806d01b525e601e91f88407080c53c8951043e2a5a026c405009914565b98978809b447402644e589ca193a18fcd9709f901364e98471234e0c7c02684591465116e2888356863f116402681150816116c22c918f063e01344e980bd01aa103c8a180ef01d603a41dc92210a2a093484d828104f212942828d6b06ae278c4c78ba109de2a5c4a88a431569145602680d508b2116c075840b01de103c2ce831f13a602f48a1852306ae1f6400583230a2a28c66b389468a2b16749238af688b711640268a38863f01344e980bd01aa1164207914308e2121422d86350706444c518831f234e28cc28a8a3983da046a28ac53309fa06ac28a4a3385c2046a518c9d308b2121431a871506a241541c183270946013408a80e9004603b408d845b05c20d6c0f680408fb31f641b549d3825a11640268114928f2d145b645159ad62d844db8203150a2a5c4a88bed1569080e101823704422502101ca770446251a0aed113041a154c51840d582ba154c22c804d022a03ac0778515080a28c4205840f2286080c04e811b025a081c65780e901de03b415682dd025a081c6d9816b0772445c4e98179159203524e9c28904f22ada101c15d08b2013408d81e70405057622c804d022a03ac076812d0236082c65d82dd08b20134554811481ab167489d8995170a274c329858702ba13bc5c380d51466419c51c4ab78b3a44ec4ca8e5d131e278c0ae8587132e08d45dc498f932a13c45c0415d82ba3bf44c74aa9823604b4076820b03ce0b82553c85f046e21c24f1c59d13c62a9c5548b3a954f2654553858d156d2e8654c8953156708dc5594b8189de2a1259dca872452278a588c14f041d2bde5d0839707122622564c2810499290e5f68aaa93c741147a7815d208e0f1c55049d39772265c11b8b9a82bb40e48238415208903568558c15180e161c8214081806a03540ae404d81020d9c02649c1897e13f424f91f4935f1c7c38581268103102c207808092c313145c085369023129c24c85368ca315c41db43ef893e13f2040c45b0b39013620580910112450c4118459009a121431a8ead01220224040808f228611c43288397071620445828beb069202b41f748118122450c115821f15922bdc5884651a28602240488459009a1214328845b080a103c40889af12d2278c4e989e50b4e0b2c4b08a82935f0224048822d1d562bdc8a84811a28602240488459090a194422d840f182620444da89b909de161c4d7482390463dac11b822b1639208e4e089ac809b0134328906a8777278c1158b3a809b013422c82ad022e03b40968ead0816103c04880890102023c8a18471013a0fbc1dd8c1310222b4c57e8b0509de162c4d743bb904608dc10f8827104a0eec5644823a4b62562026c40b080a103c0488089228601344118961148627064e4822d12c52586202840f012202248a187590eb61c7c37682f7023e25844b489e313a60d2479a8af713812586202840f01220224116896512d63aac79a8af712c1290e521822d12ca25ac2e4c5a70b91290e4f189d31326162c8d44823846e08ac09f8add164e))) (q (q (ReplayFast.packedGroup 6 0xd4c234837907360f8c47486fd15ce0d34395439b86120c1c18285fa86f30d54092801106a611ac23483e318790d56092835508d600442348c3d08020d3a1aac34f069a2e7c1fb8bda869f0d3c008812508d211b461d846b08d211b4627834d08d611a42368c4f06a60f745cf434f824a11b42348011187611ac2248c4e824b121422a8405002211ac2368d11187100460088485024a115c008412586a60f0409285bf0b390d2e2b785711af9004609285bf07820d4c008859c863704cc1c1401188d611a42368011189e0d4c227846b08d211b462785f307820d348f78571173d049600883c106a61604315846b08ce0494090862508da11a418d8c4f11fa23ec62c834b14a62eb4069834f055a38f462d85f31b6616442ca861d23de0d5463590790c9d0d3e18d846d002211a41a58a53175a034c68182c517f90d2e1e08011063611a4236835308d6313c1a586fd0b4215bc234846d063600442358dcd189d0d2e07784530c36045a18dcd11002211ac236839a80230f041a9846b08ce004409980a306960de418d8403090a27641cb8c630a8e2b24908431b86a611ac2338469121624244eb8c5f0b620e5c62e85471592193c2ec84c50a1e12bc18d834f06b60df21bcc34b002210141e08353098a04cc233835308d611a405189d7072e31742a38ac90b7e14ac2cc4359874631dc6f1434b802204b456f8407078216741a9401180220e84008877307ee0d4c2038379173e113c85740c9893612b42cc40118192004438a837f080a152c1a9846b08d224242628a8880230c1c064835907820d4c008834b077a0fdc010838315ce12fc1a7434b880a0d2a1acc54f06360e0a1a7c4b7066e1c021a5c353019211a42358909192a0e0c18d8444819303241a9834b0ae2119c64a8c6b15910d2e1a9857108ce32545648c6f07960f1c636835918e103261c087150a8e0d4c24b84d908d611a41a38c5d08060d4c24b84d906960d4c2b885730aca03221a5c353092e13641a3846b18c613c42cb8aae868f0d4c2b885730aca156c064c46b08da38146d78e2501920ea438986ff06960d1c6ca8dc719cd004618384cb062200441a74445860e131428840f381e6008a1d0c34d0e290dee096837b08590e6e2078c52869f0d3c257435388d611a41d0835308da313c222839b175e162c2038c5e86a7177c1d083530dfa11b4234886b13be0c245ef8c1918b6247433b4c198bbe0d4c60c844f17b530661a985df074221ac4ef8bdf0a8e153c325846d08d20fdc62b839716c627425efc46d08d21c541be812d07ee2b7c62d49df90d6177c1d083530dfa11a44ef85fb060a2f7c38a872b025a24742f9842c97bf0d4c31e842d0bbe0e8443589df0bf60c745cf846917be0e5c22789e1123a307a5efc3530bbe151c1d0886b173e11a42278c6693bf2e7c2368469089e316a435c44507420e6c23684690b1a2eb41a98bdf07361bf41d084450bbe163423485fb060a277c435872a93bf0e8422285df0736161c1a98bdf0bf618f460c842d063a1634234839713be21ac60fc0f301ee0c140118085212930662a38469080e31924efc469080e277a5efc39b0dfa0d4c1d084450bbe1634234830917be0fdc1d8837d14ca151c57387a9072e245a5efc46d08d22eb25edc37d06fe18f48ac4b9f884a109c31e917496a303e489845df874211141cd846908de11b46118407173e30c2222c3a106a611bc23684690bbe2d442228c23183a30cc1d5844b083d11161d0846d08d211145a885df07420d4c37e8469080223a44758c490e5617cc57383b116eb113c2124b51874211ac2368469189e2b2e2008c3c8bbf0e841cd846b08d2177c5658c3d07fe32dc62f4acb8742177c1cd846f08d22b2c60e83ff195630c2565c6fd06a60e842ef846915961c541be812d060a0fdc3958427089223a2565c3530bbe18f45a883ab15952d4631e86430dfa0d4c1d085df0c56189423488e911d62b9c1d88425048610b42bf842f149203e411d8bdb1bbe0b0436c87610c1519de1d88ae68bbf0e842368469088b30ec236846907420d4c2378c2307022dd42358c4f088a1bf42ef871506fa028c05380ab13a20c9c1cb849d09ba315c224910d17be072c6ca852f035e2c922efc46d08d223ec2378c2308d6313c47e863d15ce0eb456543a1881e10141cd83a1088e11ac2368c5308aa115c61c858718a90e8620286771a1610141cd846f08da177c237846d0742309a395c37d0e2a0fdc18d812d0bee10b22fdcb5106f917de2fb85fb095d1b2e2a3871486a711bc23683530d960d343958c2708d2308c1cd911d1852161c2ef472b88da11a4237840f1845177e2058c188743161c88e8c2886a71b2c1a6839b08de32c41a983fd0806447460f8579186d0d4e1d08cb10d960d341a9835f0dfa0e6c237846708d2235461883ff0bbe307463e8c710e56388c1e68d208e570c1c3954c7d88de11a4365834d196230c41ff8c1d07360f141e98c7c8e57108c1d8872a874332c4365834d06be11141cd83a119da11bc2018c9f183d32c6365834d06be11141cd8cb10742101467643a1888a0f041d583a11c4933b62378469193e3072658c6fd060e1b2c1a9846908de0d3420288d50e5216fc1cd8cb1186633b460e8b9f8b162e7a676c3ab07f6137429584fc996311a41a6846f195716245cf46cb86be) (ReplayFast.packedGroup 6 0x26fc048822b1031261e1828307012e02644c349c9a286024440849bf81121e7a4dcc0ad20bd26d6181830706d5264e44081d511c9261e465905f1081260682b917c92ef27e4118892a92870b34283491d8a0e25dc64148fb856a337a474c38117d521ae43582650ad921ae4358f1104b63c02435c25904ce3dba3ffc35f0e291dce3b9856284ef16a413b41bd81ea06f23b9c4dd21d91d76220813d224505565d081548e9f1ffc3f682210fe91d2e286850f0c9d1c9639286848e571fd43c0821f0fd91c96714809d0c551b1e2a486768a6714cc5cb86c7132514ce2998987046a29fa299c233046e250a291c5330a4612ba38dc46507351c5e11989ac8e2743242578513041515fe318857e8e031434289910a8dff284c37f8a2f059a2f8237fc2b314b91bf624a920e8b2b16442ca84ae8d97116417346c784622a121ddcc1307763da478f46bf93922a941188bf48d7b08d411b8a8e8d5f0b4c5ea46ab841a418c921462d8a2618b234fc1e7233d1a6e3ae869b043608644da469b930208c45b246778cd2158a326c1e119c101c60ee80708c5b32ec0e28065041918ae050820c8c4b028c36546158a2607a467c429182820a422ddc5bb04fd05560aa8f86875713bc1d5460d89ee16b22efc49f092e13f22eac18921aa012c10545c183ee03122b7c25f04ca09a478d456d8ada09741318fd68adb3cac12b8f2482f305e4106455185a61624306438388763a0218ec547063a0e0a2a7c54f12aa08dc54d454f846608d44dc454b83da1b0a288c1010a0f47b44bb82b9145913fe178812f03da0b7c4e982e08997327406d44b7806e31d2246ce7d1591122e23a915c89130284731448780da3822233c0a108fe02f2229c0a118f5113e220844585821a7a201c4bb1c0d0eae330839324710ea638b8730874735bc06043a199e61c9c6ad4185830a43542b1434785760d1a1cdc45b06d505560aa8ba11fb2097479b437b89663582146c4dd0b5d090624e849509fd08e624e849509f905be0a88b1082b3458c08940c5848205d203bc2f305ea2ae411e8aba80e300bc07e8076804f0bc417a802700e233d46c2864d03a201fe55f8abd055e2ae2038c027055a04bc17a807103c607bc6c2864d19a201fc6cf8d411bce341c089826701fa282203fccd1055a0bc409782f5051a341c08980fd141901c601382f105ea34f411c864d0a2607a40e58cd100e2099412b920680e334f4018801d0006063c0e681590d561acc346839b1b3e0bd4178864d23fe374c02c82ff039a0ab4001814705e6341c03f80fd018a01c433a821f02de28a211ccd3d004e0bc417a837b1b0a47fc28981e91ba6072c66880590062000c0c781cd055a0bc417a8d0700fe098c07e8159141e283415a8239142e08dc2968a1487370bc4179824c84731abc36386b30d1a08e4159807086f734f415682f105ea06b40f9806d04aa367c14682571685009e0018db706f636143268c93008a06541cd81cd03e207b46688027036634f21cdcdb706f636141d081cf073634f21d0c003192606540228db706f619346c2839b1a7a00ac0d980da87370bc409782e105be35bc4e9437b83ce33d213bc65d09e205b403c867b0ea2047c13b43599c2e0d64003834f1be60ccc6564379817a30ba1acce17067a32b21aac14900ae19d21a9c5d908210d3e23a847700dd0d2e32c874f0dd247f437341b380ae0d2c24484870d7e06ca1a5c15b06961aac24686bd03650d2e3a5815a868f08f42f586530b1244b436786d91a4d04a6220813d2315049621b875e824310e4283869b0ebd03de392871a81e70bd42a8864e802300440798353081e2d4a079c40b002101be26e8320807b03dc079401188da11a42378011184610041a3846908de00440928a410dfa11ac61583530b0218b409081290c4a307401e84ed0bb2137461885030b820a043a88bc717d21b3c4cc8d91245e0ab45eb823b186603e4786403d86b21bf41a58311007a030400886fd06960c4401e846f08d230740928a41137e30bc1b2852b0a5e30cc587844300de338a1a5c3e506a50d1e234801108de1bf42368c2306a60d1c20084070b3d0d1e234846f08da308c2b8856d07f50496008846f08d611a46158451024a11a4237801108d648fc615412586a60044237846b08d230ac1a580ef0dfa11b461183631caa109c1d585a080230d4c2628011068e04941a991770c2a11242d04347868e0dec1a7801108d60484234837906aa31721bcc66918c20de4602437b86a6160431686250b890de63ad86ed23b62eba1aac3470b7e00441a985570c2619ca1a7c01108d611b4338840517f631441cb89cf014608b463d8b22868f00441a78405068d0d3e235846d08d2313c3378c52868f00441a9846b08d2175c62f412580220d1c335866f06a616042b98125069e0ff42ce434f8c5a11ac090862508da31545fd8c53091611ac23682ad059a0ad4528904f17b90d1e234812508d600441a9846d189e125c2ea834718ba0d3c1cb83e513ae0c4401e9094868f17543348346869f125c24f84fd06b10d1e200859c824b0d4c2b880110c6a18c41a6837d06f61c52008c35308d20044092834f06aa0de424b856f0ae20e6c1c085fb07420dec38a83e30a8e311426c8346874311ac2348aca87370d3c092801108d611a41a68aca86f30d541a781250022)) (q (ReplayFast.packedGroup 6 0xa521ffc6050b1a217a14ac0d50aae213a04bc01b009a1f3200dc9d901aa20f41778303060e0ffc461842d0ca61a944e488bb111e0b04506873f0ede1d8436d8295102e006c09c879701160dac217860a8037223c1ff88c30ca6276435280d5107a0bbc21689c9117628343b786db1bbe08ec31780e3012e0c1c184867d080a22cc06f887b0aba22dc22384250c7609fc140801a941b11ac23788b71a2222aa447c309060e223c5a888b70abb0ffc4618653085a035441e82ef0d4a272445d84051166454c2ae49d9860e0c242f58a0c93931a941ff88c30ca610b406a883d05de0c1c1848469027a1104881872f0e6e1d0c8ec8a0c8d4b035441e8305060e14e42a0837d11550ffe04b840f1176195c4e489d9116e0ffc45980d5107a0bbc35280df050a21ea04bc0d5107a0c14183809701361e5c53288aa93b3272420788bb060a0c1c1848b51089210948c0863d025a0e14455888f0582110407d8603060a0c1c42f82e30d3a3fbc1b78ff49393103c45d813d0cae0c1c18488af13922d4444780e3058217ac3b4885e939322bc20788bb116e285c4dac441027a195c6f091652205260e18283071425035606a885e8cc3022c0f940d593a622ac06a88bb070e26d433087cd06120c1c4e48b51116e039446385e901aa22ec32b82d3027a1da445791cd081a260a06ac0d50142119c63d86611021272606a86610932007c25389c90392441c29b49c988a6035239ac42f225505566b18155065a357a330ca2901aa02843308369017119864da87cd223a22ec4e988ab086a04f42378303060a0c241c3847d0e5e272429588bf0a76198439a89d920323774804841b062a1cfc4598a098b4a0fea4ecc435060a0cec1968e9a939310d41839034936b122406a456f8ade15b23ebc64304111f1e44281d511f91e461c38dd88e931e440ea87a28e43197423d44818efe277c3d3444f889e246c3308920889f196c32e8918883f1f1c0ea87d687d70c1c184841e821341fc6ec40e781ce110c22088ea81cf1f4c21e87de81ab274c18383090f2e22ac084863d0a9222fc1178817089e109445b80d50f9a039c45d8535118e19542f4843b145e272430540e786120c1c21288b7117e08bc40b89b500da1d2445f8661086a04e44e988ab072203942408731211628bc70440d586120c1c084863d089e109445b8549117e1e5c117881713a622ac1c885390c8602643908535111e231c17585ed01ce195406a88bb02820faa06ac44f0212152445f8797045e205c29a88c701aa157620588ae87d711bc1828309238210cc5c1872f0e461cfc20e83eb1985113e0848549117e1e5c11788170c7a190c1828309085e157445d909f0e5e1c8c22787cd08a2117c39088b7115e223c3af8cc2889f04242a488bf0f2e08bc40b844f0e9314d4463444f8f2e10bc0848549117e157445d909f0e621d343308a2f089e464c45b455d917e274c455839108b2115c22a87490f9910b618283090b52169c43d81d5116504262ae879713a622ac4ec88bb071e28b40a0852f0a56205c463865714121cc43a681090f9a277c45b8433085904262208108941337648e08a08945b274c45587970aba276445d838f028210bc297852b102e231c32b84810e621d3408487cd08a222dc216d19305a2217a084c1410cae1204398908b060e0c2416a81091d1e1d7407088b70bca10b250bc407116527663cb89d908ae231c22388b722861f34217852f102e3a3c329840f118527668a1801f0606004c183836b0a5e024a2aec7970aba28b206ac0d5117e19544e988ab0f2e0c1c1848a2f08862724305919313b127263cb80990ed61c2c6f2840511651da6069858d1c791d2645788c70956126442f85a122e5157650b88bf045e205c29a88c70caa15740368369139207a40f887cd041604b48c08485116e453c21d912b111d157645f822f102e14d4463865513a622ac29d839106060c1c1b5842f088e116445b87cd145e464c3b48749081e157427788c2945b22fc3cb89d311560e4445d81410cc228b43e68a51118e3764398874d145e113c70d88b694a322fc1178535102d113e183830916a2113c44749d98bca2762517c2d3154d28b64e988ab117e08bc40b80910cc205041c88303060e0dac29a842f08a2117c4638481116e22bc39885e90e9a18142c68aa6945317cc45b4a178272035606a87cc8be70c1c18485f316e9285622889de93a7154c4e94a0d911e17a45a888b6941322dc4ef87cc93b3109445b49d3860a0c1c05683848fbb45344e987dd141214ac50a841106060c141848a171d5228342f189d907920cbc8154a0d86060c145064a17895612642d04a158a56101c50484ab09321664184830317023eaa506d031065e407a504c9df1412242c21b852b123d28264ef843d086214ac48a47dda29a274c18383090fbe282421e84310fd2107c3ee4a09a29a1f7c4e98a090efe0e540a08305060e0c2423e872f1c2640d481d9025141a1f3c509c54706f928363ef8469060a0c1c184831506e21f5c0ea84070f8e1f945ae865d0b5218ec39f842508361f72504c7df060a35dc3e78387141a2822507c63b16b928261818a092025283621e852b0fd128261848f43079640ea4efc0ef230127661818305203a3a4419a900893a726fc3e949cf860a0c1c29c853b070a232a4dfc9b5115e) (ReplayFast.packedGroup 6 0x2374181830506120e7c20d8315205e0f54803441b860a0c1c1848f3d1e820dbc79c438587923bda14ac01b12420a54116882a852b0a5449084530442214a14ac7b3103a248202fc01b094e126425582950942117492c805f0816246c4278665178a1ccc38e81430802240c2308385100208cc2968920870b106c42985970e120e1446e441b93a60a0420d4461894e126425582950942117492c87b3103a14bc490445d852a102c48d884f0cca2f14399871d0802240c0e6822504260274400885308ba08ac3d9445d870a02840bc841b91ba44cc444429588360a54200805f05021fdc00d8233044a2404296881a88370a54205841b0802118422e8303060a354a230c307072a0e1c1c987a3119e1894480445d89da22dc00d441b852a100447e429580be112c14a840b0956126425384a1083614b492b441b88160a5420d87ab0456006a225c303060a10b66ba8d52852b106c02f8295072a0e4c29587ae852b106c02f801f0606004c183842d039a117414a809306d50a5602f8295028211b214ac41b00be0a543d3878d08961dfc21a91850035112e20d878d01f6118400d442d8836017c21685350f0910b602f85350a5610b220dc05f08160c14183841b14ca14ac22583870726236a225c8d70712246220dc41b0816112c00d886d0b4e0c0c18287df16aa13b46a9444b8836017c22585810816006c2d3865f0b8a1d6438f870b09e2246441e81270f9a274c46b44f1860e189446b83151cae1224425441b80be006c0a1841b08c21f0c236c44b0b0234c2230c65d178a1ccc3aa805f23ca0fac2e4858108961ef429687e088970c0c184846107d1106e32e8bc50e761bb414a841b23a221a220dc65d178a1cbc38287330e3a10d48c2841b1066274c43081270a7614ac438441b82861974182870910c235dc20d43eb828634c21c2c305060e0e1214ac44b07d5026e18283090b4e0a5202fc05f124e21d400d865f0802241c2d3840b123e050c04b9005178a34c433d873304b613c43699179100a0a04445409791760e4c492405f895612642cd86db0fde1004205846d0cae017c04b89030036050c384821f11ba22ac3d940978802169c2d4809701361ff639d86ed0036154616386ee812f0c141838395070e1e8c532887e80bf1ff436d87ef0802102c23684ab0932166c02f90730eb21d4c39b874d013615441ca80971f4e006a2a8c65706060c141838a6501160dac297842f08be15448d9409b8cae22fc23d405f8db61fbc200840b08da195c481884f10b2150404d805e90b31fbc46e88ab0f66088c4c18920909f0c141838395070e1ecc53288dc88db0bbc48d88fd0f8e194c236884f108a1d44839484f92360c1441e85411232235c6bb87ab17da006a422c30706121cfc8ec85e9109d1fbe36d840108161fbc00d85890ca60b1c42c89d3108a212c4ab91a890b30d2c3e388fd11ae41cc3ac875b0e3e1bb479a811f23b50d2e163814306951fbe429891b13a6035490a88dc8db712ac24c859b132a1004205886710da1b6c41989d310c203540a18653070e120c399871d22662164352867b09e20a043f746db8802219c236840b10da203435286530db6226c3e18441027a1c2488188610e5e1cfc29e898310e1203618383090bd617a442d8b5110d11a9618283090b4e16a435247fd8ffa006c16382cb1019226e181830911351ff600d84ab0932166c20587fd117e230c1098fe110951ff604e84ab0932166c20588bf1186089411587fc918712ac24c84a709423f8492b48bf86060c2421783e88ffb1ff47f0886c8ffb3f8432c891b0f561ff43e380a10c5605e4839816b20ce221245dc38713062382384c5410e1122de0a18b79173216a444148b38f8e217c41e84ef0d311f1e18283090b4e16a43e348af88da11ac47c4811a29a2042455c305060e2992408c303060e0dac045881090ff0c14184887f03aa233a3a4c30506121d2244dc45f07d1223e32e8305061217144cd82958b520a5241bc305061220dc0ea8844883f0c1418485a70b52107a3e6c7cd10950e16051838490f70a040b3485f85d20bbc06a884a909f242c5a8889e907b14ec29e88d713a6212a40ec2370035205e11b822301aa2112404c9d310811f76425801b13061f3611089188f2f226c5a888f88edf17a432c86088db70ba417780d510651b16098864e8d4b21640ea88668cfb12ec8b7462f81aa21022d8c1f70d89042e07682a28103031c04040b7821604e405b455d897626920bbc25104d605da240c943123911f629a881c885b209c11b822301aa20220d9c0310365106e11088708313069c0c44377850209421bac53d0a7623744e98852852b222c0ea8906812f10bc22084330901006e14a88bb060a025c1838a6511560e1c06a883d01361504234801b118e0bbc18183090be60ffc45b87cd086a04f423e872f0e0a0ddc1ba831511660fec2d285b11186197439f841b1d420cbc80843ff8be6007c181846301120e6a14ac01b223a231a04bc0d5109e006c29588c68037025c45d865700361f344ec842d07fe277c45b8433052a15743024295852a22bc1ff8303061216041f442958782006c1ff82950fba22fa1ffc0971176195c00d87cd13b210bc22f88af07fe10bc21680971176195c2aec76b0e6e11ea216c295117e025c45d898318050a5600d87cd2292))))) (q (q (q (ReplayFast.packedGroup 6 0xffe02f812511ea0c14183804d0fa60ffc465898314ca23bc1cb879e87ff017c0088309060e01d444b8b5111ce17a40098653070a0e241c588ef0f3e119c42082ef0a821cfc372913f00350496255849900be1664092841d07fe0cac1e583051e750ffe0928305083a12ac24c805f0b320ffa20ec125060a0c241e483d506563ce21ffc309065640ba092c05f170212ac24c805f0b320c0c182900d06663a52073c05f1701025e183903680eb01d4026812480eb025c009805f01ce1f4c2c384ab093201d42cc828b06060c243e182bb07fd0496092841d012e004c02f844f013622041a38862889f004c04b84ab0932017c03a859906060c242c3843d1f5510762178013012e194c2f582eb00be10741c288eb08d2090c0ea80d5119621042a087430e6e389a20ec013012e04941f8801a883718243b3875515050fc62f5814311f5090e15a8fe0824b025c009809b110a0d1c43640f7852a03dc09241d593a622ac4c188410f3e23bc51c853d1f05026e182830903aa017c208409780ea039c3f4841d083601d407387e90486004c04d805f11ea0bac234865d089e245421880970e5e1cfc22988e113a60fc2229c5410a76215c49280d50562114a20dc07501ce1fa450a841a889f01d40738a150fd1106e03a80e70fd2106c20ec04d123d106e03a891508d6039c3f482430026026c02f88f505d6197421880970e5e1cec39f83f10dda1bbc06a43f1883a215a04bc65d012e11ea121c307061217942f682431229039e073807500260fc448f813d0cba0bac02f88f50836440c398908b239221d220ec5410a7a23844c1892487e3004c03a80e7083a0fc432f801a883b0c1c18485e50bda494c48a43f180260bac03a80e700be23d420d809b060a0c1c184841d11c2274c4c18d1110ae24942fd88af122a14f41f88906883b004c175807501ce017c47a841b01361074492914d088e2454227885701aa119c3db822b08a714bc417444f88de0bac2a087430dc6113a20ec46f00260bac03a80e700be23d420d809b0a761d0c371841d0f6e20442238915089f1d7c2028906883b11bc009807501ce026c175853b0e861c2c04c84051bca241a20dc09b060a0c1c184842f087210fc48a891f084a3444408914d0c76179447087b7124a0fec237853b0722196c48389af0e85039e07d807505d6004c02f8305060e0c242f58653083610bc073843b088620448a688e7070a1e7c4779181084a3444096863b1196261c4e783fb08de1d0c92a88e488370b0400986530bd601d402f841b070a2e04304870f0ecd106e02f84ab093201d42cc80130582161c07d828b06060c241ffc2e31fd501d62f9807487e3452c3af4075a23a01d21c2c01300be0c14184841a86eb3b941c28ef080eb14ac02f807511de2464487843100363f841588535104d01d603a801b045a11f203ac5ed00ea11ac227801300be23ac459858b10d90a561cf902c80eb113c009805f052a0dd445583f10a7614f4465883f0ee210c406a887f1f4e1ccc2ac807487e3113c009805f060a0c241f883ff0837169c2d4899287ff0bac53687d308c626fa1f8c44f052a0dd41f8838d115617b423582eb002610c423d872f0e621cfc84583ff083e04f48e486a487e322ac175801300be232c3b8887f0b5229b41ff87ce86eb17b423582eb0026017c182830706121e7c3b884310f461d242d483750e7e1cbc390838d0bf61e6a1bac53b0a7a1e6c4e98788852b17b423582eb0026017c0a0839914721cbc14a85a719660dd214aca390e5e11ac009805f060a0c2414a88e503aa22042d483758e7e14ec29e880911950a562358431102e28e4397830506120a541ba8a090e7d0dd629d853d10fe274c41b429594721cbc2d4873f0a7a0a5411b80d4852b16a40a084ef21c6162c419401f9dce3be41e48efa80270a5448d846907e21cbc009844f12420dd420d801f0e7e169402f830506122d7200fc41d01aa007c48885e9124e004c49084ab0932129c250822d0a6a496220ec0131242214c110801a88370ba417780d510a50fc614a891b00be23c400f89110862004c2278921147211ec3d9838d1156237200fc01f142a1f9200fc295123617cc4938309060e2d444518013089e0fc2009c29512360c1c184801316a217cc45189270cae007c22887e507e304f41608b28803f0a54009805f06120c1c1828a0f0849004e4c188dd052a246c02f88f1003e0c0c4888431002614ac49386570bd20e6c1f8876b0e6e437c93187e501121eca1f8c2951236195c02f845311e1004e29582951236017c47889110862260c46e84ab0932166449384650bd2004c3d9841b190a240c399872f073e1c74391841d02460c541f84013924e12ac24c805f0b320a5448d88f10862007c2538013011214bc415845701aa071c5c0905d180d115e32b82cb1f4e41dc8c9441b860a0c240ea8889052a246c4c188dd0f660e3c20d903d00be15e4478441b9306237414a891b190a1cbc17685e90cae106a229c5790c09106e4c188dd052a246c234805f11e20c0c18283070612106c1e683cb201e40341b8873f0b4a2d7220dc05f11e2260c46e8295123611a41818305060e0c242298b5d0b4a1cfc1b88f2f07923cfa14ac295229a115c2238911080a106c481445386060c1479d83c91e59106e14a805f11e212ac24c85991306) (q (ReplayFast.packedGroup 6 0x53c0a8877706090e1655482de860b03e404a8623060a0e1417587ad071e23621c2c49b094606340a6814f0a023d4a182c0f90c46008448b82350f510bae01080f9012a0c1417587a8860b008407c809507320e4446a43038f2a1e4c159877c85d70e343cc42e9856a204a16cc2d90f760acc40942d985620b243e4416f902a231415f888c8243209445e82b1114103de22c9052812b02b42a9816e8043013407c91d30c6a121407c862323a6053c8be81510eee081c04a8643021a102c0a9812d0c7a0aac29c84ad00420064217911d088e0ef416c82e901ee0da409040f78f6a1e3c3c987a50f3a03dc3d042e991be21f446488cd112203dc468412185d204843e287c90fb61f4407b87e68243048444e8877112a228445282ed0b5619548a94121829a126c25481510a6e07cc1568121110e243449180f711d9048609c82eb11e6244c090887285d7038c175813908de17ac32a84450ed61d84385812b0e7e0fb467e40f78b5603da174c8e3120a22643ea88ff11ee17a4160865501c604e43b4886485b3190c6b840f985b203e4403883b045603043c342d980da0b6418180f910760c1442a865905d21efc172813b016e0e0c423430581f2201c41d852b06090b6618180f9100e0b641b9c14d02a20c241b8cebd03a63d62184c1cf03b63b2a16cc30301f2201c41d82d9060b08b4426430381f2201c41d82c310610b6616c87bf05d303e4403883b011208ac3c342d981f2201c0a6815106d214ac8a68855109211047bb81cf1f71041e0a6815103e601b41c140f98a5e03e2082c15302a20b647c040f98a6a0ba441d885506121efc09d82cd10620c0c37586e50d421b640838847016e20e41718ddf020a098407c4107907604ec18186e70e9a1bac35086e90da60b34072843b0bd20c14866810710a209841428407106a45e4421410590760b3409d80e3020a01b45ab430986121b9c3a6885510620be441c85eb10760ad4426866304661fb43038589050e2142184c85510760be441c82b50dde0134424430781222d5a174c84d0a6a12b424d859b0b420ba42048848860b10ec3b742e99076215441882c70b02050c17487bf05f220e42f583030dce1d34862842f0866211c07791108607476c41d42f982a6054416b810a85d320ec42a8831046e1e1c1748839016e211c1c991cc85d3022c07d828b05c62d5a14ac08716ad080e0a681510cc103e60a9814d0ada3dea05bc0f9016d01e632e807883cb0fdc88941d583263862046c12d022a045c04682e0824f00442fc85fd1829049621c8443087e3182073c2c11735035676e8ff901fe3c9a05bc15302a217fc155409b8d36080a04bc6bf0d7a1c5c4a540759ce23e7c1978f9c8023004418183050bc6354a02fc1e50a31006e2d5829480270cec7e44011889614ac0098309060e01d44538b51122a02dc00d8907073e03540088305062a408a00dc01301ce101448f40138036049c05b80130b0e0044255849900be1664092840503a9006e00980d508de194c2f484ab0932017c2cc8011016e161c09384371c3a29e43b08125012e0dc439f85a90b4e026c00d84051105049e05b80130b0e194c07380d508de0044255849900be166403a8305060e0c2444f885f0f8e2d444858a7920521d844228371206d026e255849900be166400880b70026161c04d8125080a07542f4812683ab035403a8315060e0c243cb4127813612ac24c805f0b32004405b80130b0e387404b80d5024a0dc4329846f0c121d8439f80b7002212ac24c805f0b32004c02686a522e2107a092c3052051026e05b80130b0e194c0738075060e0c2444f87c716a2242c2f4841a8037026c00d82c7059a01343e140e7824e004c00880b7024a10f439087310e9a039c32e880d0c09049e0098011016e049421e87fd0e41049607380b7002201d400983070612229c5a8891508621c843998755111d035605b801301aa161c0ea88e081ab035409289d30fba049406a80b70022004c0ea843d0e421ccc3aa812683ab274c42b88ab13061edc1118924824f004c02f830506122d742d28a82824b035405b801100ea004c183830911c2224c46b865316a210f439088d30e621d3453c4123873e0fcc091909681ab0c0c18280d5130610b206ac0b7002212ac24c805f0b3201d4009830706122384449858716a240f4469839f080a233a05bc05f016e232c4e988ab130621043cf822311dd02de008805f060e12ac24c8599016e2e0481b40b787fe0044009805f11ea194c184830700ea225c5a888e70bd20ba4092846b070a1dec25584990b320be41828345083a16142c184532046105481284590fa6049c29d853f0a820dcc477873d03aa210423386f101aa1e7c1868e07059a00b405b412780be0494184830700ea225c5a888e70bd211ac0098653070a1d0c38f870b024e113a229c05f062a113e20288e4883b0c148148371065a1a621ffc05f060e12ac24c859906060c1407390d685d3017c09288f506120c1c03a889716a2239c2f4846b0026194c1c2801111d610cc390872f0e761bb439f8541108203542a8886283ab16142c18e9c824b0ba4177862e802301d4009805f060e0c240088125070a225c47a8b510ca6239c2f483ff11d6075420e88ca83ab274c0ea82ef10811076184830716a2239c219838d11de14bc40c84570035) (ReplayFast.packedGroup 6 0x7fc87e44458946126c281442d89c2139220fc3af0ae6034220ecbc323b500460088712883700442ca44078022148a1ffc01123050fce008860c87db00442fb43bd80221ca201ec011007905660088158875700448b1439f80223a2a1c8c0110b5906e600881b8837700440dd437b802243221b9c0111c410d8600890fa863b00443b2430780221d5a182c0110ccd0c0e008907885f300442f740238022008a176c011095d0bae17581cf228d0bae7af81d31d850ba675a82691da90b665198ec68573163421e8608855f18f42b142a3825e1b120fec13d03f90a56156886a851f35bc27f426f800612320d8c03903610146054805084db12fc26c42238cca2f1210ec0ab063905e62a48178842712ec1bd405f80c2017a101c01103ea008487b41fd8cae2ca20fcc03114c504ae17686d4821719748d840e3855e0ae2064c4e317750256064852b01c6042c14a809503f2209204ac12b0216025407141fb804207ec10f8223117907ee5b780208217042c0d780210f06088c412412b81c604ac044812b01c603242319117239507e60108221102905b60518714825704ac0b681f905620abc297880a83f305b4095852f102a0adc42e416d82a605440648f810f260484446412b825600840fa816d055e251a0b6c12b02a605440648f810042087c3c9412b81c6054c0a880c91f02223442e82b7060e2052071c0e3223a0322090c21f0041038e08580e3024207440e782f88243008407181f902a605440648f811026208423488151b620b64332816d051e0a04143880f10161b5c41440f9843e2052071c0e30042042c6d840e381f2032401080e3104222e42968221122d038e07c81fd040603e4090846902a605440648f8100420bbc0a788150f760b640a1866501c63e647d981fb042604ac37582f6842709b4140880e83fb008408583031029048607c815302a203247c08813021714d406440f98192008410982170a5622f2064c0f9085e042c8a6849b095203240e685368217042c07c812103fa1f2c22088b883fb032410980208217042c0648095019206be0108213042a1e5207cc0f9019200840d78213111906be08580c9004205440d78fb906d20dca0b7c3610c4903e60648021042605bc0a98151054603b403687cb024202dc45a843b01f221e407082a50c621794085802105de053c1b484851faa3ee47d188b904de07f432b86a282df042c1b980c88217048406481cd02a6054416582d502de042c3e541218192008410988c4820f17942f485eb15d903260a98151020e0ba441680c902420b3415180ed0f75032606482e9050e12b424d880b0b360bac10e4303843e1e0a174c10705d2032217cc021029a053c0a8830285d312b424d82e910e60c1c3f382c505d60874143859a843b00840a7815104390ba65ab809105d10bae0b68021029a053c0a8830485d32d5c17c82e905d6022c297878b046e21ba175c16d029a05445ab8021029e0bac182c25f06073d640fb8f5085d744fc373874d0cb20bac30342e985f20a1c3e08021095a126c0a781510b360ba43f142f9858e0b343e042eb82a605442f285eb054a022c2978793046e2282083c0c9020e0a1c42e88c5004212b424d814f02a223042cd82e98b1208767d281f71f7905b60108153029e05447d981f71f35041e40a8107102a231417c87cb05a62172090c2e910290436077844d0229032601080c91b61041e1838dbc8193032408383070f95041e064802103ea08643958b57010e1ee2064c10702420324086816d01c60874446416d820e03ec6de8121019204340b686df0ed6087444688b90bd6377c32b813d08821824175885d169e162443c828511810bae130885c843b008432c813b04322d5c3f987fb00da46e20b6c6a1020e03ec6de8121019204340a6815102da22e43708e0882db1a84086802104322d5c24387fa819300846d88121020e0324175816d117a00840fa821c85d700840fa874e819303ec6de80210192223410c87f281930bac3fa814d029e128c205840f115a230406490ed0b0e1cb2175c65902762d5c8a6806d0e6905b610c8020820f041c090c80300420864462410782a6054415180ed020e04843e582c70f8100ce0198b408243054c0a882a301da041c090814d059a20540f988150042086c045879482431fd416687b8820f0084175812102da041c3f542eb81f2008443c82190fe104860a7814d1ea2054c7cd810d020e048412e8f12820f054c0a882a301da02dc3fa87f90f72196409d81068243054c0a882a301da008409082190f9504860a7814d1ea205447cc828b02423e8c1af83651f423e74860909d02bd04860a98151054a18c405b842f088210ec2428908821b36c401040f982a6053c0a882a50c7609fa04ac08906e5008607c8021021a188c1758095071e0e443d6410d804203e40868153029e054431191d30eee081c31e87ad025a0aac3ca8121045a1e0a090c795200a0ab41838302821b048418287f501f204848e98643021a21e407c91d3029e05443bb8121004222f40a9863d040e04b4155888d10ba0a1c1d588c08243008407c839f046e0a2c1c89005056a048429a8922873f03e411b8153029e05448e98777040e18f457c88a0812b02540a781510eee2362010c02101f20e4448b86230f5208dc45c4391829e05443bb430581f2))) (q (q (ReplayFast.packedGroup 6 0x4ac21a8b19021630fa095c01b0132322c238852b188a14d458d8473021708b46c74099803611c423980990d82292204cc47108e6110421d8c3c80c7006c2388473174e2e9421a8a1e803710bc238813108ee0454044801b013210740a58063174e2e744c5838f1bfd018e00d809902963834031842f04d22efc6a340998036018c2178131022a2d1c04c83c707a238041ae8dda813310bc098811504ea0e9c00d808908e20d8c30d8d591bfe351c2b983a104e22e9a00dc0990036042c2178131022a02240478179039a09d423a847308ee055c1db812b092e2e744c5905d0435055e04c801b02160d0c2178131022a0224239847702ae097c60d89c504370e3c6a54157885e2efa04cc01b0216018c2178131022a09d42388473174e30f420a809902562efc0fd412b88ea11cc1db91950435042e031842f0262045413a83c7083a2d1c1d38d4e8133006c1a1842f0262045413a8b47074e097a00dc42f02620454044817908e211cc04c801b087a10dc4eb822b1809006e0318099085e04c408a808902f209d4238810b02563044156847108ea11cc16d8bd1180a2ff45ca825d02ae420c54a86dd0e3a006c1408bc082570f1c2388475045627844c889d105b6055c4d3894f1a6a0a044ce410b813210bc0988115011209d4156847108e611dc218810b136226f4802410b886205e42398477021608ac5f3410b82f20e3c115843100c60f1c1e9817908ea11cc5c9815717f62a4c0858287181102662178131022a02240bc83450632018c2178131022a02240bc827508e21064230846708ea11dc5f78be3171e26b4134825d02ae050404c838f02562a3c6988bbd05062fda233c4670456262a233c2ad04ba1bbc37286d9210608ac4e682db13450c662178131022a02240bc8471063211864e3822b17e50c662178131022a02240bc847308660c621a2c473063327141158bf080c7018c68e8461085e04c408a808908e211cc23b814b1a26105461e8c1b138a0e3c68b414b885e04c41b1811480c711842178131022a023c0bc81cd08e211d42398477152219441db868919fe34b42b284a5092e343c0a5806320ba0bf468981af19e62e8c5d38ba5173a12e42198319068a1242230c42f02620454047847508e6118468e86510479118662383c5078634b49168d08883b08f41e983c707a238b45b58dea847b34b41e283cf1a3a2dac684417982f2107421b823d085e11c40988115011202444b38b39160608dc2958b34883b08f42178471026211cc8888b2c847b05e413a8473087a10c411e8c0b05ba2c0211ec179086209d4156823d05ba11cc23b91b5161908f60bc8431087a09d415684731666401409a90c7074105e613a842f08e211d42398179187a2c6461c918f05ba2f645d28bf11886050c8ea8bc904620a1462042318286169c20e4179885e04c4230817922222c820bcc47104ea118423382ad085e04d423a813105b60b7456b8af3162e2bf42f681430cca08f457281150112258c11b821f163a2b0c118817914d5119e58d82dd189111862178471026210cc8888b1a87d72c842198b18874b10f42188b32874311dc1d08431086630841c789cc874311cc23b8291071e30b2148c9c5087a276a13ac42f0262045a11ec5ab047a09d417b42719b4a0974689425f9a8e10546a7421b88ea11cc5488651074107ee71682691a9d06be0d78d2d19e6097c67f41af8e4e36d412e8d5a82a7011402380c2827f12c425a8d5a8247376c5488da082431dac37187670e3a048a084c5ab2059041e28f852705d903e606383cb074902de511843b175d006601080b7043e006442e40b78f16006600c802103ea11a200cc1fb029a053c00c84fb0355006601080191182087c3d8401983f60a0408480b70a8e025415685a9020e1e5400c87a90286266420e84ed0cee1ed200cc0f902a600640a684a3080a0c9c9234107850204240fd814d029e06ac27685a9012a2ddc09088b90ce2447c0838095055a231409f8998820f025415680210b12194c2e187530e9a087c45c8107090a10bc86641098f1e008410f8878820b0e6469840f9812a12b485980f900420414233878081f303e410d8105829a053c2ed81aa81f3025425690b2816f02dc07c8105071622a2082c12101f306bc07c852f0f5903e605b839707121e6205bc02108c2042413880f9016e087c45c40b78242050404a82ad111a02dc08288b51c36231207cc0f904e3042413884610efa1ea43c980b70f4a10d404a82ad1cea1e52084c27108c200841f5821f0f9622e401083eb043e0a440fd852d021223121f5c29104e207ec230877d0f5214b43c5869d0f690a4607c81af835e1e0a07cc021042a03e2138c461012a00840d78271043e086c4548815117211bc2a082d705ba2234462885d0bd6195c1488879068e0a1c460429180420bbc0a9814f0b760a0c45888c10b4e3e0c1484271835e02540108153029e1ea43ca878304320b5c16e87810f261ed43c585eb04e21e3c2dd82830f421ec42c483ea84e302541568021047a09c4377446183f644dc230446984361cac233c2190f29086e01081f504361caa230c4610f16008410f885c88c3126c2568461081e166a230c153029a359a22ec12f131d071e1d5811480d301a428d81c688a73dec1308f64889f02ac011444d8282337a225c2ab026e) (ReplayFast.packedGroup 6 0x18fc09882a902933094127800f10f5020601d8649026a078482e8161092a068c106864c80af0204623826700ae35bc667405788e611d40bc8a190102311c1338dc3018e159c18080070962036401781871b06052402b81910d4e00240a98c90832300141ac850b06be36fa0c3c081188e099c0c38db903c61b0a0c3c081188e099c6488081029505e60bb8d9d04ce33fa040c4c30352059c0058039217a05e413380811b7105e626181a902ce002c01c90bd18fe34241978d0e82ef05dc12d82591a5a00141ac8c470bb60f8c875417782f209840bb8dcb000a0d641f1807282ef08ec002835902ee104c0d7417782f200141ac841302ee001c1308cb90676152c6f5417782ee06a43814177847605da0bcc23b1a0a04ac0bbc1af02c7001420983588257311c3248135098606a45a28b6118fe42fc095820b19f632f405c81f7032a02bc4a0414d800a0da41ac413f997237ac1978dfc8257130c324813519ee34140d284df03be059c105800b030d03361918c9a81870cec69f40b7816e11042198a20805b030c01b802d18fd030e6848029192d00e623a847709ba0ca2002c00502d600e400380c3066a00140b580c30662329201cc0050bc6069c26f90ec803732041978d3e800b00e40668c81000a006c1f28d3f029634fc6408109869e0cbc6a140dd81ba3742040cc91065e36ea01cc039000e0d3c04081091ba2326c19c8dee8213020406ec1091bae0cbc6524081800a0f9400d4039800a006c1f28be5096a001406e8193019a006c1e0847108ea11cc23b83dd03aa02046ed8039192e031c2b98335067a478c6e88263064626ec00b8dd504a210541408aad200a2a4a040c4b501ba064c06c801b078211d423b832d23560cec3788c9b191a1adc19185730086005c0bb40399a7e07546d04005800a020401c810986560ccc64b40ff969611c423b8e7912b2085c4b74039819a020400d842f07d20e7406f83c11c3e375c6a58d6d0972063c01c4081819a04d4238847308ee0d9c1ad8081017603fc4de8e1f1a9609a468b40ff81be11cc23a81af1432097c20a8e0d04d2344a06fc47308ea06bc50c81fb1a3902061ad801b06ce0014066842f026204540408cf31a96351c366868b07b6353a040c005010232e41998e1e810312e4002801b06ce04d405d835b078211c4239847707b602044de83331952105465040819c22329468b8d6d018e06448f14005800a033406f834f1bfa350c6b484b9069e006c1b38cd707b6063c6878df104d203fc04040df819a006c1e080df1bfa350c6b48dd10972063c01c82691a1d037e1a78004807346ac89c867c800b0334003813f09a6006c2178649026a083401c80df0212065c0028d3f1982311c39c83e9152234da002c12b000a334a095c00700360f048d586f70d6a33143644109929a134c00380cd026a1924106803901be371c66a847108ee30bc2ad808b01122cbc65a81cf066e34fa06fc367129a001c09f819701be0424002c1db0009042609a847108ee0de46a540df826a11c423b837919b90016003801b0782311c01880ff198a09a435983bf0d1a001201cc007027e356c0ce80391bd60d9c6778c4701fe076c00080b31c3d00e600d83c1235600e437b86b5198a1a546778dc71b3103363248135021206a400384d3188e08340a380cd0256037c6b780b9029a055e19d8dea829b001c623801b085e0fa45488131022a1b2407f833b1b4202bc130892e81bf006c21783e91522001c06c8c470782192431b8cb9192e323425882fb01be1ce413085690de21bcc63c873d0e8a14242c784c903de336a095c94d025604d42388477017e30bc652412b86ce10bc09a8471026211dc08a80b9185e337407f80af1259033600d80cd07ca0e9c217847308ee0e6c0068a7c819b042421781310352045c6238007003618fc1f285dd05020334153812b0a22324419d8db8825713340a6801b0c9211d432284770b2614d4290905d05da002c19184ea819b1334066857304a2003c29a905c8213006c32281092236042c2ee827f0a6a0332084c01b0c8a042413f810b881a0a22084c01b085e11d42398a19217a0fa206fc4b3006e0c3204cc4b720e1018e29a81628037042c04c8e7d02d619142ee8157099a466c13f822d0256018c10d85810036192409a847108ea11cc23b8d8f041a197c80587590eb61c7c37691d11492291451e8a471422050c06f8109082e37e20abc10b013239f40b5800702f206ac0ab422d8256006c238847314562f2421a8bca82e705cc33e421b8256006c23884731499026608584bf0bb6167c24f80990a5616ba0abc12b003611c4239815682f305ac67481991901055e4f68aa3086a2a82095c10b08e211d41a9812b078e311a095c10b168e04ac6ed83d11a39052e19d8006825734a40854099803604ac04c8c8a825711c42398125025610c421b8a5a825711cc238812514ae10f452a410b803611c4239810b0256055c0a581790436049421f852b18b9086e2388473070e29520bcc431086e10e452d852b14b1052e0a5843908e211cc23b8a3f087e30aa0abc10b025611c4239847702ae10e421f83891855055e085812b00360e240a5c47108e611dc5208431147d04ae70f83d30479042e00d847108e6026464585350a5604ac525810b13f504ae00d8099191614ac29a847108e6)) (q (ReplayFast.packedGroup 6 0x467a11fc23f039e07640e6893f202a069c13582718612085e73b8367042e3ed2135c55f233e144c316806703c1097e76f82538676391211fc23d039e07646e3836716f63eec19b8fb4847b07640ed8edf1dba07640ed833d1c8908b613c91e8838b137c04a919f0a2612f400a8067038a0bb482885f9054d086e76d8ed906de3b7210bc33916f507ee19c8e6083c3025427a84bd0ac2016c17641df875600a20dac1b52405067e57a8adc82cf0fb40b3419d833e067201ec03d085101ae097813319ea01aa0eac12f022906be27a8106834b0fb42124153932e054c5cd419f963e0e2c587419da46a259a0ccc6410855064e297809a832309a4793418795b60e1c56a4179871229020bbc26504ae3f7a0b3c51706ad058e1ca89c282c30bc4093803281eb2b844f98ad323ee2b6a078c0f501e2008a0afc547023902e62a2838b072a2a7200dc0a1003602e20abc2f30051054e11b822b177214bc570414d9b4e0a920a5c0a1005105262b784531e05051e8c99115212d04fe25e8e5a826f066c0ce8eb0826b012c0144131819e15f411f412b825604c47a583cf1e6504c61e183c51e6d04ae4bf8f4c8247151c38a83812465044614e806719750426033802881ff12f4183829281e70fbc2cc4005800a112a06fc0051ab90376002842c81b300145c240d7800a1d2a066c00501e503160028b728187001418f405d800a017205dc0050ae902c60028ac8813300143484087800a365a040c0050d5101ce002915680c700148d3405b800a2eda02bc0050be1012600284e6808f00142e7403b800a0c1201cc00520dd00de0029080806700143274029800a04da00dc0050106021c17a80a1026e469c1d5817b1ec50026002814f0c1e184c29084e705d9001e1668e74800b006c0028007007234fa003c01b000a32040048109000d002618580c2800b00a4019803706160024002835908e211d419d832f0822001c1e083e307b20d3c09f8df1008e343a01bc5e3029500ce01c8dd70066001c1a780dc805300a463f814d18f2002401b84030dee1ad40ed815e806f00141ac83d5079632e41ef8ca880670cf464b40298072325a00dc01b00520a1c87540298052006c0d480070346134c0c68c47006e036419d830b026a1924106800506b211d423b83d91952031c0cf8c9b064626ec021801519423a640198c88805300e4014403385fe051c02d85c0805335bc00d8c97026a19240d1820d0352134c00486370172334c057896f03ee361c0f18dd70ac603fa00dc01b188e001c00283590e0605941b286c9005200cc1f183d9067600ea023c0c7013100ee6488cb91952135c856817880671c0c0b2800506b204c408984c908e611c40318464805304c40898477000a0d641af8007026a1b246dc8c971baa03f405d8dd7016224a449a819906de1a5a00dc7030986059c098801b001e418431f86450bc60a2413f91df04a6078c154401b8986178c55b40098036002400283590c9204d40988029022200ec0f684c9195e2d14361905d041a134c364800d1d3200cc64481d303ee37b456140338012006c0f68b45000e0cec00d8009195e04d4324820d099207b482e800d1d322d1400380d9000a0d6401481110d861b24269835f006605dc6f581231baa361c25885670602074c2d8403b800a0d641b2803302ee11d4239803b1b6a28647ff403b80120ab400d812b02ee0f341ea81228053006c004800506b2187c0f682e68037012401d801b0bc6001c1988d4a803700ec0248313005200141ac84710c8a2d741f0801a8077012402b8269188e01cc023832f0075015e024805700e6001c19a804680e700141ac83e108e211d42f1841080af00cc0248313027d01260398049069e001c0238057067600ea02bc00506b211d423b805680e700141ac847508ee350c1a7800719020cec69f805799d60f8424984d4809300cc68782691bf9011e0198cb904d231fa01dc0331bd609a46844039800a0d941ac403382c60022016c45f05cd0026004800506b20f8c0398009801200b46ad8dcb04c634b2016c009005a34ec1348d04805b0024132826719e500a60028359073a0f7c06f400982ee00141ac805700120f7c5488db48013015c0bb800506b200246da8da91b3a13346468029000e0cec1b28da0805305dc67f8029018e0c040d490bd20c2059c6d081cd001600ec01c8ccb1b4603f4023803303c635fa004c0570c7e04c40048049055202040d484c3217a41840b3802d039a002c007803b007230946fe8d2d1c5a33bc6cc8cb91bd60bf402380c701fa00ce1aa86870065020631f813100920aa402b800506b20d94003808102ae32e2040c573099a0522024c00900ae04c40408113018a001c62381530ae6012463c80cd0676334a066c00506b20f9c06b40499cfa04d404080b9028e311c639847508ee00bc0b08ca919420c04063805900e21a1c33a8043009203320bcc4b319b1058662380fd03ba02bc0f1892a82a702040d6898d19de32e407e802f00b238b4063830102a605840d18d7b028e07749064161a17a055a062c1a903c64182004c057000a0d646e18d051b960c0406385730012176c1f191f4801305840408ccf18e636fc02c8d0500ae372c64880290ae6001c73e80d902a606640a380c5001207d435d919704d6094400e8e9882c3015c6e584cd0ae6) (ReplayFast.packedGroup 6 0xbd400881cd05c20a7401442919fc20a44218843313990a9e05d83e882d3430c8978168854b3bbc775832f1ca1089605d80d080c301848508225039a132482e800b0d86068c8e3820880c300440e6822500c2185c264905d001a146400586c305ea068c8be8d5301ba0c92146c5b90b6a0bb213ac5cd0bae00ca136c1ff00c508961438224847b42845f58bd3039e004a112c1ab02fa00440e6809d047a131c1b380c107763c8c11286110c2e186c13681f500420bd428982ed00e6122c889913a847b06ac00881cd21120eec791823d044a186c13a826d84da301c205858b104509d617a8011039a044413a4225839a0bd400882e105ce03b489e822504eb07fc01442718c5a0822137c51305d909b68508c2f05d509ae7b081d31d89094e30f82e6847f073c0ed82e8845f09bc8594225839a25841128c06844f00cc15580730b7908961128227139608bc6254227844e08bc6668ba8844f2df44c542258af208944f3822f18d108962c58579177208bc4cb41dd8c22185c01941d18ba6178401940b9861202e4742832b1d0502e619983391fc500460e680112236089c11281cd00221b0c264905d001a3a6405c8225044e00440e684c920ba003474c86c303a207747218ecd06723b42113c0110352073411386c316b1089e0e680110d8606a40d184c920ba002c00782270a921ddc316854920c604b48be8d530ac60c94318849f06ee0a9a113c011039a132482e800b034606a4361822722fa471a113c011039a1b0c11281dd0352068c060917d0412018488e8c2f1c9508966b7801083c30bd40a540b981720784498833903a63b7210dc133017d07ee05f813316c5078676b81d31f6907660138c8f06763712009cbff03b2004c73d41d9865a0cbc73f416d86ce0d8c0b681fa8313062474481d91d0d06260c48ff106663fea0c4c18903b30cc419e8e8483130cd47f640bd927626a44ee81fd13c901d603a8edc817339dc0e98e4480eb02cc0578e8680c313243564011817a00448be807506ce01840c481d90a9215843bb90f520c60fd42898615025a07847c48369090a02e4112822716b60e1c4d541d9831212f4008807500c202f40e681d9041245841368a5e83b3076425e917d06ce1ab417f80a9223a43646178f88831301d41b3806104bd03fe0968116802301d41b38061017a08fc25e84df01fe158400881891cca0c147b841898ac202f42a482f509be025408380b100e602ec03a836906ce069c10d40ff847e137c25e8075017a0bd40e6818901fe094a12fcf7f04be399c19e8f8484bf0cdc19c8e6c847f01d41b380bd047b0d8c1c081fb97d6354a008c095014207ec00841c5838a0b2c1648a4e8437018478583e9052a262c1138a8083f715248838b4d00b618520ecc0a105fd07165fc82d51469062604a91b7013a14340e24075817a428c0c4807503ba018405e8ec303f63afc720821b06660764760421b80c201d40ee81891c823b0c19985e3051a3b020fdc06100ea077476183391c810626030807503ba0a94762407580c201d425e80bd031245f417e8513012a07347ba8e6506720ccc0fd8f711ee630bc29b836521b21374335800b05f248b4310418980c20bf405e8095039a01d40c48e6503f7018405e8f7506720ccc7b88f7303b30d6c1c083f4831312f428982a880eb01847bc827500c3076405e8095039a07ec289823f0a92086c30a823d097a158403090f520c645f41b3812d00b6078417684dd06d2121403a818f01720c22030c561097a018430a85490a260bd404a84df06e60bb401c805b0b6a2d3407680930016062211ec26b043702f411f854903f6144c0ed81d9012a073412f90f516da418c8be8ec9037e04b40c7823d097a15840f0805b05da136c26e907d08b6086c4a4822b1519097e05e81d903b63b74722833906663b5c76c835b11d108fe0fd8513017a02540e6823f014209c417f825f097a0aa6154853685ff025417f425f83b2097c13842a985ea080426f82a884e3030411f419183223ff211fc1fb0a26076405e81cd047e0d9c138917d16b212f429b8307041a02a488e90d9185e0c267f68e87065e3f92183c09d0bb6297a17fc6ab041a14c404e837b0b22297a138c1fb0a2602f417a8095039a080413884bd09be14dc154c4fd072200ea138c23f04d7076412fc36716b108fe0fd851303b6076405e81cd047e45f412f84bd04d5097e05e823f22fa07ec28981db03b2073412f8ed7098e09ae29b8edd223a30ba12fc1d903b6097a11fc1fb03b6076405e82f5039a080411f8edf097a03fc26f8253808e13f211fc1db03b202f411f8ed706b63b741c08beb06623b6211fc1db03b2094a10bc613016107ee0ec81cf04e107168b084e30836297a05ec217017a371c1b38b7b055207140e881fa838b085c05e83671b8e0aa45bd83391cc902f617f823f042e073417e8513038a48cc13580bd127d0c1619c8f7485ff08fc10b84bd060e074417f8dc706ce3984154832f060a3d72183c23f097a085c73282ff1b8e0d9c154832f1ee60c1626e8d4485ff0734060901485fb0dc40e881dd1d7108fe10b823f1b8e0d9c5bd82a9066e3de40e88f6085533dc40e88f5a847f085c11f827503ba0a96761833d1c8109d67ba833d1cc908fe7bc81dd1d89085e0ec823f04ea371c0e7821684eb07640e68309247a)))) (q (q (q (ReplayFast.packedGroup 6 0xcc474f4165825e0a8c076816480d30b1c1628a068027453426e801300d107065838b13236a2cda0ccc38505cd05d61998f7c80770eac01d416f8006012206ec0dd063d05a68d683a51641058e21b8b2c82af04bc0cc414b802228741658a26823b0af450e411185620b2450d40cd81621662034d117212a01a2030c39102c1017e2188a5680af0f942ce403b81e20b92016c14b21fd004e0b7832080230b0c16782d11475001600280110ec6004c17a80110455004e00880050691004602f82f50026157c25e8005003200440e6802d019a1ddc01d90e8805b017c009802d034e1dda016c1cd002200b41b2811100ae0454664402d839a004c002801900be13d425e851305da01842b082f50abe02ec00884fb005a076c08e402d8436187c016411d88220ef45ae40cd8a26033430882e8819b0bd42b084bd068a021c876406185ea157c2b084bd07ea02b4867817502b9017e02b8013039a017c67a8b4502d2073c0e98cbe80bf004c2b0806106ca121402b8157002607340088005097a15842af893f09ea018402f811d05d602ec1b2801906ae14ac1ad81a502c60df438a812d063e0454066411d894a044408e41578e2201860098005039a24fc0c680570abe15840e0805f00e602c405d8b4505d601840ab833900c22d9c0b9835283b7121430f86ca8383073400881110a2604769198028819b0474245405f800a073449f81db0025015e00985610022015c06684db09be017a066c0130382178c876405f80be03320e0c1cd000a004c02b836706d2006413584f509f60bd42af8561097a069c14082710eee070401b83bd04521042135c3690483158424241db803206ba02bc06d002607341b38057168a036a02bc005002615840088369039a371c49f848506ae0d9c27a84fb0abe12f400c80570352076c1b1852b020e0df4170816300e60c1487740578502015c05880bb07d210441fc848b006e1844170405780ae0bb41fc80d680bf017c3bb422580e6089201dc4f70cda13cc2e8803b02c20b82052c1c916da137c0524229880216f410dc0b1054d085607682e0823b13e427a863b073e00dc172409d80ce0722002c0c1039a004c10d8011042a08a408e82f5013a0904392910b19f2137c02f829d052e001208ec11d05ea442c02f8046823b46dc08e423f8a560b9211ec4bf0162166a115c2870479086e143822b043608f60098011039a0602115c0c1042b073400880891991076e7c481cf1f8d015e17685bd00ae00dc1704181897a16bc77086170c22030a01bc2f1006600dc17e4175860a122a0b4cd3303b6331a0b2c0d70c01055e603823f05b2074c4f1401b898a1bf429b401380360d540e68013127d037e213860080d3037c19440618632073c0ed8ecc8027055c295801b00220734009806109924174006869f00360d540e681570d8609ac15789730502073400882e1029a068c173914306ae03b482e800f00161b0c11e825120f605a46e6849f064e10041158069135a1c1c4ba4069842a05d45af406182ae14ac1408069098e00440e682e705c203b400d81ab002647a4030919f001a44f418840698356004c0b28181039a0044170801b06aa00640ab85270a3e041c1828d53065a2fac034812282c7058c1ca89bd070e10cc22b89aa845b0d4438a422b80220ab411582908027055c2958d6f0356006c6e381570022073417382e1021e0d9c009822d055e0aaa1abd245045648121aac0c1011200440ab81cd19910abe31882ae863f037c193415780360d240ab80c0847b08f482e800b001e329c192423d8926125c4ea832482cb006c0d591e917a6076c18f41579ade006c11481ab0502006c8f483670027006c5e981cf1b8e004a098c5a9245d006e0b28157003600440e68e292216394c7198caf026105960ab90a10eee2fac00d81cd047a3ec40b2826b8026074c18f423d82ae1ddc8508beb026308f41b380618262076c0e9826b00c20cd473043539c82074c730434f851a00ca196c2e1048e053218fc31f1af20cec4bd429f81be0c8a0ffc55b016a25420abc01b02ae14ac0e68e29002204440f041578a2600440e682e1053e006c08882e7065a149c1a28549052e07d401082f502ae00cc146828882af18cc144815703fe09fa1a2c54903ea008417a866d072200ca196c4891c510c7e7718ee9066a391a18ccef51eb5018676081d31eb9006e00d8061002207342a1431387a204aa186c12b07aa3eaa184c12d172104c676781cf04d643e4720401b80c2006c3bb817d214a04b42a481f500420bd40988669155201cc1b0413180c2006c3bb817d214a00440e682e7050e0c2409890a10eee2fac096854903ea00845218107049615dc1018ded16b90c2600d80610eee07d401081cd02fa0dcc0a6430786ca0452182c50f05fb17e417642a9891616dc17640538b521ac200dc0610a56006a012c4371809006e0e6801100c20aa417e8549031a07d401084c90222290c36182e71ade417400d913d0016009408a842f06be11442b183810c66068c208805307ee354a029c59d00220ab41fd832509a2014c1158175171e2fdc5fc8bf3186a48da0bacb67016a02bc1ba405380a626b414889c680a72d9c78a804502ea1a0402942ff876a0ebc20842fd8a9207d401082f50cda1324289839100660ba614f82e08553018429581ab03fe) (ReplayFast.packedGroup 6 0x56e20589b7128e167428a858b01cf0b54073833706723ac209bc99f130903ee850825881ef00046a984050153057405480ad064500060dc81870372177407b8b591aa603ec0e6826303c607a412f8213040214cc132826b026e30bc8be838102b60d7c0f2909102ee0002100c287037303dc04880f70402251c04d85970a6a19cc16c8113050216745bf8261025e036461781b8840314d413181e304be2d6407b82010a660b642ce82ce8403078c6a981ab040209845f54187850e026a07bc0f704c6061a135c2d504ce3cc47a2833b1cb1098e8508d5304b309645f58493221d007e00f809a81ef03dc0c3c53502322d6207bc1b70a6a038c5ac406788b202440f980f7030e019a081c579053a162c0a941018202040c75b42578c1e184c061404584d6098c12b8f2080573a8c7798fad1f1e01140154085a4120364102808484c3475c3ff917e8407080c10341b983723c9c7fe82611fa50bde77980af1d450a766348c17046e279a08cc9470b460a72033c11921a2019a141c2371495007e0d5828323d1000600f80011d5202bc00f42ef93222e5411b8bb284b706ac14091e8846b0dfc1be80ab1aad029637f80a50a9e08d43684259a1422fac0e58eed040d06e60dc8f2104ce3f720dcc25904b63d1a0b8c7d702e104964e28bf1046e30fa02fc17d02f6101c12581b8804b049402f8025127208dc52c422b8406082a0b8c1cb040e08ac101415b84be070c109815b04ca1acc16a86f502e2039e74a833d2041038e07385070902038a175c38d073226aa073c48101ce141a174c3950726254216cc45f22fd029e053844e85ab410480b833b1d4d09fe13f8288859f0644132826324010b3617d830120210b26160858917ee312c11b89ca8427084c25c84b520410b065fc8c4d046e273215ecbab08662e9215dc431087a2ec215cd03b207e0f248094025804a30420bbc25702ee09941e18fd8855741ec0a441c58c76190c3238048832306440e28f9304ce3c220a7c015197501d603a80b3016a3912084c14f072a0a72032c065021105d615581751ccd0aae19583391cd10aa651a8bf108762fe214dc937138a10ec4e640a1853629840508a66854f253c4948955019e251214ec93d134224ca14dc29b15360b0c543429b85a20b2c53f406f9d4a01ba14ac08705d90a4626f85d484ef0394313405f824a10f402f417992fa0b140bc426b9fa6097479341c584ca2f320c8c1911ee906f60de802282930a540a44183838a2c8457e82cd13f504ae009868500fa18aa064c0c902560f4c0c142498bea021a06bc4c501ae183c29b42458aaa02c2115c24904fd08668848e7913120e344c8415983ee0562108c2d505922e6a0fec2f3069d076e7fc8ef301fa3d0a0ebc9812349074e11a81d282f346cc0bc8a5883a708cc4d941b3884610841b541618cda0582004c531001106be22183d6824310dc090419b8cae0ae20acc1d70365044604a81588057066c0154069822227da008c01100d1044616181108317062c0d741bba3a60ffa0c3c1870375072e0c3831c838315ec108413d827a1de2083c18b020d06c600281b08317004c00c41878c4600620b7c16b02dd00ae0158682830b0aec53b407d800a01f20b6c5730309053e0a7816d058e0b345114183878e0c4c80d416d972a0b4c51b414f94b630441628bb4826b032c014411f8b3a107c8cc40e781ce2e22071c0e30d5d03d605d81a480cf019c0e540c99f560c34878812a802714bc00940a5890227aa050c2c714e9020e292866906c20be4245407b80f6062a024c2a9006500b603480f48027004c01681a7050202fc0608b4d014203240b6402d802600b4009807b010619a436380488107020c0028a7521120014041801314ce01ec0c18049050a19c45398a61069629ba03dc16b00062d3409a404982d6000c87f9121055e0122009c52b038243d4002814f00260a0489380bf01822d3404f847f09da02945a4818710422b1c5748b3915b62c0c58782ef0b521624163846f0a82170c3ac87510eb61c7c367873f0dda17a417b91d1165a047c5008f351b2201ec592823b076603420c3c18715a62c2468c808913f1061e0a1818703a62bbc58a85a9070e2de20c3cacf030e41d2009c1c1029e13b4041800514c229d41448a6714e6162417982c703a629bc8a68671080a42bc84c905b002603047838ff283a716246068550829f053c1d181aa829f0704041800514c229d45338a73069629bc338814e8383020c002840f050e29bc5308a7514ce050c8ed86eb0e6e452489289e90f2229a206fcae103b62b4a034c0690b962c22067c2c103f902965838995167e0b1c0e0408595d60932041c219031a020c016c4df02d6000c5a6802c8107063410c80a5170e11148ef808305e603045a680bf00ba027c042802305e615841b1852b06d2041c04391c3048a033c06f41858ae20342041d0f5043203041b3855f014a06342b08773224e0014295847f0112020c17380b903a606141c38ae3157e09dc58341d383a62c0a10cd089043206347278a7a814b06341158285014908ae2f182199ad6063488d42118536093a041cafb04322b0203dc07b0106008a0b2c0ef02c9061610c818d042247dc4f8414f800a01f42b140a58cda053c0c291070a921c04880905900c202920edc2cd13e5074e7c88b38839f)) (q (ReplayFast.packedGroup 6 0x2fc05180c100f625e414081a9013e4224022808b223a004417380b88117422405f8013047248cc00f85df23ea028c5a6800501160da4064819f20f60664099408b9616022a03dc0c100f642d424986c303f6354a045c15315fa27ec1628ad680f742240608281035601ec044c25b1aa501ee00f870d0926422403d405d8af238d45704045a1b2096a016cdf502d22cb200fc02d0112007a016c1b7003f0304045801f050a00b40098505005a10046c481b9025500b6140801f8182022c00f40118022037a00fc3a3003e004c20685051b12030403680db08022d340a5401f9b120304206840b0802017403680db008a00b45a6801f0171011600981bd0bbe08e403680db017e42245a680a319c2007c04b90d3017204940468179008906f60d581b9a226354a0a5c01f1aa501765a680131b120004060806d1ade0b9c06d861f0c360fa483d81e100ba1a7c0cc40df8296037a06bc63b0c62035a0dbd117227906d600990890d0906ce06880a6834f195c2414187800a3c3a0a5c211029505de290804882eb01f480a82f5006504ce15580c8805b004401640938032008c099809282e325b44af8967048625720b7c00524390596002916c819f2b8456d89f3019e2b420aec95d12ce257c4b683f112d5056e56689f1157a033c5634157a00a2b6a0a9cafd200a2c6a0a8c4c5019905162978000826f194c30240b5816a0bda09ac52f0049040608082bb176a10dc5d7413387560342030c4f700c104960ba8f88806b26e401a40d581aa2bc208ec15104dd046600c80131049040e319822880c319b40304101857a2e9a07dcb39165a10ec50040f596122f3c59e40bd841a09c40968f0c805b00b405e814a81ab0b0c15b82d117a9032e08081da817b084401640b5816a02cc72640b793f2280c11b892a814b01f413890148133259c59a82371605025e128824f0196434a046c0691712047456940858c660712033c1350499017e099864b0e2900fe7948f7704d24002018c49f02ae03d2012c02b081e00ac0c38001007e14d4018802b03da079c1ad90a1185e10340e6818703ea051401282d700be359c3ba806703720f4c1e28f4080cf0a1c04b405f82a6397421e82ee804b0b8c88681f5004a051201fc02b081e000429a835b006200ac1b3827322fe07cc0bb807503ba30bc1c0818680630d94000402b8a6a00041b2802b098e00c40f681e70a0a0a2404d853300be09e401f8171011a081a02fc56b1cde357c0ff8d66807f09e412381ca806314d4000836506ce0d6c01590bd0a0a07cc8bf809b070206dc04d80a500ea03540188405015206ca018c0a5054e02f411982eb03a500ae00081cd00620d6c1b383650a6a00ac0f681e7050206ac2d7874102b6127c26d84dd06fa017c01f828b05c60454026867302c9017e6178af708161f640078251248d00fe71f80671d4e3bdc7e89037015e142c0da402b800200c41b2917f0a6a0d9c1ad8281098e073401581a9007e078c697840b010a30bc1b6917d00be26dc4b88067023204dc1a38fbd0cfe3fda042c085039603ec101824b01c60622042c06702323ff2015c1ab0b5e1d0424f84dd06fa00ac2058405090a1f64318800f23de09441dc81491cba2bdc0fc402b985e0644015405f928e45f410c402b805604044978a25046e2872018c5350002063414081a703460d9c1ad836503d22fac0de81e70062102c3398c2f061e05ac001801901320b5c02f808514610266205816b0006068c140818d05c6443405b8d6703820a640b78029080202641028226816f054c05b815c80632fac0de87d9001e040c16b804d049a30bc6b3803082071f6400782e3221a07c420283b904022bdc08181c3024a35cc1e38a0b1e75040e08182c8840300c468f812503f3040c0dc41f1985e00c468f8025804a0492018ce5d020600c20ded17f03e605dc0c4408d811a0b8a02fc53503ce07c40be817b080e071c171805f049608140de41e98346069c140838104b600d20f2c3811c9e08d206acffb1d0e03540d0892883bb064406a892e806b0df41bf804b0a9900c67538ef71fa23e4c05781f8805f00c401780351d8500c678480311d6d040608080d4828b40d47c78fcd207e05147a141c39d5e0cf482341b99e8e40f41e3903e836702940c4415d85ee05720bbc0e3036e0462092c12505820a6c154843b050505ce7f381731eed05767798f8f03f23f3207bc023014e08b200fcd51053d000638c801f20da0a1c00f80010e8212f427e84db09ba03dc0ee849f03ce056c27681f103da0ab40e689b72166019c1528b690b8e02cc0ba875316e2070c3a689850c0e179c2f581b51f8a0cac7e5415b897a1d0455b8208803f00040f381ed1aa603ec00f800103ce354c07d809b0002079c6a980fb03da06ac2cb816b23d247ac13e81dd02b6019c339822f01cd019e4db89470b1204da000c00120da0a1c29a800120da06a425e823909fa127c26e80b902ba019c08c8001097a13f424f8535047241b40d4815d00ce137405c8741034e08240db80e282bb000429a815d097a13f426e80b909b6127c3a08673023205948c6415d897a13f426e80f701721d0483681a7041207a40db84fd09b6137433980c3215206cc5ae84490236038a07bc02701ee0cac19c8c9881ef009c9138ca28003000407b8b590a6a04640ad866f20d5) (ReplayFast.packedGroup 6 0x6a41b284fb002600b422a9143005e00142af818b0ac2450c00b84550a5614bc0d4836509f6094c03980b1017605244ca8011029e3fac56b402f85ea0bcc17880db000a0b94034802f02ca061c059896d12b604c44af402f9a2a03f46e0402d831614ac297801703520d9427d855f0ac20634009802d008600bc0018cf501b600140ce8d4902b23632017c0130ac2157c27d8017035214bc295818b005a0d7c25e80b100e6020c27a8013003200bc2d9803701520b84002807512b100be037805102dd00b600c802f00460bfc1da841107c6117c0168073010603440788005019d00be86c835f06ca00bc208806b018900be224845f025600bc00283d9059a0f8c21784ed00d200c4156805b0322033a018c05500622cfc59c896d166604cc0a08693015e1bec2008080806315940188b2d16623db456c403181ca17a43ae8b37103e259c58786530272182c0a3815b07061d9c06380af0df2432c19f834101f20c5c33c4017897a157c2b080130032090400b800d002a0074297852b031603dc019836706b600c401c8005033a01a404580be807303ac08a4033802e00540098019003a00342af80f721b2062c12084fb0ac200cc05d80390c76086c5ae40398482005c019851f09f613d425e855f0ac2004c00c81fd009200e408184108067004c00c801d002a00342af80f70a5614bc009802d85e202a4170812b1b81005e00b852f048213ec27a84bd0abe158400980190a3e14ac0c5802d08220ef4019800b18020874188836b0e36059c065402d831614ac00b852f0482157c2b0802d04360b9c00882f505e2000c67a8005017a3602016c52b0a3e005c297824109ea12f42af801300320f6c1ad81a5007600fc05f8005033a1c54055802c807f00148d7403b8a5e12f427a835b002600641ed81a50a56005c120803b000a03ea01dc52f061e12f482e835b07ca14ac28f8017048213d42af8013017e1004173806f005a0144084803f02dd005e297855f0ac214ac0c5801700760d9c08d82150229020e0958d66802f062c295851f0a5e090427d84f5097a157c2b08013003210440d483bd005a00dc005801703920c44115845d02a202ec0648164807b04b408a40338a5e00b6009801909ea12f417682410abe15840c6802d00da0d9c0d480330a560d8c06d8031017602c4039821b0192060c1738149020205ca019c36700260064176845d017601cc049402d805a046c0168013003213d425e824109f6157c2b0803308220ef408a8037025e020c170403b8352117410d4033805a004c00c84f5097a0bb42af8561022a00cc0e3402d8026006427a84bd05da00b406f803b075e0f6c01181a9008100ee009801909ea12f417684fb0abe00f432385b50aee040c295830f004600ec068403d8ac213d425e855f0026006401e40df805a004c00c84f5097a090427d855f0ac210441de803d806e08fa016c013003213d425e82ed048213ec2af8561005a0fb401e8411077a032e1d882a3085100f625e8561002600642af84f507da0bb41d69087007a00ce097830f043500b601684f5048212f42b0801300320bb42af815707b60c3c1ad80050066032c0ce805f0e2a01cc06f415780260064176839b0802086c193831a805b004c00c84f5097a090427d855f0ac210441de80370a560904009800500d200b405a817082a7055c56940bf802600142978153017e0d9c05a8958817f178c751855f0ac2404c0b18773017d058e0a980051c2a157c2b081a90316058c05d80b10571054e2f18e15002600640bb815302d105de70a855f0ac205dc0b4c1690352347a0bbc5d9047905a681f8f431a3e099c88d81ed1ff1058e7c78cf12025022e8d7808a82c3192c31c856281e71764079415b967209dc5964155874a058c59c4153898a02dc12b40d58ce24402054c0d501522e6c57082b1171902a63018d65057e0b2c5c4409581524692014c0ed012a0bc40144093811e024a04ac153003e006404a815302a9025628f8527072201f404a4155803e0a1c714415385ae475a04ac1611cbd016e04a80f100b5053e56b858715c1052e2b084bd0026006401c808707e6140a09bcb3b029e0a42095c0050339006e262829322c209d400d4121825624fa05ec1f702b501ee09680ed00f502de33484bf0c1e14742af82170529028e0128292810b055478c4081962a0c54595406980d22804040840f1409020601989fb00d2280405b8a030ce244742428a07080a10bc223858713fa27fc2d385e9024204da019c01f1256102c5008395006501a623c80a3006727e400f892b028200cc50381a70e761bb42a889f2806700cc4f4801f12ed00ce05b8a0313f2088c39d86ed0e661b4c00f892b028201f43dd821f13e201a4502851d0a4a2b141568033010a0a344fe89f522f246f411d816b017900ce17a86690066020417c817d16d902de00f8557016d01a617a81d1200a17d403440a39402028c1ca8013125504ce32e8657167d03ce25f80f281b300cc13d80d8824b0bb41248cf88233118c08d40df825a06ca060c6330afd02fe197902481732054110811881470e4c501409f898e000204ec6170c2205da04bc097067a073a04bd03306663ac2046cea720820cd4814408b965a10ec59c401fa292007a03dc09d041d01166e483d51a01007e38c801f050e06d200fc1b5003e))) (q (q (ReplayFast.packedGroup 6 0x7c0018ab5055a2a5c010809b0d722a2c54285eb03361db437686ee80c301b4555806100a6169c0038aa5003e254409c8a850b162a5c162848e80c32a140308007154a01b4555840f1562007c4a88071156a195c16989b50b1a019c5578129073a2d443148343069a383c54f407180c2001c552840f156210fc00f895102722a5c7d38005058a1cc4538908b0136429c07084ce80c3001c552840f156210fc5458a8501a6018454b406d880a001c5528ab1087e2a148c28a9680cf04f41d481ae800f2a5c00f840b008a00842058ab1010e2ad400389ef01222a141638e75086604345574007810e2ad420580071561019600189ee80c343cc8468fa680bf018c0334023804605ec0dd40539532014c01c8ab280a7007c4a9402785c2000c16f4009803e008400482870775002600f8f190012009c02f4009803e01b40048053058e1bbc0a186eb0e6e47ec200882280a7007c036800512be0504582839900420a040298ae2804f007c0108f1905020014030806d000601a4032802709061ccc39d87550dda47445718b0509de01e2004c5bf00da00142c480090462259411b8b268013257c0a0800880db001404c40618cbe196c582405f800a03d202ec05d1e2d016e25e8d4480ab015405a815d12c5014624e849500a1015e769895e80ab05541f58b1a80a3140c00b84fc808f057c1be40398a5e008600f8020806303b402a4021927e00840188057000a067401080471c5224fc03e8a430ce2137c26d803900a1008602380571c5224fc010807d000a43b406a8563033a46940eb90cf22fa0e0404a804f06b60d8c083824707ee030488d804101ee03c40b640479c5224fc010807d1cbe011c093805a80af017c02b8e2880bf007c88d893f1c521b1c06a80051cd6299c050900514dd015e010807d0026147c49f805700c2016e1388285026d015e009893f0a3e12f403e90ed00fe43a426d80398eee09c4150827e8057005c0d5400995fe2c0c583895f020a2c12001c0870006186430d80091ade046a004c0090006186430d811a80130a1c0158003098a183c309801f003200e400481ab0102015a004c61306c614ac00481e900d900e660780030c36186429a801f0032016c0bd80ff011e00e202dc0ff1ec500ae00184c50c2614d400f80191b8e18542898e490ae60474039817d0355009e0138395072e2cd2001c02b00b6187c29582dd003e0454001812d0105016e08c802b8a56022c00f802b08c6016c30b80ff0106018c30a405b8116007c295802b00b603fc31085f50c2a020a02dc08b003e14ac015808d00320b6c308810f012601c41b3805b0a6201dc02f80848127022c00f852b005601f2046c52b003e022c0158d6f010e068c08c82db0149022e14380878a6a007c043400385b6000c65d40878a5638a2010c021000a02e2017c2e7005d020e03e820b20290196034813b0272257a001c00300c9006e001801a8103000c05b407f8006052a03bc003013901ce001812480e3000c06c40678006019a037c00301ad01b6001824480d7000c066405f8006037202dc0030301016600181d0808f000c02340578006030a02ac003228901460018086808b0ba44a783971561002600180088073000c0ef40078882001a016c02d1ad6063488d830b028900b66b5818d005a06840ca90bd1f5100b66b5818d005a065c85e8e72805b35ac0c690bd1d25009e8bd89688007007c17a802d202a01441438003004e2704012402d80720142001c01f000605ac17a8045005a000c0b581aa804f00b4001816b004e06ac028c01f00a1009e01382f30215009e01384c1003e00b417882f305ea0a1c1f28017128e177c27e824f09ba491a016c055003e0bd480a8027005a0f94012405580aa00e632586390071015685e8026805b34bc013c02d09da190431c8647003e009c0b08174804f009c03681ef01b5009e8478027005a000c276816b00a2486c0d54027805a13b4001816b05ea009c0d5814502410146001816b05ea01160c98120804f00b401380450676321a022c00303ee0114147802d09da0762022c00505e20bd40a2807e805b015c016804505ea0bc46c991ff1c06015467280591b8a009c0018d2300e21a3435981b124363552022c05b00a2011402ac06d0995011602a8005004e000c90d8d390a5e063c2ae83c1008a14d407940558a6a0152028c05b00be01440f9405f80da014406d402d80ae000c178812f05ea00140fb805f005a2af455f82b3056a01a43478acc805b017c016805705e204bc0f781130a6a038a02fc02d00ae017a016c1ad00ae000c0b582f1025e0bd406d800500da044c0f9806903ee048455e8abf0566371400f802d2029017e0288dc480af015c0a2805b803e000c0b582f50242005c80a40518352014202bc027051e35546918057000a0bc402d8e391a8236b412e805f05c618746cd8e2e80bf01b420981d480b7009c1478d551a4600147464057800a000c17882f504aa33946d68b8b01b6364c0f581f700ee2af202ac2f1025e044c071405185e6178c14440498bba015a021c5e31cbd00fe1b2811a807714a404f4039802e158a01bc097011900ce85e8000806345f427491a4805f00445ac4017805a0da400b402d802e06a41b280410316005c1af855f0ac2004c00c802d0e2a017c0968225014d00b6295852f002e) (ReplayFast.packedGroup 4 0x54000852f000e002c8b5802b02f6467c0bf804f00960004297800900be001c0008017055e00240018dab029a02a40c44009800214bc000852b0002001c0048017005d002600080090ce20d94242400986ce0014034800100260044173807500ae259a000c0090002007a004c01b0011007e00f801b004a002200dc01f0042006c000c0010a6a012200dc40b00361484335802100de131400c830302e9006e00d80218042131c88e835b026a028c29b91611dc200a4188800b005a01640288037000a0172016c32507024052014c021223a04d41b38047223a04d417380070042131c88e81350a6e102402886c3002206ac0c483fd2225008688e80011dc2013402d802e800f021c0108007005200b42ce40078816001a016c5dd005300e400f8024800f00e4019802d0052008473585350072000401d80070052007c09a858107ca1774339805300d614e43a340338066446a016c03920d900a6010803b003e0514297835b185e01140f280290059011e22f8115042a4552014c13f008d001e0038aa500c227bc0268ab100ce2abc00f8951152e019455a85e90052014c22682c7150900a60328ab500c227bc0148a8b003e01345588007154a01140c28a8480cb0184032406780c227bc077806708a2045a033c007154a01844f7804d1562)) (q (ReplayFast.packedGroup 3 0x149c28f801b002a0024001800d03464174106807b061237b4007d1f3000a0174073400d8042002c000851f002a002400781c9004e0034088400f800200248a18021001e006c0038549002600640df80410045003e0058001000e362c00f80150012000c009800f003a03a465d8111023e0ab414b812b1ace00140a940218002001c004851f002a35bc67c826d0055007e00a80012142144c09183630021006e1b38009002a00fc01380ed060d005629780008023002400890cf012a02b401840118002151c0218007002e002400180110d860014023805d1a9a039a008c001000e00ac00b828123d200d41ad8d528017) (ReplayFast.packedGroup 2 0x36001400c8001001200540018007002e002c1b58047001d002e0068001000e005c6b78088800b0d8c00a835b0022002c000800706be006400491430006005c00980051aa60c8c200803d247e018c02a4019850e001a006c01b0002001c00b82630002001c6c580170a92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26799 : (runProg 6 (evenMask 217) (s26799,get4 s26799 0) p26799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h96 h100 h102 h104 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26799 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,Z7729,(R u1 Z4 1)⟩,⟨Z1168,Z5084,Z1168,Z1168⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5741 u96 96),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3175,Z6608,Z3175,Z3175⟩⟩,⟨⟨(R u102 Z282 102),Z4444,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u92 (R u76 Z1428 76) 92),(R Z5228 u90 90),(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨Z2478,(R Z5964 u68 68),Z2478,Z2478⟩,⟨Z3351,(R Z6817 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z690,Z4684,Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5368 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u100 100),(R Z6126 u74 74),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3666,(R Z7040 u74 74),Z3666,Z3666⟩⟩,⟨⟨Z952,Z4810,Z952,Z952⟩,⟨(R Z2027 u104 104),(R Z5509 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,Z6306,Z2965,Z2965⟩,⟨Z3982,Z7251,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4298,Z7767,(R u65 Z31 65)⟩,⟨(R u24 Z1191 24),(R Z5110 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2327,Z5822,Z2327,Z2327⟩,⟨Z3226,Z6658,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z334 79),Z4502,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1491,Z5293,Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R Z6000 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R (R Z6863 u68 68) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z730 15),Z4724,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),Z5402,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6155 u74 74),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3724,(R (R Z7100 u74 74) u104 104),Z3724,Z3724⟩⟩,⟨⟨(R u24 Z989 24),(R Z4838 u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2104,(R Z5563 u90 90),Z2104,Z2104⟩,⟨(R Z3016 u90 90),Z6412,(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z4026,Z7345,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4344,(R Z7831 u104 104),(R (R Z87 u68 68) u74 74)⟩,⟨Z1259,Z5168,Z1259,Z1259⟩,⟨Z2364,Z5845,Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z6714 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4546 u96 96),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1510,Z5319,Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6036,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3521,Z6908,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z767 15),Z4769,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5418 u90 90),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u63 Z2826 63),Z6198,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3773,(R (R Z7152 u74 74) u104 104),Z3773,Z3773⟩⟩,⟨⟨Z1064,Z4880,Z1064,Z1064⟩,⟨Z2136,(R Z5604 u96 96),Z2136,Z2136⟩,⟨(R Z3092 u44 44),(R Z6506 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4134 u90 90),(R Z7446 u104 104),(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4392 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1298,(R Z5194 u90 90),Z1298,Z1298⟩,⟨Z2393,Z5865,Z2393,Z2393⟩,⟨(R u63 Z3272 63),(R Z6749 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5339 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2632 113),Z6086,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,Z6991,Z3596,Z3596⟩⟩,⟨⟨(R Z911 u90 90),Z4791,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u102 Z1959 102),(R Z5458 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u118 Z2896 118),Z6250,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3873,Z7199,Z3873,Z3873⟩⟩,⟨⟨Z1108,Z4900,Z1108,Z1108⟩,⟨(R u108 Z2173 108),Z5706,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6558,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩,⟨Z4180,Z7631,Z4180,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4256,Z7737,(R u1 Z18 1)⟩,⟨(R Z1177 u88 88),(R Z5088 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2280 108),(R Z5745 u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3200,Z6626,Z3200,Z3200⟩⟩,⟨⟨(R u102 Z288 102),Z4464,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R u92 (R Z1442 u90 90) 92) u96 96),(R Z5247 u96 96),(R (R u92 (R Z1442 u90 90) 92) u96 96),(R (R u92 (R Z1442 u90 90) 92) u96 96)⟩,⟨(R u49 Z2510 49),(R Z5972 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R Z6836 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z695,Z4694,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5372 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z6132 u74 74),Z2700,Z2700⟩,⟨Z3684,(R (R Z7046 u74 74) u104 104),Z3684,Z3684⟩⟩,⟨⟨Z967,(R Z4818 u90 90),Z967,Z967⟩,⟨(R u36 Z2036 36),(R (R Z5521 u90 90) u96 96),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2978,Z6314,Z2978,Z2978⟩,⟨Z3992,(R Z7258 u104 104),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4306,(R Z7781 u104 104),(R u1 Z37 1)⟩,⟨(R u24 Z1195 24),(R Z5116 u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2344,Z5827,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6670,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4522 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1497,Z5297,Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R Z6008 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z6870 u68 68),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z737 15),Z4751,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,Z5406,Z1817,Z1817⟩,⟨(R u118 Z2792 118),(R Z6166 u74 74),(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3742,(R Z7124 u74 74),Z3742,Z3742⟩⟩,⟨⟨(R u92 Z1011 92),Z4846,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2109,(R Z5569 u90 90),Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z6428,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4034,Z7359,Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4354,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1277,Z5174,Z1277,Z1277⟩,⟨(R u102 Z2379 102),Z5849,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3260 127),(R Z6722 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4622,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1514,Z5324,Z1514,Z1514⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6050,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3553,Z6921,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4776,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5427 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R Z6206 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3829,(R Z7159 u74 74),Z3829,Z3829⟩⟩,⟨⟨Z1074,Z4886,Z1074,Z1074⟩,⟨Z2144,Z5633,Z2144,Z2144⟩,⟨(R (R Z3096 u28 28) u44 44),Z6530,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨Z4142,Z7458,Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4404 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1308,Z5200,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5872,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6755 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4658,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5348,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6092,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z6998,Z3616,Z3616⟩⟩,⟨⟨(R Z915 u90 90),Z4796,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5463 u96 96),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u49 Z2921 49),Z6260,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3877,Z7218,Z3877,Z3877⟩⟩,⟨⟨(R u118 Z1112 118),Z5057,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2187 u74 74),(R Z5728 u96 96),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u63 Z3127 63),Z6567,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4188,Z7694,Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4264,(R Z7748 u104 104),(R u65 Z22 65)⟩,⟨(R u24 Z1183 24),Z5095,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5749 u96 96),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u118 Z3212 118),(R Z6632 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u102 Z293 102),Z4482,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1469,(R Z5262 u96 96),Z1469,Z1469⟩,⟨(R u49 Z2524 49),(R Z5988 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z6844 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z717,Z4704,Z717,Z717⟩,⟨(R Z1762 u100 100),Z5394,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6138 u74 74),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3699,(R Z7052 u74 74),Z3699,Z3699⟩⟩,⟨⟨Z973,(R Z4822 u90 90),Z973,Z973⟩,⟨Z2040,(R (R Z5536 u90 90) u96 96),Z2040,Z2040⟩,⟨Z2992,Z6334,Z2992,Z2992⟩,⟨Z4000,(R Z7275 u104 104),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4314 u90 90),Z7793,(R u1 Z41 1)⟩,⟨(R u24 Z1199 24),Z5137,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2349,Z5833,Z2349,Z2349⟩,⟨(R u127 Z3248 127),Z6691,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z366,(R Z4530 u96 96),Z366,Z366⟩,⟨Z1502,Z5307,Z1502,Z1502⟩,⟨(R u49 Z2543 49),(R Z6019 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,(R Z6882 u68 68),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z750 79),Z4756,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1824 36),Z5410,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6172,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3759,(R (R Z7130 u74 74) u104 104),Z3759,Z3759⟩⟩,⟨⟨Z1045,(R Z4854 u96 96),Z1045,Z1045⟩,⟨Z2121,(R Z5580 u90 90),Z2121,Z2121⟩,⟨(R u127 Z3050 127),Z6440,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4042,Z7387,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4362,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1285 u90 90),Z5178,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2383 102),Z5854,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R Z6730 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4630,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1518,(R Z5328 u90 90),Z1518,Z1518⟩,⟨Z2594,Z6062,Z2594,Z2594⟩,⟨Z3574,(R Z6939 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4781,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5431,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2850 127),Z6218,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3858,Z7177,Z3858,Z3858⟩⟩,⟨⟨(R u24 Z1078 24),Z4890,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2154,(R Z5659 u96 96),Z2154,Z2154⟩,⟨(R u92 Z3106 92),Z6536,(R u92 Z3106 92),(R u92 Z3106 92)⟩,⟨Z4162,(R Z7473 u104 104),Z4162,Z4162⟩⟩⟩,⟨⟨⟨Z268,(R Z4412 u90 90),Z268,Z268⟩,⟨(R Z1362 u28 28),Z5205,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5939,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6768 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4668,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5352 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2667 36),(R Z6102 u74 74),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3632,(R Z7016 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z935,Z4800,Z935,Z935⟩,⟨Z1989,Z5489,Z1989,Z1989⟩,⟨(R u113 Z2946 113),Z6272,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3881,Z7238,Z3881,Z3881⟩⟩,⟨⟨(R u118 Z1122 118),Z5073,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R Z2211 u44 44),(R Z5733 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3152 127),Z6580,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4202,Z7702,Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4288,Z7755,(R u65 Z26 65)⟩,⟨(R u24 Z1187 24),(R Z5102 u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2304,Z5817,Z2304,Z2304⟩,⟨(R u118 Z3220 118),(R Z6642 u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z309 15),Z4490,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1479,(R Z5266 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R Z5994 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z6850 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R Z721 u80 80),Z4712,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1782,Z5398,Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R Z6146 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R Z7067 u74 74),Z3716,Z3716⟩⟩,⟨⟨Z980,(R Z4827 u96 96),Z980,Z980⟩,⟨Z2050,(R (R Z5540 u90 90) u96 96),Z2050,Z2050⟩,⟨Z3012,Z6348,Z3012,Z3012⟩,⟨Z4018,Z7296,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,Z7816,(R u1 Z45 1)⟩,⟨(R u24 Z1203 24),(R Z5145 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2355,Z5838,Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z6706,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z4538 u96 96),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1506,(R Z5313 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2550 49),(R Z6028 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,Z6902,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z760 15),Z4764,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1831 36),Z5414,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2806,Z6190,Z2806,Z2806⟩,⟨Z3763,(R Z7139 u74 74),Z3763,Z3763⟩⟩,⟨⟨Z1052,(R Z4858 u96 96),Z1052,Z1052⟩,⟨Z2131,(R Z5585 u90 90),Z2131,Z2131⟩,⟨(R u127 Z3062 127),Z6496,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4122,Z7440,Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4372 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1294,Z5187,Z1294,Z1294⟩,⟨(R u102 Z2389 102),Z5858,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3268 63),(R (R (R Z6741 u68 68) u74 74) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4638,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1535,(R Z5335 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2621 113),Z6070,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,Z6983,Z3589,Z3589⟩⟩,⟨⟨Z885,(R Z4785 u90 90),Z885,Z885⟩,⟨(R u102 Z1955 102),(R Z5443 u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u24 Z2866 24),Z6230,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3863,Z7191,Z3863,Z3863⟩⟩,⟨⟨(R u24 Z1087 24),Z4896,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 Z2163 108),Z5688,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3111 108),Z6546,(R u108 Z3111 108),(R u108 Z3111 108)⟩,⟨Z4169,Z7596,Z4169,Z4169⟩⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z4426 u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u92 Z1369 92),Z5219,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2454,(R Z5956 u68 68),Z2454,Z2454⟩,⟨Z3323,(R Z6783 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),Z4676,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,Z5362,Z1659,Z1659⟩,⟨Z2686,(R Z6110 u74 74),Z2686,Z2686⟩,⟨Z3654,Z7023,Z3654,Z3654⟩⟩,⟨⟨Z948,Z4806,Z948,Z948⟩,⟨Z2015,Z5503,Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6290,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3886,Z7245,Z3886,Z3886⟩⟩,⟨⟨(R u24 Z1133 24),(R Z5077 u96 96),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 Z2223 108),(R Z5737 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),Z6592,(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4234,(R Z7714 u104 104),Z4234,Z4234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4250,Z7731,(R u1 Z8 1)⟩,⟨Z1171,Z5085,Z1171,Z1171⟩,⟨(R u108 Z2274 108),(R Z5742 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,Z6618,Z3177,Z3177⟩⟩,⟨⟨Z284,Z4448,Z284,Z284⟩,⟨(R u92 Z1429 92),(R Z5229 u90 90),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2479 u44 44),(R Z5966 u68 68),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3352,(R Z6829 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z691,Z4688,Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5369 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2697 u100 100),(R Z6127 u74 74),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3668,(R Z7042 u74 74),Z3668,Z3668⟩⟩,⟨⟨Z964,Z4811,Z964,Z964⟩,⟨(R Z2028 u104 104),(R (R Z5510 u90 90) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2966,Z6308,Z2966,Z2966⟩,⟨Z3986,Z7253,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4300,(R Z7776 u104 104),(R u65 Z34 65)⟩,⟨(R u24 Z1192 24),(R Z5111 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2338,Z5824,Z2338,Z2338⟩,⟨(R u63 Z3233 63),Z6659,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4508,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1494,Z5294,Z1494,Z1494⟩,⟨(R u113 Z2533 113),(R (R Z6002 u68 68) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R (R Z6865 u68 68) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),Z4726,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),Z5403,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z6158 u74 74),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3733,(R Z7104 u74 74),Z3733,Z3733⟩⟩,⟨⟨(R u92 Z998 92),Z4842,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2105,(R Z5566 u90 90),Z2105,Z2105⟩,⟨(R Z3017 u90 90),Z6416,(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨Z4028,Z7349,Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z88,Z4346,Z7839,Z88⟩,⟨Z1260,Z5169,Z1260,Z1260⟩,⟨Z2367,Z5846,Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z6716 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z406,(R Z4548 u96 96),Z406,Z406⟩,⟨Z1511,Z5320,Z1511,Z1511⟩,⟨(R u113 Z2571 113),Z6038,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3524,(R Z6910 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z768 15),(R Z4770 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R Z5419 u90 90),Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z6200,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3774,(R (R Z7154 u74 74) u104 104),Z3774,Z3774⟩⟩,⟨⟨Z1070,Z4882,Z1070,Z1070⟩,⟨Z2141,(R Z5605 u96 96),Z2141,Z2141⟩,⟨(R Z3093 u28 28),Z6512,(R Z3093 u28 28),(R Z3093 u28 28)⟩,⟨(R Z4136 u90 90),Z7450,(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4396 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1305,Z5195,Z1305,Z1305⟩,⟨(R u102 Z2394 102),Z5866,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3273 63),(R Z6751 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4650,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5341 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),Z6087,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z6992,Z3613,Z3613⟩⟩,⟨⟨(R Z912 u90 90),Z4792,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5460 u96 96),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6252,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3874,Z7201,Z3874,Z3874⟩⟩,⟨⟨(R u118 Z1109 118),Z4901,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u108 Z2174 108),(R Z5725 u96 96),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6559,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩,⟨Z4182,Z7688,Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4258 u90 90),Z7738,(R u65 Z19 65)⟩,⟨(R Z1179 u88 88),Z5089,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5746 u96 96),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3201 u54 54),Z6627,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u102 Z289 102),Z4468,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1447,Z5255,Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z5978 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3376,(R Z6839 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z696,Z4696,Z696,Z696⟩,⟨Z1712,Z5390,Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R Z6134 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,(R Z7047 u74 74),Z3686,Z3686⟩⟩,⟨⟨Z969,(R Z4819 u90 90),Z969,Z969⟩,⟨(R u36 Z2037 36),(R Z5525 u90 90),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2981,Z6318,Z2981,Z2981⟩,⟨(R Z3994 u90 90),Z7262,(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4308,Z7783,(R u1 Z38 1)⟩,⟨(R u24 Z1196 24),Z5120,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2345,Z5828,Z2345,Z2345⟩,⟨(R u63 Z3239 63),Z6671,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4524 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1499,Z5300,Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R Z6015 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z6871 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),Z4752,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1819 36),Z5407,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z6167 u74 74),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3746,(R Z7127 u74 74),Z3746,Z3746⟩⟩,⟨⟨(R (R Z1019 u68 68) u88 88),(R Z4851 u96 96),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2110,(R Z5571 u90 90),Z2110,Z2110⟩,⟨(R u63 Z3037 63),Z6434,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4036,Z7361,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4356,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1280,Z5175,Z1280,Z1280⟩,⟨Z2380,Z5850,Z2380,Z2380⟩,⟨(R u127 Z3261 127),(R (R Z6724 u68 68) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4624,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1515,Z5325,Z1515,Z1515⟩,⟨(R u113 Z2575 113),Z6052,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3555,Z6935,Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4777,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z5428 u90 90),Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6208 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3830,(R Z7162 u74 74),Z3830,Z3830⟩⟩,⟨⟨Z1075,Z4887,Z1075,Z1075⟩,⟨Z2145,Z5634,Z2145,Z2145⟩,⟨(R (R Z3097 u28 28) u44 44),Z6532,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨(R Z4146 u96 96),Z7460,(R Z4146 u96 96),(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨Z244,(R Z4406 u90 90),Z244,Z244⟩,⟨Z1341,Z5201,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5883 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R (R Z6757 u68 68) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4660,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5349,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,Z6098,Z2645,Z2645⟩,⟨Z3618,Z7000,Z3618,Z3618⟩⟩,⟨⟨Z917,Z4797,Z917,Z917⟩,⟨(R (R u102 Z1972 102) u104 104),Z5485,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2932 49),Z6264,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3878,(R Z7220 u104 104),Z3878,Z3878⟩⟩,⟨⟨Z1119,(R Z5062 u96 96),Z1119,Z1119⟩,⟨Z2203,(R Z5729 u96 96),Z2203,Z2203⟩,⟨(R u63 Z3128 63),Z6568,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4190,Z7696,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4266,(R Z7750 u104 104),(R u65 Z23 65)⟩,⟨(R u24 Z1184 24),Z5098,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2295,(R Z5750 u96 96),Z2295,Z2295⟩,⟨(R u118 Z3214 118),(R Z6637 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z294,Z4484,Z294,Z294⟩,⟨Z1470,(R Z5263 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R Z5990 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R Z6845 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4706,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1765,Z5395,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6140 u74 74),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3701,(R Z7057 u74 74),Z3701,Z3701⟩⟩,⟨⟨Z974,(R Z4823 u90 90),Z974,Z974⟩,⟨(R u36 Z2047 36),(R (R Z5537 u90 90) u96 96),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2997,Z6338,Z2997,Z2997⟩,⟨Z4002,(R Z7277 u104 104),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4316 u90 90),Z7795,(R u1 Z42 1)⟩,⟨(R u24 Z1200 24),(R Z5140 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2351,Z5834,Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z6692,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4532 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1503,Z5310,Z1503,Z1503⟩,⟨(R u49 Z2544 49),(R Z6020 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,(R Z6884 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),(R Z4757 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1825 36),Z5411,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6174,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,⟨Z3760,(R Z7131 u74 74),Z3760,Z3760⟩⟩,⟨⟨Z1046,(R Z4855 u96 96),Z1046,Z1046⟩,⟨Z2122,(R Z5581 u90 90),Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6446,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4044,Z7412,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4364,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1286 u90 90),Z5179,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2384,Z5855,Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R (R Z6731 u68 68) u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z478,Z4632,Z478,Z478⟩,⟨Z1519,(R (R Z5329 u90 90) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2597 49),Z6064,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,Z6943,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4782,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5432 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2852 127),Z6220,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3859,(R Z7181 u104 104),Z3859,Z3859⟩⟩,⟨⟨(R u24 Z1079 24),Z4891,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2155,(R Z5660 u96 96),Z2155,Z2155⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6538,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩,⟨Z4164,(R Z7581 u104 104),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4418 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1363 u28 28),Z5206,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5942,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3316 u96 96),(R Z6769 u68 68),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z657 79),Z4670,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5356,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2678,(R Z6104 u74 74),Z2678,Z2678⟩,⟨Z3637,(R Z7018 u104 104),Z3637,Z3637⟩⟩,⟨⟨Z939,Z4801,Z939,Z939⟩,⟨Z1993,Z5491,Z1993,Z1993⟩,⟨(R u113 Z2947 113),Z6280,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3882,Z7239,Z3882,Z3882⟩⟩,⟨⟨(R Z1123 u88 88),(R Z5074 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2212 u44 44),(R Z5734 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z6588,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4206,Z7704,Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4292,Z7758,(R u65 Z27 65)⟩,⟨(R u24 Z1188 24),(R Z5103 u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2312,Z5818,Z2312,Z2312⟩,⟨(R u118 Z3221 118),(R Z6644 u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4492,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1480,(R Z5267 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z5996 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R Z6852 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4716,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1808,Z5399,Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z6147 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3718,(R Z7096 u74 74),Z3718,Z3718⟩⟩,⟨⟨(R u24 Z982 24),Z4832,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2054 u38 38),(R (R Z5541 u90 90) u96 96),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3013 u90 90),Z6406,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z4020,Z7321,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4326 u96 96),(R Z7819 u104 104),(R u65 Z67 65)⟩,⟨Z1235,(R Z5147 u96 96),Z1235,Z1235⟩,⟨Z2358,Z5839,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z6707,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z4540 u96 96),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1507,Z5314,Z1507,Z1507⟩,⟨(R u49 Z2551 49),(R Z6030 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,Z6904,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z761 15),Z4765,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),Z5415,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2814 63),Z6192,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3764,(R Z7144 u74 74),Z3764,Z3764⟩⟩,⟨⟨Z1053,Z4877,Z1053,Z1053⟩,⟨Z2133,(R Z5587 u96 96),Z2133,Z2133⟩,⟨(R u127 Z3063 127),Z6500,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4126,Z7441,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4376 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1295,Z5189,Z1295,Z1295⟩,⟨Z2390,Z5859,Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R (R Z6742 u68 68) u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z484,Z4640,Z484,Z484⟩,⟨Z1536,(R Z5336 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2622 113),(R Z6074 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3591,Z6984,Z3591,Z3591⟩⟩,⟨⟨Z887,Z4786,Z887,Z887⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5450,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u24 Z2878 24),Z6232,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3864,Z7192,Z3864,Z3864⟩⟩,⟨⟨(R u24 Z1088 24),Z4897,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2164 108),Z5689,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u92 Z3112 92),Z6548,(R u92 Z3112 92),(R u92 Z3112 92)⟩,⟨Z4170,Z7604,Z4170,Z4170⟩⟩⟩,⟨⟨⟨Z275,(R Z4428 u96 96),Z275,Z275⟩,⟨(R u92 Z1371 92),Z5221,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2475 u44 44),(R (R Z5958 u68 68) u74 74),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,(R Z6784 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z671,Z4678,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5365 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2691,(R Z6112 u74 74),Z2691,Z2691⟩,⟨Z3656,Z7033,Z3656,Z3656⟩⟩,⟨⟨Z949,Z4807,Z949,Z949⟩,⟨Z2016,Z5505,Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z6292,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3946,Z7247,Z3946,Z3946⟩⟩,⟨⟨(R u24 Z1135 24),Z5081,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R Z2241 u75 75),(R Z5738 u96 96),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u127 Z3164 127),Z6599,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4238,(R Z7715 u104 104),Z4238,Z4238⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4252,(R Z7734 u104 104),(R u1 Z12 1)⟩,⟨Z1174,Z5086,Z1174,Z1174⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5743 u96 96),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3198 u54 54),Z6619,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u102 Z286 102),Z4456,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R Z5232 u90 90),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5968 u68 68),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3357,(R Z6830 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z692,Z4690,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5370 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u100 100),(R Z6128 u74 74),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3680,(R Z7043 u74 74),Z3680,Z3680⟩⟩,⟨⟨Z965,Z4812,Z965,Z965⟩,⟨Z2029,(R Z5514 u90 90),Z2029,Z2029⟩,⟨Z2976,Z6310,Z2976,Z2976⟩,⟨Z3988,Z7254,Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z35,Z4302,(R Z7778 u104 104),Z35⟩,⟨(R u24 Z1193 24),(R Z5112 u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2342,Z5825,Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z6663,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4510,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1495,Z5295,Z1495,Z1495⟩,⟨(R u113 Z2534 113),(R (R Z6004 u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R (R Z6866 u68 68) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z734 15),Z4728,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1814 u100 100),Z5404,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 Z2790 118),(R Z6159 u74 74),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3735,(R Z7106 u74 74),Z3735,Z3735⟩⟩,⟨⟨Z1000,Z4843,Z1000,Z1000⟩,⟨Z2107,(R Z5567 u90 90),Z2107,Z2107⟩,⟨Z3018,Z6420,Z3018,Z3018⟩,⟨Z4030,Z7352,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4348,Z7841,(R u1 Z91 1)⟩,⟨Z1273,Z5172,Z1273,Z1273⟩,⟨(R Z2370 u38 38),Z5847,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3258 127),(R Z6720 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4550 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1512,Z5321,Z1512,Z1512⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6040,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3525,Z6914,Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4772,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R (R Z5420 u90 90) u96 96),Z1885,Z1885⟩,⟨(R u127 Z2837 127),Z6202,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3823,(R (R Z7155 u74 74) u104 104),Z3823,Z3823⟩⟩,⟨⟨Z1071,Z4884,Z1071,Z1071⟩,⟨Z2142,(R Z5607 u96 96),Z2142,Z2142⟩,⟨(R (R Z3094 u28 28) u44 44),Z6522,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨Z4138,Z7452,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4398 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1306,Z5196,Z1306,Z1306⟩,⟨Z2397,Z5869,Z2397,Z2397⟩,⟨(R u63 Z3274 63),(R Z6753 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4652,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u96 96),Z5345,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2634 113),Z6090,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z6994 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z913,Z4793,Z913,Z913⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5461 u96 96),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨Z2912,Z6254,Z2912,Z2912⟩,⟨Z3875,Z7216,Z3875,Z3875⟩⟩,⟨⟨Z1110,Z4902,Z1110,Z1110⟩,⟨(R u108 Z2176 108),(R Z5726 u96 96),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3124,Z6560,Z3124,Z3124⟩,⟨Z4184,(R Z7690 u104 104),Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4260 u90 90),Z7740,(R u65 Z20 65)⟩,⟨(R Z1180 u88 88),Z5090,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5747 u96 96),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3203 u54 54),Z6628,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z290,(R Z4470 u96 96),Z290,Z290⟩,⟨Z1452,(R Z5260 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z5980 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R (R Z6841 u68 68) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z697,Z4698,Z697,Z697⟩,⟨(R Z1737 u38 38),Z5392,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6135 u74 74),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3690,(R Z7049 u74 74),Z3690,Z3690⟩⟩,⟨⟨Z970,(R Z4820 u90 90),Z970,Z970⟩,⟨Z2038,(R Z5531 u90 90),Z2038,Z2038⟩,⟨Z2984,(R Z6322 u104 104),Z2984,Z2984⟩,⟨(R Z3996 u90 90),Z7264,(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4310,Z7784,(R u1 Z39 1)⟩,⟨(R u24 Z1197 24),(R Z5127 u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2347,Z5831,Z2347,Z2347⟩,⟨(R u63 Z3242 63),Z6672,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4526 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1500,Z5303,Z1500,Z1500⟩,⟨(R u113 Z2538 113),(R Z6016 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z6873 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),Z4753,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1821 36),Z5408,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 Z2794 118),(R Z6168 u74 74),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3756,(R Z7128 u74 74),Z3756,Z3756⟩⟩,⟨⟨Z1023,(R Z4852 u96 96),Z1023,Z1023⟩,⟨Z2115,(R Z5573 u90 90),Z2115,Z2115⟩,⟨(R u127 Z3045 127),Z6438,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4038,(R Z7379 u104 104),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4358,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1282 u90 90),Z5176,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2381,Z5851,Z2381,Z2381⟩,⟨(R u127 Z3262 127),(R Z6727 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4626,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,Z5326,Z1516,Z1516⟩,⟨(R u113 Z2576 113),Z6058,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3557,Z6936,Z3557,Z3557⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4778,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1899 102),(R Z5429 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),Z6210,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3847,(R Z7169 u74 74),Z3847,Z3847⟩⟩,⟨⟨Z1076,Z4888,Z1076,Z1076⟩,⟨Z2146,Z5640,Z2146,Z2146⟩,⟨(R u92 Z3101 92),Z6534,(R u92 Z3101 92),(R u92 Z3101 92)⟩,⟨(R Z4148 u96 96),(R Z7470 u104 104),(R Z4148 u96 96),(R Z4148 u96 96)⟩⟩⟩,⟨⟨⟨Z247,(R Z4408 u90 90),Z247,Z247⟩,⟨Z1355,Z5202,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5915,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6761 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4662,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5350,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,Z6099,Z2647,Z2647⟩,⟨Z3619,Z7006,Z3619,Z3619⟩⟩,⟨⟨Z922,Z4798,Z922,Z922⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z6268 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3879,Z7224,Z3879,Z3879⟩⟩,⟨⟨(R u118 Z1120 118),Z5066,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2209,(R Z5730 u96 96),Z2209,Z2209⟩,⟨(R u63 Z3140 63),(R Z6574 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4194,(R Z7698 u104 104),Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4270 u96 96),(R Z7751 u104 104),(R u65 Z24 65)⟩,⟨(R u24 Z1185 24),Z5099,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2300,(R Z5751 u96 96),Z2300,Z2300⟩,⟨Z3215,(R Z6638 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z300,Z4486,Z300,Z300⟩,⟨Z1471,(R Z5264 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z5991 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z6847 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4708,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u36 Z1770 36),Z5396,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2738 113),(R (R Z6142 u74 74) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R Z7058 u74 74),Z3703,Z3703⟩⟩,⟨⟨(R u24 Z976 24),(R Z4824 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u36 Z2048 36),(R (R Z5538 u90 90) u96 96),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3002,Z6339,Z3002,Z3002⟩,⟨(R Z4006 u96 96),Z7279,(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R Z7799 u104 104),(R u1 Z43 1)⟩,⟨(R u24 Z1201 24),(R Z5141 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2352,Z5835,Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z6698,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4534 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1504,Z5311,Z1504,Z1504⟩,⟨(R u49 Z2545 49),(R Z6026 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R Z6886 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z755 79),Z4760,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1828 36),Z5412,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6182,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3761,(R Z7133 u74 74),Z3761,Z3761⟩⟩,⟨⟨Z1048,(R Z4856 u96 96),Z1048,Z1048⟩,⟨Z2125,(R Z5583 u90 90),Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z6448,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4046,Z7434,Z4046,Z4046⟩⟩⟩,⟨⟨⟨Z194,Z4366,Z194,Z194⟩,⟨Z1287,Z5183,Z1287,Z1287⟩,⟨(R u102 Z2385 102),Z5856,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3266 63),(R (R Z6735 u68 68) u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4634,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1520,(R Z5332 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2598 49),Z6066,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,Z6945,Z3578,Z3578⟩⟩,⟨⟨Z864,Z4783,Z864,Z864⟩,⟨Z1911,Z5439,Z1911,Z1911⟩,⟨Z2855,Z6222,Z2855,Z2855⟩,⟨Z3860,Z7185,Z3860,Z3860⟩⟩,⟨⟨Z1081,Z4892,Z1081,Z1081⟩,⟨Z2156,(R Z5662 u96 96),Z2156,Z2156⟩,⟨(R u108 Z3109 108),Z6540,(R u108 Z3109 108),(R u108 Z3109 108)⟩,⟨Z4166,Z7584,Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4420 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1364 u28 28),Z5207,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5954 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z6776 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),Z4672,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5359,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2680,(R Z6106 u74 74),Z2680,Z2680⟩,⟨Z3639,(R Z7019 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z940,(R Z4802 u96 96),Z940,Z940⟩,⟨Z2001,Z5495,Z2001,Z2001⟩,⟨(R u113 Z2952 113),Z6282,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3883,(R Z7241 u104 104),Z3883,Z3883⟩⟩,⟨⟨Z1129,Z5075,Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R Z5735 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),Z6590,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4210 u96 96),Z7708,(R Z4210 u96 96),(R Z4210 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4296,Z7763,(R u65 Z28 65)⟩,⟨(R u24 Z1189 24),(R (R Z5104 u90 90) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2318,Z5819,Z2318,Z2318⟩,⟨Z3222,(R Z6649 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z328 79),Z4494,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1481,Z5288,Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R Z5998 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z6853 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),Z4718,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,Z5400,Z1809,Z1809⟩,⟨(R u118 Z2781 118),(R Z6148 u74 74),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3719,(R Z7097 u74 74),Z3719,Z3719⟩⟩,⟨⟨(R u24 Z983 24),Z4834,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2083,(R Z5559 u90 90),Z2083,Z2083⟩,⟨(R Z3014 u90 90),Z6408,(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z4022,Z7343,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4328 u96 96),(R Z7822 u104 104),(R u65 Z68 65)⟩,⟨Z1236,Z5165,Z1236,Z1236⟩,⟨Z2360,Z5843,Z2360,Z2360⟩,⟨(R u127 Z3254 127),Z6708,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4542 u96 96),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1508,Z5315,Z1508,Z1508⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6032 u74 74),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3517,Z6906,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z762 15),Z4767,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1837 36),Z5416,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2815 63),Z6194,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3765,(R Z7146 u74 74),Z3765,Z3765⟩⟩,⟨⟨Z1057,Z4878,Z1057,Z1057⟩,⟨Z2134,(R Z5601 u96 96),Z2134,Z2134⟩,⟨Z3068,Z6502,Z3068,Z3068⟩,⟨Z4128,Z7443,Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4378 u90 90) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1296,Z5191,Z1296,Z1296⟩,⟨(R u102 Z2391 102),Z5863,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3270 63),(R (R Z6747 u68 68) u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4644,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1546,(R Z5337 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2623 113),(R Z6076 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3593,(R Z6985 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z888,Z4787,Z888,Z888⟩,⟨(R u102 Z1957 102),(R Z5456 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2880 u54 54),Z6242,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3866,Z7193,Z3866,Z3866⟩⟩,⟨⟨(R u24 Z1090 24),Z4898,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2165 108),Z5693,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6553,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩,⟨Z4172,(R Z7617 u104 104),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4438,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u92 Z1376 92),(R Z5222 u90 90),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2476 u44 44),(R (R Z5959 u68 68) u74 74),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,(R (R Z6786 u68 68) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z688,Z4680,Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5366 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u100 100),(R Z6118 u74 74),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3661,Z7035,Z3661,Z3661⟩⟩,⟨⟨Z950,Z4808,Z950,Z950⟩,⟨(R Z2024 u104 104),Z5506,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6298,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3978,Z7248,Z3978,Z3978⟩⟩,⟨⟨Z1142,Z5082,Z1142,Z1142⟩,⟨(R u108 Z2269 108),(R Z5739 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3165 127),Z6600,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4240,(R Z7717 u104 104),Z4240,Z4240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4254,Z7735,(R u1 Z15 1)⟩,⟨(R Z1176 u88 88),Z5087,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5744 u96 96),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3199 u54 54),Z6620,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z287,Z4458,Z287,Z287⟩,⟨(R u92 (R u76 Z1440 76) 92),(R Z5234 u90 90),(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨(R u49 Z2509 49),(R Z5970 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,(R (R Z6832 u68 68) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z694,Z4692,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5371 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2699 u100 100),(R Z6130 u74 74),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3683,(R Z7044 u74 74),Z3683,Z3683⟩⟩,⟨⟨Z966,(R (R Z4815 u90 90) u96 96),Z966,Z966⟩,⟨(R u36 Z2035 36),(R Z5518 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2977,Z6312,Z2977,Z2977⟩,⟨Z3990,Z7256,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4304,(R Z7779 u104 104),(R u1 Z36 1)⟩,⟨(R u24 Z1194 24),(R Z5114 u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2343,Z5826,Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z6664,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4512,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1496,Z5296,Z1496,Z1496⟩,⟨(R u113 Z2535 113),(R Z6006 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R (R Z6868 u68 68) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z735 15),Z4732,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),Z5405,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6160 u74 74),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3739,(R (R Z7121 u74 74) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u92 Z1005 92),Z4845,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2108,(R Z5568 u90 90),Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z6426,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4032,Z7356,Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4350,Z7850,(R u1 Z92 1)⟩,⟨Z1274,Z5173,Z1274,Z1274⟩,⟨(R u102 Z2376 102),Z5848,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3259 127),(R Z6721 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4552 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1513,Z5323,Z1513,Z1513⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6042,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3547,Z6916,Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4773 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5424 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),Z6204,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3828,(R (R Z7157 u74 74) u104 104),Z3828,Z3828⟩⟩,⟨⟨Z1072,Z4885,Z1072,Z1072⟩,⟨Z2143,Z5628,Z2143,Z2143⟩,⟨(R (R Z3095 u28 28) u44 44),Z6524,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨Z4140,(R Z7454 u104 104),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4400 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,(R Z5197 u96 96),Z1307,Z1307⟩,⟨Z2401,Z5870,Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z6754 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4656,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5346,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2635 113),Z6091,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,Z6997,Z3615,Z3615⟩⟩,⟨⟨(R Z914 u90 90),Z4795,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z5462 u96 96),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u49 Z2920 49),Z6256,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3876,Z7217,Z3876,Z3876⟩⟩,⟨⟨(R u118 Z1111 118),Z4903,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2179,(R Z5727 u96 96),Z2179,Z2179⟩,⟨(R u63 Z3126 63),Z6566,(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z4186,Z7693,Z4186,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4262,Z7747,(R u65 Z21 65)⟩,⟨Z1181,(R Z5091 u96 96),Z1181,Z1181⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5748 u96 96),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u118 Z3208 118),(R Z6630 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4472 u96 96),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1465,(R Z5261 u96 96),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z5986 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,(R Z6842 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z705,Z4700,Z705,Z705⟩,⟨(R u102 Z1756 102),Z5393,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6136 u74 74),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3697,(R Z7050 u74 74),Z3697,Z3697⟩⟩,⟨⟨(R u24 Z971 24),(R Z4821 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2039,(R (R Z5535 u90 90) u96 96),Z2039,Z2039⟩,⟨Z2990,Z6326,Z2990,Z2990⟩,⟨Z3998,(R Z7274 u104 104),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4312,Z7786,(R u1 Z40 1)⟩,⟨(R u24 Z1198 24),Z5135,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2348,Z5832,Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z6690,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4528 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1501,Z5304,Z1501,Z1501⟩,⟨(R u113 Z2540 113),(R Z6018 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z6880 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z749 79),(R Z4754 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1822 36),Z5409,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6170,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,⟨Z3758,(R Z7129 u74 74),Z3758,Z3758⟩⟩,⟨⟨Z1025,(R Z4853 u96 96),Z1025,Z1025⟩,⟨Z2119,(R Z5577 u90 90),Z2119,Z2119⟩,⟨(R u127 Z3049 127),Z6439,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4040,(R Z7380 u104 104),Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4360,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1283 u90 90),Z5177,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2382 102),Z5853,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),(R Z6728 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4628,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1517,(R Z5327 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2577 113),Z6060,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3572,Z6937,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4780,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R Z5430 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),Z6212,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3854,(R Z7171 u74 74),Z3854,Z3854⟩⟩,⟨⟨(R u24 Z1077 24),Z4889,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2153,(R Z5657 u96 96),Z2153,Z2153⟩,⟨(R u108 Z3105 108),Z6535,(R u108 Z3105 108),(R u108 Z3105 108)⟩,⟨Z4160,(R Z7471 u104 104),Z4160,Z4160⟩⟩⟩,⟨⟨⟨Z261,(R Z4410 u90 90),Z261,Z261⟩,⟨Z1356,Z5204,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5931,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R Z6763 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4664,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5351,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2664 36),Z6100,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3620,Z7008,Z3620,Z3620⟩⟩,⟨⟨Z934,(R Z4799 u90 90),Z934,Z934⟩,⟨Z1978,Z5487,Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z6270,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3880,Z7226,Z3880,Z3880⟩⟩,⟨⟨(R u118 Z1121 118),Z5070,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R Z2210 u44 44),(R Z5732 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3151 127),(R Z6576 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4200 u90 90),Z7701,(R Z4200 u90 90),(R Z4200 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4272 u96 96),(R Z7753 u104 104),(R u65 Z25 65)⟩,⟨(R u24 Z1186 24),Z5101,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2302,(R Z5752 u96 96),Z2302,Z2302⟩,⟨(R u118 Z3218 118),(R Z6640 u104 104),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z308 15),Z4488,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1478,(R Z5265 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z5992 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R (R Z6849 u68 68) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4710,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u36 Z1772 36),Z5397,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2743 113),(R (R Z6144 u74 74) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3708,(R Z7062 u74 74),Z3708,Z3708⟩⟩,⟨⟨(R u24 Z977 24),(R Z4825 u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u36 Z2049 36),(R (R Z5539 u90 90) u96 96),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3003,Z6346,Z3003,Z3003⟩,⟨(R Z4008 u96 96),Z7291,(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4320,(R Z7802 u104 104),(R u1 Z44 1)⟩,⟨(R u24 Z1202 24),(R Z5144 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2354,Z5837,Z2354,Z2354⟩,⟨(R u127 Z3251 127),Z6699,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z375,(R Z4536 u96 96),Z375,Z375⟩,⟨Z1505,Z5312,Z1505,Z1505⟩,⟨(R u49 Z2549 49),(R Z6027 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R (R Z6894 u74 74) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z4761,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R u36 Z1830 36),Z5413,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 Z2801 118),Z6184,(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3762,(R Z7136 u74 74),Z3762,Z3762⟩⟩,⟨⟨Z1051,(R Z4857 u96 96),Z1051,Z1051⟩,⟨Z2130,(R Z5584 u90 90),Z2130,Z2130⟩,⟨(R u127 Z3061 127),Z6494,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4048,(R Z7437 u104 104),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4368,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1293,Z5186,Z1293,Z1293⟩,⟨(R u102 Z2388 102),Z5857,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3267 63),(R (R Z6738 u68 68) u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4636,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1534,(R Z5333 u90 90),Z1534,Z1534⟩,⟨(R u49 Z2610 49),Z6068,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,Z6982,Z3579,Z3579⟩⟩,⟨⟨Z875,Z4784,Z875,Z875⟩,⟨Z1923,Z5440,Z1923,Z1923⟩,⟨Z2859,Z6224,Z2859,Z2859⟩,⟨Z3861,Z7189,Z3861,Z3861⟩⟩,⟨⟨Z1082,Z4894,Z1082,Z1082⟩,⟨(R Z2159 u44 44),Z5683,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u92 Z3110 92),(R Z6544 u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩,⟨Z4168,Z7587,Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4422,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1366 u28 28),(R Z5211 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5955 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,(R Z6782 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z659 79),Z4674,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1629 u28 28),Z5361,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2684,(R Z6108 u74 74),Z2684,Z2684⟩,⟨Z3641,(R Z7021 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z941,Z4805,Z941,Z941⟩,⟨Z2002,Z5496,Z2002,Z2002⟩,⟨(R u113 Z2953 113),Z6284,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3885,Z7244,Z3885,Z3885⟩⟩,⟨⟨(R u24 Z1130 24),Z5076,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2217 108),(R Z5736 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),Z6591,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4232,Z7711,Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4297,Z7765,(R u65 Z30 65)⟩,⟨(R u24 Z1190 24),(R Z5108 u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2326,Z5821,Z2326,Z2326⟩,⟨(R u118 Z3223 118),(R Z6652 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4500,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1482,Z5289,Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z5999 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,(R Z6855 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z727 15),Z4720,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1810,Z5401,Z1810,Z1810⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6154 u74 74),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3722,(R Z7098 u74 74),Z3722,Z3722⟩⟩,⟨⟨Z986,Z4835,Z986,Z986⟩,⟨Z2084,(R Z5562 u90 90),Z2084,Z2084⟩,⟨(R Z3015 u90 90),Z6410,(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z4024,Z7344,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4340,(R Z7829 u104 104),(R u65 Z71 65)⟩,⟨Z1248,Z5167,Z1248,Z1248⟩,⟨Z2361,Z5844,Z2361,Z2361⟩,⟨(R u127 Z3255 127),(R (R Z6713 u68 68) u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z4544 u96 96),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1509,(R Z5316 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2569 113),Z6034,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3519,Z6907,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z766 15),Z4768,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5417,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u63 Z2823 63),Z6196,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3771,(R Z7151 u74 74),Z3771,Z3771⟩⟩,⟨⟨Z1063,Z4879,Z1063,Z1063⟩,⟨Z2135,(R Z5602 u96 96),Z2135,Z2135⟩,⟨Z3071,Z6504,Z3071,Z3071⟩,⟨Z4130,Z7444,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4380 u90 90) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1297,Z5193,Z1297,Z1297⟩,⟨(R u102 Z2392 102),Z5864,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3271 63),(R Z6748 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4646,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5338 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2624 113),Z6078,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,Z6989,Z3595,Z3595⟩⟩,⟨⟨Z889,(R Z4788 u96 96),Z889,Z889⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5457 u96 96),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u118 Z2886 118),Z6244,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3868,(R Z7195 u104 104),Z3868,Z3868⟩⟩,⟨⟨Z1107,Z4899,Z1107,Z1107⟩,⟨Z2168,Z5694,Z2168,Z2168⟩,⟨(R u108 Z3114 108),Z6554,(R u108 Z3114 108),(R u108 Z3114 108)⟩,⟨Z4176,Z7622,Z4176,Z4176⟩⟩⟩,⟨⟨⟨Z281,Z4440,Z281,Z281⟩,⟨(R Z1393 u75 75),(R (R Z5224 u90 90) u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2477 u44 44),(R (R Z5960 u68 68) u74 74),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,(R Z6790 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z689,Z4682,Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5367 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2695,(R Z6120 u74 74),Z2695,Z2695⟩,⟨Z3665,(R Z7038 u74 74),Z3665,Z3665⟩⟩,⟨⟨Z951,Z4809,Z951,Z951⟩,⟨(R Z2025 u104 104),Z5507,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,Z6300,Z2961,Z2961⟩,⟨Z3980,(R Z7250 u104 104),Z3980,Z3980⟩⟩,⟨⟨Z1167,Z5083,Z1167,Z1167⟩,⟨(R u108 Z2271 108),(R Z5740 u96 96),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3166 127),(R Z6604 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4242,Z7722,Z4242,Z4242⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26799 ok26799)
