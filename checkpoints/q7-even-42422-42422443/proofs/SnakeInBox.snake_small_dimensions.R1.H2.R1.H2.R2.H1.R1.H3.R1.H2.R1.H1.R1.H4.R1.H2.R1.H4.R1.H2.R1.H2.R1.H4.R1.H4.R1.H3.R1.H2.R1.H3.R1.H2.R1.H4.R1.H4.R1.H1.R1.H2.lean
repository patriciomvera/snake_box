import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s35417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 7453367392674450538516) (lf 57349)) (node (lf 1269903) (lf 981884785264377910) (lf 1269903) (lf 1269903)) (node (lf 1044953874094915720) (lf 131948912148524) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040943787) (lf 891813887665029176) (lf 16040943787) (lf 16040943787))) (node (node (lf 684626317392527492) (lf 3359063) (lf 1062968270321975332) (lf 684626317392527492)) (node (lf 1333122668064702472) (lf 1080987066810892384) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 6241804357) (lf 1008911876090331200) (lf 6241804357) (lf 6241804357)) (node (lf 16577880275) (lf 129756868477023) (lf 16577880275) (lf 16577880275))) (node (node (lf 1319057) (lf 878285499884830736) (lf 9003056036550084984874) (lf 1319057)) (node (lf 1515669) (lf 6420169582758764707864) (lf 1515669) (lf 1515669)) (node (lf 68725987057755) (lf 1004411577682149384) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332443) (lf 7748434226463977652232) (lf 8255332443) (lf 8255332443))) (node (node (lf 119307817394313) (lf 1008895937198424092) (lf 972892981789605962) (lf 119307817394313)) (node (lf 2072769) (lf 963856087935975452) (lf 2072769) (lf 2072769)) (node (lf 1990819) (lf 1004393987374891044) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 8117333081340843999244) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3506479) (lf 1044953870738718740) (lf 1335443)) (node (lf 6510092321) (lf 1080971125435793466) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 1135030259721961516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 1004418178778546244) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944059559947) (lf 3490145) (lf 972878685722312742) (lf 15944059559947)) (node (lf 59926403964965) (lf 9297843639466133225488) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248573974) (lf 981897974504865868) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147507) (lf 1099005867393450088) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946361877) (lf 981891930814890000) (lf 8117477220718175928376) (lf 1946361877)) (node (lf 135802102669479) (lf 1008889885857513496) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 666609717040283660) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419804) (lf 8560172030501967134728) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 113260637044780) (lf 8560280157574954451026) (lf 12550627475)) (node (lf 1441222253865320480) (lf 8855301932278463594524) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638241477) (lf 122610043355172) (lf 15638241477) (lf 15638241477)) (node (lf 17249018049) (lf 8707745985290935238668) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 9002758795676143108132) (lf 11074084997)) (node (lf 1351843) (lf 1135014321366990912) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339913230) (lf 8855274924974350483510) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 122610043633734) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771571798148) (lf 3441009) (lf 1062968270456193062) (lf 85771571798148)) (node (lf 16040452263) (lf 1116971880478507024) (lf 16040452263) (lf 16040452263)) (node (lf 16711885015) (lf 8855446074954330406990) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077753) (lf 6051198663690790535176) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 878304192119652376) (lf 9003056044246666379320) (lf 5838921751)) (node (lf 66524279136281) (lf 8855274908481676066840) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 1004423672578670604) (lf 1843423) (lf 1843423)) (node (lf 17249050845) (lf 9003001974662858768392) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361549) (lf 138549404860460) (lf 10537361549) (lf 10537361549)) (node (lf 5167947781) (lf 8855446047466539712540) (lf 5167947781) (lf 5167947781)) (node (lf 15638257831) (lf 891817740720455718) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 8707854071681992327180) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 7453367401470543560740) (lf 11208351879)) (node (lf 819750800901554310) (lf 963883583041880142) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131956429406352) (lf 9150666024534118629430) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 1062972121162809418) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035172900632860393480) (lf 3391869) (lf 8560172049193664806954) (lf 10035172900632860393480)) (node (lf 63225610002451) (lf 1008885487811264528) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003542139091) (lf 630578720997998600) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238745) (lf 8707601867903835865096) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10330428896601853558792) (lf 107212853051420) (lf 990910678431400004) (lf 10330428896601853558792)) (node (lf 1531963) (lf 9150512885654113337368) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 1004410478975811604) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 115457138689183988937637950) (lf 7453223273088327909388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 1008913530592428078) (lf 270351) (lf 270351)) (node (lf 14564253893) (lf 1116992771199516716) (lf 14564253893) (lf 14564253893)) (node (lf 136905372803303) (lf 891817740988891178) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473689) (lf 7748380189865518874644) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 8560172037099036901396) (lf 1106053)) (node (lf 1564823) (lf 1080963977066709046) (lf 1564823) (lf 1564823)) (node (lf 43435877294091) (lf 1008919572671741996) (lf 43435877294091) (lf 43435877294091)) (node (lf 9224444023324234301610) (lf 118759604609080) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3539287) (lf 9003001990056021557284) (lf 5033517067)) (node (lf 58827831877675) (lf 1135030264486920288) (lf 58827831877675) (lf 58827831877675)) (node (lf 5570600981) (lf 9150512907644345892928) (lf 5570600981) (lf 5570600981)) (node (lf 16309182643) (lf 134155385634932) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 783715955024183312) (lf 990910677223440434) (lf 5570453523)) (node (lf 16443187349) (lf 7895909108658213191704) (lf 16443187349) (lf 16443187349)) (node (lf 6241869853) (lf 945830694914506760) (lf 6241869853) (lf 6241869853)) (node (lf 16980599019) (lf 7453313342881852227592) (lf 16980599019) (lf 16980599019))) (node (node (lf 7969822190145161576596) (lf 1135014318951071772) (lf 990910678834053194) (lf 7969822190145161576596)) (node (lf 532543) (lf 1116978477548273692) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 882810541331480612) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 7231952416195958210572) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3277107) (lf 9003001981259928535060) (lf 872488965)) (node (lf 15100813469) (lf 107215269232704) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 8264961095818015064110) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 1004423676336767044) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42334217805837) (lf 3195235) (lf 9002839861568947552294) (lf 42334217805837)) (node (lf 1351139264859291684) (lf 702640711807500304) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 119311441748119) (lf 1008923970718318668) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 6051162634893771505672) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 1116999919636250640) (lf 8117513249515194957880) (lf 10537312403)) (node (lf 135801968320663) (lf 783709903146827800) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766813) (lf 860278797688422412) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020088513050675347548) (lf 8560199052099731406856) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698373275) (lf 119857706909740) (lf 9003074072938827055186) (lf 14698373275)) (node (lf 2105537) (lf 981870486714155036) (lf 2105537) (lf 2105537)) (node (lf 15906676901) (lf 1044940127917113380) (lf 15906676901) (lf 15906676901)) (node (lf 9482761497348356702400) (lf 8117477196528920117260) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 7748398213060121411620) (lf 13221601413)) (node (lf 1351717) (lf 117660831105100) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 9150449851752004452406) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 1062958376529264710) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3539313) (lf 8707908129171172032550) (lf 3154255887)) (node (lf 12953444497) (lf 9297978747454954586128) (lf 12953444497) (lf 12953444497)) (node (lf 15101272217) (lf 9298239990318203011150) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 972858892499451912) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429659287) (lf 107212584878104) (lf 972886384317087812) (lf 14429659287)) (node (lf 8120639513) (lf 8265006119719660945432) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 1062972117002059788) (lf 1843297) (lf 1843297)) (node (lf 16980484317) (lf 6051198665889813790732) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805813397) (lf 837765199141748782) (lf 10805813397) (lf 10805813397)) (node (lf 1630279) (lf 9298239962830412316700) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1004418176765280294) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 9003074034455920082956) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 8560172045895129923620) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 1080977173353726030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839151123) (lf 1008908577555447866) (lf 5839151123) (lf 5839151123)) (node (lf 16175177961) (lf 122610043732050) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971768328) (lf 3506557) (lf 8560199070791429079082) (lf 1224996691971768328)) (node (lf 12550856883) (lf 8265069165716397735952) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855819) (lf 738665112055087112) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 7231871349203642138632) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462613) (lf 878301993364799516) (lf 8560280149878373056580) (lf 101715094462613)) (node (lf 12550824091) (lf 8855446045267516456984) (lf 12550824091) (lf 12550824091)) (node (lf 1925349) (lf 1004413777510744084) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 8560027917512914272268) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 1116999921649516590) (lf 778267) (lf 778267)) (node (lf 14564253833) (lf 1080966172666970156) (lf 14564253833) (lf 14564253833)) (node (lf 16712081641) (lf 1062972119015325738) (lf 16712081641) (lf 16712081641)) (node (lf 3391773) (lf 6789167512429386874900) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 8117477200926966628372) (lf 1597573)) (node (lf 2214830097) (lf 1135014320695902262) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 1008923970718318636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930637) (lf 1044936275599810616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 3473755) (lf 6789167522324991524902) (lf 13624254603)) (node (lf 129205167055019) (lf 5756068777307456864272) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852498965) (lf 8265123235300205346880) (lf 7852498965) (lf 7852498965)) (node (lf 139104933028083) (lf 1062972122370768988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 837759150552727568) (lf 972885284000137272) (lf 12013723795)) (node (lf 16443023509) (lf 9297861658262689251352) (lf 16443023509) (lf 16443023509)) (node (lf 6510321741) (lf 990896930509520904) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 8560117987306438590472) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 102265520603180) (lf 8560280153176907939914) (lf 1269787)) (node (lf 1581247) (lf 819740899189112860) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 891802892548751396) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 8117396131735627300876) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 6272640672762163413028) (lf 1409392645)) (node (lf 12953329809) (lf 963877535526600768) (lf 12953329809) (lf 12953329809)) (node (lf 51132458639373) (lf 1116988373153185838) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 1062957271447494724) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017453136196747268) (lf 3342691) (lf 8560172046994641551398) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 9297861653864642740240) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 1080987063388209228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 7231754255613330292744) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 83565836787736) (lf 990910677626093624) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 7084369463003828371480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520860) (lf 1004410478438940684) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 8707809033486695284744) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 131948911886371) (lf 1062977069904658536) (lf 85837127537679366701088780)) (node (lf 614467) (lf 1134992876326453276) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1062972118612672548) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3252619) (lf 972892977628856332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 9002776810074652622884) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 123158389325900) (lf 15369281669) (lf 15369281669)) (node (lf 1695889) (lf 1116992771199696950) (lf 1695889) (lf 1695889)) (node (lf 62129856946281) (lf 1099000917913403462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3424633) (lf 972878685990748202) (lf 11745239183)) (node (lf 12886327440) (lf 9150422809263519252496) (lf 12886327440) (lf 12886327440)) (node (lf 1794139) (lf 8855446081551400173658) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 6125057697579801018376) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429642887) (lf 981891931351760920) (lf 8117477227315245695044) (lf 14429642887)) (node (lf 106115288719513) (lf 927825091357147160) (lf 106115288719513) (lf 106115288719513)) (node (lf 12987084341976450695200) (lf 860278798225293332) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 7453151215494289850380) (lf 1056879) (lf 1056879))) (node (node (lf 14832378013) (lf 95668450983982) (lf 14832378013) (lf 14832378013)) (node (lf 12027664488512300269574) (lf 1008901980485435436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 1004423674323501094) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 7748371182666264117268) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1140924421) (lf 3490125) (lf 8560199067492894195748) (lf 1140924421)) (node (lf 3825524745) (lf 1008923977362178134) (lf 3825524745) (lf 3825524745)) (node (lf 63228026216531) (lf 8855446063959214129210) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 1062964968028889170) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 3408255) (lf 8707809052178392956970) (lf 88520417976457)) (node (lf 1515699) (lf 8265123208911926280208) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675210) (lf 1004396184519131144) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 8707610875103090622472) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119309428007063) (lf 878307490923020316) (lf 9003056050843736145988) (lf 119309428007063)) (node (lf 16845856923) (lf 9298239960631389061144) (lf 16845856923) (lf 16845856923)) (node (lf 1925351) (lf 990873288258060308) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 6789149493632830849036) (lf 2056383) (lf 2056383))) (node (node (lf 778255) (lf 878304194132918326) (lf 778255) (lf 778255)) (node (lf 1613961) (lf 1008911876090232876) (lf 1613961) (lf 1613961)) (node (lf 7315742763) (lf 1004410480989077554) (lf 7315742763) (lf 7315742763)) (node (lf 3522845) (lf 8707628896098669903892) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 8117513229723985657876) (lf 1597575)) (node (lf 4362346521) (lf 927848738104918074) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173398212802) (lf 1080983764853276716) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623630630988) (lf 1004411581708681284) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624369291) (lf 3375457) (lf 8707628905994274553894) (lf 13624369291)) (node (lf 1053937981793255562) (lf 684626313297985552) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 1062977068226936936) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161436819) (lf 89619861962768) (lf 9002893914660080746552) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 864774695634173976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 1044909887320743944) (lf 53332555702301) (lf 53332555702301)) (node (lf 9298289549712696230074) (lf 7453367386077380771848) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 5100634147) (lf 9003074068540780544074) (lf 10537361555)) (node (lf 1581121) (lf 8855274910680699322396) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 945860936114782244) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 7453367388276404027404) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 972868789983297572) (lf 4630683653)) (node (lf 303139) (lf 1080969474624847936) (lf 303139) (lf 303139)) (node (lf 12249124504285601103884) (lf 9150666020136072118318) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449927727) (lf 909835982755938374) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 3342701) (lf 8560235097389424853030) (lf 702640716170477700)) (node (lf 11745452199) (lf 79169937834000) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 1135039055815114828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 8117197971152999383048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910023) (lf 783715955561054232) (lf 8560280143281303289912) (lf 1677910023)) (node (lf 35737953558553) (lf 9150404799263056248856) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 945832893937762316) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 1062968268442927112) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875768844) (lf 136347495268387) (lf 9003056064037875679324) (lf 10478164982626875768844)) (node (lf 1663171) (lf 9298086840443081441308) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 860288695038050342) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 1044953870201847820) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 8117396144929766834212) (lf 9597689991)) (node (lf 3691307015) (lf 136350381572172) (lf 3691307015) (lf 3691307015)) (node (lf 1974497) (lf 8265123229802647207990) (lf 1974497) (lf 1974497)) (node (lf 1657386792662171752) (lf 990902975072010314) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892968591) (lf 3539321) (lf 9002839863767970807850) (lf 13892968591)) (node (lf 16107700368) (lf 8265006115321614434320) (lf 16107700368) (lf 16107700368)) (node (lf 104575551798932480008470554) (lf 9150666047623862812768) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775325369) (lf 7453223270889304653832) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 972892981386952772) (lf 31337759285257)) (node (lf 16711688377) (lf 1116976278525280280) (lf 16711688377) (lf 16711688377)) (node (lf 17248821469) (lf 1004400583371014164) (lf 17248821469) (lf 17248821469)) (node (lf 1007711) (lf 6125057699778824273932) (lf 1007711) (lf 1007711))) (node (node (lf 14832345229) (lf 963865988708352046) (lf 14832345229) (lf 14832345229)) (node (lf 15503843527) (lf 100060658843692) (lf 15503843527) (lf 15503843527)) (node (lf 7584161893) (lf 1098983323579875366) (lf 7584161893) (lf 7584161893)) (node (lf 3277077) (lf 8707601874500905631764) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9731907719) (lf 3490127) (lf 8707809048879858073636) (lf 9731907719)) (node (lf 7046897701) (lf 1008926176385433690) (lf 7046897701) (lf 7046897701)) (node (lf 981902380672499858) (lf 9298239979323086733370) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 120960775348316) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 107212047671312) (lf 1062968270724628522) (lf 10805715085)) (node (lf 12013838485) (lf 9150666003643397701648) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956382669815962) (lf 882780300131205128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854496202495295672) (lf 7453250292487068925960) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101715094446217) (lf 107212853313564) (lf 8560235114981610897478) (lf 101715094446217)) (node (lf 1532061) (lf 837755296490553372) (lf 1532061) (lf 1532061)) (node (lf 1990891) (lf 1062930883168428052) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 6789167508031340363788) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 107214598144054) (lf 1319055) (lf 1319055)) (node (lf 1908953) (lf 113254932774956) (lf 1908953) (lf 1908953)) (node (lf 16846266603) (lf 1062972119552196658) (lf 16846266603) (lf 16846266603)) (node (lf 3473695) (lf 8117396136133673811988) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 7748515297854340235284) (lf 90117)) (node (lf 1564827) (lf 981891933365026870) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 136347495530540) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 1004411580903374904) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3408215) (lf 1098997067341004836) (lf 1138699)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 7852499027) (lf 1080969471202000960) (lf 7852499027) (lf 7852499027)) (node (lf 16577880243) (lf 129757339123820) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 878287698908119056) (lf 9003074050948594499626) (lf 1204243)) (node (lf 2007225) (lf 6715317487938654404632) (lf 2007225) (lf 2007225)) (node (lf 53332555816989) (lf 909832137216704520) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255332411) (lf 9002812823478508863496) (lf 8255332411) (lf 8255332411))) (node (node (lf 119309428072601) (lf 1008913529384468508) (lf 8117513259410799607882) (lf 119309428072601)) (node (lf 16980123805) (lf 981870486713892892) (lf 16980123805) (lf 16980123805)) (node (lf 1597603) (lf 860280998322323492) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 8560054939110678544396) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3522863) (lf 1062968269248233492) (lf 1597587)) (node (lf 10805813401) (lf 1116999922454822970) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688581) (lf 1117024657037197356) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 118760409915460) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957921293) (lf 3514795) (lf 8117396146029278461990) (lf 24740957921293)) (node (lf 59926403964941) (lf 702640709660016656) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038389123694614) (lf 1008919572671742028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 1099008059235991647) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 1008895936393117712) (lf 8560199078488010473528) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 1080947480969183256) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718491165) (lf 1004384090159480844) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020102025499227619436) (lf 8707745983091911983112) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698111123) (lf 113262784528428) (lf 8707854110164899299410) (lf 14698111123)) (node (lf 1581241) (lf 9298023790048298139676) (lf 1581241) (lf 1581241)) (node (lf 15638241445) (lf 990896932388569124) (lf 15638241445) (lf 15638241445)) (node (lf 17248952545) (lf 9002893890470824935436) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 6789167521225479897124) (lf 13221568645)) (node (lf 1368227) (lf 113260637044812) (lf 1368227) (lf 1368227)) (node (lf 13893198023) (lf 864791189114060854) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 990900776048754758) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3457393) (lf 1098997067475222566) (lf 1171471)) (node (lf 16040452239) (lf 1134986279256424464) (lf 16040452239) (lf 16040452239)) (node (lf 14564384921) (lf 9150593980134220103758) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070710259515496) (lf 6789068426640514777096) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893331) (lf 864780748853870616) (lf 9003074058645175894072) (lf 10268893331)) (node (lf 4362543129) (lf 9150422813661565763608) (lf 4362543129) (lf 4362543129)) (node (lf 1827035) (lf 1044940126306500620) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 8707908112678497615880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 138551552344108) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940561512599404548) (lf 9150593952646429409308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 1004411579695415334) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 9003001976861882023948) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 7748515306650433257508) (lf 13355835527)) (node (lf 1035927981531652258) (lf 981897981551394894) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 864793388137316410) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1098989367538212938) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224988445433233416) (lf 3416479) (lf 8707746001783609655338) (lf 1224988445433233416)) (node (lf 63225878437907) (lf 1080943082922934288) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439131) (lf 666607518017028104) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 9002749773083725561864) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345598984) (lf 783715955829489692) (lf 1044953873959944260) (lf 10330428900450345598984)) (node (lf 11585104751532957909018) (lf 9298122867041077215256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876645) (lf 891794096455729172) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 7748371178268217606156) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 1080959579020197934) (lf 778273) (lf 778273)) (node (lf 1777863) (lf 1135007169977434156) (lf 1777863) (lf 1777863)) (node (lf 16712016103) (lf 1004418177033715754) (lf 16712016103) (lf 16712016103)) (node (lf 3490073) (lf 972868788909555732) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 8707745989688981749780) (lf 1138821)) (node (lf 1826967) (lf 1080971125167358006) (lf 1826967) (lf 1826967)) (node (lf 58829979623499) (lf 1080977167783411756) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 122610043519032) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3359067) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 1117024662070427760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852417045) (lf 9298086860234290741312) (lf 7852417045) (lf 7852417045)) (node (lf 2007157) (lf 1044956066809110620) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 878297594512916496) (lf 9003001997752602951730) (lf 10134659219)) (node (lf 1351829) (lf 8264843990133075312664) (lf 1351829) (lf 1351829)) (node (lf 68725718605901) (lf 1004418174752014344) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 7748461248061741924360) (lf 16980599003) (lf 16980599003))) (node (node (lf 7969822186296669536392) (lf 95668450738220) (lf 1044953874362597450) (lf 7969822186296669536392)) (node (lf 516155) (lf 1134992876326191132) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 882795693293994020) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 7453313345080875483148) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 8707908119275567382548) (lf 1409359877)) (node (lf 10805780625) (lf 927847087293972544) (lf 10805780625) (lf 10805780625)) (node (lf 51132458688525) (lf 8855274920576303972398) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168868) (lf 1044942878508122180) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 80999653353768227677749252) (lf 3228003) (lf 7748515307749944885286) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 8264843985735028801552) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804250415255) (lf 1008926169741606988) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 6124949611188743929864) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 1135014318145765392) (lf 8560235107285029503032) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 8264925054926368129048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 1004393985764278284) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025498824900700) (lf 8707773004689676255240) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 8043618171440365453450) (lf 119859854393388) (lf 1044956074325377116) (lf 8043618171440365453450)) (node (lf 1597507) (lf 1008892084881031196) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1044925280483532836) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 8560199054298754662412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 972870989006585892) (lf 11074183301)) (node (lf 3020201989) (lf 119857706909772) (lf 3020201989) (lf 3020201989)) (node (lf 8781650092016033906830) (lf 9298023804341949300790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1062958370959122502) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3252619) (lf 9003056034351061729318) (lf 5301739535)) (node (lf 16174817455) (lf 7600896307069098344464) (lf 16174817455) (lf 16174817455)) (node (lf 136904298930329) (lf 8265123247394833252438) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872528070710259417144) (lf 8559955857719852957704) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 8560181070686570725444) (lf 12282159251)) (node (lf 12953526455) (lf 8855301930079440338968) (lf 12953526455) (lf 12953526455)) (node (lf 1585337444088922204) (lf 1098955282677751820) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445872513900345131228) (lf 6272559594774731063308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682645) (lf 878304193596047406) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687948871) (lf 9298275991627431346204) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 118760074952742) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 6272631656766815633428) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 8707745998485074772004) (lf 7305658333200028598407)) (node (lf 3825524773) (lf 1117005970372755534) (lf 3825524773) (lf 3825524773)) (node (lf 7718264915) (lf 1080966172667117626) (lf 7718264915) (lf 7718264915)) (node (lf 1974509) (lf 1004423677276291154) (lf 1974509) (lf 1974509))) (node (node (lf 9731956877) (lf 3539325) (lf 8707773023381373927466) (lf 9731956877)) (node (lf 12282388627) (lf 9298086833846011674640) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 860278797419986952) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956054201) (lf 972868788104249352) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119307280507029) (lf 837759151358033948) (lf 8707854102468317904964) (lf 119307280507029)) (node (lf 16845856947) (lf 9150593950447406153752) (lf 16845856947) (lf 16845856947)) (node (lf 1990885) (lf 1004418175557320724) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 8707601870102859120652) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1135002774548742190) (lf 188431) (lf 188431)) (node (lf 15637995657) (lf 1116994970222805036) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465828) (lf 1098971775352168490) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440925) (lf 7453250299084138692628) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 8707773011286746021908) (lf 1138823)) (node (lf 4362346525) (lf 878307492936286266) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 1080981565829988396) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930605) (lf 1062950674377728056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3490139) (lf 7453250308979743342630) (lf 11476787339)) (node (lf 129204361715851) (lf 684626311150501904) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852302357) (lf 9298140903429819285568) (lf 7852302357) (lf 7852302357)) (node (lf 16712114419) (lf 1098999263142838335) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 878304191582781456) (lf 8117450199120411656248) (lf 14161207443)) (node (lf 1098979476094877844) (lf 783709901133545496) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8389402717) (lf 990866691188293640) (lf 8389402717) (lf 8389402717)) (node (lf 16846250203) (lf 8707691939896383438856) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 107214866432044) (lf 8707854105766852788298) (lf 3959660571)) (node (lf 1564859) (lf 8264961085922410414108) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 1004411579561197604) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 8560117989505461846028) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 6789149506826970382372) (lf 2483134469)) (node (lf 15100813457) (lf 981891934036115520) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 9150512897748741242926) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 1062972120760156228) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 3211625) (lf 8707745999584586399782) (lf 86321394720907)) (node (lf 11142328850567594852390) (lf 819734300642869264) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8191327264458147414166) (lf 1117015860944044108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 7453115184498247565320) (lf 16712130743) (lf 16712130743))) (node (node (lf 702645114753925252) (lf 89620398571544) (lf 1044953873154637880) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 819738700165857304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 891789698409218060) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599021) (lf 9002956938666584981512) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164982626875818004) (lf 131952334995500) (lf 1099005866923688040) (lf 10478164982626875818004)) (node (lf 680003) (lf 8043708243428550230044) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1098968476817285156) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 8117513225325939146764) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3293509) (lf 7231952429390097743908) (lf 1105927)) (node (lf 125355399856260) (lf 131952334995532) (lf 125355399856260) (lf 125355399856260)) (node (lf 16175079631) (lf 8265069186607118663734) (lf 16175079631) (lf 16175079631)) (node (lf 70926084186217) (lf 945866978798223434) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3449251) (lf 8117396148228301717546) (lf 13892722831)) (node (lf 16107700398) (lf 9297996761853464100880) (lf 16107700398) (lf 16107700398)) (node (lf 67626206978075) (lf 9150593986731289870426) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905775554745) (lf 6272631650169745866760) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 1008895936929988632) (lf 8560199085085080240196) (lf 14429905047)) (node (lf 136902151184567) (lf 981868287690899480) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585337444088922144) (lf 1004393986301149204) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056863) (lf 972858892767887372) (lf 1056863) (lf 1056863))) (node (node (lf 10537312397) (lf 107214061273134) (lf 10537312397) (lf 10537312397)) (node (lf 12027736546106338197510) (lf 1080959575597105196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161895) (lf 1044940128051331110) (lf 7584161895) (lf 7584161895)) (node (lf 3457297) (lf 972867689397911572) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677860873) (lf 3359055) (lf 8707773020082839044132) (lf 1677860873)) (node (lf 7046897703) (lf 1080981571400237142) (lf 7046897703) (lf 7046897703)) (node (lf 50033618214931) (lf 9150593969139103825978) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 1062972121699680338) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 3473791) (lf 9002956957358282653738) (lf 9731940489)) (node (lf 1466533) (lf 8855446040869469945872) (lf 1466533) (lf 1466533)) (node (lf 8191345281055680184474) (lf 860285394489851912) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812229816) (lf 9002758780282980319240) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88520954912905) (lf 85767007526940) (lf 9003074065242245660740) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 9298275989428408090648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004423673115541524) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 972868788372684812) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 864791194952532022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638143173) (lf 1080969471201902636) (lf 15638143173) (lf 15638143173)) (node (lf 8255266891) (lf 990889780932476978) (lf 8255266891) (lf 8255266891)) (node (lf 3359007) (lf 7231952420594004721684) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 8560235087493820203028) (lf 1204363)) (node (lf 6509830169) (lf 963877535123947578) (lf 6509830169) (lf 6509830169)) (node (lf 981897982089117834) (lf 1135026961187029036) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824881924623630630956) (lf 909834883244310596) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624500363) (lf 3408225) (lf 7231952430489609371686) (lf 13624500363)) (node (lf 1053944578863022218) (lf 8264825971336519286800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 65426781003847) (lf 9150666030031676768320) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549861) (lf 1062977062656868447) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 107212048007184) (lf 972886383511781432) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 83567984345112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 1062954524547579912) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 7748515291257270468616) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 10939367468) (lf 990910679370924114) (lf 10537361547)) (node (lf 1441187619047669792) (lf 864776895462899740) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6778560549) (lf 945846088077295652) (lf 6778560549) (lf 6778560549)) (node (lf 17249050817) (lf 972885281047347212) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 8117315080136474017828) (lf 4630814725)) (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 9298239972726016966702) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 945864779774967878) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174300680324) (lf 3285391) (lf 9002956955159259398182) (lf 79174300680324)) (node (lf 11745452175) (lf 963849490866208784) (lf 11745452175) (lf 11745452175)) (node (lf 15101272279) (lf 1135043453861691468) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 8559919828922833928200) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 878297595049787416) (lf 8707854095871248138296) (lf 3691192343)) (node (lf 66524816023607) (lf 9297978751853001097240) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 118756651819020) (lf 778331) (lf 778331)) (node (lf 17249050869) (lf 1098997065461956616) (lf 17249050869) (lf 17249050869))) (node (node (lf 86322065875085) (lf 136350381572140) (lf 9003074078436385194076) (lf 86322065875085)) (node (lf 1728707) (lf 8265105201110486532124) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1004403883113906214) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 1062968268711362572) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 8560118002699601379364) (lf 10134560903)) (node (lf 6912663591) (lf 136352529055820) (lf 6912663591) (lf 6912663591)) (node (lf 1843345) (lf 8855446061760190873654) (lf 1843345) (lf 1843345)) (node (lf 1657395039200723052) (lf 1004423676739420234) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7453367404769078444074) (lf 7600842263877932630150)) (node (lf 1466419) (lf 9150449830861283524624) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 9298240000213807661152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 972867688592605192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84626873552489231146975240) (lf 85764860043292) (lf 8117513256112264724548) (lf 84626873552489231146975240)) (node (lf 16711622809) (lf 1134990677303197720) (lf 16711622809) (lf 16711622809)) (node (lf 15101304993) (lf 828743699524943892) (lf 15101304993) (lf 15101304993)) (node (lf 974959) (lf 6272631652368769122316) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 963877534318641198) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503909063) (lf 963870381587218476) (lf 15503909063) (lf 15503909063)) (node (lf 8121032805) (lf 1099000915765919782) (lf 8121032805) (lf 8121032805)) (node (lf 3375385) (lf 9002749779680795328532) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10268778631) (lf 3539279) (lf 9002956954059747770404) (lf 10268778631)) (node (lf 7046733833) (lf 1080983770423492698) (lf 7046733833) (lf 7046733833)) (node (lf 1089988771729391762) (lf 927847081589702720) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 122610312216668) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187981) (lf 95668450910254) (lf 8707854088174666743850) (lf 1187981)) (node (lf 16443138213) (lf 9298239956233342550032) (lf 16443138213) (lf 16443138213)) (node (lf 1810525) (lf 1004410478170505224) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 972870987127537672) (lf 2056315) (lf 2056315))) (node (node (lf 119307280490633) (lf 927848736091652124) (lf 1098997069622706246) (lf 119307280490633)) (node (lf 2072763) (lf 864776894657429532) (lf 2072763) (lf 2072763)) (node (lf 1925315) (lf 1062972117538930708) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 7231889365801174908940) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 927841589735833654) (lf 1564833) (lf 1564833)) (node (lf 1777801) (lf 117653516156972) (lf 1777801) (lf 1777801)) (node (lf 15906726091) (lf 1099000916571226162) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 8560117993903508357140) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 972885281584218132) (lf 90119)) (node (lf 1826971) (lf 1008906383028650038) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 138546787221548) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 1004418177973239864) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3424599) (lf 8560280132286187012132) (lf 2885787659)) (node (lf 32438747504683) (lf 1117015865977405536) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241804309) (lf 1116998268757835840) (lf 6241804309) (lf 6241804309)) (node (lf 16846315731) (lf 134154915053631) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 89619861700624) (lf 972878686527619122) (lf 3422724115)) (node (lf 12416491669) (lf 7084252369413516525592) (lf 12416491669) (lf 12416491669)) (node (lf 6241869901) (lf 909801897895477256) (lf 6241869901) (lf 6241869901)) (node (lf 8255135803) (lf 7231952413996934955016) (lf 8255135803) (lf 8255135803))) (node (node (lf 6789122479188201341064) (lf 1080971123422527516) (lf 8707809069770579001418) (lf 6789122479188201341064)) (node (lf 2072733) (lf 1008892084880769052) (lf 2072733) (lf 2072733)) (node (lf 8929278100447367282850) (lf 1004396186398179364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 9002776796880513089548) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 1098997066267262996) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 1135014320964337722) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710789) (lf 1135039055815114796) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 122610043617348) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42333143965709) (lf 3539297) (lf 8560118003799113007142) (lf 42333143965709)) (node (lf 59926403915789) (lf 6862891436130552741904) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441748167) (lf 1080977167783411788) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1099008066416705644) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 1008913528579162128) (lf 8707773031077955321912) (lf 86321931657363)) (node (lf 100617327796375) (lf 1116976278525018136) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 860277698176778252) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619420) (lf 9002893888271801679880) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627467) (lf 117658683621420) (lf 9003002015344788996178) (lf 12550627467)) (node (lf 17248559289) (lf 927827290380402716) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 990882084351082532) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 7748542315054057996300) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 7231889378995314442276) (lf 10000375941)) (node (lf 1400995) (lf 113262784528460) (lf 1400995) (lf 1400995)) (node (lf 16040714443) (lf 8265006136212335362102) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973579) (lf 3482023) (lf 8560280133385698639910) (lf 1140973579)) (node (lf 131403384938639) (lf 7084369458605781860368) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762043033) (lf 9298167932724164952142) (lf 136903762043033) (lf 136903762043033)) (node (lf 113643749955258445950943288) (lf 7231790284410349322248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 878307490654584856) (lf 7453376426261984362564) (lf 10268893319)) (node (lf 8120705081) (lf 864774696439644184) (lf 8120705081) (lf 8120705081)) (node (lf 1827031) (lf 1044912086343999500) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 9003056017858387312648) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832345243) (lf 819750800632234030) (lf 14832345243) (lf 14832345243)) (node (lf 15369543813) (lf 9298167905236374257692) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 909832139229970470) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 8707908114877520871436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 972885282657959972) (lf 11208417415)) (node (lf 1035923583015338118) (lf 1008919577168183374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 8265006138411358617658) (lf 6107619411) (lf 6107619411)) (node (lf 1974511) (lf 1099000918181838922) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971784716) (lf 3441021) (lf 9002893906963499352106) (lf 1224996691971784716)) (node (lf 11289920813158002606098) (lf 1116971880478769168) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 1004384089891045384) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641107641) (lf 6272640657369000624136) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330428900450345582600) (lf 878297595318222876) (lf 1062968272469459012) (lf 10330428900450345582600)) (node (lf 11585104751532957843482) (lf 8265123213309972791320) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 1004411578487455764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 972867688861040652) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 1080971124630487086) (lf 221207) (lf 221207)) (node (lf 1908935) (lf 102259682132012) (lf 1908935) (lf 1908935)) (node (lf 136905372803301) (lf 118758665084970) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522841) (lf 8560036929110215540756) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 9002893894868871446548) (lf 1204357)) (node (lf 8191210140627507527822) (lf 1116992774085738550) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385855918146) (lf 1117005965339246636) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930667) (lf 990893079467360312) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403029131) (lf 3391835) (lf 9003056033251550101540) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 1135039060579942512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852499013) (lf 8265105220901695832128) (lf 7852499013) (lf 7852499013)) (node (lf 68727597867123) (lf 1044957723861254236) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403094675) (lf 819744752043212816) (lf 7453367412465659838520) (lf 10403094675)) (node (lf 2007205) (lf 8855139800492854706200) (lf 2007205) (lf 2007205)) (node (lf 51133398229021) (lf 118756383383560) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 972878683709046792) (lf 16980598971) (lf 16980598971))) (node (node (lf 7969822190145161576584) (lf 107214061027372) (lf 1062968272872112202) (lf 7969822190145161576584)) (node (lf 516151) (lf 783712102170083356) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 1004410480049553444) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 7748461250260765179916) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 9003056024455457079316) (lf 2483101701)) (node (lf 12953329817) (lf 927848738507571264) (lf 12953329817) (lf 12953329817)) (node (lf 59928551710733) (lf 927837185985052718) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 1044942872669577284) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 3260771) (lf 972885282792177702) (lf 81000833945388945089052676)) (node (lf 1351139264859291660) (lf 8855139796094808195088) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 135804116164759) (lf 1080983764853276748) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130803) (lf 6272523563778688778248) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537345173) (lf 702645107102547992) (lf 8707809059874974351416) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 8855220865286147522584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295962) (lf 828739303625916428) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067245805) (lf 8117513223126915891208) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 123156241842220) (lf 1062970472834891868) (lf 1286173)) (node (lf 565315) (lf 1080949679992700956) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1062954526426628132) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 8707773006888699510796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 8117333094534983532580) (lf 13221666949)) (node (lf 6778363941) (lf 119859854393420) (lf 6778363941) (lf 6778363941)) (node (lf 1843407) (lf 963870381587398710) (lf 1843407) (lf 1843407)) (node (lf 8855513644349823500462) (lf 1062972120894373958) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3375481) (lf 7231952432688632627242) (lf 5301985295)) (node (lf 16174669969) (lf 8264979093723850162192) (lf 16174669969) (lf 16174669969)) (node (lf 16711884953) (lf 8855446079352376918102) (lf 16711884953) (lf 16711884953)) (node (lf 13872528070710125199416) (lf 8707529810309797806088) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642899) (lf 963859940656201752) (lf 7748542345840383574084) (lf 14429642899)) (node (lf 12416639129) (lf 9150449835259330035736) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457348640) (lf 738671709124853780) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056891) (lf 6789068428839538032652) (lf 1056891) (lf 1056891))) (node (node (lf 10805813389) (lf 864786796906020910) (lf 10805813389) (lf 10805813389)) (node (lf 47834057990151) (lf 95662612267052) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 122610043371558) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 6789140490831622602772) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3391821) (lf 9002893903664964468772) (lf 1122313)) (node (lf 2617548809) (lf 1135020368882270286) (lf 2617548809) (lf 2617548809)) (node (lf 6107586579) (lf 1116994970222952506) (lf 6107586579) (lf 6107586579)) (node (lf 1974505) (lf 1044950569250971730) (lf 1974505) (lf 1974505))) (node (node (lf 9731956873) (lf 3359103) (lf 9002920928561263624234) (lf 9731956873)) (node (lf 16308953267) (lf 8855401004873196158992) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855771) (lf 1004393985495842824) (lf 138003407855771) (lf 138003407855771)) (node (lf 136904835801273) (lf 8117315064743311228936) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101715094462601) (lf 878304192388087836) (lf 9003002007648207601732) (lf 101715094462601)) (node (lf 12550758555) (lf 9298167903037351002136) (lf 12550758555) (lf 12550758555)) (node (lf 1876163) (lf 118757188689940) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 9002749775282748817420) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 1135014320159031342) (lf 778263) (lf 778263)) (node (lf 1777861) (lf 105558217064492) (lf 1777861) (lf 1777861)) (node (lf 1925227) (lf 1099000916034355242) (lf 1925227) (lf 1925227)) (node (lf 3473693) (lf 972870987932844052) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 9002920916466635718676) (lf 1204359)) (node (lf 6509830173) (lf 102265520750650) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1117010363385823276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722466349) (lf 1098979471933562936) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624270987) (lf 3539291) (lf 972870989140803622) (lf 13624270987)) (node (lf 837765199679471754) (lf 6715299469142098378768) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531274456344330260) (lf 8855446067257749012544) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 139104933028069) (lf 1098999263142862940) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 864780748316999696) (lf 8560172056890246201400) (lf 12013756563)) (node (lf 1499191) (lf 819738698689380376) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 1004423672310235144) (lf 6510321693) (lf 6510321693)) (node (lf 16846250171) (lf 9002839845076273135624) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 105564055535660) (lf 9003002010946742485066) (lf 6107144219)) (node (lf 1564855) (lf 837755297698627612) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 909832139095752740) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 8707691942095406694412) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 7231871364596804927524) (lf 4630618117)) (node (lf 15101075617) (lf 1008911880586788928) (lf 15101075617) (lf 15101075617)) (node (lf 59929625468941) (lf 8855446057362144362542) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 1098986069003329604) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 3178861) (lf 9002893904764476096550) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 837748699420786704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 1135030259721961548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 7748263089678137262088) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 83567380365336) (lf 1062968271664152632) (lf 1237015)) (node (lf 1515577) (lf 8264961083723387158552) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 909804096918732812) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599005) (lf 990910674404868104) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164982626875817996) (lf 131948912074796) (lf 1099008065946943596) (lf 10478164982626875817996)) (node (lf 1614019) (lf 8265069172313467502620) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 860280998456541222) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 9002956940865608237068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 7748461263454904713252) (lf 4764803079)) (node (lf 1368103) (lf 131954482479180) (lf 1368103) (lf 1368103)) (node (lf 15101190289) (lf 8855401025763917086774) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323242088) (lf 118760812568650) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3473785) (lf 8560118005998136262698) (lf 11745222795)) (node (lf 16107552912) (lf 864770298393133072) (lf 16107552912) (lf 16107552912)) (node (lf 67626072694859) (lf 9298167939321234718810) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775456473) (lf 6789140484234552836104) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7896026202252887867526) (lf 1008913529116033048) (lf 8707773037675025088580) (lf 7896026202252887867526)) (node (lf 136901614297241) (lf 1008889885857775640) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305049) (lf 1004396185324437524) (lf 15101305049) (lf 15101305049)) (node (lf 1007735) (lf 8559955859918876213260) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 927837191689322542) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504384708614) (lf 1116988373152940076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121032807) (lf 1062954526560845862) (lf 8121032807) (lf 8121032807)) (node (lf 3490065) (lf 8117306064141126238228) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9739988966106397196292) (lf 3408207) (lf 972892979239469092) (lf 9739988966106397196292)) (node (lf 7046750217) (lf 1117010368419266646) (lf 7046750217) (lf 7046750217)) (node (lf 102158438020456222074355730) (lf 9298167921729048674362) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 1098993765584724050) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 3506559) (lf 990910676686569514) (lf 9731940489)) (node (lf 1466517) (lf 9150593946049359642640) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029675162) (lf 828737104602660872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9187586568371679461560) (lf 6789167505832317108232) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101715631349909) (lf 89620667269148) (lf 972892981521170502) (lf 101715631349909)) (node (lf 1581243) (lf 783712100156801052) (lf 1581243) (lf 1581243)) (node (lf 1892547) (lf 1044916484390510612) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 8560036924712169029644) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 878307492667850806) (lf 1319067) (lf 1319067)) (node (lf 14564237449) (lf 1116998268757737516) (lf 14564237449) (lf 14564237449)) (node (lf 7181262891) (lf 1004423675128807474) (lf 7181262891) (lf 7181262891)) (node (lf 3408159) (lf 7748461254658811691028) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3440943) (lf 9002956945263654748180) (lf 1335435)) (node (lf 4362346513) (lf 981891933633462330) (lf 4362346513) (lf 4362346513)) (node (lf 1053955576127045770) (lf 1080987063388209196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016382146554406048989228) (lf 1004413780731969604) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 7453313359374526644262) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 8855121781696298680336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834326425623) (lf 9298239982621621616704) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 1099005865245966440) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944596496403) (lf 927848735286345744) (lf 8707755016679445807160) (lf 15944596496403)) (node (lf 93696104730988573316399126) (lf 927825091356885016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369933) (lf 1062924286098661384) (lf 8389369933) (lf 8389369933)) (node (lf 68727732084845) (lf 972885280778911752) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 5100822572) (lf 1062968273408983122) (lf 12550643867)) (node (lf 1441222253865320504) (lf 7600923335263932383260) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15906709733) (lf 1004418176631062564) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 8117450174931155845132) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 8560036937906308562980) (lf 9463472261)) (node (lf 352291) (lf 1116998271643877440) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 837769591349788726) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 1004418178912763974) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771571798154) (lf 3375473) (lf 990910676418134054) (lf 85771571798154)) (node (lf 16040452267) (lf 1008885487811002384) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930391) (lf 8265105228598277226574) (lf 136904298930391) (lf 136904298930391)) (node (lf 9150697582724241866934) (lf 8707493781512778776584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 878301993096364056) (lf 9003002001051137835064) (lf 5838675991)) (node (lf 3825655833) (lf 837753098675372056) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 122610043158540) (lf 778327) (lf 778327)) (node (lf 141304224653533) (lf 8560280116893024223240) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361557) (lf 136347495456812) (lf 9003074085033454960744) (lf 10537361557)) (node (lf 1613893) (lf 8265123215508996046876) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 882810541465698342) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 1098997065730392076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 8707691955289546227748) (lf 11208302727)) (node (lf 100617059360903) (lf 138549404860492) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974417) (lf 9150593966940080570422) (lf 1974417) (lf 1974417)) (node (lf 1657395039200723048) (lf 1044946171204460618) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187857) (lf 3219847) (lf 972885283060613162) (lf 1187857)) (node (lf 32439284424723) (lf 9298023783451228373008) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 9298276029010826690656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283609) (lf 8117306057544056471560) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10330320810210796666888) (lf 89620667007004) (lf 8560235113882099269700) (lf 10330320810210796666888)) (node (lf 136902151184537) (lf 8265069170114444247064) (lf 136902151184537) (lf 136902151184537)) (node (lf 17248821465) (lf 1004403881905946644) (lf 17248821465) (lf 17248821465)) (node (lf 974943) (lf 6789140486433576091660) (lf 974943) (lf 974943))) (node (node (lf 270363) (lf 981891932828155950) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 1008906378532012076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098345) (lf 1004403883382341674) (lf 8121098345) (lf 8121098345)) (node (lf 3408153) (lf 6789149498030877360148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10268778629) (lf 3195219) (lf 990910676283916324) (lf 10268778629)) (node (lf 7046897673) (lf 1117012567442522202) (lf 7046897673) (lf 7046897673)) (node (lf 1089990970752647314) (lf 963875879145537600) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332147) (lf 127557845188703) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715081) (lf 107214597963811) (lf 9003001993354556440618) (lf 10805715081)) (node (lf 16443138197) (lf 9298275985030361579536) (lf 16443138197) (lf 16443138197)) (node (lf 6510321755) (lf 891817738707189768) (lf 6510321755) (lf 6510321755)) (node (lf 8389615707) (lf 8560054936911655288840) (lf 8389615707) (lf 8389615707))) (node (node (lf 119309428007061) (lf 963877533110681628) (lf 8560280150977884684358) (lf 119309428007061)) (node (lf 16980074653) (lf 85767007600668) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 1099000914557960212) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 7453250294686092181516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 927848737836482614) (lf 1826977) (lf 1826977)) (node (lf 1908873) (lf 119852807847980) (lf 1908873) (lf 1908873)) (node (lf 15906726059) (lf 882806688410271800) (lf 15906726059) (lf 15906726059)) (node (lf 3522847) (lf 8707691946493453205524) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375401) (lf 8117450179329202356244) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 1008913531129298998) (lf 1237135) (lf 1237135)) (node (lf 58829174317131) (lf 981897974504865836) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772246187) (lf 118760075100216) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3490135) (lf 8707854084876131860516) (lf 5033271307)) (node (lf 32438613270539) (lf 1135030262339436640) (lf 32438613270539) (lf 32438613270539)) (node (lf 7852417093) (lf 1135012667535753280) (lf 7852417093) (lf 7852417093)) (node (lf 16846315699) (lf 134154915053663) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 107212047745040) (lf 7748515314347014651954) (lf 5570207763)) (node (lf 16443187365) (lf 702645109854011416) (lf 16443187365) (lf 16443187365)) (node (lf 8389369947) (lf 945860934235734024) (lf 8389369947) (lf 8389369947)) (node (lf 16980599027) (lf 7305739390291907379208) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969714099905612644488) (lf 1116999920441557020) (lf 9002956974950468698186) (lf 7969714099905612644488)) (node (lf 138551351525532) (lf 1080949679992438812) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876069) (lf 860285396368900132) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 6789203536828359393292) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3227955) (lf 8707854076080038838292) (lf 1089541)) (node (lf 12953329821) (lf 105564055633984) (lf 12953329821) (lf 12953329821)) (node (lf 42336231399437) (lf 1135043453861691436) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573168874) (lf 990899676537126980) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 42334217707533) (lf 3162467) (lf 8707691956389057855526) (lf 42334217707533)) (node (lf 1351104630041640972) (lf 7084252365015470014480) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804250415315) (lf 1117005965339246668) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 1080971122617221136) (lf 972892980581646392) (lf 10268876947)) (node (lf 135801968418983) (lf 1134990677302935576) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 738667311078342668) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227553884) (lf 972888579313844232) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698111115) (lf 117660831105068) (lf 9003056058540317540434) (lf 14698111115)) (node (lf 1581217) (lf 963856087936237596) (lf 1581217) (lf 1581217)) (node (lf 15906676933) (lf 1004423674189283364) (lf 15906676933) (lf 15906676933)) (node (lf 17248821441) (lf 972888579582279692) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 7453250307880231714852) (lf 11074117765)) (node (lf 1466531) (lf 117658683621452) (lf 1466531) (lf 1466531)) (node (lf 13893197967) (lf 8855301946572114755638) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 1044943972181205062) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 3506545) (lf 9003001991155533185062) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 9150404794865009737744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711950553) (lf 9150666037728258162766) (lf 16711950553) (lf 16711950553)) (node (lf 13872528070710259515448) (lf 7748299118475156291592) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282175639) (lf 89620398833688) (lf 7748524331441874059332) (lf 12282175639)) (node (lf 66524816023577) (lf 7600923333064909127704) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 1062926485121916940) (lf 1827023) (lf 1827023)) (node (lf 16980549853) (lf 9003074032256896827400) (lf 16980549853) (lf 16980549853))) (node (node (lf 88521223348365) (lf 878301994572759086) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 9150666010240467468316) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 945860936248999974) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 9003056020057410568204) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 8117450188125295378468) (lf 13355901063)) (node (lf 1035927981061849222) (lf 1008919579315667022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7718232147) (lf 9150449853951027707962) (lf 7718232147) (lf 7718232147)) (node (lf 16175177961) (lf 118761349439570) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784712) (lf 3473789) (lf 972888581595545642) (lf 1224996691971784712)) (node (lf 11289920815357025861650) (lf 1134986279256686608) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 860277697908342792) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185305) (lf 6789149491433807593480) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84122774184073) (lf 819744752848519196) (lf 1098997069488488516) (lf 84122774184073)) (node (lf 12550824107) (lf 8855419023669752184856) (lf 12550824107) (lf 12550824107)) (node (lf 1892581) (lf 909808494965243924) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 8117306059743079727116) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 1116988376039227438) (lf 221199) (lf 221199)) (node (lf 1630345) (lf 1008908577555300396) (lf 1630345) (lf 1630345)) (node (lf 16712016101) (lf 1004423674591936554) (lf 16712016101) (lf 16712016101)) (node (lf 3375389) (lf 9002758786880050085908) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 7748542319452104507412) (lf 1335429)) (node (lf 2214830105) (lf 1135007172595253302) (lf 2214830105) (lf 2214830105)) (node (lf 99739700883462732043010058) (lf 1135020364117164076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930661) (lf 1004423675531460664) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476770955) (lf 3440987) (lf 9003074047650059616292) (lf 11476770955)) (node (lf 102816082649227) (lf 1135043458626453624) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241689621) (lf 9298122889031309770816) (lf 6241689621) (lf 6241689621)) (node (lf 8389599349) (lf 1062970465587028060) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 878301992559493136) (lf 7748515317645549535288) (lf 14161191059)) (node (lf 2007189) (lf 9150287705672744402968) (lf 2007189) (lf 2007189)) (node (lf 68725718605853) (lf 122610043125768) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 8117396129536604045320) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969822190145161560200) (lf 100066497314860) (lf 1098997069891141706) (lf 7969822190145161560200)) (node (lf 516143) (lf 9297942725255005323292) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 891817740586237988) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 972878683977482252) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 9003074038853966594068) (lf 4630585349)) (node (lf 15100813465) (lf 963875884313002048) (lf 15100813465) (lf 15100813465)) (node (lf 59929625468997) (lf 1080959575597350958) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 1044957722250641476) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000834017446539126980612) (lf 3309923) (lf 8117450189224807006246) (lf 81000834017446539126980612)) (node (lf 1351139264859242508) (lf 9150287701274697891856) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 135804116066455) (lf 1135026961187029068) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 6789032397843495747592) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 878287699444989976) (lf 9002956965054864048184) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 9150368770466037219352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135155868) (lf 882782499154460684) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980599029) (lf 8560235080896750436360) (lf 16980599029) (lf 16980599029))) (node (node (lf 51129237020685) (lf 123158389325868) (lf 1098999269853921372) (lf 51129237020685)) (node (lf 581699) (lf 1116978477548535836) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1062939679261450276) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 9002920912068589207564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 8560054952304818077732) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 123156241842252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1974479) (lf 1008906378532192310) (lf 1974479) (lf 1974479)) (node (lf 1974385) (lf 1098987168514957382) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3408249) (lf 7453313361573549899818) (lf 9731956875)) (node (lf 16174817425) (lf 8855274904083629555728) (lf 16174817425) (lf 16174817425)) (node (lf 1117015867454570648) (lf 9298167937122211463254) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775554793) (lf 9002677715489687502856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 963877532842246168) (lf 972888583340376132) (lf 12282159239)) (node (lf 16711622839) (lf 9298023787849274884120) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 1004392886789505044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 7231790286609372577804) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682637) (lf 878307492130979886) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 927837185984806956) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 990896932522786854) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 7231862348601457147924) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1140924423) (lf 3457357) (lf 972888581192892452) (lf 1140924423)) (node (lf 7046750245) (lf 981902379597906006) (lf 7046750245) (lf 7046750245)) (node (lf 7718199315) (lf 8855364999165921312826) (lf 7718199315) (lf 7718199315)) (node (lf 2105585) (lf 1044957723190165586) (lf 2105585) (lf 2105585))) (node (node (lf 1187983) (lf 3383707) (lf 8117513241818613563434) (lf 1187983)) (node (lf 8929061901273685835922) (lf 9298122862643030704144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 860280996443275272) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360920) (lf 8560036922513145774088) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119307280507017) (lf 864780749122306076) (lf 8707908145663846449220) (lf 119307280507017)) (node (lf 16845856939) (lf 9150666008041444212760) (lf 16845856939) (lf 16845856939)) (node (lf 1876131) (lf 122610043224084) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 6272640659568023879692) (lf 2056415) (lf 2056415))) (node (node (lf 516111) (lf 837769597188259894) (lf 516111) (lf 516111)) (node (lf 1908933) (lf 927847081589604396) (lf 1908933) (lf 1908933)) (node (lf 7315742795) (lf 882803389875388466) (lf 7315742795) (lf 7315742795)) (node (lf 3490077) (lf 8560054943508725055508) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 972892978165727252) (lf 1335431)) (node (lf 2214797329) (lf 107214866579514) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 1008926169741606956) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 891820484734795844) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476885643) (lf 3318163) (lf 8560054953404329705510) (lf 11476885643)) (node (lf 1053944579064422562) (lf 7084234350616960499728) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1531287651155066900) (lf 9150593972437638709312) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16980582645) (lf 1099000919389798492) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 878307490117713936) (lf 8707746009480191049784) (lf 14161240211)) (node (lf 31339772796967) (lf 837753097467297816) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057741) (lf 1044940126038065160) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846119099) (lf 7305793433487435923464) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 107215269134380) (lf 8707908148962381332554) (lf 6107389979)) (node (lf 1564847) (lf 7600896313666168111132) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 909817291058266148) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 9002839847275296391180) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 7453232293481722200100) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 1008913531800387648) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12249124504285601153036) (lf 9150593962542034059310) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449960495) (lf 1099000917779185732) (lf 7449960495) (lf 7449960495))) (node (node (lf 702640716170477700) (lf 3244397) (lf 8707773021182350671910) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 864770297587662864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061472918) (lf 1117024657037197388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 972854494452875272) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910035) (lf 107212584615960) (lf 1098997068683182136) (lf 1677910035)) (node (lf 4362543159) (lf 8855256894083166552088) (lf 4362543159) (lf 4362543159)) (node (lf 138553499295900) (lf 1004413776973873164) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224719085) (lf 1044953869933412360) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164980977407000588) (lf 131954482479148) (lf 8707908158857985982556) (lf 10478164980977407000588)) (node (lf 1630403) (lf 8855364982673246896156) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1004396186532397094) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 990910674673303564) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 972878685588095012) (lf 4765048839)) (node (lf 3691372583) (lf 136347495530531) (lf 3691372583) (lf 3691372583)) (node (lf 16174932113) (lf 9298122883533751631926) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 122610043666506) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3506553) (lf 8707691958588081111082) (lf 11745222791)) (node (lf 131954281660560) (lf 8043645186436697161744) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033349713947) (lf 9298276025712291807322) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456441) (lf 7231862342004387381256) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 1080971123154092056) (lf 9002920942854914785348) (lf 1253401)) (node (lf 12953526425) (lf 1080947480969445400) (lf 12953526425) (lf 12953526425)) (node (lf 123709890961569) (lf 801722103908155412) (lf 123709890961569) (lf 123709890961569)) (node (lf 1007727) (lf 8707529812508821061644) (lf 1007727) (lf 1007727))) (node (node (lf 14832345237) (lf 927848737299611694) (lf 14832345237) (lf 14832345237)) (node (lf 14430101703) (lf 864791188308672556) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642341) (lf 1062972118746890278) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 8560027921910960783380) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432583) (lf 3457359) (lf 8117513238520078680100) (lf 84122371432583)) (node (lf 3825508361) (lf 1135024766928781398) (lf 3825508361) (lf 3825508361)) (node (lf 1089990970954113218) (lf 9150666026733141884986) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332403) (lf 1099000918718709842) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 3539327) (lf 1044953872215113770) (lf 10805715085)) (node (lf 2007219) (lf 9298167898639304491024) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029609626) (lf 882810539452432392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302006923448) (lf 7231889363602151653384) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119307817394325) (lf 85767007789084) (lf 8117513257211776352326) (lf 119307817394325)) (node (lf 16980123835) (lf 819740897712635932) (lf 16980123835) (lf 16980123835)) (node (lf 1892515) (lf 1044957719029415956) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 8707610877302113878028) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 100066497495094) (lf 1319063) (lf 1319063)) (node (lf 15637979273) (lf 1135012667535654956) (lf 15637979273) (lf 15637979273)) (node (lf 16040960235) (lf 1044940128856637490) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 972878684514353172) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 990910675210174484) (lf 1597579)) (node (lf 6509830161) (lf 1008913531397734458) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 1117015860944044076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016824868412175078228012) (lf 945863680263340100) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1155085) (lf 3473761) (lf 7748461264554416341030) (lf 1155085)) (node (lf 24741897609229) (lf 9150269686876188377104) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 9298276011418640646208) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 1099005860212703327) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 963877532305375248) (lf 972888582535069752) (lf 15944596496389)) (node (lf 101717107859607) (lf 963853888912719896) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 1098953083654496264) (lf 6241755165) (lf 6241755165)) (node (lf 68727329366109) (lf 8117450172732132589576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 13086851116) (lf 1098997070428012626) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 8265006121918684200988) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 118758262431780) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 8560172032700990390284) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 8707610890496253411364) (lf 10000343173)) (node (lf 417827) (lf 1116999922857476160) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 8264979114614571089974) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 118760544133190) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771370446980) (lf 3408241) (lf 1044953871946678310) (lf 85771370446980)) (node (lf 11745419407) (lf 1080943082922672144) (lf 11745419407) (lf 11745419407)) (node (lf 123709622509721) (lf 8265123242996786741326) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 9002641686692668473352) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 837759151089598488) (lf 8707908139066776682552) (lf 5838659603)) (node (lf 8120639543) (lf 8264979098121896673304) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 990868890211549196) (lf 778319) (lf 778319)) (node (lf 17249050861) (lf 8707854069482969071624) (lf 17249050861) (lf 17249050861))) (node (node (lf 121506572230805) (lf 136352529055788) (lf 121506572230805) (lf 121506572230805)) (node (lf 6778626117) (lf 9298140883638609985564) (lf 6778626117) (lf 6778626117)) (node (lf 16577798375) (lf 1004410480183771174) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 8560280119092047478796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 9002839860469435924516) (lf 13355786375)) (node (lf 127005875364007) (lf 138551552344140) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079569) (lf 9298167919530025418806) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200706664) (lf 1062960569982378058) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 8117450191423830261802) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 963849490866470928) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 9298276037806919712880) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 8560027915313891016712) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428900450345598996) (lf 85766403620892) (lf 9002956971651933814852) (lf 10330428900450345598996)) (node (lf 1116998273120780440) (lf 8855364980474223640600) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272225) (lf 882786897200971796) (lf 15101272225) (lf 15101272225)) (node (lf 909407) (lf 7231862344203410636812) (lf 909407) (lf 909407))) (node (node (lf 270359) (lf 1008901984982138926) (lf 270359) (lf 270359)) (node (lf 1630405) (lf 1080963973643681836) (lf 1630405) (lf 1630405)) (node (lf 13282196226605860044900) (lf 1004410480452206634) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424537) (lf 7231871355800711905300) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10268844169) (lf 3424597) (lf 1044953871812460580) (lf 10268844169)) (node (lf 1333122668064718856) (lf 1135026965952036954) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8929206034056095482002) (lf 981890277923455040) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 127558315868264) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187977) (lf 117660831105059) (lf 8707908131370195288106) (lf 1187977)) (node (lf 1515685) (lf 702645107706527768) (lf 1515685) (lf 1515685)) (node (lf 53332555817037) (lf 891787499385962504) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615675) (lf 8707628889501600137224) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349897) (lf 981891931620196380) (lf 9003002008747719229510) (lf 101715631349897)) (node (lf 1581213) (lf 927827290380140572) (lf 1581213) (lf 1581213)) (node (lf 1990851) (lf 860278799299035172) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 972870987395973132) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 963877534855512118) (lf 1269911) (lf 1269911)) (node (lf 15638143113) (lf 123151745384492) (lf 15638143113) (lf 15638143113)) (node (lf 16040943819) (lf 1004410481391730744) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 9002839851673342902292) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p35417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44dc02f801b1016486c88f5105a3d62132405c05f0016202c7c780f503b20302405c3bd23ce44dc9068675220a173c213880b05e616c2906d20d246a44d42d391112422017a90dc56d0ad6121c90d5211a4223e3c2189131246319ac90ac7490c4d4846005809101e6447c060842303b244c2906d235226a169c88883ad0b52415c11c805f0106006c00991e7226e161c2b685671c16484442687ad10c2229c4058f8f0122023c88f90d10bea159420984110b72134421d90a10b6e446c1ee856f0ada15ac2b3826708fa4832405c58723ce44dc02f85a72222484442987b9100616a482b92310026491488f924b109a1eb440585a920ae08e404180130ade159c14f85f504de0a2c90a90a0a48b08e404d90d1053e093a91ac05f23ce44dc2c3923520ae16bc88883ad2456484442687ad114e491488f809b21a208f42f885650b6e0f9c88d5211875a0f0c01a8f8f011a4842922c5ef246a415c2d79111075a161c45383e7223616dc2b29241847e4902921c47d0b5e492488852358c16479c2e7824907e216c2913c8b511b6229a90ac2b104c9017e921911100be48d485040fd876217bc2b2405fa3ce44dc02f856f0ada491482b9243222203f47fb80370b4e44d411c85870ad2159c90a826521a20ac42f882a1049e1ffc3d6880b05160224913911ea4a319cc33a912702324412913d227083d48de2b78569054248da07ed24520ae017c2b785671c0e382c13790a104ca0afc07e5221847200cc910524f9f1e4936213911ea493121c893522f807a48ba921d1e7226e490c01f9248a487017c8f391370ade15b49218024a4974854868524989263fda923c239049d491602f856f0ada010401285af2222479c89b924389263fdc243810f224d48e61118188a46f0a6c868405f80be48dc2d7911100720c2c7fb523780be415c01992371f1d48c62d485a720ae00ec8885229816e06ec0e3820c80bf15bc2b48e071c1648e4868805f1f1e0a6c42bc05b00b20024078836d0419017e02e90a1246a444491890570b5244d402f911b0b6e0ebc029858708660f0c42687ad10ae0f4c21d85a9226a10cc11d91e7226e15b42b492430bde447c210830b2451490e2c383c3109a1eb445385650cea49061799104a47f0f0c30f923d90a248ee46588b6a47301748509235222248c482b85a9226a17c402f911b04760ebc2c39239246e3e3c21980850786213442887ad0f62202c3e388b7051602bc30e82b101ba193c16a523780b601640048e071c1648da078c1cd01e202da91cc05b00b200247038e0b05463e3c91bc0f3016e07340e0820ca46b16bc1379056a46716bc82b523180ba48b2917c0f3017548a69138ff6a3cf169489a91e7245216b482b85ab222200ec11c8587245e093a90bd217101503f62b7856d007e0094085817301fa0202917d1e70b5a415c2d291350ade15a415090d105320ae4916c26f214148562b7856704de48528f3c5ad20ae16ac888803b075a169489a858724560f0c2d690570b4a44d49098083002608e42b78567109a1eb4405826f2142099415c82b123ce4342915c4250866447c0488f8ea453200c3dc88530ffe1eb442b85ad20ae16ac888803b075a167c89985870ada15a49148ff7078610942178433223e44c47c781d5008a02e407a8f0d083a10ec221911b0b6e01541e9522990061ee442985ad20ae16ac888803b075a161c914911f084a0f0a914c5ab222215b42b4841f0912123c91252278922122c912d13109be449a911d057054a00cc89b82390b0e093c21983ad0ada15ac3ff87ad10c2124c24684871fee44c4893810f08fa134426f911f010e17bc2095221854a093a90fc6bb02a60cba90ec2a3053e44d42d49056a437449c26f847ca433218490bc8db1099485685082b904c9484e15082a521a2023c7c75211875a124c7fb801b0016381c70583c3091a00d401791311f1e3c340ea808b0266483e0b981670419483635d8153096922ee10a81f30a9e1fcc47788988fb322ec3ec520b90c2236c3e252098d9e1b6c3be5207827a1a940b186cb240b1f8c45188d6a4071c2c27a52018482091476951ff8daa1b9c3be51fb877247ea8fec5c1063e019413351fb8c0e026c20e51f9861a0bfc7ff51f7811e043615c829882170434085820ca3eb151c325844aa3e7051c1a6818490bb225c42e51f18ec2197447691ef91de22f28f6c8db10c147ae3d6885690df231443751e991b6202a431c85910c5479e2f8828aa3cb052410651e38b6e0f4a414c5af04a51ed63da882890b31ebc42c51e18b46094a8efc3b5078d219e1da85ab078d209e3dc886684a70904129480d904e232c40651dd843614e4039855123b703a48ecc89f0fa723143e9462b844a02d40ed4151829a054401246278c5615a431351d7829e052c01251d5828a050c01251d38e16067c27a51d18192039a8e7c06904cd07be0f781e70dfe0d9439387bf906e23bc46f43a187120e823dec6350f1e14ec064821f0aa2226444f87bf0f7a222c3e988c309ba0394216865aa39b473488984272241473621584312219472e0cd819f083d47268e49125086644328e4c42d084e445a8e3c48d090244ba8e2c4651491470e8e191c5005200b47a451c5a3863b040198ea6a38700ac01880371d5147068e08fbb086246b28e0c433085e3eda8dfc221073d) (ReplayFast.packedGroup 6 0x48ae2e5922a8feb1fd40f942658ace168c07e82649fc73f8c8614fe78a264aaa404c8d31011221e4518886905f234c4174fe19fc23f9a977c5c90b821bc2976c22f09920632975c1a7240503f602e80fc858b1df4162820ca5d301a42e583dca5cf035c06a8024a5cb00442b68252a5c715d400c91cea5c30e543598147065d4b7e29c87930a9d4b5e3c9851502424aec90892d6a15742ac2458487200942ae80b849322b111ee1dd847a9fc742b42498fe29fc34b7c7f0849321554b7e24584871fbd4b7628a92aaa16b052485a52db84820104948856704a54b6612085c123c2002413352d784264b560c981b2a5a7122c8ad52d18926122c8ae52cf834e033c10652cd8f1614f496284651116223447788e31132220c2a781df093d4b2e3c592c98a2a4b1e95d8215114a06cc3f8c84b0fe14aae11092aaa58b065c382846509b54a1e94390631f9e121483345538a72154a961c63f0c7a1612960c395028e0caa95fc5390f16153c36192bd913a234646988d0a57714e410a85150a9d2cc61a4833f068a2cc295cc5c10bd54ade02e803f01014ad615c8296a56716a412946638582198c1694faf884a10cc7d7404f8b5e013a85dd02922da12248d24b4d8eca1dac3a5447b8d1211ea59ccb4d167142d62a286b707b612da7f3cfe72176122485a52b19afa39dc2448e3688f7046423d52af8a2a147c65952ad8802110c1ee52ab8a721e4c2a7880b074113660ca846509b14aa65b5807315e94a9e2ba801904cd4a962a084c9045e1e642b043c780920f1a951c1f503fe0612950c04100ba020294fc4c9045e1582624c5f1010a159414588b1102320f44084b4d86860cf462441fd83fa082c0c24b3996720cdc5a6529d821e11f294dc0110032020294cd28d25214a5e01f8133252b005404052938a8a1504267529180ba099a947c5430a8a11da946c5c90b8a1df2172c23f05c94a2e1118184a5130eec087847aa50f4a1c7e884811fa94a1e247848920ed4a161dd847aa50708ac0c6528192920d0c514527f8486170413151ef81920e3431a878f1142197440cd1ef103149f606482b6a4f7181c04d829aa4f3192432385848893100422483dca4ef2bd40518bc2a4eb3e3c0ac8f529f533ea49398f9d084a3f02939cfa924e6108c7d0527388523ea67d68fa9085e3e62938d1e90f8949be3b587630ded32b66568cb90a0232c2936c7830e4949ae215842722d549a60fa81ff030d214e44b8852a4cf07d40ff818c809f013c1294f419e5a3d042438f1ea4cb10bc2188ebca4c715c42b98718a4c315a42b587189c17172c705525f8b3a1704060525d8c6a0e3c06482b4a4b71e0c37e86110a161c9c92cc65b24af238447188bea4ab18d4309865aa4a71e1c1cf45518a721e3c2a852518b2a17c411e808524420a2c8f487fea49703043ca877ca4930edc2a3854507b91ba636b86e90ef94916163809501b21072921c0890515209646d8824a48349043098615196949065ff8611184148de91b827704e240d291bd09b04da414a0c7c18f0b3216548b9418fa0d61644836418b831607dc0c7484f823211fa18cc38d0631017e01783c300ea017c42751bf871246fa91ac02f078548ce1db806301b20f72915c24300d20b0413252278122106a911c19f0336106a90ec8ef1031484e29c85510362484644d87e991c61fa2906c14903191eb635387aca3cf1e3c29c863308821974384d1ef10e5030638487070b0902f605e800b0181473e1218264a237024420e4e0b8486473a703c603083a106400e870f0b09295e2cf86e30bd523760f380e4916f065426e48b38c6a1972450c63504ae0ada430c091083d215e2ce85fb0c49202e42387c1914622823dcc5a30f63011c12947af871a0cdc8df47ad871a095c31a82b703d60c6a37cc147045a0d440c6424f8aca489c30f410d86860cf462140f18b76015c1ea405f91ba1f02016c587005a44cc2d185a120ae444411c803b00be093c01691330b46415c2ce91350b3e168488892231f1e15bc2b685691c0e382c1509213021a48dc86890a105320db413682bb1e1a00f4078885701e608348ea808080bf00b489985a12222167489a805f005a44cc40187b910a6168488885a3075a415c01d85870785017e212911f245600b489985a12222167c9089136805b017c786802d10151a3607d80ba821b15bc2b482a12426043486845df81ba0b5207ec069080100b602f8f0d005a483488f83b10b5244d42d79111084a17bc2c383c3109a1eb443080fd0106104c268801b23ce44dc2b6856b248503f602f8f0d0b5e4444016920d223e0ec42c385a9226a10941e188510f6222dc42787af116621343d688a70bde173c8f386f5226e15bc2b682752142446c2ef86190bba295c07e840124a201a412880248bbf1a342ef861318051bd637c87650de91a36346924101f9446e02f8f0d04ea42842d79111005a483488f83b10b0e16a489a8425078621443d888b70bde479c89b856f0ace16dc2e9911b0c321874034871f04ca44c415c90d1243a3e3c02381d9017d00b6017802d2466444290dc7970e95483602f8f0d243648348885225a476200290dd1e7226e124c24684871fee44c4893810f243548462b68569091a121c912841ea41b16bc405c27b20ad017e02f83f12221017e8f3913700be1234898405fa3ce)) (q (ReplayFast.packedGroup 6 0x4e5e2a992f502c54e563ef87d0a727201442a5391a3b2154a9c7d21d0f994e361038184a7171c1420284dca7130e7c9c3d32902c54e1695a80e4a707146c41253478e2e13e2922c12102bd209610a80a325f24d1c44f81e70fa60392354c6ab0282128231cc6ff03260e2c28d8785042a14e444c889b106e1fa4465836506c606cc0da87270e4a491404285f10cea0414052861d116a47a441288a705160b94354863911594e060a3832ea68718cc9a1537f808a02e29bec3a1269603929bdd3310cb54de63f587df02bd4dde39393758fe223aa7bfcf7f054a43e29b9c1b526274c4c0725371832e13729b7c1f9040e061a9b6c14706614dae02e91cea6d31e1428b861726cf4c3497d53658b82473a9b1c13d02c54d863c383a0a55b1f543f792ac81bf4c4c06f52ada55a037a9afc19f09ed4d76319843ea6b7065428793598dfa1372912c595054a4884912861ea68f08549a353538f064d4c97c4b318dfe2cc431a8285264f22f490e8837264e0ad20f7c6ff0e4e07bc46f921d05694d5e0d4871709ed197e09081b28cb3197c3a88658a6ab084c9a753539136227c46588c326994d4622d82d8a69f1e441d0534d8e4e1d5c32d534b8faa211a9a4c79307414d1e97c921103694d163e08820a687032c21f53418fa6039a99fc78f267b18cc995865ca677230c32e5339832606d299bc091017d4cd60da921125f54cce38584f6a6632124464532f83661f763f487dca65b07ac0ae532ba63e154a994c7e3108d4c9e0f38364a64b065437e846509b54c8e319865ca6434bec98fc7c1118d4c763eb8894a63721cc3e653198c760ada98bc5c125214c5607392b50cb94c4e3e987eca623495c393530f840e0632986c7272617232c44d5309a5f2476407348118f824bea3fec8110ff94c1e4568898a60b01cc0518ea6a3b7087c05391db25f54c0e02c805b04194c063db87faa5ff16742f552f383d6039a46ec8dd03694b3e8ed92f8a59b07cc45752c581ca196c95ac7d711914ab60f381b4a53300f405b927d80260202939c3d7096d49ae37e88a2a4bf032c07352558f0a146c97d52539186196a928c83b1149491639285910e4d0b161cb82c4a4530114914524387724ab2624c23d189122ee29c88baa47f0eb491f47bd89fe1ef291ac24325e509961218264a4271a9496651f784864a628f1c2152425017e1d6805e9c0f0ee492247ad867e1eb259cc4fb24e5136629d84d88a9f1e2c2a74b318f06495247bc543259d23d629d92c491e710b493548f184864ad2477c38f24f9238e5988b3891c3090c92f48db8712494a469c2a524a123161d69234916f17d492148a38a7622da44bc3af23c51ebe3c987ae91270ee4703484b848a47da15ac38f05690a3611e828c851708f41454415876210521e7c3af079d0f561d783d486370e3418d42b7871e0ada208c3b108210c761c6831c85670e3c15942e7847e0b9a1cfc389073d0e761c4839c87370e241cd43c3875a0f0a1e8c3af07a10f4e1d783d288eb0ecc23a44dd8a76137221fc53f087d1fde42587f69093212c424483b909620ea41ac84b1069208e42588228fcb212c3f247d790961f5a0f9c8a303e51fbe45187ee90e3228c4384879914621e241ec8a311251f5645187d48fc7228c3f14007907a001a402c83d10091f2e41e87ca8f6f225c3db47c9912e1f22461c8c5118521de4628876903f231440f4815918a205243fc8d310fd221646988849197238c470488d91c62232436c8e310d9204e4718812915b23bc45647bb91de1eea445c8ef11152206477888090e723bc439483791de20da416c8ef1059219646588648f8f232c3e348a791b6229a3d5c8db0f551d86479876091db23dc3b048b191e21d82457c8f50ec122b647687608acb22b42b248ab91561592454c8a90ac9229e45385648ffb22c42b247fb915e15920f9c7fb03e51fe63fc81f28fef1ff40f947f38fee07ca3ddc7f303e5001e3dd80068f6f1edc00347b38f66001a3d5c7ab000d4bf602691de86c70e2c1b1436587160d9226dc53b09b5127e29e849e894714f425144a18a7a1282220c53f0881103e1d8840e88270ec4209440d8762103297dc5390a9d152e29c854a8a9b14e42a652eb8a864baa96fc22125bd480e2a19202a53f150494f529184864a421e3c3b5078d4a761dd929ca5f3087c2a851bf8f2646fa911c3b92445489e1dc9226909f1a24427486187722182910c5952441446e1dc911a81e30ebc07851d38a52474a163c397058d112e2a3844a852b091414a4299848a0a6214bc245052d13c62a184f088430ee4210441b8772106a20cc3b908310cb61ca832c86630e541984333872a0cca23bc3bb08ed0dce1c9837284cf090c13342638486098a134c24304d10a6e122829a88ff0eec23f4479877611e2130c24304c112e62a284b8896f151425b44b58a8a12d2195c39506550cbe1ca832e85df091c177429d848a0a721eec3b707b910761dc841c883f0ee420f447d877611f2258c545096112ce2a284b28ac315042b044f98a8613e227ac54309e913ce2a184f289ef150c27b51cb8772472a974c3b725d14b861aa92e0a16b130c85a52a78b521ec2947c3bb251d49ee122927a8b07160c953521f872a487a8fec24323f94bde0af92f5913a1f7e46987dea5e7382c13385c108014bc6168845d05a5) (q (ReplayFast.packedGroup 6 0x368e212803b248e200c42983c29b330e4c1cb82a1052e3496a488cee987b0b8ca488ce685c708fc6dc8393072a0e5c13d826104c636246c78dad00a6004c2b885730b660eb4017829d1b0617c41708d95083a10ec44b91eb10b2213445488c50cf234946cc42e18be20eb411f8393072a109404483c3109a229c3d582e305c230f2692c395072e10bc2198da31a4a137c048847d083e00542b882689b970e4c1cb860701360a726decceb072a0e5c6de8dc78ace098a6e2c571083937069db88329b7b33ac1ca839723be00241304db9872a0e5c2e5806904d136d61ca839724fd35462f486ee99d733ac6dc4d29802602e2675cd291b9e33ac6a8848d1b6934a66948dd307f2372a694cceb1aa234a46e38dcb07da36f42438db5861e37626bfc44323f534a66e58db5294635fc2c78ceb1aa252cc97e8dbd0076491c40188530ffe47ac0878555078634a46e284df253a11e42bc8499094a10646e0843b1bab16dc1e74d2999d6354421284271baa34a40ea87490a6d52ce6758d51294635fc2c7856b251252cc6de8db5294635fc01d92471006214c6758d510ad64a7426f8dc52512043c1e184271a5201140ea81330986372aa59c2090eee0fb41ef84b6a92f137c4304ceb99d637642498db899d733ac6e7848f1b7336f41f68dca99d70c0c6dc94a31afe33ac6de8747296609e46e94ceb9b96528c6bf83f504ee33aa6dad4a31afe0e4c1c894971b6a0a8414f8dd51a521d240ec8386a97319a431354b78aaa14daa4fc433078552662d583c6a92f528c6bf9499293e525aa5ac38516f552ce2cf84891b96371c37094b18cfe1a72a57c1190d120bbaa56d49b015d52ae2d68252a9330e4c1cb9498a9530a5c14a94a78ad252960058252a9470c2c6a8830d1bb2124c0278dbca9430e5c1c880fb05a1527e1c98397274d527604280b0a9371f1c4005499811e0a521eac5b700aa0f52a4bcdd5054a34a2a4ac0ff05a1524e33682d2a9230e541cb948f80ba0982a46c6350cb5522e1c586ff115952263c8937d843a4df2a43c84911d952161dd8a29145a28c4519868788ca101428291828d071a1c34154838dfe1c9aa40c22f029215843b284b6a77f03349df547f88664012a3ec149030d503e10f80cb281e154aa3dc21b02be1f7c44e8552a8f306a438b84f4a80f1e14a0354778f3e1bcaa3ac79f28d94d2e9a5839ea8e7064c37f8362a8e31ae4199546f8f0a140497d546d84521582a35c21f27a951a610f8552a8cf1aac0a0831aa8cb0a149d454638a3606d2a30c13d0d4a127aa2fc52326ed2d0e5b993771685517644e889f11a2230c365875b0ca920d641a88a4a8b7475c01282eb065d5156319865aa48351549208c1ca8b31d5c32a54438682510aa26c6ff042a146ca265457868204ec353831aa8ab490466d86171961514e2ee913ea8a31a94a2288d70f82221c2a981df093d306ea288c1b0a062e2aa28c5010a362e0aa27d27b048a13e404b81a3053615ec01253238bba4c8aa26c61326cd512e309872aa893054c25c54478436058aa22c6a50d8d2f6e09d813d17b5510e09d942ea8833ea447991510866464a089c11702260832a1fd18d1f76109c8b2543d8c2a1844613543b964e184459154398c2a2dc2a1bd4370a2e146c583543796b6146458851c1a3824582a1ad381028e0bd40c44c4d827604f4626543381522c32a18c51515fd50be3c5939784364e5aa16c7870dfa142c9d153498f1e184c37e85010e4d49561109348a4a7148c3088783042a49549299366a85708443c180a50f654f1645693c491bb08443ea87ef11b9509e0529426a853032ca13c211284b4954a11d1d901c94f4e3c7821f27a54f2e9e580e4a843087ca0fd39101cd507601e80b6a837181414d5419842a4952a0bc6fd0e4d50563f18832a6f34de40dc53f9a7f206caa09c61126ed5046a088bc30a4632caa08c51b0a2e2ebaa07c43f10ee227aa06c153096d502e0a484b6a813144c9fa5407a5f64c2e9858724a80b032c0648c3283df0a140f753678f0a4d9aa01c3bb077213caa00c7830422184c05192c4a7ff051c0c2806d01cd4ff698d80e6a7f74dd40da53f98fde20e29bbc1930dfe4ddc0da53f78fbe1fca9fac61326a5494e44f875724a54fce13e865ca7e34dd439253ef815e1f2c42a53ed8f6e203a9f5d30301014fa698592faa7cf1f7c421839ea7cb051c0c453e3824206c29f0d1d927614f7e446889aa7bb20f426e53dba69646fa9ecc21700e6039a9ebc3a1036a1fbc42353d5819603929e9c63301964b123d9c611276904e644088990aa504de09c813705ca1ed43d953d18c6a228440c865a833306640cd8024a79f185432d53cd8276058a192c20d064a0b1a9e5c7d30ff14f264468874a78f04f49e153c5917a196a9e1c163272b4e5407353bb8792110292ec6350192226444f921d0fa6230c92e93bb01c91ef60cb87050f7922e630f87cb11714f0620293bf8c7610fa341c6830ef94ef631d82b4a7770a8c32d53b9908e4ede3e08552a76b032431a92c4a767084431c9254a763032407253af8ee60b1a9d6c78525f54eae44f88c30fa6226490e80c90c6a22cc477827501cd4ea60c986ff06c94e9e2fe8296a3cb15148f253a58f0e4e8e1d087272743232c420539f843a029c9be539d82560494012539b897e48329ccd32b0cb5) (ReplayFast.packedGroup 6 0x1f1e6bb85b90b6e0c44728424f886600d41d685f1054608f4455824f0f8e1484a4e4bfd97fa1234a7d4bfd8be20a8c11e85891c42540c71483b3086a1c7c339824e90030c4474b447f9af611c41858db088e33a346bb94e908e235ec400847f297e39ca400c5450a8e16e42db8dd688ff20042c782390a86151c23f85ed08312006a758de90ffe39fa23fc3b3114e19e43398df905fa3a92238ccf11d1a53aca748de91aee200423f85470a8a54146b5826f1aa64ba46b285f1010a00cc2c7823904f63394238843307e2358223fc47f1d1911ce68383c288e30ecc2a285430a8e2ff45fc8bfb08e60f342389300900333c474694eb29d237a40198d770b1e150c2a384190ad237fc91085f10a82151c40188010f9248ec17195010c3937fe21992fd04f609e41378dfe9bbb17c445386790ce637c417e8e3699e33a34a758d5529d633c46bb4db79bce377c24094bf1bc533c613c8ddd04f609bc67894c51b6d37a6152829f1bd153a6a518e8ca9af15042a194d69bff33ec6ff94c51b7d535e42a88510f9648ec058861f1c9b06b4a744dd79c9a4ba46eb4e8daa16535c74655158d4e22b2a6bc5410a86535aa89c3111c6d54462fe829aaa1f16e42db8d939b024ba46c952df84421e4c1cf880b25bd542e746950b1ad154361bf82d8aa1735bc6b080351aee163421383c310a248ec42a87cb010e15042a185470a5e14b49eb81ad0e3635ec05685ef2a021862a7ec3031ab93a3674694fd1ae635f46b7848d1ac154162a285470b7216dc6a992e91ac953f674694fd2a0a0fb4a5f8e89090639a2a84c17d25255416a7e8e8d2a0a52fca84848d1ced5426a7e8e8d090254129fbd3f702b9541e0659420aa0b52fc71b84831c41540e2a285470b7216dc70ccdbf25d23862720c5450a8e37349748e409ca315142a38ddb25d23942a7ece8d29f9540606e864f08c153fe1f88d14a9fb3a5c73d94bf1cd60fb42438e28a9f7121c7354e8d861e3a32a7cd1ed109a0f0aa7bc5410a86142428a8caaa9eb00d405887cb10aa0f0aa79c5fd0c45536698f865aa9a70ae41344e8da98235cc6b584811ac235be1f68d6e9cff163c01992469c5f150c2a392269aef35dc7174e6f8e8e14b26bbce7f298239bc2a0854329a612046bb94d91d193a863fb88a50a9939fe7508e2f9cfe38baa78c21b0f164beca77d2bd0d95539e1a492069d433a84249848729ce35daa76c5410a8607642974e7f87da39fa23fc5450a86151c20d8419003615e423f54eb8a86151c04d8607084153a638d8530a9cf52fc73754e58a82150c29654e38a82150c29783850a5953862a1854708361064005856923bd537e3a892faa9bb15142a194bca9b70c0c3a553bd819a4ef2a6cc1d70e8e14c2a6bc1d70a5d535610a94cd25f5534e24984891d42530473754d18f2218cc10e94c9a9920e7aa67c78f25f2533698f865ca9970e8c16c54c9a6762112a63d3a10e49531602e803f02f2530e07f8080a97f15142a194bea98319fc94754bf821e11e2a5ec3bb109d52ee02092b2a9670c2c69154a38a86151ca24c5fb08314f5e2a085430e9214b29dbc7850e554e8e3cc852b28d94a7603f82d8a42f1e1c37e93a29dff14e4289868f0a9e4af43634e9d8f3a1bda74cc1132509392614f8efe9c571c2c2784df786f60a6a6f0c5fd0c4937662b982669ba717ec20e4dcf8ae2473a6e5c607083d371e0ab84ce9b7b0ae48e74db9810e10b40574db5830605c41064dad8a5a067c29b4da9833e13e2208c0870bde10426d1c5552375104621684109b331aeca244d95803602ea12cc23b04b2096c9804d8f84264f5a6c4c0fb0179361e2cd803b248d360e42488d89a871e3436388d910920e7a692c78d073d346e2f8861c9a2f004c05d4d11801a006c05c4d038c224b12675c67f2509014e6758db500a533de0ea80b880a733ac67b805290bb21743fd4cfda42e0f0a67bc395072e371c1ca839704c233ce004825280a736f40298cf30b1e16346c44cf39c56166c6d440539b7a33ac0298397072233be33582d299cf169434e85790c4130f609e9445112f48140af47718b4a1d0c34e42e189be11da029c0531c563624a48827b19ed014e0298db919e619d468882e11b1e09ec6dc8e490ee2225c67e85f11b963782170cd1105c236b413d8d0285c334442db8675047e0eb41c98395072e33bca488ce700aa00bc1308263002615c414e8d830be20b843fd8d9510ba30f420e4cef8cea0e4c1ca839704f609841319491112e004c2b885f1053a33ba679ccf31a2e37da679ccf31a2f0e4c1ca83971a4a0982029c393072a0e5c0298d1719e6346c692c01505de15cc1314d1b872a0e5c1304cf3872a0e5c6c3826100ba09ec6794d179d3a0bdc6fb405380a638ac688cda91d32524468b94a11a8610cc4628d0790aa20149104c3d88760f4a171c085015d014e1718c3d00a6524467b405380a6340ea488d1a80a71dc467e8dcb00a617c469240538ee233f444b867900a533f6a488d0280a700ec1ca839704c2098ca488053002615c468391eb083e213426f83c3085e344244bc771075a366411f88a910b2014e6dc8395072e0984131949100a6004c2b88cfd1a06107421d88968ee3100c3b88da29b3336e41ca83970b6616dc134805d19f91dc63b883930ef60e541cb8d990ae2182413480130529)))) (q (q (ReplayFast.packedGroup 6 0x1b2a62ac13d027631527b0c6a71bb93bfe30a80a9080a3eb2752c78b1d1b086c2a94d29801234a2744c1c1016d39fe21288c49cef0c7c1334e73885a10fa717c2211c5d39a64218e65905e519a728c4bf281539061b6829a9c7b086471747018e02104a71bc1d9017938be3c993b9237d389638293069c43083c9bc4e19a9de154a703c6a70d95381632a86cb1c0723444604dff918619526fdcdfb20c210b47af4dfb886610947b04df9811e02ea6f8d1732332109c7e44c498b6e31226f6c013053134063c38d009bd3530474c4c49854631226f1c593247d335e27e8cd69bbf00d4a4f4ddd8f023bfa6edc7832895376610a94629baf0d34a1a42658b5e09926e6d49123ed353e1cb8e06929f08544a74ce5843e353a281c50319c91f1e2d287c69b930e04a5a4dc3819a4f026dfc197271536f6284932489b3142426c454f8a72153a450c38f114136362cd8d8c9b030a8c6c04dbb8a3e53da6dbc4bf290136c610993609b4308bc9cd48b7847a22da6cec04123c1364e2a191d29b1b00ec1e14d858b1a23126c0c0850be20a2a6bec4df083d35ee35d940c9adf16f42df877c9ad717046de4d698d4e0c626b2c01b001a03e40e780b889eb067c27a4d6183fe07dc0ed4d5d80c608326acc21902bd253e28192fa929b25344a785849aab084c10e82191521354e23285092031353e064942325f134ae30987830cb5348e06586330881343e11a87a70ac1342e04c84e7083d341e3ca86ee9a03142c37e9417285a23a40ee93dc99f718cca674cf186b60622672c1950ee9335e47a93df0a99213e10a81b28f6b087ca374775842a06d23b4c0cb26264ce2338c78b288904e63c5821b0272518230dc3031c1d16ce1a881888acb1694238c5fd0f8d108644088cc87eb05ec26743e98b9e040c187861a87c300f402e8bfc83fb173c6e68103049e11c430d8d2b1b0252fc6e481fd19ae09e46dd41fd9bb6120ca768dd08207040c0fe83f507c20fa413d8cfa87d35304244827b1a150f8608194c107c212241fd8e6887c30fd41fd8e24820707f42c7823907ea0fa41d783e10a8a150c2a385b31b7e38dc2458e210776213c23c928f1be2040c00d80150ae619c42bc84211c3a09ec67d9291062a473c17287b50aca0ae42fa8dde8b6707f42c7823907ea046c1f483af07c215142a185470926123c9588e971bb60eec4278479251e37ec081801b002a15cc3388579084239942d982e5062a099a2d9c7b50aca17bc9eb8ea483fb0fd42e7876919ca046c2a085450a8607f43ba84932562376c74484790b664a3a3bac5410a8a150c6df8e2108f24a3c71285b3802a15cc2d941fd841615143ba854303fa36fc71083bb109e11e4947832f002a37620fec11b041615143ba854309264ac46ed8e890776213c94781fd065e15cc9484ce58ed253046ce85ad060e3394676c04104a53396702827d1a151da61fa8489091636341868e3687eb0fc402783f507da343a1fac27b07da36820fec7690a8215143ba81fd1a0d0fa62e78ce519e211c41fa83e919d933c62a285471b2533b62a285471c313396676827b19c933b61fd8e408f8f1d1431145b983a64dfa2d9c267069a0d3c26743e18b6e0f84a8185b907eb0fb472043e18b6e16e41f083e9892612241fa8e5087c316dc2dc8e4107c2173c30d94bf19ae0fa42438e5087eb53041f443e18b6e16e41f08e4087d315142a38dc925d238f21f0c5b90b6e33c41f0827d19c90f861f094dd0b6e0fa471e87c72a0a12241fa950287c31f1ca828ced07c21da43ba85cf25261bc42db94c11c7a122469143e18b7216cc2a285430a8e4ba492483e1002a540c24484791b9133b61058775065e16dc2dc85b303fa0fa49488dc299cb15142a38d0125d233b23e3c5b90b6e33c42e7811b0f8e09e46724d2387da540a683c6f1099d33c62a285471c064ba46dd4ce58a8a151ca874cd78dca54225fec0f3010122d60bc80f3256d186e1278d230c3635ec455c5410a8e19ac400461b849e348c45584711a9e08e445a8bfd1afa186c6bb95050b1e0ec43fd88531ade358401d842507852ff62388d4f1aee09e4a7e48b58bde17c46b494eb1aa922ae7178d68900303ec230461b8a8a150c33986751ad652f46ac44718c3653b423847c788e2186c0ea85410a8614ba30dc24f296511fe10f92ce88e30c2c6b984711af611fc6be871f0ede1da43a5861b09fa0bfc6be8d770ed21dd42a18d5d0de21b0466b461b85fe35f46bb87690a821dd46ae86f10d82337223fc24f1a46011ca554471849e0c2c9538d22849f3a34a518e8d1aee11fc127847129d635542c494e11ac200d4219880088e3093c7468d7308e235f4246861a88e3093c7468d7308e2186ea708d6088e353042408d6a849f11fc2388e8d1aee093c30d8da70f8e53846c647c7a97e12046ce461ba9d636142f882a30b1253846c6803508661f1a127cd7708fe3a34a70861b049d1f1e91f871b29c9186ea5f858929d615042a185470f8e377ca818e251c4208f404282a30be20ecc6ee87c5116a0fec296852f19f61c6c0d680290c36540405547c7a9d61f1c21980350b1220061e185f105460214219803529ad1f1e3e394bf090e378a127d4e129d6093c6db47c7862237b2127d4e11aee52fc5fe95131aee5384a5f8bfd0f8e1624400824f062239dc33c82f91bf5) (ReplayFast.packedGroup 6 0x9dc81e55fdabf640cc13a905aabf709ec13690a48b8b17148e755f98b8a0b048e755ad84de3b9a897c77b0ef2005403395ac847708ec2498489225d08ee88c848b221d015e02b823b01124c02780c6730cea3c02afbd0a705424242763d5f71d8a3b1c2438eceabef57dc24984891e6557de792848b1e3557d6244907aabe70114ac255f19dfa09bc77255ef9fc209d484692d11fad57b68318fcf091641b2af5cf0d20ae09b485055e997e64b7c60e55e78616062aaf2c35f05e253daaf1d0a1226609d478655e18d2e341aaefc2c12bbb0e0416955dbabb609d413d9030abb7413c1369096abb33ab41508ea8abaf0a847b750ff853e43fa724cebd1c923b827bfc2a11efd57563b387732b5d1a268b291b5090e467208cc6890231574e3a38312917317c41518085117202ba0c7c593031d574677a82a11da9573e19d92deaaef1a6c2d8550baa1655daae6c34716a9536e3b6876729b5550622895408eeb08543ba55cb89864832ae4c1931b1d571e89f82a520b555261a09548a7331e3c9cc557b84320d1cac35577aaf655daae2c77b0ef2570e0898478a73318549cc55c1850a4ef2ac6cc85193618545fa5007a032121c8035553ab1a0d1caa955bf8f22196aaded4172b774c7c32c42b3850a0acaadcc31b10620acaadbc78f27314f8e10793e2ab6b08843c9855310164952ad9c7670ee656c634b86f0ab5f1a5c37955ad83560832ad5c29f20f9542eabd821904262c2a393c6ff0326542c3935251a83249449d455a98a2e4beaa20cda90a5911163b385610a4a1112a03c1ff040e02748ea44458bfe111420c5155843e56a27d4c68f0a26501a479cfa9288223cc21a843122a956a605285192669197e290865eab4f1a9496655a58c22520aad1c52726bd562e3c6958a9063207c41855a18196322aacfc5052a71360e6c19444ab3b12fc0c44da39b4646d2acdc219041e2a9aaccc2210aa5565e2678400ab2b232c3905325a64a4bea70cc78b0d4a3862ac9c1cd046d046608c847cab2304b494554138f06504aac7c7ef02c9543e3b687732a1d1dd60c98774ab1b554c19d893cab171e0464c53e98a364fa2ac4d13f1f2610cc88a55878f220e7aac2c10f0265560e30891baab03170c1ee500b884e402aabfc61126cd55f63c5878d192941863c69060aaf7088410a821b160955e611985608c9b159c32655779692083c5cf44498892170c200464d8ad21932aa0c5752a8155d62ff841caae70234045820caae3180414c556f812e0832ab6c4c3281555ae28a92deaa9f4754aa78024a59f0854967556987820efc980556785e60dcaab2c009002602faab1c00b0531558600d8132aaaf0d04aab553f824214843c2953eaabf185c9e05307868e4c1aaaec51529f9389629c8e25129d556e30082969c43048428f8e20912f1a9409e88970d95555e3c09556aab3028c7105557841e04843479548aaab4bdc0f281212595554e4a2834113e95056a0a9466aaa3095ca335415a82a511aaa7c12703090bb61a682ecaa9b03245e7554b8ae615e432655398a7e36fc3829538a60f048410c852111b6210c42387df0fde4c1aaa4c13b0d4e540a4d3c3bb076e36644d35547a91620faaa2c32f065a053c8e75543897a35eaaa0c57b0c994af62fb86228d934af4364553f841e4bec44e889b0fbe1fa4983d30702bd54f637f953b91be1c92a9cc88d116154de2de85eaaa6b14849fcd47303264fe2a99c5f70c4954c63c0868f0d8d4bd628a81210a9a4bd40ae552f8022007c05f552da26a44442198f8eaa570114099552987760edc2585527926624dc2c249bf937626fc2c249af935a26bc2c255258676381a176c2ed27014bde10d812125ee4aeaa3fc705032e136a366d02328fe3d4a364c6cd0e9e1b22a91c19f08f9546e3c2951aaa43067c0ed551f8dfe54763478724aa37145c2a555198a22144c6024503842a140a3bac7750a99140e2a6889b01521fa42815517886a3e6a0a6c4b7029a12c2a89c21b0a22124ca7e53c99b7e4f246e1550f89f207fc25c484f83261fa4427550ba6ea06ca9f4d3e9290538f61a38e3ca7831e0434793c0aa1304840b255058a524d7aa31d4630d8d1f763ee815aaa07225c36355018f16154aa7ed2f70a9953ee174921ea9ef054c19953b7a7d24edaa77c141093d535e3b3877329ad53b61a986f08eeb48443ba54e986ea0bbc18954e58f0a144c97d54d7898e1bbaa67c51b25bd53161fd93a2a96b12ec6bd4e058f1238120a6c14d08f952ce09d9396a92302a428c9481842a4ce2a37c4f709e2068c9424dc18f163702a31c8cb119d370610d8dc0a8971e3c2a954358276057aa16c5051921505e3c7854aa81b20bc18d4dc19b82515a9eec10b02a94f5e35383410d954f0628e872aa773045410651c9a3923e547c484251f151c7638e88ac9e533d0c794842d1d754e6e0d481a108f94e2e0b192050d8d4e260a98330a6f312f437b5325a3b20382989d1971f8a109c8b741b9a3623ee42199162836f06549fd941682cb06dc0ee81b882c305940ef8160a60f07940d952cf8a36506490881b8a56f0dd414d400180020f0a958c78d24914a4e1a48b4aa51f0194133524984324e22744c08d1d1148fe8358f6b084e41ca8fbc613190d474e0d4837280d301a48e74e7780ca39da71bce3728da02f2830c39f1b06)) (q (ReplayFast.packedGroup 6 0x76ab16c79f099615828d3c481091a469ab15c12b024a0e5c973820d03364e72b14c243058d589e93d82c6a75f4ebc1995625843a0e8240cc6350cb6206415b56158c764efcb0a82b6ac47141c23291a4ac434d2c072561f828e0612aead5d522e15876319937aac37159c2b88622ac33141c34790ba836f084405181b6ac2f180c20c45e58bca1784060561590f220821f4c3e91aed4dee3c8937b0739584e2ce85710bf21ba42f554d58f1e535232ac4050c661e0c308850b0dfa1954463883d10f21374b08c1e7087d441e0838105220d583e1a18337166958163c787851939377e2c98ddea42713f490956038cc2580aaf9c1d52be5562e3c5958aab37085cacd557d8f1255f2176c6b505d954163859504a7131aec9c440698b9601a2a42c3b929094f461c793d0864b0e5c1924137827604daafec64b0c820b4aafac34317d957c6afa95f1190957d619b834518a157c619f8c42a45b44cc9169056abdf1d1418955e9abd209e41399038abd341fc13590be9ef757a47bd8c84abd30d141a48b44abcb0a9482150a3a2c23edc2139188a07709cc13c903aa08b428c89c826f20b13dee1a18b5891770e2c45d4f5f9ebe0a9415190449ebf3dec1508f5eabc329cc2328a7aa1ff422c87f8fc4abbf09bcaea55db87ae35eaaecc16326520e6aaebc09909d606aa017c0ff005d57568d3848920593f4624384931fa209bc80d4fcf9f9e09bc96891709fbf3f44afa8fda9fa3121c2498fd09f9f3f3c7ef826f20113dfe52892df145100be332802e9e233dfc7884449889216f2ad9c34516d553660c78e989c0b1a9c2ee8e04a643084c34d464d8c9a0cdc1a28c5ca0971774ac44ee98f1e5364a0b4ee1ac1e57f413d826d21893b7e622833d1691311e623833d16951ff62fa87fd116d3aae3c793210cb522ee0c980cd1175203e2f785f1219d112682182a31eb9063eaf79070805f03ec38d8773031e0e0476f802f009e0bccaef8ee1065a112482590d7101e22e46f182a31d5610cc79082731dd13aae5f6833717b1378e77e82731dc922e675d82731d55203e13e8271212e3dd485885f100520a8c6f14449831e0e0416982b11dc2577c224802f009e3b7c07d871b01ba412c86b880f1d5e3bd478285f1054600d46f1480f917200a4ad98d810546203c3e482e30866562413a909aab67424413a90d491733dc413a8f92805f3b7c0c7838101f61c6c06e904b2bbe0b4c77082b12baa3b441fc83ef2a6e161c01795b31db500be1388277246e40c47ac802f117157568258ed107f200b4a9b55b384d63b944698eaa9dbf112476f818f2bbe412c86b9331a3863bc69988f4304e63bc2998c27d04e243228e1cf13214e09d489f50d78b4654da825d5b307f25752770c2bd05a53b7e0c784492bbe3b4e76f905d1da63b8276fcedf1da609ac7784edf9e2609b48534ed384ee09c481f45bda0ba3e5414f90d6831f5794b08844905fe576407d871b01ba3b7c2de8a5707de063c1c083012386575caef82d30562576c8258ed31d5222e476b504ba662419445c904aabb7470c92387ff23d2576c75b8d811df5576e13693311b024252aebc0fb08923dfaa6dc2a52bad3b7e07d844905fe5844aec845b29b613ec19a87732bc2584caed95df07023b7aac6cf371dd609bc76d4edfabd20b4c15895f11dbe1774ac692df183d576e1c082ff2c22576407d95df2bb60b4c158960520fe09d481c561381f641c4aef95eeac23112417f95d92bbe44baaf2c2bd2bc957661f683f92bb25844aee555d842a0484aae5611857a0ac407d871b01ba577cb0895f11dbe3aa47698ed70b1200d445c55f1ac02234caf85611abb657bcb0295ff005202146c0880f0f9202bc219906904ea40d2b02c26d04f6234c7ba55efabb657bc15195fe9bc710cc6f148b9886622e2aecc3f92bb157961bd955aabb31124aef8e98a0e341c4aec55d784da575aadfc8d31df54cc67b9826d1ec93dfe7bf904b05463d92897cf39218209b4840507185460a947694f11a1f23eec14f90809d333a64864908b04da3d0a74cce991dc209bc7784e9984f6579247bd331269d1a6e998839a8c9b325c19f8c4488931144a99864d2bbe04042d390710b3a1dcc34d8d07059203442d4856d0ad60dec3a483851da210043b98f1108923a64009806711ee44ba998d3312b7d41c622883f907da54cc32696052b66130416095330ad6193406881011d320c04a99869b20e23b1a975d2eb1ba541c6a9985a90d3641c2b02d5330b520fe4aef96051da1582e24684811e65581618084512a66193422d83e307da0404068869b0ad61dccb02960b2ada3a64763560f9dda3b741378f3cac0b54cc1f6845108b60f8c080864d01a215ac3b9960b2ada3a64a9995df0b521a6c3a4960491ef1dec3b684f111ee374a74cc77b0ef23a62b05d5330c9a577c164877306be582cb06c2f10665582e1af8153099d58267b4826d1ee942a613b826d2151581e1389040ac0b3f841369286ac07169ca9956019d5609bc75d55ff9ed209d47ac55fda10a09d481d55efabb609b413d829f1ee941c67f0826d2bdd40de8388275206d579681f827521153fd67f98fff090e3fd2ad6c345067e2f5a9c9cd8727263632788c30128fa5792768d03d1dde3b7c76882731da93bbe788827904d63bba788d5ad1e2140f6afe827d04e2) (q (ReplayFast.packedGroup 6 0x5a86685820cad3f026c3038298ad3b1a0423e569b812a111c20d561789ca585ab4cc4e7037e14bab4bc67f2d2b137c23e520b8d66482a681c339279911ce01a84330b2611ca448c68305dd21de3c18d0289bb101438281971b7e137444881e110ee10fab14cb730a462c3a6e7c2bf239d12be25783dc90970da417740e98572373c42540e381c60784074561b871a04ec3fb55bba0fa124484155a583f608240c3556f8f0e06542878d8ea7fb13fc20284dca7bf032c9fe8d2289bb4bec9ef84dc9037204c40d54ff8a322092a75c3e30895479e06591e6a9bb09c413a86caa983586c97f54bf8f0656926f6c26304c215c46f6549bab764be2a1ec2a321b14fbe335862690231e3c40853e7852a024cab753dd868a46fa9dcd38f01cd4ede1a59388a5271a5c37a525d86a6491e35986f6a33b18d48bac78f299a5902893c78f24ba5902877c4e108ed3fd611d8ff4929328a45138024928f25244a38024a0ef3ecc877829f20ed09fe2ee827ea0d71194a304fa182c23a5e10c93e69d230ed46a085ec9cf70864b214e6ba7ba083272dc57d0ade18a2722c5930b1a165c8de40ab8066491ca4d80aa9c53444489384891fed383e1a2929299372dbc1a18c9a9a0310146804df5a87a308c30b8cde9bcf15c42b485ea9ba345d48a44da78aea15b42f54d778aee15bc2f54d738afa15bc3104d418af615b43104d1b97da300c1a38b1a9a2b0914b1448f19af601a49c448b5872a052c9dc882b8d660cba175c2eb0655187e359936c8c373d7c871906b053e3e822f6c55511e515161cb839125e10fde8119165091246721f4c219043a2a6a173c5f10c3d093e048922e820b012c8f041038c663ba201bc2e71c5200dc6d383f71d2e0c44a608d73091239aa01bc3e9020a00dc2cd824f1a2a151432781030c362314428826d247637443348e911a3618746f385ed1095186e2a18547244e396c33384251d21151608285410a8e2002127c3fd020504160828d15049e0fc4714424f820a34546a083f71d2e53047358489049e0ffc73d43f78926121c9db8d72820b35040828e9707ee396c081854507de38a22a2d4eb1bce02142cc8033006e151430d843329463a4230dd3ef118915162a381030a820374336846087ef041474b85991a8200dc08183ef1c52109c4628855100a361a1f4ce2905cf0fb473d403785ce3454082803685cf00dc1fe83e904de35da0fec08f245d041613b861a806f00dc6f382a1053e07f201bce9729d6396c45a83f71a820a940438e911c1e17f401b810529d6396c1d894dd047215142a38df51ba24ba44788e4505ce20ac3db805529fd37d613783ef1aed0b9e1b0836705ce37d21fbd4bf2d2a0fdc4258dd0ad2b15c41fb8dd105724dac68a827b1cf60fcc6bb43f784de09b46bb83f71a2952fe74b88b51c1f124c71448b59c1e35dc45a859d0bfa19a431253b7a97e39aa45acd731d220a9445a4e0f9ae6173c12788b59a82023c0e980fb26fd07f66a088ab1d21041e2ce86690c4504160838105276d040e6bb827904f609bc7078d1503fa040c6b9824f116a3502a6ec6750ce64ede6fa94dd1cd545ee3c293b6a2eb45ec2439174a8b35164391480bac82202cac356938a0e23d2441c88d11055a461cb86490ef95a3e1d19056aa070c3c1818188a66b085499a41ed85ee487a0f4c53f0a722ed4345875903d2078c3a981ed27e21a5c66241ed8a7e14e4661853d197a1a2c3ae81e303da1d4c0909503066a0cf46b68c5305fa487a0d1c1a70345540e0909502ad1b0524b45c223030d5a0eb418722a7f74fec39253a18e4a4e8469256898b4a1882b43c8e52d0b2344a98568391d621241d056819ce2122471852738d621304939567f8ade160434e53f18a424fc432f567d8b3e1a720d1c1a3004959ee1ad818aacf3081c25c5677840213e2b3ac70b09f14d1e0d49346ace71c3c3898584ace3003c0108132aac3002cab040038a7e14ec001566f891a39e2a7cc03529f25992044c53f0a7602242fa8414acdb15c4312566b8f3a1ac4377440f802a04ca001c85b23d62194426840f00060f0ab32c53f0a765992b34d1eb07a1599e29f853b0bde10326eac53f0a7a3752b32c087081d598e02a83d080ef01dc94156618bde104ab2fc6330a2a5352b2ec4c52c65596e3cf929eac2b0334b0a47fd847a1ff2b2cc3950d661df2a73c21700e6539a6e5c09b1b95595e35886f09b2b00346ca5655801e007405d40e183d6038235bc6b7096d506e1b7941a8d031a14340877ca0c7120c8315653890e41da7eac48d09263f52b28c5c104cd1efe3df8364ac9f1e0437f93a90f7e1c9233dc67d0cf61df26c1c21d0f1a360c1cf564d8422028c0da530ba616152a98cc0cd2631592e31d825711dd592635786ad0b094ca61a19328a69708749a556478d4a1b2a905c35526d936e62f48e9c882336e49058410ac8b0874039934ba696039a994c073288e4ca48df5643827a1a943c6839f10861f7c44288d11ab2518424586c6ac7f4ca4ac343db8bc658fa0a6c70b0e0e1dac2608d070d2a05341ed80c08f371e6c1ac95b0ac831e3ca34563f8bce0302b1ec7950e95502e358835d28160f9c6d0563b8f1251a444e889f11a2230c361875b0cb958e628892deac6f1a44683563584ae0c6ab19c6b1096d58c62e3877c9033033440c562fa4d2) (ReplayFast.packedGroup 6 0x5b9c00f8011059602e48bec5250ada15ec1da83b90c4a45f44d189ab133e10140529348a2fb14941da83b9014645f453d8a6914aa10149a4c5ed1f4d45f60518525042213ec8be8615149a29140ca80cb26e545f62aa8fba9dff5b9c2b6801f0af600441dc891d22fa24941658927120e4d2448180b7289a149448d86251dfe2482a26c907124e15b42bd892b0c46184c48d83b91d2202a47dd53498c6614ac293891b1256496c490517da2fa0b2c493517d86fe240c10a84fb0f1e4bec44d87e91196241c8be891307760ee49a3892126920ddc495517d89f65204054891aa297184ca414ea1921e366448f48f98bba5352234c78b0a950f363da8ea105960f32204c82f28ad0f3649383cd080e2494483837f07020dd4481892b289a244a203c4c71a1d0f366d38929124e177449396e7123a23e48be89251a1e12ec48f891b079a1474282892b1c5624821e6d14b07960f341d583b507720eec8c891a122d2101c204846708d255a28bec9290f1218ccb719179a99a152a8a5c3b5076e0eec8be914b090245e2b71c51509fa240cafc89209d431ed41bf8ea0a9cf539c542878f1515539e3c4878b1505537e1cb82bf1cee0832750c7b5003e004405b8ea0a98b25a46cc897c9d430b2c7505429814650a2750c3811a823a82a42c7890bba539a715c3b9077638aa7bec6332b6d3a86b7383b5077223cc522897901960b2c52a8633133e50041c08a5e9ca3032c319940090d7148428989828f6b21ac32187b490d721ac51b84590f6937de052933890df1304358952890d7394427d89171452087c4378a410f0a4bec44d88cb07760ee44358a33268e284ca418a3f8c2e265a437c3bb077221ac519934714260e2c2a18e5109f6245c10f96e7145a28a43da80cb0a7e0e5c3cb8d930e1625c43be819310de28fc3c59335132d21beb2c86b113ea28c40a08ea090d7394427d8917043e5b9c5168a29019610146fb860b10d610dc053899690d721ac4378873113e537c21f4df7adce28b45148405122e007c2bd83b500220ee44cb80bb25ca029c6fd8fad0542185c7be8df71481394651487b5003e004405d83b5077219ac4794db78a4e57e23d5c0cb084e10cc9ae870928a904fe3d5813f08d2127a3ebc3b70776052426184b28f6b5b9c51689170f6a1f5c6db8a3b14821e0c1da83b91a8228a43088f231e56515421388c70faa038a6dbca3b0fae29043c187b52dce28b431983b5076e0ee41dd96e319f613242008a290b9e369c30886550cba596c51988bf09f64d1c4659483142533eeb7384608faf5b9c1dc83bb0fae28cc38584f10a4a11823ebc7b51476245cb738a2d076a0edc3eb96e31b6e28dc72884010b9e13f467d4e51899a28fc27e85dd19f536de48b801f00220ee495284c90a5628a405c8971080a02947d347d789a228ecb738a2d01960edcb748a371ca24d7443d87d701ce084410b8971128a14ac6db94849ca3008c00c801f002210144a447b59476245cb738a2d019601b494d87b51482394451996e9146e53144b88a2904221014073931b26b95ba67288a33043e039c3e9889f09fa4be2728c3b907765414385897109e213ec2928a29146e029423f47b580da28ecb738a2d0c6614fc1db83b907761e0c3da8a372dde28cc9a38a1307161bfcb7996e90ec228fc34f86a51ca228c2b79c7832de55bbe51d96e7145a1e0c31986fd2dde5ba4b79c8c314525bc6308865aaddf28ec0118019003e004451f85dd0caa2522b74c78300da5b9c51686330a7e0eecb7496ad2dde28c41aa89f5071a1aac3b056e78c965b9ab77c78307765ab4518853d099a01b41dc86330f6a28dc2a083fd14525afc93786f70c22596434f945513ea22f4461838d29161d84b76ca130dfa5bae9a38a328f6b032c10f80e70fa6227c97c87b5283213ec51995f912e15ba61dc83bb0ec61d9c3cf87952dce28dc5208a2d043e032c07387d3113e4be43da84fb09e228cab73c3b70772036422556e5a22644a4243913cadc7245c0398944adc30ed41dd919b22c2121c8d74ec5890a120476256df868e590aafcc19f280554ee28e850514fd4e3ea35938f277947d606c91f4829f0d4c3598395065e0cb4105814f2bf21df26dec6fd1b7a1e04347888b2a755b763428476adb717a4260966aa47f18447554dfb9bf648faa90c2232a415b662908baaadaf0d241a28b4eadab2f2c1a48b10ada70d3ca7d4cf182921314678473d8e1611f2274c77d09d25a72398c73d0e621df2895cffb222a122489556d18d321bd2b67c35125814cd60c9851901524cd2b66c35127115b2e28a9334ad93146c10a9366ad8f17dc2fc877cad8b04ec1a09446ad871a642d856c1a0ca41d42448fd2ad7f1dcc3b386f6ad7b1a4434a8584ad7741fc3609082ad731e8492e56b7844658ac0c456b5a046124c8da56b39f62121c7de56b18b8e1ac41ee44b58d6212d2b57c0390785033e06980cf083902be01a8085015e1f143e591e910aa0a2c2b183c2ad5b052435884c509695aae30a85191d555aa68828d8cad4f00b42f59132aa03087ca8052578e42495c32b56a5828e4a3aa7bc6bb29ed5a8e26f8118ad4308b4b0f543da28650f47cb569f860e0bec90f47b78226137cae19695095215e4b5045b785725a7a1d9c0550b6e0ecc0148589047a02142f888a90ff621643db846907a9))))) (q (q (q (ReplayFast.packedGroup 6 0x46128a7d2ab036145260118019003e00444a350eb880a49aa86ec6b30de5436682f90d9053e3e5a85bc6fd0f0e1c92856c0a31b1d0816102877ca14703d4a0e4f9bad663e6a7d6c2a51f1d3bfe33582d89ca30ff430f48698d660cb21e5d2e5079511d629e853b08e9037e0b2821101bd001e0038869082928ce1da83b91466459a6e1cd4119ef50fc3fec7fd229e10b47cd49a7a1463bfc8a7842b1f35214e3a388748b33007c0088cf687970f2c2cc861f003e0ed41dc8d871006214c6c6922f0ffa370ca1f47fd884a39422ccc3b920de187c00f899f245e3eb22c7c4271f710f2e1da90650af60ed41e585950b1e16648b2916322ce19a408386971b4d0f2e1dd83b522b20ee48a783b722920eac85b90ad0b064b8c15c89a705625b9c86e89a30796119c3fe50b7876a187c13783fd22c541ce07f861e9f5b109c7b24eff884610c47d34e7f9e4e109c75b4e5188663e9a6e1c66b2bfd290667e8d80947f074c05b4a378b2639fa519cfbd084e463a518c6350c6628b64e996e71489284e31a863314d65b9c4f449f5876a0ee41dd914f090e46024e7c5930546187491e88c4931b1dac3b186f292e31e54ad7468d8a6e23ca30fc3b7076a10042e7866d0c3e1a324a4c3a32bd525160a3835525d9241e3c789452c811a364db857f0ada007c2bd83b50aea00441dc8625133e1a34b73819d13461e44319865d118e1f043ea88792b3226bc22d80bb120e50fc10e80cb01ca10b49ae468d933e15b42bd8625136e15fc1da85750772263431a868d08b603ec4d788f30f1e13ec8bc468d931a267c2b6857b0c4a26dc2bf801f076a15d400883b90176241c479943f233a39444d789c3089a14ac8be89608c3f0edc1da84010cda15b400f857b0022478430f862512920a643468f10929306741cc96e70ada19b42bd86250b9e0ed41dc82d908b603ec4798a4514a2295411087932679251631994cc91470b6416a83990339187e45183b7076a100400891e10cda57fc788801f0af60a640ce82b909f6251422d8da7225e187c30a92ab1505187e1cc8f7f066a0cdc940861f13f1251600f857b114657fc7888299033a245e1cc82d89147007c008868c90eb0ed41dd849da156459c8128489233d125605380e2879b28446cc8a768363245c0118019003e00442288949147e28dc29c8917079a29040ce89cf071e0eec516863b019a21d45198d931c56265c4b884fb032207d410a854d113a226444d887f10e61eec3f48441087e228c518813d093a05044a289f500fe47cc08d81b1084e1252451c3b7077636643eb8fac90eb28fc5168a37079a29040ce89cf09fe10146e193c910ea21cc509888d1132228c1be89709147228c3a6894e947f116c48bc19d05ae00640088023003e252448b844f1459265e1dc83bb2ce9245e22c8a37122e087c0ce89cf07720eec4cb80a727624e3c3e6828510e6284c6e196ea9453087c07243cd879a28fc5144df791d21f042a54a3b843e1406a1192fa879b41cc51b8a290a2e37dc9b39073146e0f3451d821f08ba245a1e6d073146e0f3427d819d139e18d477443cd8c9e41cc51b83cd12e21c6cafc8a330a0242dc6a080fb1dfd42de0ce89cf0c6a21dc48b507388b241cc514871b147635043088555079a25c41da83b907760fdc0ea943ea0e728a438d84591476350430883cd12e236dc519850b0772464c202844d14591f3e0a487ce9f5b27d409d89449bef0ee41dd86ff2dd90f3638d83cd0a6719ac6a043cd879a14cc6fb8fad08ae28ea6fbca37042a1e145148523033a273c1dc83bb145a4bec44c889b10e61fa44658dc3277e28cc9a38a13267210b4a414533879a28dc10a87851452148c0d6871b003e0ed400883b90776245c05c88f325f614cc44d93470fd237dc5094fad945206744e7942b08a2245a1e6ca29079a116451d43cd833a273ca15845b122d06761e682c9079a116c0ce46558a4a38aa0cec19d12e25b9c51683cd146e08544cb8a290a32117451d86330c2a3aaa0cec3cd059a0f3416489971f5a290451d96e7145a15b42bd8623044a0ee41dd92e5216e4d1c0ce8a33145255a430985750772101432a8e6120e609e415c94df01f616f285bc997148228ec3c18633142628a4695925b117e28cc46595f909f6452a7d6c3cd05920ee4a828a33132e5b9c51682cd14764b94aff90b714520ae430a840520e643ac07d829f1f5957fe2b6857b0c4942de1dc9505146603fc5148615080a42dc839826d1e5555a69728a3b132e15b42bd83b50aea0eec52086230c2603fc74c8ed31b4e1bb452b86889dff0ed41dc88f3145139463098611133d1da63c487688f6b184cadb4769819618cc2ee9314879b1ed41c087b50ed20f3427d96e71ca225ec4c482cb130a18cc4b087831a5622fc4658375229625b2728c37f0f6933ee190826690ef087c75547698f6a0f3467d87688f9f0edc1dd84bf09651da677f87690f9e02944cf47cfadce268c06589c304220b2c4db863310ee267a3b4c2cb1dfe028c10884fb2dce0ee41dd876914d2032c07287cf0fd2593499c819514424d1c53d47699dfe028c10884fb2dce0dd47288a6d0ed22892728c0a304221e0c30993771ca2286267dc7b519f60f329a4d5ff04f6582267dc2cb269233eaa6ac3b7077604ec09e9481940e3664538544d9b3227e29a4c1ad1dfe) (ReplayFast.packedGroup 6 0x1e2c10f92fb114a21241c093dd036112ce1d98655096629441c090ea89671a1c259878d111912ce1c081b1076638ac27d89970322195434384b3124a136e1a292de896715fc2b6857b0aea455485689ae87670ecc3b084db08b614340cb87050a760e2c34383b70776246c2848211145a116452a88b1107a07cc47a8135149212ec259450d89b61d8438283b307161e6434389790a564e8c22c853b0046006400f801114aa22c494f84bb110e251c8358a4889ff113452244db8ec20ecc26d84ff10a6116c226801f002206b405c850d07762474b5980a50c3e15544be84651f65214e27f876109b614341d98405035a008c00896b30c3e155426481331251136e3b085050ec20ecc26d819d03620e0c4b293c912a1136e3b081970e0a0ecc429852b2746225442492a50d0e15fc2b6857b0aea136a44ac3b327461d8444a8dbf11ea25f622684bb14c1136e22684590976136c23295e12af625324bdc2192b0d136e1dc83bb09b6460c4478405110a2984a30894a90a71a1c3c68761076615041b08023003e06ac9b38853045e1f3c4be846511ea223c44a88851092137424f8969026a0e5410684c90c3e03b4b12890290a7008c008813312f61554429497b925210144a8c44d12f524a61da83b9077645448c18489202122c63c483b7077628c445786a50d4e513452447bd8c6654e23b0c4ff14f60ecc3cc8361003e15ec526876113560a6c30a88b1050a27740ce87bd2ce922c61da83bb21c643c487c84810aaa43ea3dec5550d0e4a7c25d845b12a229bc49082172dbd1d86aff84ff88b20ece34383b309fe29e44d58a4d0f1614443b08921043e1ef42a989dd114a1c0c0ce4761859e453a27fc4ff0ec222361c081b08f7b087ca8080a727c11d8627e92aa89ff0ecc528850509fe1d8422b8a67279253123b0ca510d0e1e34282844f124a29445338dbf112a1c0e424962489ff06744f08a510a0a4f242278a6689bb1194a7743b3a9ce0e2c34383b70776137415a8a5114aa28c4526891b242614e427e870525f226fc52442b58d0e0edc1dd898712525b9c15a8a8314f6279449392130a72065c064821f14e654046cc88a51416586c3eb8956856b261c49496e729ce0e2c34382b50a761c141d9948113c245e449287611162141406487d31186223432d937111ea18542168a7107960394261821712a90ece0cb87050a765b9ca73838b0d0e0edc1dc84ff0a9622943e083b3115e18b431a844b12165acc0619213043e187ca0e89db2c36130c49d43b38d4a1a9ca0e87bd1d410ad61c58687076a0edc1dc83bb14f2277451189210a2214e42a580c9233a18d410f8ce51132227c755921d115a1f4c2168433056a1c0c0739145076645324c3c43b08c1137622889291426261c26e86330c76279226ed4e709ba29e453d8511282e227c46193cf1355288e1db83bb0d4a1a9c99e4a138a7e539c1c58687076e0eec5288a551462293490984fd0e0a29244df9416930f1144494853f29ce0e2c34383b7077606744c38a5114aa28c45269213044213f43828a490a9e26fe6cc88992a2a27e24c3c19d08a224a4a73898709ba29e453d8221273226aa26ec9bf09fe13724dfc38b0d0e5204acf49878eae18cc5418a7b0442065c9fe4929a9ce0e2c3438a6714d2298c29c921309fa1c14a15854b0d4e1f04457863513ae573c0ce46878d0e24a45114687937e1a1c1dc83bb268e261c2968a74930f0df44c349298d0e2a1452d89bf15161444a0b88991116261c49483b914262a3ca828a7d1b7e11445354a138d0e2a1452d89bf15161444a0b889f1186284ca7396f0937f11744944987925211744c389bf0d0e2a1410a8a5b0a222a2c2a888a510920e049aa81b0a1d74b740d849bf8d0e2a144c382151252296c288857f0ada15ec2ba83b907762a3c29b878529ca29d444c8457111629ac8758a7d268e288c99a89be9f3b3e747d984871f8527a628892aa925324a4b758687150a296c288821f0a9a227c3e980a7276227a4b73946b14d55bae2bf856d0af615d44df56e987720eec27c8dad09e11a1e22c868694eb15fc2b696e88d0f15fc2b6844d14d6296cb59861f0aaa12ec53a868714fa38acb74c69d2dd11a1e1dc83bb0d0d5ba652d8a8b076a0eec5478d410a3a1844b71d1a322d6121c8dd5675acea187ab59c3fb2ceb15b400f857b076a0ee4312922f19ed58461be8a1eac130ed41dc88f314a1034e1db83b901a5253e3c5894eab5f0e2c1c789caab2b06744b255698c6a18cc49d96e71295537e107821712050f361db83bb0d4a0f32893c21f224d522e14f8f8ea2fb0ee41dd88ad29161bf48be54cda5ca48b2a62c2cd13c152061db83bb0d4a1a9ca40535990f220f4202961126b150fe29e853b14dd3a464a5813d14c1370e1da83b91d22370a8acc0cb0192456214cc399033a007c2bd8299214715b42bd83b5077218a4a9785ed214550ae1db83bb13fa36645304ea1876e0eec75054238f160edc1dd86c70ce20f3635383cca83b0edc1dd89c71b32276a9b3c3b707761a9435394c4a1470f2c972861f003e428c788533d94de36645015281ab2a226a935c2cf1249204640888c6a4b707fc0c440d381a6112a8c2c389071e06744f0517d94f24d1c50f51798c6618d48acca672dce2782516c0cb019228b2310c4530c413e967d284330cd6)) (q (ReplayFast.packedGroup 6 0x4a04a8d405789660d942bf856d07661a741b086870046006400f857b07560ed42ba83b707720eec347851d03ba0bbc14c83bf033a0a7413480570d0e0d94259851d03ba0a641df81b107660dfc29b43bf8ec252043c087612a3e281c472833b2d090ad66f88faf22ae10b47d1429983ba12cc1b2851d0d0e1a3c15a857f0ada0ecc34e8299077e1374b7043bf8d0e0ecc15a83650966077414c8db706c2008c2bf82ef0a3a1a3c2b6869d0032007c2bd83ab076a15d41db83b907760f3c205819d053a09a42aa8057a32a46948b6917f221643f4863867902120efc1e085bb0bea015a1e7c51d0d1e1a9435086a30d4e288c47e8555079d102e28e868f0f020e64a8f88e511a254c419d955314061f3c3de89fe853314743c0936712d20a640d8833b10d5077625983650a3a1a1c347857f0ada0ecc34e8023076a00441dd840b0f7e57e485d96e1280604cc0ff817b02fa4bb40ee47bf881612cc1b286870d1e15fc2b683b30d3a007c00887bf1b6e155405f8a328f7f0edc1dd8d9909660d9428e86870d1e1e041d9853706fe06c43b0951f14e2239446883452889137651981d510e9102e1db83bb1b320c5425983650a3a1a1c347857f0ada0ecc34e83b509ba1a9435086a3144623fc1e7852d081615548b3440b8772102c310c555231d102e2b6857b080a1094a1586211b450f3e1d583b5076e0ee48ca916d22fe101420583bf10ba0f3a26ec4b306ca1474343868f0afe15b41d9869d0af60ed41dc84dd232a45b42128629237513761db83bb1b320d9434384b30afe15b41d9869d0a6a14b426e81d91b851376a1f851d0f021bfc1c5845309ba298c3df88ad0c7627740ce82cd124208741a2883a8f7f1a3c3c0953c89bb147434787810f7a29846df888b09b91ef628e86ff076a0ee41dd84652d26457c8c3888b084a237c39044b38d0e0d942bf856d07661a741db83bb0f7a1efc6db8a4d0d1e12cc6cc8a492c4611942aa919e89670d943de87bf0d0e36dc52689f90d4e12cc52487cf0a0e1e048a4834110d754c446788cb2a3d20ee3478781073e4e84421850711a2288ca9847bf856a25e20eec2b50d0e0d944c1868f10d61e0437f883b1f521c940ee87be90770ad4343836513061d840ce8965050a25823deca510d0e0d943c086ff0d1e144c98547618dfe08847d444dd91be547a259c4dd11065a4a1b2c3b314be0ecc1db83bb06ca366453b82b513121a1c2bf856d0d3a19542598a7f242623d42328a89111e2214a3089590ec21164286cdc303aa155443a44b387660ad44c48655076e0eec1b28d9914ee14f42598687079a0e2c6db850d151229b43c5854b1132229445688490c7627b49ee819c8cab13ecafc953a86cb0ecc50882b5131212cc34383cd07160d946db95f9151213ec29c878b0a1a29b42a58899114a22b4424863b0caa27b2286c3b3056a2624afc86871b6e2a243c5853909f612cc1e6838b2dce27b42a58899115a113c31a8a8c86cb0ecc50882b513121a1c53f850d15120d942828a5e86cb29fc1b287890f1a2a340ce845313da297c9e48a6c86cb1ef44f683650c7618d4536845315190d960cb853b09660f341c588ed115e20ec443836509ba0a1453b84bb07951ef61e6838b2dce0674536833b111a20fc1cf821d12560b3454687bd14bd22364458dbf14bd14361d98a7f032e284415a898909661a1c27e84691132229441b83650a1a212432ac19d067646fa286c9ed050a270a259c3b907761bec3828da914fd0ad60d6857f0ada0ecc34e868700460ed400883bb10a6195429a82b50dfe143452684b32c3236f409987cf1491143615a86ff076606b432a853510a615fc2b6869d0d0e1e041da83b907761a3c8ca91a522da1c9421384892b1e23a215ac3b3035a195429a885307161a1c00f8011079a297c53f8705111a2a243c5894f1c4a2264316888b1b7e29b406982b5017219ac286488d8afe15b434e96e114fe06b4011801107761d8409989590242354c25d8a768ec315fc2b6869d09925b8232ac3b30caa1bfc4468a5e8cab19541d988530ec1223632a83b310a606b41b087610e9a225444695c890a7147c2908a5e8ec30ecc343876114be1e04347872511be23ac41b88491b6206744e99465133d1d863438761035a0ecc1b088950f1a5724429888c912b007c2bd819d053a428a446c0a91385214e0c981ad07660ed41dc82990362084c6c793a50152182c2f683ca8ec306b4a97465587665ba437d865489671a1c2598a508cab0ecc0d6856d003e15ec0088655017218a4286c3b3035a14dc34383b50772143232ac3b3035a14dc2b6857b0caa0b3c314952f03624b74b044655876606b429b8687076a0ee46a0952f0a1b582447984b3842a3ea452f43b38d0e0ecc32a8997032238ac27d84b30a1a214c6d3845129ce0eec6c9952f0ada15ec1da83b925ca18943b082c925c6223444a80a91bf60e8c9a480ff1ddd22565288a4513a6295431d88f8911b1a1c2bf856d0af615d44d789b713461774b2f47618afe15b42bd857503620d146c792ab0ec23dfa429c57f0ada15ec2ba82cf03621e346c792ab14a21d8605489ae8a1b12cc1d98e2b09f60eec6c986550d0e260c3c5854b113a227c46888c30a1a11744c2450da6ce177436588b3068a5652259c3b31c5613ec1dd8d930caa1a1c25989831206) (q (ReplayFast.packedGroup 6 0xeae1b280190022034c011801f128e01fc06e86870fae2924352826903ba294414c84fd0f160eec1dc8057142e4d1c1da83b712f214bc4a7917722b63cb444e805500be23442cb858d0d850d961c281b483bb034c0118019003e00440ee87cf128e0edc1dd81dd1b3206d406980570d0e285c14c89f906fa04ec1a08979041e04842848195265e057a0eec1dd04d3034c8e2829883bb06d40698057142e07741be897883bb034c22d891b003e00441dd81ad017207742aa83cb01463ec20eec0d3053214240d681b50046006400f801107764a944a38133024240620dac3ab036a141c14c41b5836a1bf414c41b58afe15b434e86870d1e07741d98365036a09a421e87810a7e1c9446f88ad0d3e1a941df84bb2a510efe0698a4887673a142aa8e9284d30ed41db83bb1ba215548bf41dd8d0e1a3c3c081dd036a14fc02b83b90776287c8c29481268e29e437e872511ca237c468917d2a6218ec4f08345033907761d981dd1fce06720eec6870766144c234889b1196227446882690f1607741df953083bb0edc1dd81dd1b321a1c1d9851308d2226c465889d11a209a43c585490afe15b434e83b5077e1b0c971827d04e63bcc86183f51fc10efe3aa872483bb1a1c1d9851308d22274468805703ba0efc4f841dd8d0e0ecc2898469113a23440ee83bf8d4e0cfca9841dd87760ee49a386870766144c234889b119609a43c581dd14050ece134868707760ee402b8a25268e29fc27e8469113a2344a118335110a0f342a4857f0ada1a741db833f1422366453b8465234a467c24f853107f6133c09a959084d309a434341b58d0e06d4134c68f075506d60da80d314a209a41d5c0d314bd09a6134829981a6015c1dc83bb142e4d1c52642698d0e144c234889b11961e2c0eec6fd0e4906d627f80d38532077414c81b500ae1a1c2bf856d076a0ee41dd80d30d3a102c2968537268e28943478269230e455c7d7848903aa4052069c05701a606d41df840b07660ed41dc83bb092e45348ab848b20020eac7cc80a906f612ce1c2896c892f0ee41dd8497230e124c80783ab1f49125e1da83b9090e122480a83ab0cd60ad2205c3b507720eec8a89183090e46521dfc1b50e8e0c3c4944365877218848ca41b5836a0a6622c80d2836b06d40eec4fb077e38ac25941b580ae0ee41dd81dd268e287c14c83bb07724d1c02b8d9312da08544cb81910d0e1e2c2a5889b0fd20eec1dc934712da264c05481b485331a1c02b83bb077207749a38a1f0f16152c44f87d31136232c06996e9144a1bec3478721085a113c22e8a1928d6244a0eec0d3089e015c14c83651432298c24b86870f1615fc2b683b508161a74536868f0dfa07748b6440b80ae0dec50c4365880a102c1b244978a0614ba1b2c6870f16152c44f87d312420d944d5440b88ba034a1b2c0a728d50a6653c840514cd034e02b8687076e0ee41dd829914424d1c53d853b0a0a102ca738a83092e57846cc8a0b071a1a9c2a58899114a0d9426a84d7080a22b4534862d01a6112c3eb89270186255c10f961a86cb1a1c14c840b29ce2a0c1dd83b900ae28849a384972bc229ec282854b113a234426e8365076a140c8a8449785320eec24b8a7308162a0ca7383650772015c510934714f6141434383b50a96227446884dd22b6140e1be852c89bb0edc1dd8d9914161a9c3eb895702760d04a8986c6892f0a642058a8329ce0d941dd83b900ae28849a38a7b0a0a1a1c35284dd0a9604e4a28889d12ae0cd4442887f0446127c24b8135023606241fd928a89bb1a3c1be8a8c88170a64205844d14d1102e1b2829907760ee402b8a21268e29ec2bf856d080a102caf084bb274627d434e918e88170a641dd83b900ae28849a38a7b0a0a460c2aa918086cb007c00880bf05320eec1dc805714424d1c53d83651506261428284dd01520f2c25d95e10aaa102a26ec29907760ee402b8a21268e29ec2818a69080a0d9454184dd0aaa3e9a281c29906ca113454144dd94f614141da83b9134e102c25d95e086cb0a641dd83b900ae28849a38a7b130a14141dd83b9268e29ec28189b68533015c1da83b907760a6427d836509ba57fc67b85ed0b3214bc9a3850d0c2a264a2ccc36500ae166430a837d132516661b295ff09ba0a6427d83b9076a33dc2f680570b323ba4b08459987720ed467b85ed0d0e45e4299c5dd2b7914361db83b907764d1c4cb8a1f04023ba431686330896286226ec3650532015c04f84fb003e004407d80b90a560df450f846112263394b7389ca86cb0a64343857f0ada0ed41dc83bb0d3a35041b2868f0c220ad48b991a9091240bc1d5c0fb0b310d962bf856d0d3a0a6402b83b9077628949a3852d0a1a14d214cc6870afe15b414c869d1a8212cc1b283ab0c2a270a259c8530a3a19544c442998ada15ec3128298879f47347c8429985320ed41dc88f306fa54ba14cce2b00ae287428295ff05320ed41dc83bb2306456c21291a28533015c7158a1d0a0a1a1c3c48465079e0e3435382990c2a0eca14cc3b90532464a205c3b507720eec8c1915b084e3eca14cc53b09aa101450c96e70532272a1e7c3b70776286c6cc89f08783015c1d943bf8a22141453c43b386f6264a1d5c3b507765b8a1b2c68f2b050d86b4393c0853b0ddc0d842998c6a4f12134c3b90a6646620eec517084a) (ReplayFast.packedGroup 6 0x648bc91850756193c069856d0af60ed41db83bb04761a5c3118a890f06184c896911d222e126c244917d0fb6058211dc20b0756055c00c80d300460ed400883bb1fea08ec099837f03621e447d0420b89ae015c26383ab29aa055c00c80d300460ed400883bb0772082c3708ff5047604cc1bf81b1043258fc6ac420b8772135c02b84c7075601cc492806d25ca3b4410582988773135c02b84c7075600648bc80d306b206c410c869b0c2a29421d5c4d700ae0ee41d584c712a90eae1d584d68773135c02b84cd003255a4ada81b106fe0e044978959042a1ed2105c4d70032193c06980570ada15ec1da83b9098e03ecada86250415135e00c864f20e6228a25cc0ff05b112ce82b9135054243420dac01901a6015c3c794b3272e04d409e89ff06a606d224bc21f27690f363c7947a87830e8c768420ba392294200fd5b50361006624b83cd0032082c2ba826701a612cc1b283c1033a06c425c82cf121e007c48f890b1202050412b94148973116493543c186ca00642ba826709ae115c16683c108b613fc50389e104ae12e227fc0d3044246fc42187df105e13fc4ff9363127913fe069857f0ada15ec2ba84dd129a554449d44dd81a64f3226bc057003e4a6c30f84c72b6a249225cc0d300ae0edc1dd8a67263220743ef882f28ce29c4b5686b10972255409a821902c5135607f8ed08967125c493820b14160f3406983650782116c539895715061aac0a094470fb61f7c416884309aa0c6a24bc019041615d413380dd092e4a6c02b84cd003e0ff425944d584ae27943d7819c8967034c02b94cd06ba0b6200fc057099a034c00f83b500220ee42f48459299a0d7433581b1017656d467b8a50892f0f3424b84b3092e015c30f84cd098e0d941e680d314e62a0c4ab86ab02824ca4a23819d0fb6279441696348967015c30f84cd098e0d94069844f0966456453889550282085c9e144b381a6087cada819d0966275c748894b01924e54a2344b3ab6a067410f925f0f9a1f4c90e889f2c96153428889d2892f015c30f84cd098e0d941e6820b01a6282c4ff8a07127a04f410f94470fc2113c3e9925f13f910f63358cf6879b015c036861f099a01b430f820b01a6015c1b284c7079a11744ab8a8318aa086c52a851129fa04844c2837f25be06c21e6c20b087a0f344ab8073124d0f36036861f00ae131c1b280230032007c008844f079a251c039891a887b24f4039890e879b034c1e6819d087a01cc48f89251216086c28882570a9a20d4a33443d929624044aa893b043e1444b2593450a990f3606983cd2c7225521e6c0d300e658e449243b38f3a3542105c057069e082c1db83bb1b32034c02b83cd076610f44ab8a73027a131c541879325be4bdc27d84fd130a57e453d443d8416117494d83b500ae17a433586b30f3a1bc406980230032007c00883b9087a4b9405d8ed123920ae448d899f128e01cc1fa443d80ae1acc2ba92e32a8a0bec76843b3833a0f341d9843c88d30bdc378443da5ca4b8c205c3f91da10fd6ae88f1287670f341ff83b2879b015c1e681b10f42394492e43cd84160f344ab83b707763664539813d0c3e01b406980570d6608640b187df108625c446d8a8c879b015c1dfc6b31b71082e02b86b306aa482c14c820b1b720eae266805685330674971420b87324a741df805681a70cd402b80d30f3e131c30f92e507fa1bdcaf486b30b05034e10580d300ae008c00c801f00220a641d584cd12aa240410f844f128e252c288854d113e1f4c2bd85750ada15fc06980cb2a4e029c07243ab80ae17a419a80190aea4b946dc86b304ce57a214cc0570532133430f82d5033a0e6494e429981a6255448089572c82087c3c7889f2756230c49d96e7129609a431993f28417034c10583c1127a0cdc0ce81b112760b3c1c0895706ea24dc14c89588417116c10583ab0783015c03f83bf899a187a1d5c0d32b6a2552105c0d3066a015c0ce81b107564b8c3d082cf241606d44ab8381126e24ec10589592a8259641b5829996622502069c29908b6034a1d5c0570d6615d40ce954481a70efc069833d140d034e06980230afe0efc17783ab0c3e015c1b28157066a00642ba801107820f34972837f04ce04cc18986e11da10f360d883391fce28421e0c21b01a60eec1c081b1067227c44ff8cd725ae280c6c98968877f0eac30f83f9066a0d0c1d9c0570d6615d40ce81b10f421bc417b9544875703fc14cc15725360a621b2c86f00ad0a6614c861e853b1e54ad84299866a0a6414e834303610a7602b86b30aea0e643d0819d2a8a0bdc16a85e90de10a661a1819d03620dfc06995af00ae1304a6f833d13e227fc48789c712d214f409e80730192064c09093f684d3032ca0f41dda0e23922069c34301a506d6359833081a70dd40d8405787660eec1dc8057268e034c134829904361a1c3c5815703ba008c1da8011076e0d9409993670756153c44e87df105e234436586c72156133c6cc896928ae09d4b62405781a606d402b84b281a7034c02b8a170d0e0a643c58269053a0d1caaa429d853a06d21d9c26906921a1a1d5c3ab09fa14544bf43ab9306142453c4299836a015c0ee837b143d09a60ee81b501a6015c0118019003e00441dc83bb142e294414c8947268e13f43eb82690756246c1b289790a5e02e47d980a30781)))) (q (q (ReplayFast.packedGroup 6 0x904121806d07f657a471789151456087c13480df0f1e28e2343c0170482090c007868701020fec1fe835d0dc357a491646878482090c1e083f90d0e3bac76d83a304d657aa343c24304821a1cb4786a384e240e2343c243048209dc4a446578cae15bc2bb85028caf195c0d482590482090c3438ed1066a38bc48a8a2b147a540444f87d328d6289c05389948d43177432e46878cae00840d48259002e0904121800f00da02041fd95e91c5e24545158a3d043e037cabe82688caf06a412082430aee0b2c6bb83c107f657a4b4783a3214209bcb5343c18482090c1e04655843e01cc1344621a9ee133a30fc1492cb9037e06f8243048a06a432182c7040e07e44ca866b0cda090400e800f0c3e3a640c38a3f031d187e0d489950cd60964515821f003a15f403683f124be1f4c20e8a272caa227c0538b3925f61e2c1ad8a3c81bf090c12281a90c860b1c10381f9132a19ac33682591456032c00b8241003a15f40078ed1207a02041f88189083a289cb2a811b014e23cc59c81d701be25ba2fac5cf0cb916ee065934a8b33429c89f826f20b9160e850826f226515fe120824503b915ee06583ca8aeb0874ac34317868a177400c40218352008422c83168adb1d4421f454f8482090c295d3492c023aa2286c63326411376263947489af081c163431788b6096418b449f84d616f218bc57d0ade1894b2a801d083a15bc00791df0bda33da144c6150c222702143c2410ade090c2bb8e991da61bb42f5402188b624640d48021050e25d41448a5d0352096452180cb1336028ca448381144d0a260d48259148618cc06594011335008612c80210a5611646b98289098e090412296551e22266a16fc3432c890a2629584591ae6294c52e84fb2cfe0a2216ec1d709390a2652c868f1b46184c4cd402180420a1e22c8a5284b303643258d14804324641238021002e00742be8243048a003c20e8a430a7e18cc065825929ee291c1438d15275e1d9c3b6813503fe051ca3695a306e6251c2638a4b142a085c52c838b0e0a065c3c495a6850f091c12194f7148e008400b801d048a003c100820706661a7c3b2876b0d664a7cad1837314b2251c5258a150f1204f410b838b0e0a065c9664259948618cc29f82291232091c121824513ee09641638201050e15849d194751a1e1dfc3b18a5d14b2289c1b986a7043a0cec1cf954714290a1e48c8021002e007400784bb098e13245238a59128e0d0410b964306fe289a12cc9f71486032c29f857d003a10741148541072e008400b800f0ece1db4161946d253e568c25d89471496291c0aa813d042e1aac232820d093e0644b0d8888835306a416989d10352273422c89e913bd058603981608497146495541a99316092c49c8259138a135c0108241048a0cf41d1837f03521434a9590d8835309644e2824b12720cf4143837f12c60e044f5813b06ea2724121830f024214847ee826d03510a1e1bf8963049624e426b824120be0c3c0908fcc84b30e8c123824329ee2764434832d0d3e1374125893913ce04f426b837513921bfc3c0825913c60a1c144898a850f092c49c853d06ea27241c588e911be1f04456863313aa3a9422689de84b3092c49c84d7059e242410b807306924e2a125c2470486092cb6789c4849708b426b83751392090400e8243001e09641ae838106fe27ac4b1898b0dfe064c16e947327520b7c48480b701460a1c3f788e90512278c12583171eb20a84290872885bf0e044f5825906ba262c120856f0afa090c16789e30c46184c03f8ed285bb0dd44e4825906fe258c0c9838113d61bfc4c5822d09ae20e441b87ef11be0a1c48482cf13c60a263c186130e450a1e051964d1bb213ecb1689de84b30e8c4f384d7048215f4122833f0496278c6bb85dd20b643548a087c7227e0a844c5424b86ea272447d8247048200741218245001e0b3c4c5890906fe258c05b80a31ee23de47c38f5d05120a1c16f82dd049a092c12c415b842e01cc0ad44d789ae0dfc4b145038cda17aa26bc4d709bb0e044f544d7835a135c26e85028a1b091c12083128a071a2c12382412ce20d6418944dd89ae0dd44e4868b048e09041ae85210626262c08d84dd0fd21fbc47484ff13c60b3c48485032db62762281c2110486482c4e28193071614f40a087f50196275422989df13a21e148aa44ff8f06452a26ec1650152274226bc68f13cd06a610787dd25a9015e0d480568937191c16343cb8f1a4d2a1ddc72b0e9a1ca21dcc2850c6a4c9c32b43b78f16381a1dac27504f640e21d5c2b905a50d9636886dd0ef90a662478489225108ee35785cc84171e1ca63839c836b02e49bf803d28f906c613a8fe0833b3c0478186791e65034e28485210a2a335202bc247048a1c5c1b94023842a14640529324803f13e4279870b0a6d00663c894c880230064008801e803300641e58057098e15fc2b6857b0aea26ba008c0190796015c263857f0ada15ec2ba89af00320f2c02b84cd126e015c00c83cb099a034c01183b500220eec1ac837f02663fd434b89612a7e270a00cc20b033a4b8c00c84d7036a4b941fc903c8033015c00c95b506b206c20dac20b033a4b8c0d883ab00320d940da420bab6a00661d584d70032034c02b84c7041608ec1ac834f0362281c10c963f09b908ee10584d700ae131c1b28a710a7a) (q (ReplayFast.packedGroup 6 0xe8c22bc0731dcd112606f834908be0b3c4ae8995041e590a1e0c0df137606a401082b1048626cc1698d770bba0e8c85241a981be008412b83c1131e06a42bf43c18892117406f802107820ac4168838113810f06224802104ae037c38d8457093e0f0426ac5810ade15f42bb898f020e549a1e0c44901be005c007815706920d0c040856d078217a44dd449f88921c6c22b802104ae037c12380170486003c24f837f131e24144ae94f7020e096410889a5126602044dd807307821e042e79206893f112438d845700420ac4168445788be0b3c1c344498042095c06f82b1048e0904121898f035226cc16994f7020e09641bf89a5126626ec6bb895d041e0d243c485dd207a481a12cc24704860d3c43441a981be090c123802104ae263ca7b89a5020e24cc09e833507460d3c4ca89bb04321c14352827520c1041e1238243069a4b0206fc1a901f60084158810707460b4c0d480df0482090c12282590892095c4358243048a22bc4474449869a0d6c19a8021093e28344f9878d073a20fc90e93bd08ae27ea12cc0210562228c083c1a900420904121825904ae1124458810709a920d62b7857d07020b3c311444981f606a212cc0df048e090c96081a90482091412c849f206203fc224449f80420a144f7886f06f2015c1ba8967140221fc4f9425981be091c12192c100420964142829f13de21bc1bc805706ea214a12cc1a90486091412c909104ee09e444a909701e6041c458425983520914137826d04d6435477a810701e6127c1528f788353037c01082b104820074122800f05a20dd41d1837f04b202dc0d48257121a27bc4b3828501463d6c1358f7883530074007802105620b441bf80b707460dd41208243048a22c4083883520623d6414281a891630904121824510d6090c122849f115f0a841528f6e90d73d64435903e91470e8c677488d9eb221ae151903081bf21ac01082b101be524a437c9ef06f6283a429c9f312ce55bc500457f80420ac412382430aee091442944498482091482182712401037e00b800f29860dfc1d1838106ea223443581070042091c120856f048615dc76980df059e17ac434844904ae28243098a0e889300841208243048a40cc818828510dd037e0108241003a090c122800f016e037c2bf8449050a09c4818488d90d6041c01082b1002e003c44682d101020e8c451488d90d6041c01082b1003a003c44680f311460e8c169845f017d228e1208243048a3b4c150889504da09dcafb48958486091477a826b1dc922364358107111a03fc2bf410780420ac42be86692bba041a24fc241048a127c447c243048a220a446c243048a09b4a6d8883a1320a7c7bb486b80420ac443583a305a203ec435802105620e8c169824104860914441818f0cd63a62441c02105620e8ca4a487f8426143cab782a3242d21d610c95d890df27bc19e893e90d7090c00b8241001e530c7684449848209142244853865655140ff876b06e5212ea7b835e907717a435884c11d3920d61218245106a09e41358f75053e425a41ac243048a081414f909104de4352102cf7104de3e4a101c20304091dfe10a877e8f671e0c3d9414f8f42053a405c42729f11fd6110880a8caf195c777472984361ca23eec7932b3112be2e384ae8d0b1a1487747d7822a212a1f4c3512d4101de0a2807685d708841f4414b82960baa3e7c6ad2c6d1efe3c996048f7b023ca0d47b580220ac401092e68eff1e149f4423f841e4bd209bc23f026d197e107865e8e571e2caaa47298a221532390c7872a3d1c161a392b08d0f19fc6f4465784ee57ea2fac78d2a49117e07d845f0bea090412182451cb619b407f94d888bf17d44e0845f059e3f9c4ca445f88be26b230cc5930c3117d61c1802105621174168456d866a091c121833d069227cc4348a3c8a9f029c30a92c4892f1e3c24b42cd842a1542143d31908ae2682134c0352939096612382432d9d06a64b580a31221037e4888991127e01cc2bf40218042037c1348a350702037c0108269146a06a412c8a650592248c06589ad05962a043198a8728020dfc4c0426983520a1c16696550a9e008406f824303520a1c1668923043a096453280cb0cda09a41208245031e01b41f8925f1ebe1f34527842510e615b49cf454f8042037c12181a9050e0b34491821d0cda19ac134825914ca090400e857d048a3a6403683f124be1f4c20e8a4f2caa21146fd90ff04f20e6a143c269004206a412c80df14ca091c1218a810c66245c07f80fb050e08644a9854f26f60cd419b92c11409153e06f80211502185452742878f2200840d4825901be299431982690482090c122934f11ee21140c788c30be909a601089ad01bf06a406f80d11a2a18b416480fb01fe0b3413489b3132a1e3c1109255255623dc42288c30cba173c2a78435133509a6ada81a901be0b2407d80ff059a28e4120856f0afa091451386250c2a0a1c78840df8cae06a412c8247002e0904121800f0d0e037c04082691da20cd471789151456250c10f807324be1f443ef8163027604f44f994f7145d09a632b868704d1037e32b868701be09a62e7866d2b6a06a412c89151456241c51c40df8cae133432b86870482090c3828ed1066a38bc48a821f0352096451580df14721e3cb20863304d2227c1da933a8e0b195c34381a904b2) (ReplayFast.packedGroup 6 0x155c11b49c98c2e50e24e2c9c5138f271c24784912231271e8898493227927168fc8ff3138712347fc49c1892612448b046b58d721ad402b44f7834613da4dfc6030ef926ee43386f4936f1a4c18949b3ad6a459236fc5790d791b4e36986df0ef926be249849122d526b600d81549357414c82c848f1f9926a61b680972a2126961b6820c93471ccc39f877c93431b64375877c8cfb115c33e8718933f0e5c08380d0933707e410389510309265e2219222932b114c378499382d605dc10649918132374a4c7d1fb19ed262e2e48cfa9313028c5cd498792f2188a4c2c15920450b4635d8153123a0b424c1c2670332054410649818ed61d8c37841c3839e070c106497f95ca1a3c573497d809237e24bcc453035125be2d3862482ff05fc0b6891c830305bc0c0820c92db247405d496b833208324b4c0f701d60832060c0c10e95259e083923892cb2adc559833b15810e4e1c9837b06de1ea448a49638e6624524b0c961295d13b604c8095122d080e276820291ff021c47f4961a6ae52f24acc7a10de5255e1b8820c859f41347b382a3210d06860d281a1004905ce022816702e6247416780b90376244a4aac1f92719254e1ca814704190ace31a82b292a3049c09787b481a308ac068820c929f01cc10b8343270e15d220bc4170e2659dc22542cf801e247402282cf017125363cc85250ac1252e290890892931a3c29083ba928f08bc0a4959c92871ed4163491180ca0184106407980b601e402c891092834b049c4847a927f24fc4a0901d091a400a4a0c4810906403249fd007205124f604b820c92771acca764939845a1acc2668dd6926f1ac426086f690df0f9c1fd84b6806f00dc4374933806e4faa470c03711c1127e01b849e86cb00dc1b2492f806e5b1a274c03709d124ae01b969c8e6300dc3984011806e0042494c0371cd5249e01b91fe924b00dc6da4923806e4f9a448c03711211ede01b87b6924300dcb4848b5806e22d248fc0372b85112601b8448923b00dcab94681806e1a0233dc0370cf5246e01b9612923300dcb2c4917806e483a48ac0371add1a0e01b8682822700dc0894325806e0c92489c03726050b1601b82c4922300dc914490f806e4a32486c0371b991ba601b86e8835300dc0d4490b806e4822085c03702151df601b877c841b00dc10649098f025472483c1930dfe4fea482c2231ac20622481c03d17f9240612b961491ff488401994ac8a830ff437b40378a82538c01b48fd8ad617aa455c38305b1151e2b8936a8a8701ec01245418a820e1445545418a8e15042a188fd1956141c65a48fd8a2613f465748ab8a8e150c47e88018a2a13f45d4476f8af215ac31245478a8e20043b74547884610a421585471c6622ac69845478a8e20043b7842b07da22ac69e45478a8e2006a5188fe8edf241c4828e1d1cc210c44558d368a8f1dbc2a08547100224023b7c5430a8e1dbc20c89030cd63984482890787da395a481c66b0852108c71983ed1d051dbe335876e8ef3002468b476f8ef21dbc47f86091202240c4828e61084638ca482c42f08523872481c04908ba37e2480c9011a9210ac7304901886a10a469b48ff8a86151c91394e111fe38cc21a8d3091ff10bc2188d4891fb15042a18dbb175614145de48fb84f209dc79441ed860607b247cc6ab29dd23b63c28df724d923ae7e4829f22050b4e1bf82d291c300f49f548df8a2e4b7a349c6990d26015a46ec0a32849236e31a84d4919f145c95548b18f061844a4648a38d621bca44ac2a3211d223e3f4964c90ff041c0c3486f80ce3572287c5e70bc6015a0dbc50f036d21ae05288dc90a713346dc483581464df2411c19903b5207e319861511ed1c161a693e48bcb087c7d44585816602d40834581843e4c221e9c85d07a5142e285863326b115fe10a96aa8adb1dcc3b386f089ab145c91f449f8b8658c2008c0112d6d117e00896bc88af0044b3941a38022068a0ccc01103310f6e00883da829b00440a6445580221792229c0112c911126008962a88230044a0343c18022553a168c01128b50b3e008939c8513004493c428780224b0a12cc01111c106a6008924a8183004406041518022475a083c01123a9037e0088150804b0044012405780221612018c5271a1d005e227841c801f06a406f80210562005c121800f020e00c41688905074609644dd80571266020419e845684b3037c018890500420ac4168837f12ba007400780b70746041c0d48243067e3dc4052899a80af037c018890500420ac4168837f12ba08441ba899103260e044e080c9074e0e8c1d482d5020e0e3c0d989a50a7a05043dd87f91132207cb2589a108a60962018c1070352037c010838f0b0215bc2be857701ba00c44c88057066a0cf419f83372a4e26ec4ca822b06fe0e041d482cf12ba27044d986ff0c6a1e0c0d989a50a7a1aac45688ed1132208c98c89a108aa0966a0c89ac83671ac467884c5061e1bca02bc057059e037c1c089b3035220d412183a3214e0a244cd405781be06a401082b105a6265422f895d04260e6c41f921d050d00c6010837906f6015c1ba895d138226a44ca82131b62143cab79217032a211c41f87ef107a48740d9935b263200c4208410781be090c123898f29ee26940d480210562005c00784d5020e09644dd83490782112416889050102))) (q (ReplayFast.packedGroup 6 0xb127d3c91913f13e9634a81a882b71f7c0ad4a7d8ee61d9c53e4fa3a39a3e227d0c757274926563ca899496770d0c19b8b3a8e6300bc3984f99a50a12722fbc5f714613e1eafa8b1a9f072fcc7bfc34316453de635c936a9c1f133c90f96a31b31326e7078c9a9edf2dac19e8c5c9ae71a4c5114bd79ae62f5c19e8b18944b28941894f67a2c6408424991b292c71db401789629ebf1dac3b186ee9eb7300c58d8bed1c7a2ffa31cc639275923f62b988fc9ea315ac3114f4f841e048429087269e6b2eb42ee8bae8e6f169439b892f0c493cce2b3966c9e63003494a4f2d8bba2b92795c02f13451cf660085dd1805163e8c5858f22c501e6009807883670d6c0d947078e0e1cf24e7c433139d11261118448933f02cc4cf4a2b88ba54ca0a6c3db029919163c48a2a882f191420b40d1872e0342794c78b257512be03384ae9e07137c2b4841f003615ac23e490f84aa243a003c3b1000d3c063c192569ddf083c9f84ee58f1251724e7c5f1139d3b6607f83b49d671e24991491b844658ba262c4c5281517de2fb891a9d432ffc7178bec9d2732143478c869d23147c28e8bc49d0b0d2456d4e83801649f273dd16122ce12448024609801e1822735c34d26d939863eb83129c4b115c29a410d821a3892625cc9f067e312a72dcc990a3a320272bd58b0f0a327a51eca3d04860caa4f8c48513e2457a728c5711c93004c8e74b61868a0d0c5b04a6194c20d0c1a48c969c831e2c64f4e338f024e82715c4252241045608a820c9c4b2d1419b8b329c3b1e743784e079e0a10cc7894df7996638bc6424127824e06225fecbfd169d37c67b2842d20dd37a68d5907d04f63cd2304c2870c1123fe21688fe9bb3144c6434dd784362d126e1c5171b8537466e88eb3084a3af26e8c433084e3caa4f0d0bb13c24b4c49f4dcd8a223732495c1131255373628985151761370e3c2930d2a3536fe3c2928125f50fae30f8149098a0fac0c64dbd9642307c1a38bf094ab5a94115891101a2473a131c26314aa09826ddc8f31b6f026420d4db59222473a6d3cbf70a2e2fb26d1c4e10a59363e5ee825717a135ce1a18337162935be19a8e2e9abb0d0c7174d539c5e307a6a8ce2f16413526aa88b769a832c9c28b8b1a9063095c41894569a7b083c9224129825204c401243b5ab1a0ed485f826d20fd04be0978127004934de5ff95b517d934c6ad68bf5066e2f8268bd2371e0933ee82b913304f63c32679ccf317ea0d0c5924cf3868a0d2458c4cef84ee09ac775483190624c62672c63d0c7e1a4c2b64cd784aa098c487c053121d33560e089689403488c5004caf89ca14b2649d0bd235609bc83e4c91a13609d47824c8f83fe02740a841a5834e069438c4c558036374a5fec33d18952efe787913904f64162547d21d151d2ce6595825716692b5e0858132951f095c98c4509900232ac2848baa900314444004a8d868e39ea1b9c38706d60dca545c67b0d392a2628d917a950f4344a459056950b43d4ad58fb69507426c829826f22292a061398279206908161028f5c94ff43347c4829f20a529f637783032d7d29ee27e8bbe94f3019c0a483dc9107220c81f4a778ace15c4ab1825294eb0e1c1b9c2e906e529ce15082a51f0529c60e08369070d29be81b8ed894db159c2b9869c94d73c8c7a384871e6129a62988a67870e0bc438b4107820e0094085818894cb445c7c482a32199298e79c827721012986ad98b4894bf0a9483f4a5d84fa09dc87f8a5b9ed20a8c8274a5986061bba491c295135a248a52ac56719e5294e005841c94a30bcc38b4a4f8832529c20d4a4da1a244d41518f8e949741fc13e8eda94933ce48d8827b210116f62de8a4905465792524cf5d05423de2523d1351f5a415a05fd591017d291617982ff065d290e2df86bc8bf31ccc2fc8628947f085c55545b9aac216e251ec6b5065d28e6ab38386946b122c8a34a1f85fe287a519d1fd030d025e04b8e40943f3674af3433385220d9c35a83328c13182402b41fb83f608240c24963943e0e1a38ac96329811c4638a87110a1d28c62ce862492c7258c97f4a2f8b8224444c14a2d8f121b2a515c78b0f02336a513c09108950f0609783c088e317f4a79847108a61cfc3794a2585d20e1a511c7730ece1bca510c70b070d28663b58a18934b26944914a1f85e20dca50ec7450b4a286e49786229433182435a47178e2e474a50bc7a1126d02fe48e80be935b004c4d64a15841a0c8c3be4037806e0f72509c6812509060e0c1817d03b524ee3d0893a942324441304a0f844a076a4e8c73513a12836a378476941707e44a891f286d71dac1b5832e941300bc1c34a0789865a32502d60d0661280e0288024933f0ac401081c1016a267a500c1c511e50a76359834f053927fe3ca891893fb232c1dd49fb869a4e024fcc90f04cd27de190877c93eb124c7eb49f3935e46ea4f8c48f127d278649f84932175008e0f380228dfb2b7456b8ad90dfa27824f7c21f0bca1d546ee49ed8a0e32424f5cc4b11f2323a4f4c0471bf1279e22792e893cb13f42898c9293c327844f1c21b152d278656c8ad526d22b724efc45f0ad91b7e14d85710dbd27764c28f3893b749d475b49d99f461b047cf49d78912124c7da49d58d02274e089928493a31d043be49cda016404a4e5cf4f1eae10947a8455783a2) (q (ReplayFast.packedGroup 6 0x288c12280b280cb01940278c9f07de01961688065016e40dc1c940b780ca0e4c16885450d9e263451180eb016e053e51292d8816f019416880eb04860e4c2a286cf1446261c14b80b7131a2a1c31385fb07021d244ff89a7021903ae168839300ca15143678a230b3a11c467d40b78a8a1b3c511898d016e198c82140b78f7215143678a23131a1674238909901d61e841c0837512323d4407b80b6816717f44c34065872628bc14b80650dea40c41868f1080cb28bc14b839305a229340328f111d124b6408282f3061a1acc1978985131a25c40ff814f147226cc92082d9141e13ec95590870c2a2d2a032ca2f04860e4c168854500ca1a5c18780b30c0a0da2032c2430b720192526ca4d0f7212ca517ca71145e413c082830d1fc609c478e8ec99d92124c79d504f8d4628ba7b9c1d91b1128be8888a2f148e04147fb830d1aff124c89b4a2f8f7257aa2d0c5a125710e4e1c9804f145d33ee775906a872733ec1c982d10a8a35fc200904f0c4d35fe7b982d1072633ec6bf95e320be48543138f7b005e0dec4d3927b20d5417e1688eeb19f53dce1688cfb1dd60b6277dcde12a660b1a775c3810c4d35fe07d82d119f60b6431383831b1133ee1c9903114e20a5c53bce89149a09f47b98efa94e3578c6bf8a711dd528be64f839385a2151431182d1145e013c2d185eb2572478400587b91bce0e4c82f8451083a33dc7bd82c914ee33ea82fc2d11bce28bc3dc91e10016168c2f5839325720b6495b8cfb9d1209c467d439387262932517c2d10a8a188c8188f11145e4142818c0fb05a2404416c4fed8c9641ca7b6c04f193d0b46168866d0dfb1bd41868c9e85a31bf4027866d1eda0b427b9cfb9054643da79bd05f13cd0b4633582d09aff09cc1388f3694e309f413890be85a30b443368a7119f63a2413895e2930b49d44c2815905463fb2538c66d0dfa013c20082d11afe33dcaf18e511ef50b4653886fd008e19b4027845d001e151481489e701fa48d4ac982d09df746c413e8f3894e329c437e4e899e723adc1518efa99f7425486082a31ee51bf682882970dfa19ac7884c9f99f6292e525827920611bf6335866d20a240a497882bf0c860a5c22e800f0a8a12cc4718a612b26097c83e80491d120c9410683290cde56d43be80bd1ef61bec1c281d3062616ac22b86fd043e4da4b6b8c9ea0fb11744f381531f4602f2839c0d9058d414635195eaa0531174808c37f01791c4600487109edb10044f38e0b05e6487a730d0a3117322e413e82711ee939461658ded86ea52a26b5c33d18a129c6023845d0cca27a405e80bb06fe022c538429785724bc41ba82971ca20a524f3c9e70801297652e85bc94e30b1c9784a2f857235ac978801320e5286e0398ae092d30c3480847d799224452388c401089e0f7235ac2b91bd9103e814840085df004c0d589108223002420740b786263984177800d003604444b480b68d071ad419646638f420dfc48c965124fe0b246944605817a5594164936486d3198c388838680cb1ee41898a23131a170430280b30fae01840328d2912d20da4538907d0f421a0a44acf6d112a414236dc58d0b2644fa367c59f0d9e1b6c34b8a1a944b27fc313462b96ae184c5ad42d39ffa3fa41518f4c81d74bc416c80eb058d02ce1bf82d303b207340e082d9057e18ac0598a2e8faf3e9c51296508c0b0e044b889ff05b21ab494787d712d118063008605121511c61228470a03b401480e5091a1aa3bd413a9090a1473e4c75782751ee142661c28626a11f151407b5087a3ee320a83ec7a1074e246483ac11505dd16e60e980f7808a16e409980eb01ee042a512c7a1144941ae16c906b25e141ce1ba8294a0e31d14673506f80e6085c3b4506b81de0b1a82fc401243e382a827d22b1c16268c1c086bb05b21144974504d867e2cd21c9c29b06ea0e4a821c0fb05b140f676882d92d72382a81cc30f0de940de37a86970c4d40d6a2a87091a4540c613b8f36a05f0b2422888f107b940a622883dc99df0af4ab8481190221962351ccef0d45408e14482d4a04342a482f4a5d94ba0772388c71112154076705928f2c65406631a95b6a02b1e8480a46a38d463b6a80ac79d05b1404e33682d8a02319b437a500d88b6116416c4a7b81a6144c53d42d7860640341ca835f01fe1ddc1cb82d707f60eca806c30301fe0fec1f3900d06be35ec16c866f0cca0fc47988301201f284c24e500d860603fc16c83fb07fa59ac1d986ad060203fc1fd83f11e623e627efc6ad1f31297e7dc8a5f23613d462bc8f509f6f3edc7e7cfdf2bd93ede7f08fb71f9e3f82805c6b1005e1e540a6877ca00f068c6db5005898235ea801c8cb09fd40065c2819317cd3f5e83a8fd30916420a7e8c5712522126a7dbcfd12bbd261e2ce85e3130d054614781508e2b192cac042ad81520ab20e8c1d1038a0832311cde70b3a1c5439f86229f4707340e0820c94331dcc50c49f186920cf45f041158222045239bc7370c4d1cc622e87310c4d278631f85cc927f278449f849113e13e2e3cf9246879f47341e78fa308463e2a4e6c13d047d272e4e589cd085a10cc800472d8b4a24bc39686229f6b26fc20c4fb39afa15e4b4a4203840624aa20fc9bf083d3ebe95a94548bff17fc30186e91bcd3eb63ca86f0937f17fc4df447989be11e2162c9211cee) (ReplayFast.packedGroup 6 0x54b237cc4070a6a17ae26f849c8b7f116c2f482d9080e0b542f1800f0a8a0dfc34986470f7104ce55c8b1b18022fe46028073042e18cc0658783262900c62a285cf00ca116c2268459201a23f416a83a70f4e343c38880311b42499c03b92ed12a6287c0a28a432ca204cc2b3838105a25a9c1c98ed31bea0cfc5ef861117c50e4e601833f17b104ce0c581d700ee13ec2a282d10bd654dc48a82c713a20dbc141898f17ca300c6028b7d0d1e593a018c0651bce0b44018859f06620dfc67b8d0f083a1064005801b09be04ca198cab91636300c600906f17f100c60328d0f0f4e23f46f382d10bd64ae4a9b85bf122a274437c8031058e353c1038331072633dc4f88b1a87270b448e48393163500c6687836f283600c493141338266127237cc5bf13a259f216ec06508b60cb427c82d885a30b4403282dd0f3e1be437a832d0cd60b64abc89598e86189a37cc06505a219a419693508d4703ec0ea80bc865f2cec5fe42d185ba019416886f508b6403437e830d08b21be416a42d185ba17a4032845b001e0b641f783e50d460c3418591e105a20cbc0068fde8e7b274c24e46a380ca0b742f4845b05b20b5439e86fd0d463c423dcc5e30bce1d1c712890a8d470ae4351473d8dfa291a16ec0650f460b740c5830b0e7a3c4416e818b00ca01dc933822f12a61ad4185905085bb019416e87a3865a19ac90a82d92af21e64313432da462343a16ec32d05ba1cf453b4685867e2cca196c68506160c3402782dd0a8a1e8c97882b9057a578c47182f302964e2424e832d0eca284a3d1c68505ba37b415c8a708d0b0b7464f44f988b2019225bc90f1b6912b6ae38f9285bb1514032866d1bce116c1f783e505b20b543d38d0f05ba478408285a3061a435c1ba800b257217ac14d82c70b7e245410384b70d0a127216ec73d1e2219b4032845b05b20e04032866d089a47ec22d82d505760af46f3809705b2343c3d383a707de23f42a2967d05ba1df4a0d836f0e3200c601884e12ac2127216ec20d0ed612b427c82dd0a6912b625689d28e7b0194388c6fd01f60b643d18e368dfb3dcc68746f99da20ae452e46f388ba189a367c04f0096094c200856714f11ade22e80bc8c4705246bd86b704cd18163a385368b97192c230407783f24c3a032c6230a8a01940c592670b9601dc9418a55028e159c97e92348b97172c311860500ca062c16c86cf009e0be479b46cf8c0a327a07ec0fd1d5d188e032818b016618162e5854500ca062c933810520a2170452a90128c0341247b182a320f1172e032818b045a1be40c681450b96327c538804f2469172e082965120a10f0622983c105270a4c16340fd9f2609ec7ae40b386163b42057d09f04da4152032c06501661bf2032c6010166019407e8cf3005a327c538804f04a61ec416c92f1052e44440058f8f01ba0ac486880af08a254b42138dd3223d163e32591f501b2589a07ec0b3193e013c53880fd0802172c91a902f0c020194311867d0d9a181492190110b1e0d240398c031cfe3c722c7cb25163617742c746cd95260d24560467d96460d246114623816629c464f804f0802172c07e92350c02019401691332222094c3d8804b1f1e3fdc3119243249a1cf2311d69f1afd18161e483d70c0a17741a48b2123ce2c72302cb25181a01cc10b93de8c0302cc30096d11d3a1abc3588c9f009e1c4412946018c9e02cc032860119e63c340168c9f14e2013c3d8829722223e3c868866b139e44d2300c2cb01661804027840100d229c2300c0b3193d0da6ac48e611922381c219814f84ea429a059c6050c0215141b486cf14462634059867d20d6053c33e862306d21804032800f0c0a15143678a23130e17ec4c683ef01f6189c4ff8bd72222493c379467d8c023bac1b44663942624fa311c6050c0215141b486cf14460b5400789870bf60f948fa84608c0b18042a2862306d11806334836887273c34a96807315710da6032800f0b9e0da402787b9020a19b41f2860108a20b6416a80d923ea192c302832f06fe0e4c4ed866315722ffc5be867d17f518162d192b9058e0dd493d46018cda0da408287b9009e173c032860113b61814331d52d0d9a27740ac84331e3918166008bff17f2086c99f432f8bc61ac4b19901d040e0cba300cb2116462c743c786330cba231c3e094170fba35042d0c381163111c65ff8bf91d4a4c7c759436987de414423885e30bd201941b480fb0cc625647c38f8317ae1804359897086d30f941f7905108e2179c2f185e906d2019400785450b9e0b6416a837f058211848fa86050726256419e85a117b62acc5bb8073047e2f722d0c25d0b412566a9686f287270dfc5908b2328620e4cade46f3a0ae4e4c888467d80e62732331c7a1059249fc359954505ee1bca300ca630c222c9c1a18bf68b431acc4b887a106ea3e9c4df867d0de511c6032836920a219b42d085cf0b825a9c67992b90b3e379c23880fb08a20b249b28013083a33dc2dccc0306922c6a238ca6300ca33cc1c98349183e308c60a8ac1043e512c09e8073113a3c7479d87df092605721c9cb23163618441c08b2686d30da42f1905107ca40721b4c5cf00ca41442e0866d2d4e0f946bd80b68407080c106432f8a8a0b5416c89590d26180424d42d18f420c3437940eba5562fb205bc9f1164a0cfc58a40b38d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a1eb058f1b09063c9253cd42d190129362ee86588a1338bc5cd45058a12141428f8bbc943f14446ec44f3833e13ca4f6c9ed19311886310835e8a0f2f142838bbc938f045caeb49899dc6423413a9040930b1234240907a928311dcaa582dc8f7b3fb470591f48f6b3aa413e8f688db7109c21991968cc7097433146cf82a61aec1018d988cc7051c224928a8c07180c88d406596c232241a480648c3b071c4b644d78f7a18721b4d2651e4610d475841fb84ee09f4842412babaa4b4480d84872011035e139827d1dd901ae03580d7024b1334018406b80d6035c096812501ae01ac94582232546050c0fd895523ca19b4768830d0cde1994331412580620da406b806b044619b497885450cde199409292a312aa4a2c8f2814314263b441868988824b049409581bf0f6a264a1b4c37f00d719ac03540b38db6135c17d406b8062113c22c83e300d602cc36783690d6e035c4a095f125824db417b8b4c9283035c47991fb149901ae29780b30e6a19b4367845d06d21adc06b837b130a4b040a3894105e60bd44aa8051149a01aca2749859a62287caf847b997da4b7c5ff43698cda1adc3678e6108ba116433583691d420be471789848d9f0e04059c66b01650bee55e80a5170902ce22c80b285f32b840518baa81670be4227803101ae14dc26192f10c8602cc35b866d05f623cc8fd899a85f714dcaf892c11da20bec4e342f981ae02cc35b866d0a6e1b3c17c8e611de210d421987b885f30e4c96083e905f23b42367ced11ca21b3a46ec21f11b929c66e696d9196902ce33680b314e219b47688a77861a2712538d4b70061298e9788665058d293697886651335290e5f88c1f06762f72517c38705ea1c5a49ec0931279266e4cd82c6944f05ac512c91d26fd27a63589378865f0e1419740d788b2035a4e1c4a709d126267fa8ec704e23f82367cef11cc20a8c3674557888e0832234d2851fe9035e33680d70f3a155c43486b308d1155e2a28556930b262456a455781ae19b43ce85571386289c22e800f19ca2f5c978810d130a398405389e90686289250fc6db1cc1270e33583a706ea0e0406b837f0596155c336879d144e595c49186b70cda398477886cf0546270c21a84330a6e1ee68b48273215d155e335845d01ae1e74336800f19ca1ee451392f1130a0da433680d708ba003c672879d0f72289c37a92f1130a1bc435696571a6e287c76882bb061627147fa855713a5261605e8d9506f2074c44889850625289e3368a268f730e041bf866d144e1ee47684a27861a3b42512c33d1589288e5fb8e2f1841280e6438e2f196927c63c3968293d32a5c19b8a9493b7497caa680e6938f11ec17c893e93872f6419e8b1a931f10cc78f49878116289a49ac9c71fe6270c7ff48b99c0e3aba3ebcab71c5e2af23ded23d07851c6e1038c8e8d9f378c13e8271212d18e63de82c68c332adc56083471525035e33580d689af56d44f440d78c321b3c31c8935001e199438d82c711c6135c06a80d702960bd41798a028e3718e497846198c3224d4336836887830f0438d8431086644ea38dcf95085e3e42367c6390c3224d4367844f23f6261a36dc0a701522aacada8aa68d9f4724366c44f23f518e630c89350cda0da41bf845d11721b3c366838106ea18e4052834917111b3e05380a9155e0d2454846198d9e3dec30c86cf1a6e24d43368a1e8c331b3c7bd866d126a193caf1844f23f6199433785451da2470c73087d7061a00d436d83c3109a21448f6923b13b6021cb3085ef09a2186438d898f06de506c93094a493b7448c84e82751e11263e3dc877d0616263c4e247b9861614dc4e246cf926a19b422e82cb089e276c4f88a1f06fe0e041ba86cf06921ee45d78ae51976501410d88dc943f39848e182a3212127c67288ed093d32dec0528ab693bb445c243912c93b72c6c5ff8c0317f22ae403989cd8f16541a4c3c98719ed269e64095cd1965263e26784a72881261e4719389099d16fe4c385bf085e38aa4c3d1172276108c89249358cde00c449a84ce930b27a40238942926b00c42a2866d08ba40a49788643017a365449a82c70f6a011c76849358f7a0aec3be84ab1f4518e622e864f164224d44988b27162e350457f86f90c71135e47184d725e11ee661b92a918e649dc1428eac8e23084454d46f9843e085454846cf960e2d6c54c8b5528522d42344c6170dfe370a26bc4d706551a0604880ba8cfb4454782827b20a519ee17a92c08b7f444c214910c89f3247405c43c1a22e444c21a8f8885bb1a0423b42d18cf659f2099c13306863a12099ca97068a2a7a032cb61168d00c616e80311eda0194018844d080204cc6d0818b25da4ba43678ed08267019401884f908b6100409986f5061a40f2099c06509f2116c16c8d0f09f61c4422682d1066204cc1bf838106ea19f436683c1069201cc5c48df5014a3af21e0caff164e2c5c10880a5282504ce168806508b613e422687b9066100c61f78065001e00c422d85e90bc6179c16c82d5074e04cc0c5807725da0514b52830f28ee288c1e0413380ca00c422d85e905b20e0401882d100ca16fca3b86b30d621ab422d85e905b2113438885cf026626141bf86f925121a244c3861116460cf45ef4987964e0cf45f146f98df233da4c2c2d10b9e0194018845b0bd2113409987b98e22) (ReplayFast.packedGroup 6 0xc14a3e80370ae61cf24d2d4f728e20f724c9d06b0136007c297896f8a0a3b8247fc8ff231524ae543827713091bae6e88e5a89df1d041d240998dd61b6422589a1013213ba36ec0872cc11b467f290b9091242c204bc0ff012d1ad635a85150a262e2a04bc0fb012d1af62668d768d6b30842908b8488f73b3413d8fd8812f0fe4266847b061a025a0c8d11305323fe204bc47b0616064404b822b08a247ec0c2814902864a8c35a82b9057a0b2423d804f0a8a03bc22e81b1123e284c250874126651ad623d81910d0f37b4978447b8322025c23d82b91da111ee2a2819101de08ac23d8191012e08acb0f86b51da1126e8b790b304e6445a23dc16b13490646264819085df026420e417d82fa06120c8c3f9032109c683885450dba1b4450e419183220c342a2819101de08ac2618687099a11441f68097061e08ac0c292a300a2003c2088ed12d4a15c4536841924060bdcae941fb83f62efa0c8c47b06161174228809708f61514077899307da0fe426684c30322189c6d6822b02160bbc16483a904e22a52177cdad093506460c8845d0ede4a24185845d242a2a520c8c30b14ba11741c081910236278c69b957d0d7a0d141778bf08d7b0f04b4c91c888f7151404b822b2c3e0614951814302920fb4228847b2d4a284416085730b924a1435e876d8a6e24fa35ec22b030a05240a18573250a274449f447b845606140a4814325461514077845d125614dc23d82c90d7911ee29b845d20d624fc23d876d062524ae22e8381005e41aa35ec93f075209c64e9954b1425035e06b8f3d04e24312277c4ef083d126e0c882f50616046c4fb849b1a6e28bc6dd449b969a27ec69b83c1148656d45fa92cb16f50bbeada92c91b9105f60288410812f025c0be817119bd025e0b8835725e203441a6835b0a8a126c17782bd06da025c1c385710af2274426186bc85df08ac1ab845d09360c0c17f817125e203441fc834d0a8a05f4534837b005e1cd43a0906b13f2005417784e31c89126e18182ff02e20d5c97880d107f203bc1a6854502fa126c35a80970af208ac1f684c313a63eda24dc17106ae4bc406880ef069a0d6c2a2817d1256126c160845d0c4e11744d185c909861dbc35e449b8606117424d82c712de00bc5048f51273624fa495c17d05fe0c0c0b8835725e2034411583f901de0d6c2a2845d13ee28e41608c1b074a299c4958e4587da38aa60dc37b07da24fc69b89c711e528e617f82c71dc200bc5338c1a93ef077452d827b059e22541f68591891a186a2c5c2c113ed1626722858922e216448b745898b12162c8b9476d8eda00bc51c4db784d642c2273c4e71b6d1b6e36d842d22a53d067cf8f55147b124c7e34435886a3e7c7e2842f1f7d10d621a916f086246da21ac435086645a2396c76b0ec61cb20d7d1391ff606bc7c94547a582151c51e471d8e3a411279dd1f51b963fb279bc3a325e129ce21a842b2319296e87f8a7314b50ab630b82ac94e729cc87f49e397ea2e24601824b183d1c76842826b21891946328871c85d70bac4f14b4985d62d2410b8ad88e23083c3884f2585423e125a4c2eb13c62d2278fcad525be2b826d3ce2f1b4d294e2b3857114a6094a78ccf39218209d48d84e5b9e463c6456fc42d1d61155e2ab8b3a943f287c72d49e3843e278a09ccadf15322b8409c8ae49ddb3bb458d4f1baa321474610461d817a011430e4eed98062f646e08bfe9dd711643134edf97fe2fe455c89cd18051d8655a8abd156e2b0c3b08ac083633b1c0d8812a9dbb095c6e04921825a14da35cc6b912413ad633594ca9d5b35545824ea9890a443a65ec5390a7a14fc65e40238046455273fd4111cfe32ea283c07b10fd034e06985069d1305d40228169025a13e2742cfb91d6e09ec7b24e7fa8222f2c28c8cdc8b9b1df42e6845692a307e4103895103113946b078ede83f707ec79e82791db9339e2639476925f339cb4486dd0da224ba47fc2a511fd2d862a48b6093d31e7c4f4429381aa0a4a4c1c243130529ee108937287a70ebc1e94a0183822802199c2450665141e53d85069c6f5a940c24c1b9836034c5c24d51890e444a5e7d0191efa2f3a0b0c34902c10a2e042949d24e20a2a677ccef0ef92d1e8e391189667487c26747f596f62e145c387f515452a564c28a95168e2cca58ccd51163100de934840128fa00da715c12b1f9e09ec7634e2587c647d237cc21b0df1381e7038bbe8a8701f42a14e078cfa10c407e4e0388c20f942254a87950e3d026f1cf151e0a121c7854dd99d623ad42438ebe9ba71c6c1954dc3868a0cfc5624db580e64e5a6bfcf531f7a122c7d84d7ba4664ba4163415b8f220e7c16f884303d6056a6a7c19b013933ee435884699bf08bc26481869227407c8d7848b233515760e481bd122512862ae87a8840712a42538202874b0e943d444218f064f421dbc6a70282128421083b699231d5c75548018f12196a282c8010a09323ea75846098ab02546e94bfd9c0628b25decf4504da432a5b0c6450f0a1e3c66f4115822a224259dd2eb2891155e23b928518aa51ba0e5cd0b0aad06fe0c381cb037e083253cca790a2213f463f4b178e165b724c2cb17130a2cea5a3c27b150d2a567a08b1704f62a52599d1a716652cee831906c966745742419170962f4224b299066952b46e48b484872341)) (q (ReplayFast.packedGroup 6 0x32c10b83472af61a6c42387d510f239cc072465b95fe11642c2462195fe161422c85c397122e1c2e18b890ece1dcc31084cd06b61bda310cb871712257457f8585098e116ca6b8aa3089a2dfc065865b171618845be465b8f9e1a5481146218c5a1e0c308865b118e1f549ec45c38b862bfc2c286210c5711345bf462195fe161422d8aa300e6085c2e7862d0196497c3e687d510e6231c21f865907fa0fbc05e8b7d084a2b7a2e1c5cf0056133455185c3089a2dfc1fe8031066a0d74a688b7a8b8700ac55185cf0c5a45d45c245858b0a2e1226dc78f26563aca220c6410c9611345c285df154600ac2c28afe827f087c2ca925f01961e2c3169501281e226443984410792015409f807315fd04fea80889d110a021c014877312be256cab68b810d4a136c058813f0f89136e288852f09b62dea2cac7d3113e54022c2c5490b2a16145c34595843618b42ca8aa316fa13540178b8a8b2b086c3c79641113e1f4c03993ab24be2dd43258b7e8b0b2e1410d845d0c822a8c5bf80cb00e6039c3e9889f0e522df2297c02b07022e2c551821f06ea2de437f8fa88a57520c24dc37516f111c6308851708e24d4c551447180562bfc10d845d170e0b2446d8b7488d31e2c3c28c26874b17ec3e3436f805611740ff95bd29e22c8a1b6c02b08ba300c600847116350cce4598c2c8657506c677432187460b5a168c90b05a10c1658e8b1512022c4a115cf4b1eae0a847a441bd837a320410c8b54837b08846eb419ba382066ca8b9164833710c42178fba831f044cb4b41518a4e51b206dc05901b502ae84386170935020e488898a80eb05440d683350056117406e837f05fe0e141bc835f01f63cdc077845b0f52066c27d81d106460c7c115852b1d3210b403a82bd24f61df4537941b0b2a0a9404180aa80eb0b1c0c7862d037a01d2115c45d06563a620cdc151070a0dfc22d80ef1e6e0bfc1bc802b06be03ec17883350456066c14b927b11e60fb476c419b941e067c0cd8d6108ba1ea4015835f275e0c8420f88f307da14ba115ca0f033e03bc015845d1eb608ac14b8ee11d3232b43098a02845735841588021044a4ebc12e8823045601420ffc02b08ba17745ef8b231dba2f4a0b8cbd91dda095c5e6415185fe0bc40b88151005e0e0422d80fb01de040422881ff060a0f8c1da43058056188420041ff80a23cdc68a802b06be117418f83210756097410689d1200e23cc7ad861b14b6077413d8fd51129054617f81710b6200ac22e845b074a0e8c79b80fb01de04041af838705620144010830503fe054419941ff9e6e0e8c17881fe860b0c7c4ab858a82e30bfc0b8829707da0ed20b8c45b02e200bc0778f3701f600ac1c0835f05fe0b1c19089d107da3c44234417185fe00ac22e83a31e6e03bc080835f070e116c1d28171057a0db41b78a1482e30e8c07d833514ce034c1f6817083ff0c140ff93ae89df1bac13d8dfa895315a420e44a192121d54a98449b8c2a3272234c02b1eb637a428f81be856b46c42e18fb8837f2e14ada8b7a837b288c30881bd037d08ae1f68f10837f3ba49bd8bf0837b4dec6d38bf083631a9c5fe417d9aa62fd20a2cdf51976184c65b40d1805611744e4802b08ba18aa05fc51f170d02d649f8555093901fe25489d280eb00ac22e8b23183a308c71e8bf280571514068802b003e117403f8075016a074c35e818a816b01d403f801f01a202d41158585017d01d600f807501a300ac03f83f901a2048e181803081a300ac03f83f900620fbc00f80ef1e6e048c48d81bd02d20342091c07f00621174015801f0456075c0df8a0702860d6c47e8f98805703fc0154075933e3cda015c01f025a00ac266967a8057007c096845108b608ac03a95cb03160f8c1f680fb003e08ac0c281450316587c951845d141e0dfc1c292f109420ac4010802b1da20a5c4fc961702f900ae22e801f045606141bf818b070a128497892a3141e48540a1961f035a055c06e82f3061a06c452a82c10ae6294c50984692be23b1c15a89cb0056015409141b18362007c4aa822b2546283c22e921509f6062cb0f84630f6e13bc698864d2be21efc2a592ab056a272c44e8493110a126c30b89ea89df11748e191c90657490469b92df210d01d600f807502d208ac07781bd041901d607d807484133b147974075803e116c19a845d05fe01d41f6891b09f60e8c1c292151db20eac0b8c45d14923c449208a231a6e4b7c3088bf280eb007c503845b045611741ab92f100ea061c200891b0286051438a84ef0606403a03ac01f140e03bc1158171124a067c48f830300e9048e2498a3480eb074449f402b856a272c375802b00ea1f0c3ec81230926441a093c143024d06363aa86c4812f0ac4010823b05261a4a01bc32b1ef24e0200fc0ff0456007c1048097031a0c04ad2401f81fe007c04b8030803f00dc1f780ff003d170e47f907e803f0c0400f452f9d0a29cc6f4401f81de00dc228845b009e025c115947d24d2170c52a85670ae215cc8ef89d30016107400f85050a5e37a22e1c037012e013c76c430588ba258c835403781fe00dc077830108ba0d6c47e8097045651f44e98303093900de228845b012e08ac22e8401069a0d5c70580fb01de0c1418092f105620084200947d030e49a401b8051028605142b985c3004a274c4c94305860e) (q (ReplayFast.packedGroup 6 0xcc2f780870826489405884d11c991c56103861d12da00f49b744f983f2081c0c4428f8036002c147894282d700ac0bb816b09f11c3638690470e2a0c2c7f547158e2a436c3869047061a124c87647158e1a013c823470d8e2a1c74849827704f6433c38690e88e3b03fc1368ef88e2b03fc77c470d88ba170452b90ed06023fac24990db07e6439a364c03f02f6561235ec03d1bf11a4e07d94ca8cb701b42ef462d82ee18b231ec6b31f5918b60158a268a8f051c2a3462b869e20aa310c3e30061177e1fc80308b871d24379417f82fe3a0a2cac6c91d4916160728a29169114be7638fcf04da3f82295c07f0419142e1c1900c89fb26043a544b18c661a4a257c03f031110fe9f78381087e3bfa24dd04520761c72238c6330c6a30ca22ac29f21bd10fe07f80310cd6189c2a28f2b0cd6189c2a2843f005615bc22a900b0d760d7a22ac66b0c4e0404077854508a203fc2d3859d080212bc106843f25e200bc2b389a91af511265f88c8101522e7a222c66b2131110607f8030887f03fc1d9c3a30061020601f83b3010104c609880508767059c224405384aa014c1218fa4829b199c518413f827e2e140a68444837f1a2c37a414d829a2bfc0df864f06c700ac16c41bf827e2e140df86330c5506fe0df8381171506fe0a68aff027e2e140df8b8906ba0d8c2e7965b09f62df43088659117e232ca5f849a86c704fc5c2814d15fe596c27d84cb16fa1bd41b1868b171618443c19259077506fe2ee8789029a2bfc09f8b850f4e2df411781bf00562a8c32e88c7117e1f5443c88cb01c61324226929f16fe13ec9a18405085a2e0c4a6852b171506fe03681bf0766053457f813f170a13240188b8b066a2e1c3c1813f170a053457f802b154611345be8b7f0c22515446488490aea0d5c5bd43b3837e2e1c09f8b8500da053457f802b15461e6494f84c9089a14940188b7d16fe2e0c19a80cb0c66101421f887b10e6212445e85751d662dec1ae8b8886c7596c26587470de906fe09f8459170904fe0a68aff00562a8c10f8363170e04fc5c594e5113248740df83b3029a2bfc0158aa316ea2ddcb25844f16fd0ece1b18b8707660b2c5bd43b3837e2ddc0a68aff00562a8c10f813f1716539445288490f5d06fe2a481bf029a2bfc0158aa3043e04fc5c594e5113e1f4c1b18b870a920d441658b750192039c0368031098613345c08b890d4a1a3c35a92bf04fa27ba09fc363170e053457f813f12ba11c41d98b7b08821e5c48c872f08a90ece23887dd1c5e22641a2888b07662e22238cb7707022dec19b8e2e888314bc5c4436388820d8c5c4814d15fe00ac551821f2896229442493dd0c5911065c583631712053457f802b154617741b5c68f2c750d8e0a68aff00562a8c10f944b114a212444f87d3113220dc327854906c62ddc1b58b7b066e1fd21b5c38108e10d8e3c7814d15fe00ac551821f027e051c1aa92e105b6110411687a112321bec1b58b7906c60bd40f393fe8883053457f802b154658945bd43b3829a2bfc970813f13fe1c343858b791706046427e88f52d5a2e02161c537227505360a68b8508822e2c3c2821b05862dec1d988470f823a32161c2c3170e05345c2844108e32e2c2388b7c8587053422e8aa3170a11045c587850436154c44f87d300e635745bd82cb0585117e44f81eb268111564ff8455127511060a68b85088235745bd4441873237221d9c343073d053632d814d08821a2c1d98b7508b22df45c3845f1712101c27d8747171622c430889fd117d117e22684590d7a2dfa0a6cb7b0686116c551814d0aea11120a6c14d17022dec1a1845b1546086442187df00e64d8a220c14d170211045c483b316ea116c55180c9042e01cc1a493c68883196c220845f066a0ecc5ba8217029a2e0403993630fb620b4978893b1a91117e2f483b30bbd110606e83b3098e1bd42f482d48767116c55183b316f605345c0813d129e11121d9c45f05962e1c22083b31711110631582cb170e110422fc2c91545110611a821700e6032c07387cd0faa21cc4639343098e2df42028b83129a2e2c3c1861128a9053609f895d08822e243cf86b108b22e1c22d844d15462dfc065845f072e1df40a68b8b0f062df43088faf27b1117e22c8b8708822e2422d8aa3089a2dfc0658b7508be2dec3c882de88bf04fc2268b7f08b62a8c25e86b10f3e25741c884070efa2df40a68b8b0c221e0c4589035118e0f2428584b109c22e0a220c441088b11645c3444188b62a8c1d9c44d20de2dfa161d1d116e904fe3b3877312ba16141618b870c7a18fc22c8b85027e2e24266885307660cd41ae845f0e2a4b7c5bd413f8b0a110401582c3170e11645c2813f16fd0b0e2c2802b0b2a2e1405e8b7d045e132432785c30f1211045bf8aa30ee6188416184452ada0f241ef87fd206918b61c08b7a8c4316145be864f0b861e242208b7f00562a8c3b98b8b0c421844ab683c92069165632785c30b0a11045bf802b027f2a8c065821f0b2a04fc07242c3970216142208b7f0ef61d9c94f84c9045e14942228b7d17061014232918112820b0cae246218c9e170c3168b8b0d1e188446088010c222df238ac4fb253e1ad2310c64f0b862e043c486a511a21774361458595fe1614310865b88b62a8a310caff0b0a11345bf86210cb61af68378b868d27) (ReplayFast.packedGroup 6 0x116c22e805716d20d2465882c9186a114466080fb01fe00c41c083f907da189c920913f23923c4c20182752c29015e0f780cd00ae116c07f82c908ba08c41ba834b00620e041fc862724820aa40f04231819a1e240f7805708a2116c07f82c90056117411883a300620e041fc862724820aa61a4945284632d545ae8b2b1672185440c41ef8702033402b845101f603fc164845d0c4e07bc10d8ea5113e230c1ba82a9058608c46178c2b0d1230ea118cea5113221cc90e834904620aca161cca519921a2463742b3a77a4efc142840318d631041a5803107da4722154c78b149a177426d8615066508c6752889d11a21e2c6e086a729ba510a0f7c37500ae034422e8627019a1e2c07d80ff059200ac1d183b306fe0fe4a1b854b0e9a07bc44d889f0492204c46182af149a50ca066c05708b60b24015845d019a08c45ac8b2f16d62dbc31a857f06fe2c3a118c0cd00ae116c07f82c9005611741bf838106b2189c068803106ea0fe429b81e1286e07fe79f913b04fa46da0f0c02b08ba2cfc5b68b2b16622da2066c05708a2116c07d80ff059211740668375069600c41c083f90c4e1d3406b81ff16c2086c11892fb1132227c90e88c303c230e466395c118ed078623881e11a5632ea0ffccd9186e337459882b281af0c3449d40cd80ae114422d80fb01fe0b2422e80d70702189c92080cd06fe0d6401883f907da0dd43a682a906160c3416184fb1389033666c8c3718ba330c66e80cd0841035e0ff80d684630dfc73f41ff86fe0e046e640d780ae114422d80fb01fe0b24118802b08ba0e440ff837f07020d64313803107f213041ba874d124614dc13180d72276200c86941ff843607fc0f08c3918c2331c09d833d04ae4c6440e8821105e1f0418d874f25f507fe65b8c31194e31442a880cd268a22820f0c61508e23aaa02bc38108b6114435a836d0056117478d81e1164a2c8459180570a65078622d84510d6a0b2422e81ff03c2307c611821b179d07860ff80fb08b6114435a836d1e36117431380ff059200ac0f0834b00620f8c1f683492276383c8e441e188ba191401580b706de078422e888b183a2f449e88bdc8b2b487441687ac83ff1174313845b08a21ad41b680fb01fe0b246fa92410c8a0d24752889d1132234443988b1069607fc445859527ae1c7c5f148b180620fe41f69589239217742018c0b277e2f4a445cea5113e230c44e88d1069211740ff94f127ae1d6c3508bde86df0dbc5e78bd1181230845ee8c1f019a1e049e8436f88ba308c22e836f183a30245ee86331c090dbe22e836f179e1a9c5ef46b588a2116c07d80ff059211741bf838106b204fc313803107f213041f683750a6e1ad444588b118022fec5f28bf9179a2ffc3c7813d117522c61e081fb01ae0c3449d8262911700ac22e8b2116362c8c9298b268e9b1d3452e482b9a56184c3c19310903709f475e480385460e8c730474d852e3b4215bc635056d1a863c486a0831b1d340c648018ae60bb413347ff8aaa076430247fd9e06477c005800d1f651b6e36d8425085a1ddc7cf83ed1f711dde7b986db084a10a48b483ed235516be36d8425085216bc8b4804f210916be2d786db084a10b47b98f9e8b5f1b6c3bb85af07da41fa3bbc42d078e013c7b446db8ffa3eac30587770db5007e0a4891d003d1ff607d80bd0eee454c21781d923211fd607d8df88eef0fb48c5405781a200ac22e943a803b007402b41d1a9420742041c77701051876a50861c82e752840b94079a94201e22b2c5130ac901860308dce85d72d242a482ea8e23085438842938c8e0a4a119c45d0465135e4e18a12836b164c26b401f803e06d23eec9e513d91d56a508a248bfb079c8aa456584364eb222fc45f285d0e5e107821104262a5a119c233048b10fc6f042338c4e1f7415c82bd072e159407f82330e661fd2119c2330fba42643fe82b924f6544400592b3002603fc313824507f21ccc3a484f712dd08ce3ee87fd2a22002c95985fd01fe189c15c82c9072e00ac119875514623b441af83231e551ff61bd86268feb17f4122892713423b442d489948fbb189c9d3837725e117de2a285f68fb73dec14e810c85530cf415447d98446208a2c2c21f272216123e7cdb720d107be58d8b5716522d6c0f78b3c8f931f243c8878719711f266418783190d15e6a4b84df0af25a6c23e8d6502251f163e290248f8f011c07d86808f8b1f1c3e28fda8f8f0fec76783f90f8d1f161fc902d0f8a3b3c13e91f88f8f09ec81646e9924e1ba401847c587f64092120c03d0d0100463d8856701f609041f0805d26d65a941fd801101791f0e335862701f622ac6c4444baa1e36a4225876b2cf101fe33f807e8f5f1ebc5a3913c8f5f1ebc6a891288f5f471c241910e8f534ae46f386828c5b298c16c41d1abe60754316416d8446003c03e807b02da0744411479980565432368c26b04f21b4235ec02b0d791dee5408a828eab17f449e829a8e97262c835473d8ce60f4a019c033053e0b8a1dcc2670ae641d2154cc5f17ba316c6148c3f0f06184c37f828505510ace1ba8c7283df18d430981ee85530ee413c82730552206c159405780ae0a241494729935a24f2384c7091d651c763d0835321b90cee3c8838906761a9ca438574882749bcb5f8fa681ef18b407b40b1a442200c3e487ff23da)))) (q (q (ReplayFast.packedGroup 6 0xfc471a80391bbe352a01cc0291a3e06746d9830b0f8a00e442691eb04a3375412840398072164c1e18425085e12247318e950af239d2014c19d1b6614fc29e805507a2216c43280291a9611141d787c71cc511160ce8db30052352c02388291c6900a629f853d00aa0f448f5884d033a36cc014825d064b013c71a425d8b26527a0cec19d064a38d412e8d4b0866111472796a9077d11160ce827b07ca3a7a1dfc53f0a7a598a1d7c4252ccd097612e8e9f033a03ec336827729963852197c27b1d3d0c9612e83ef1d3d097613d819c84a30ff474f419d9a3e06746a583f108e638d2118c2a5272506760ce83f11c6906760cc824f1cc5066629f853b0bde109420691ed109a3632098c329064601aa081c53f18f614e42268c80819b033447740ad866a3dec1df810c813b02741a48684813b35ac5ac402781fe009c0158335137e02b476881031de2015c453809d17ad040e22e82330b5228ac11840ad80ae111401389bf066a00c407d822500562f5c471874d01de013c22884c1021a014c9118911041a099c4d68dc4813b184c197402780ae009a029c8fb0b5d009e4d480fb001e0894015845d066a00c497883ab01de0b0412e825f07f2403422883ed004e04c40cc8915041a0c9404e832900a629746798f87053a5b0c78d889303f60d940eb831280a724cc3134027844a03ec22889a925e2097422e83ab001e009c1858a0f1046014c9118251070a189c50c40539ac22912013c22501f60cd401883ed201a0fe44d492f104be097416080ef08ba0eac007802b035a040c7bd8f870fb61acc3138dad041a014c6a7871b0252009c18680ad04fa079492095b5015502b62c480dd1e82067405687cb10aa0f0c1c8d0e1054645ba0cec085010e1c32029c7b700a6067413e89c0833b0c2c1c8410389f6092419a803107c60fb422883f904be0ac4015845d02061acc14e90050e6236b419285af116a014c23c8589138209f46ec819d14d610cc78b8ef7075e31224e0c30b025516be375827d0b5d040e64d8cf300ca298430a81029353117419a92f101de26a477d85a90b3a3b424d4c02b08ba0cd44d489bf1da2270464d8f7b0c2a33ca4e0c2f310d126fe19a85de93530cd401883f91de1268e13e95bc914f00ac22e8c47005611741a18337166d16be2d793128ca7414c219905c8b6b194c9fc92d50cea1f9c45385b50ca1268661092df17ed267e1f8818a8a0f00240098506932b0874b10479988b21e6236fc6df065515162a2877a93270524437920c895f0524111874b095e48324c1c3fd0dd10f1e1e38400922f277c48b49418efa1c2c4a049798f06517a4b7c911123d244e3098eaa8f9f1cbc3be450384560a8c1528fca840b140c48987c50906405a0c0c18104091dee3bd8a82811b0234917477b8ef61f3a4b6c97904d609e4864418192de09ac13c8f74811b022c04681811d0515164b6854512de10cc4bcd08b04e640fa4b7cf6904e63d624b6c599086608122a2c26b04f23dd421990c8803f151400f417f8a8a05fa398c5450e6115e62a28578877315141dc407f8a8a01fa4b5c54515ad1ca62a2872882db15140b644ed8a8a13b20b5c54502d515762a2855c81ef151407b493d8a8a24f238ac5450e29104e2a2841285a31514168432b8a8a0caa0c7c545031d258e2a28e888133151404c458b8a8a162a497c545125d17362a285cc8407151410146cf8a8a1b3a08ac5450229135e2a284d6839715140e542dd8a8a0b720e1c5450385257e2a2896c896f151425b495d8a8a284a20fc545083d256e2a2900a8bff15142ff472d8a8a1cb24abc54513a525562a28fa2929f15144df49418a8a3ed249cc5451f4d1cde2a28736926715144d149298a8a3caa493c5451515041e2a28106924b151466a49238a8a27420c0c5450301247e2a289f88da71514369491d8a8a268248bc54512f124462a28910922b15144c1490b8a8a24ca470c54511c1127e2a2849e86cb15141b244e98a8a13a2480c545125123fe2a2892691fb151449248918a8a22423dbc5450f6d23d62a2891c91e715148f248db8a8a245a45ec5451229044e2a28112835315140d4410b8a8a042a3bec5450ef908362a2820c91772aa45d78ba5139a2eaa458c54513a914ae2a2852a91430fc41f680308d13123c344488b92724b8417b86b306aa00ac16c866d1c3920c610c8d0290433dec73595f08c8f191c6b946e98a8a1ba240ec073168920663538803240a28b2401c20f28691fb610d820f17551faeac391bf19611eb61a38d248e9f08441098b4500562b523a5c545044625aa391c4931d951c7e2c9842519fa22da35ac06d00611a2624687c48c8b10fc159442185f22ffa0b2c54508410576978805705a9038610881650fd61fb43ef87d301c205720c6c18d0e45172eb5d90568aff116c29b45518c86172a2a5c5450e8624ba029c54500a632bc1b245339d2e35621cbc3972b363ab21cac5f103690e460278ec680eb00ac03a8391072a0d7a281c913092212148cf44719cf6270424791ae884305fc917436f9e5a2b8a199c0090e950b0e2d482b38bf619ac312423180ae41aa0f7c5a30a0505fe07f817e83cb3b347a384931e4507860f2889b0fd24f8a066d40d1039015e228845b059200ac22e80cd03de015c6608c3516d207841a5883118b5078606681ef0056) (ReplayFast.packedGroup 6 0x976002855508f235b4128c5af0b1a5aba113c0cf0b5e109cb3291ed109a00d4014859f05a24af412e8e80833f00142aa80cf0b5e14fc29d8e55084e11346504005833e00143028028833f0014067819f08ba113c29f8539176a328c0528ae8833f14fc29c8227194614e40cf8227019e001422882f8844f00a436983a50ccd067e0cf802b08a2001423c85af019e14fc29c8bb519462d7421881211ae1067e00280cf0a72040e17d8bfe800b094423c80290d161d7429d81e30a7a14e40028d610a52199c6558ca9033e54840ed8227020649cc65989a71a8514a600280290a7614e42d287450c5217e42fd935f0da632aa002c251005200143a1870c800b00a47378251089e13ec0d685af019e00a4345875f0eb214f429c85290c8a1b246548cb1196a0f5c0028e5f1e0219e62c6880a800b033c2d780350a7e14f42c9825d0c26202c42694f5000a38e2322c52904a2113c29c84df248211e42d783bd0e61094623c85af077a033c29f853b0a7232fc1288ca30866191426f85290cf21cc6b408d788cf3033c33c80288c8b14fc29c853b197e067c23c80cf141e191238dc3f91ae9094629c853f0b5e033c0148ca3084e10cc3698e5f04a2152c72a470d889e189a369c5af019e109c2188e588d9316bc0678029084e10cc2188e5f12b23962342c0290d1614fc0f187530a72130c2608b5d2a92330a33cc5fb04a25a22333c5af019e10cc2188e8e800b0014b3446618e5e1b4a2d7c029007216bc01c8e228b5f0fec1fc8cf91c5a09f42d7464584a211822d7c3031bf9169e053813e8b3b09ec6a641c987be07222a7c3a5005112466ea83bf1a3111e6187802888eb19e40848474819f00a4067830f1a4111ce01485a50565033e69d80cf1a7e0fb42478d2e819f11cc0678d2e88e7122469c8d3b08f21554014867f07c634cc6ea885b10ca110c6a383af1a6a5a5c26f82e1003614b42538739083d110e2aa867f0e8624bc3b88da30cc20d92067c3ed1a7500a6014803987de0fc402783ed1cfa110c68640298052033c23980391c4e12446af830b1b1609dc2a7403988e6033c014848d00720c2c6d2827706023832239c473019e00a4246966f07f6344a2c4c3fb19d107566ba830b1b5505ae689842f1a39033e06781d91b12033a022c04503aa05ac847455f99c635e46b383bf084a000a0cec5791ca9033e06780291a5e06742498d2088f30fe46a2419d819e0c2c693819d1a7211e469d419d819e00a4231819c88f3033c18081d71a5a1b2413b8ce088e733e41fd8e2283930f8c71140cf8392033c1f68472819f033c74081c908f2157c1f78e7c8abf157c29f853d1c2e38b41fe8cf900aa0f4442f880500620bfc9108d8a8abf0f7c1f28e2c88f3072423c454f860237f223cce2307e23434027844384f6367a0e4c0cf006a110c23c81c91d0238fc222825c8393110c0e48029019e0fec2a78d1d04fa124c70983011af1153e2cb880b006a10cc12e884d23d6375471c854f091a390a2a7c53b0a72137c2aa8caa88f3110c01a80cf08f20fe41fd8e471d36346412e9105077d11e60e480290b2e202c067853f0a7614e4b378e811caa137c2198ca1089a32aa221c1c90052165c40583e3019e00a429f853b2cde3a0472a84df0866110c65041c9805200d424380cf1ce2097442691eb039238ec1f18e66839337541df8e6d07fa3422067c0290f86153c23c8597019e06744058251090e394c2fd88570c4a39b42d4843f1b360fec13d8d08833b121c69c40cf80521f0c2a78479019e19ac3b7819d1d6a34b469d83f907f6351413e8ce0833b14fc29d853908b6114465f848d020203bc69d8d3f09c614aa067c0290a9e11e429f853b0a7216242fd82510ede189421f848d033a116c22880cf197e328c4c88c0909be02a42958bb5039200e20cec5fb0c4a10fc1fd876f029a3ad42af844d033a137c7458d1304fa38322afc46118aa12ec2af895684a314fc29c845d04a2113c22c8ca3014e2ba22c4c66b0052153c23c85971016189c24687491cb1153e1f685a70a9e0acc72a454f87de0f7c71f83f10a7e14f42a78dd507a2015468c454f90b621940448de50cd6091223cce2308e70fe41fd8e2d19f209f46fe82ff04f6362a222d1051ba910ae2158ce904fa36aa215c27904ee3462210c4bd0f3e228a197c09f0c163624192c62703e31d7c29d81e303e21d4c29c850b2a0a33449628af0807312342498d70805300a475183251cc600e468f83fb0c8900e619780391d3d0cbe1928e6300523a8c3338856864b00a475183251d3e0ff41f2859d0cce347c72783bf10b621946f080891bd50c961928d4b0072347c1f381fd1c9e37ac6ea8863011100e601c827b1b650c9601c8db3064a38d41f883ef065e347a192c59b1015094629f853908b2113c604403980523a8c2d485390cd64a9c1598d4b007211342288627033a541421080291d4616a41598e63254e352c2138324833b1d7c29d81e303e21d4c29c8cab182e2bc42a78cd0807300a475192a71a9616a4159866b0a7e14ec01c8eeb0a1606746038ca101522eca0cec0291d4619ac2d482b3254e352c01c8eeb08b6398ca5d8d1f0a7e149418594cb1d2a4a943e28e15085605645a840398a7e14ec29c8cbf1812328c31380a92a0a2ed2014c02907c63a1a014ce4f0052347c12891eb109a)) (q (ReplayFast.packedGroup 6 0x36543bc835906b60b5c031879d080201244be866525e2250c49c88671ebd0bee4aa8d11046e083447a8371144206aa168c6f113021acc66b42bd8f1a2652033c45d017a19bc33283df057a019c22783e307ca0f9c03182d105f60b2cb46835f02a60acc15f895485f71174165877913ce0f742e3849f05f65a2c502835e85f7081c31c42d19e6e0af61f3862080cf0f8c1f3803103a611744b1908e80c7018c3ce83e507c6113cb588a591d39018e22e806700c6255469442b387460bc442542899fa6124c84142878efa115c20f425d9be24202014cac1156600a455e425186260de444840db888e036a123c22f12a509063c58073069250bc0f59420844f163c16a401d8d72007210dc2bb052907f61fd870483e70c9c2e48267002a22420f8d1d92c8102e683580b925e100861588021051107a615e955a810302049784001800216d20f1c001067507560008650839f00048f841cb80024f2a0e4c0010fe5067e00087f8833b00040f9419980021eea0c7c0010fed05ae00088ac81f31cec3e740dfa62e28ca067c91104cd02e62c5835e811339ec2388689203d00e64c0893880531e2c549821b02760d040148f6115860e0c97b813e805338f455b4005801e1a4434a82870cc21cbc34a800f0d220a1c1b2879d001e0a1c3be86af123219ac002860908ba090401840058d5e11744be808f0ef248bca69806a800707ec33e848f13563fec13d8ec2800300041f280028003000471f83f9000700040018e3f000a0fb470b40058002000c0148039000a0c246b140058002000c2448e3b000a123c72140058002000c71f80290cfe00e4372816b1b2200143b885791c96066471c403982d600040018d911c8e09e470040038112000c036816b07c6327a001c1c9011200a41f180031cce122401c40038052000c01cc3091ad9000e014848f1cf2000c01c8e810e861bcc75a40898112343400083e319fd022600083fb07ce38fa01cca3724320eba000c0cf0792000401c84010112000406780291cfa35b41858d9f061209e4704408981be000406780b9000a399c73e8dd510b6123c4328003011207f46f240018002033c7408001000a027c01486690a9e256439694b901f207c405e40f9819e00a429f853b0a7200ac228845b197e2d749af81e880030ff400080df8072033c7114001819e34340008593077e47ac42688c5085e033c00180cf0172399a001c005033a39e2000c53f0a7a164c21283af000647b41e8884d0001033e05c8039019e387c01480df1ca603e40cc830d1b3503e600280fb013e39c46c4866b0649037e05c80cf000a024406f922f1a11037e05c80cf000a1f1c6cd827b07f239b2067c039000a033c1fd8cf901f2063c71880df000a00a4214819e831f001401480fb031d03e6002802901f603e40c7c5a50cd60acc19740f98072033c1fd8cf9077e216c43280051c62599c06fce1b0f8e362c1fc827b1c59033e1fd83f9019e037c01480f90606384207cc0050f6210aa067c3fb02d600a406780f919d20c2413c8cf4819f05ac6ea885b10ca00a4002827b019e35342478da50af2110c6cb83af1b5d033e13d816b019e00140228da5085e108c6d784731b2d05ae186802881f3375442d886500520014671848f1a2615e42218d05075e3472067c0df000a033c2c68dd50f62063a067c0cf10b647ac432884d1b1a03e41fc81d481f314fc29d96af0ac6123c20683f9000a05ac72e40df8052161c2cf85ad01f2037c0c7d1eb109a3634462858881f303e4014859f0b4a001474d8777085e05ae2bc8e8a81f300a42d285690cfe00140c781cb1cbe0244430911b02d613ac223848f0a5635e407c81c726fd072e002802908461ffc747418f80520014212842f02d61ffc72c416b805216b42d280050af236941fd827b02d502e60028029293202e206fc3fb092102e605c8e23000a00a40c780df090a067e3ff8e26831f02e4711818f08ea21f442c83bf07f633e20c7c02905fa37ba06fc005005252646af40b98052122405c830f1ad902e6240848908c602e423a887d10b2033a05cc005031e089c0cf8d571ae2091c05c80470b3902e62aa83bf23d621346c2858d00da0f24002853f0a7202e46cc81cb039e037c3428c52839f00a4345853b03c61d4c29c8c59098613045b2954919a5072e2aa858d00da001401485370e864cdc2af40df882e073c22581cb0122037a05cc555000a00a429d853d0a7232f4665844f08a2152c6668d790abe18440488ccf1b2602e20cfc19f0009089e002871b033f011401482fd1be5063e1fd800519c6011468940cf87f60fe424840058b5e11e400280cf0aaa089c014819f019e00142ad818f0aaa399a113c4891ad9063e26f969b031d033e2d78029019e123c1138e8b04a2344c13e8e0d060e09ec6d242518b5e033c24783fb1cf1089e2d780cf091e0fe473c40cf88f216bc0678d711ada10c41f18d6304a2089c6ba42518b5e16340678035088a0f0a113c47907f235b20cfc19f08f216bc1138e59091e359a113c19f044e033c0cf86d32cca47b442684790b5e09441fc86791ae909460cf85af091e09441fc8e8a84a3067c3698250844f11e42d78e79091e35b20cfc00508f216bc2aa819f1ada395411384891ccd089e06785af084e59948f6884d000a1554292855909c2097473e866d044d) (q (ReplayFast.packedGroup 6 0x41c2268ba508b22eb40d1906f1551021e22c8b9b0346043c6aa81070f1a2c1c1a3839f108a230c4238879155211345d280cb093225cc4bb8bad04fe18cca2a935d29a2348c4ca85ef0ba2175c1e483d5010e52d442d885917222194454870103c5068e083845d175a00ac58386bf0346116c5d58ea5113a234412686a0834700ac5838107118e1f04752845b175505ae0158b06820f041c19a81a30a12041c1ac8bae820f05ac0838b0703522e4409d81a30a921fb40d28bad0f1e2ebc09f81bf05922e3419e863504ae03fc1d984c1174e1aaca3395b910660a143e08b9525f60ddc6e641bf9552068c0d28bad020e2c1c0d48b9102761e3c19e8db48353041c0d28baf0d6605ac3d081a90e3a04fc018830d0e6e03fc741929906563c420d4c13f175e05ac0d48869034606945d68549020e2c1c3f6944b113e230c0df8b8d05922aa40c38260837f068c0d28bad0f1e2ebc45985cf05ee24ea0d4c16b037e068c0d28bad0a92041c58387ed2896227c3e9816b175e1e84359878f12ea01cc9d5925f01c62e345d2809f0c96097c48c813f030e2ec43cd81a904b20ae41ff85a303b905ae5cd8107160e35740d141078346041cada8b9a820f068c0d28bad00562aa410f878f175e25d40ef84cd174e041c5d280cb0c66222c0188b9100da01f403d838d02821aac92f85810f9a13ec439819902d64d0c37d84d3080613dc5d44107975e0694015897505aa133411687a100560364325888b006201f403d8107039e1dac48f828f07ce089a0e7c4cd0f4215020d2c28105be2ebc0d2806d08ba2aa40398125160d06960d2845d1552068c10f925f0f9a4874165813f171a4ef414281ce85bf117455481a5175e0d74583807306a62e440d1821f089e2e9492f845d15521f3490e964b05962e320d2c1a50503113c5d241a588ba2aa406581a317361e4c5d782df160e13347178335066e36e43598b9083472eac22c8baf175606945838bad03462e6c1a1845b155201cc226827f95522eb43c885bb1749068e0d18260834b11645d681a517360824130c381176106961308459034a2e9c5d6879100562aa410e863304b62e4419b9587003216ec42182751cc9096e2658355128a0ff47c5424d975e0d243278f350eb628b20c6c783049a23440c686c511ce1d6c6ff424d8f062304472945884131e9c2268ba50c664a7c27d8375172a1bfc415813e839f0dd45ca41a3874604fc0d181bf80ae2aa20d1c7830c26068c46388bf0faa232c2268ba501964f6458384cb2cb600c427d83fd037e376a0d1d45504c1061e5d69409175505ee1a48b06821f2e6c0bd84c31736068c5d786b12d5a06943ce8db908b2061c19a8bab021e4b7c3328dcd0e0e1df20d1cb9b068a082200fc07b098642d40ef8baf003e0b2c5c691cf07465b345c8833f04ae428200fc07b0986007c1f38622803f2eb40ef8baf00da5b345c8801f067e2e342ca8257100e09fa00fc22d03462eb40ef8baf00562aa4036833f039e007c2c08baa83bf08b41ae83eb142d073e1c68bad00562aa44b9897700da052424c844d098a21bc5d28baf1e6a1a7c31987890ed23acc0e781df1182231c09f8809105e21e413f82811ad2348c9a180f104b6093433b85f310b9068e0158aa900f601f400780c3019623cc5d281a307ae3cea00fcbaf045a00ac554807b00fa01b4261800f09f6343c5d5821f003e2eb479a8769174a0f5caed8623172247bc5c680d923ea3fb447981a31b95007e261822d003e42d40a4813f05964dac5c683a3031223c41858b9104ae3dc481982a50cd6429a0bdc17b066a0d145d7883b034905ee0158aa900da05ec5d2844d1c5e2eaa0c3c4591756130c0a4818b030e0cd4116850884131e340158aa9043a0e7c42387c1041251a45d5420988b20d141048da100da00ac554817b04c311345d24209889a00ac5548bad066a15d442288c303eb3acc5d241a5975a05240158aa90c3e0f240d29273174906963c88d230e0621ea0bdc21d019616ec92f83cb0ea21f345d788732776187a0bcc78d019626520b3c1f524b504266ce803080c3018402e822d02aa062498b9291028615cc1c092db29d229b43d0841280c3017408481d700c20822084c12d02f2059c02e82f5021200dc130410980ba00fc0bd8179045a003c08482bf020d042601f801b045a059c0bd817905ea540c185805d1002003c06a88db034611f41c080d311ea24f427682b105820ea40d2876b121a0c54084423ba1fa3f0c14f9088821346bc8cd9109231243d4542867302120b9440688b6834b03549c0877d1fa20692030c05d02f2018415f856704c20bd42a34209807e003c46d8381034614d20aac22d028e16ca04bc3c923e9018e4ab849c800b3074ada8bf2800719b411d82fd08ba02f41bf877900c61e740078ce525e20c1c04b841308ba0234007823b19ca0bf41838365017a0dfc9788063012e0afc3ce8d950ef2116441d84cd12ba000c12f815505f5000e34c830d000a117400780bd08ae14b40e99287000607ec13b82790411025e0078ce500d6025c917430788ba1de43ce86f50072023403542fd80920fbc1f689ba847719b422e8d95069e1de41ad82fd0982055430e866b05fe0fb437285b10db211643ce835900c6003c332891d12ba0c1c11d85cd035214b449f4307a5e20afc17d42fd88ba) (ReplayFast.packedGroup 6 0x24c10d410985fe04221e8c20f0e9d0efe2d192b8875f08643d641a9861606a2058c42d01610eb607f840e874b35dc3d44099840202620adc21902b50b1616284b686e325b42cc41f983f21c521aec79509f900de0a380368407080c45842438486198a03fc20700fd0d562ae811081a7034c24d435390021a721a8c3a30b790cee0748ac101522aba0a2c14518050cde264818a86673e8447b432f91ba50640f3888f113506860d09266864f087c9b443158a2e55fa142c7852b51078628a955d03c2153200cc315050a2d1400c92ab16a90c5618a8b5b0032144c5aa428580322d5418a8b5b050a2d5c58d805728122a6218bc2150a36184c48987572d91006600c801f062a2d6c1428b57089a116c5a88a990c66032ca008b1a80330dfc00c82e3866a3dec08684c703ab08ac7c5401980320a141978b5680330c545ad828516ae00641bf8b4508b62a6410e8575062e21045ac88cb0f3e131ca3a815109f642dc5a9401986fe2d141c4828516ae0c545ad87830d161a3c5ac879f08b6131c54c844d043a2d4431982e30aea006434d883f0b9e0c9c0ea42e3866a0b8a193c69f0ddd0c561938b1b07022d141428b570a16007c9aa884511861e44226845b16a20c5454c432f8c6611345a84327870a007c5aa838125ba2d12142c45916aa113c5a8845d1532032c192837f1636007c16580a311ba2ca49c78b5b050a0ddc59e432588b22d545a283251fce2d6a192c3250cda1f6a192cb4508b238bc5aa43158c66032c695883516b6142c00f404d809a25aa184c2830e2d05660ee85bd02b20822010c0210b890c1e00d808f12850bf6308897881f300bc07c42fb81e602f2173c04100610b9610e821716950a7e7e0829f21f50b8e7bd810d0d66339a12fc5670ae2097c34142df863e083216ac6af0bc22782097c4ed025d005e1298569002d0b4e321863f0c823924aba42c996aa0d0c64042a78cd611841fd87a285330b5414c82a7061e4362153c2d5114229fc16482d3054e0a7c24690d2854f0b5414c88a114fe0b4c82c830f05bd0a6617182a705310b8e00082d505a60b2453f82e3053e123c86942e385aa0b4c4d542df891a436216ac30d053219ac0f182d3061624d2169d23105310b2614c866b242a0a641538f8905923e5c2468f90859316943358959054e3e443968f890e8a4af40168365296212047c642a78cd6078e1f681e2853316f414c830d28790a66153829914c90a9e2de849306160b4a14cc04f0b790a3e5f9845d156d0a363c6878917e50a1e3c094630e490a06a8d86111dc909fe335854484c30104025818a84b300ac0b941c9910a072212bc0ff254106d62be856f0c49068603d807d034103a605285a680771c5c20d402d8d6a3c341f88257226a03a4888802d0d6a3c341308ced20ae00ec07f82d505620ae486884b3036a00f4340871f223d06d612b802d0d6a3c341308ced01fe03a416a82b921a20ac489a911120ae166c01d8f8f04b22902074c66b0d6a3c34130805d0cda19bc20980e9007a1174227845904fd03a613086b51e1a01740168ced0cda19bc209913508ba193c88890570076113c22c827f01d21a04259880f223e10940da427f805a1ad47868ced148e096476f426184c2415c35a8f0d07fa160a12bd23104ad098635a8f0d005a33b212cc6b51e1a0fc4a964257a22244c4247848d00020c3c89b424d93021c4c387850e8323064414c8ea8848b0fe48fe822b87fa00c2113c6e70daa0a1a104c50304563f6414f8ff083eb03cc4704117822e548a0e6c925039a257a0e5c0cb0395078e0f18627048a580c21f893307020ccc8ef41e387e200c20dfc8bd093e10020bdcdc302f5069606480e726364efa0d1c8af1105061e05182a7255a205a0bdcadb066e2b1a000c00102f63fca000c0011ffa069490a80010cd63ff2000c1a500023dcc7a64001839e3fec2198035013e164c30583ad034a13ec6ad81a31b0a061c426885510a21f148f487cb247606fc14b8fe905a608f42f88085139e0a3413482e305ce084400041a383463b0a0e7c3fd0bbd06fe13a8fdc834b068c0df8fcd1d86069413d8ffa837f05ec53b41a9861a1f120d2c65b1d85068e1fd8ff6830f0c3413d8fcc82f70fb47fb416b981a2c741a38bee820f1df42729260819b1e4c3c28e40810f0f5c06c864b0d9d007e00f8b07020e05ac22e8aa900e61afc0bd81a2803f007c5cd817b1756021c717401f82d611740bd81070d7e068c08381870bb617540b582cb171a117405e813f02f62eac5548087003e2e9c352897300de09d413d81a517220504a3380cd106620b431d8637110e233447c86a90e7a19c20d2c06d06a20fa41859033052e19ac2de418782d61174554817b1756087c0838087003e38645d3417b88b205ae08386bf1e6a2eb4043801f174e1a9451688d711aa1f04461816b155259045d5844d03e905ae5d68087020e007c5d386a50d7e3cd451688d9109205ac02b8b9a82d7021c2ba897b02d62aa2043c10702f606945d68087173600ac5548381176208240c3813e834b117455480871736041c22c8bab07020dd45d88b95021f1bfc2f24087868a041a00fc107010e2eac00f8b9b021e38f458341a3889e22ea00fc1a3160e007c11683572b95068e0438bab03462aa41208106810f021c0d28b070292007c1ab92ec834b))))) (q (q (q (ReplayFast.packedGroup 6 0x91e1c0824684c3091c1c180c106c62c8a123cc25048e0984143813e855f4aac5f9428781822c8c19a802b157e26d44d89419276622945f4884929f636c45ef8bf303be0cfc6114261827e3094a678bf301822c8c26183570059091e0608b230056091c55f40c184c22afc0608c23050e090460e426184c2015c5f9429b8bea20c413a945684c30a1c1cc826117e630740138e2e81830a6c1308287183a13041bf82af0bc6179c0078bf306864b7c27d82d901fe00c460085f70dc6145c0608c24855f1d8c3b387a109721ba214dc28705361e84002429b850e30741308937066a38bc149c37f17e50a1e143837f04c10a1e5f982610a1630943c382190742210c42088d111960a1c14d829318461e7c0a88c19216e1a2c2108335069e2f7c09d924900e60a7e22d8abe85370a1c130850b184a1e1c10c83a11082232c42188d1097a308c149c34709410a1e130850b184a14746004261827e0a1c612826117e636c442387ef05262f7c19c94cf183a116c55f8521027e0804a8442938526308c14382612da60e1a149c287184a04fc130930717e509861438c25027e0a6c1ba8be903260a4c5ef826110721fbc32f429385260a6c14f8c23054312f411589e8853f0a1c6129557027d0a6e1438c25027e0d2c1ac8bdf2aae308a149c29318390986130921e852704fc1438c250a36083c2b2812111361fa496a825e850f04fc143839926a23074ab592d7066a0ce45f494fb17bd0a1e1c08bf284c30b6c174947317d1097e1ba8be8848f0374a86420181d2028c60041cd84fa09d418d417f9b9a3a445384175977a26220a2cdf50289050e185823502ea013c13094ab128e062412981430ad63e620bac057046a1e9c2b0845906160c340278031008254347988e8306ea242c0d584e3093905b60988209091e186a070c07301c101de10880a505f9010e9338077048d00967988e830086017401241698f0a17f4a13408f805605d40b48754811b05fc0b6812d011e1e640b6802b05b23654008866f0cda1994978808d098625740e68a791b26287a0e6c1cd11fa07640fd41cd857e0764770417f838205b60b6812d044605fc0ed890507f64a8a0bfc799070a32645f8816d00562b64096822309f60734678888b191a3114355814102fe205c41988e91902029c30b82af07760924345831305b60c64135831c82ff1e640e687d5190213340bf41cd89f61e641c28c9906f2319437f8c971212239447488e711a21f5440a83850f32562c64c868f17e200ac56c8c81014e185c157817f09863234352944504f21b0a0bfc02b0f322b645f880a702da04b40c5806d01c505b63cc833506f20e141a6835b18ca32646228c970dfe1a3c353816d09f60a1a0b6c68f025a1e64a9087dd050d056e096822303b6246c482820102d9053e14c8f13052e053a09cc30100e9037e471835f005902461b48eb9131e3cfa047c1d900a1018e1bf837909f2088c015870525e20b6432180630cde0452031c4f900560b64010800f12ce4bc4111813900c60e141bc8091052612bc093806d0e0a1e641898ceb011e003c429869908a5023e06f85a50b5638a41fb96c1011e0a9469840df85b24bc4321866f124d024627c8705262e099c1dc85670b920c4c74e835280c700841118139001e0bfc27c84af009e094c186856b00c50146015800f044604e4010837f0fb2014400882d8811f34c40bd864d2be203d48ed851701c61f4c422925518950146047802b001e00841119503027201443ec86bd040e0e141bf870505b218b40018a6d04cd023e028802b001e008411181390fb202ec111870511ea05fc0488149062625841024051801e088c09c80210fb21c140c5805101be099c7058567078d0146015800f0042088c09c87d910fe023c9b7837f0c59008611181390e0a00ac005807d140e4dbc0c5967b06ae00841bc891b009248d4150402180fa281c0c5822306ae0cd412f967b001604e43828799005613ec0ec837900a20f141c2815b039a08741cd884111960a7c162898b04ce2004010857105360b64337877d0df63c440be890914450b169b7802b05430b64316866f0dbd0a7e0c5802b1d690736111870500fa281c0c587992cf60d5c27d815b03b20cd41bc8385060607345fa8bf113de2fda0e6c29f192e31146408c990d4e073214fc0f5043e4bec44e8885053e321c4f580a708c635fa14fc9ef18ce321437f832682b701f40c58357066a088cb3d87050056056c55b8ad5158a2b6c353838515ba073630b836082b713ec03e818b066a59ec3cc802b25be2bd43c68379159a0e741c2884115ee232c3904139801e141a098c2cf053e0a841528f808117013c008830b061a019e13e8eb11d4e011e2498ebe80231adc1c292a7009e019c17f845d0d6e0c343bc87b10ace011c05d808b06fe37e4316826706f24bc400882430ad615a433786650122000c0ec82f3039a16fc90f8131064a1df438c84f308b2118c09c80731e0a3c3c2468f1480cf0bfc22e80470176022c35b837f1bf218b400887790f62159c13392f1048619bc3328003013e3dec67981cd0262019c3be89870df6116409982eb14c203d42c295b526d2568207ac7931cad03b61a1815a8107020c162408d81ea023206dc0ed01b507ce3b281f283f300ac0fc42e780160c1a12fc2ff05cd086e2bb825e8127) (ReplayFast.packedGroup 6 0xad41c280d0804f009c07f80310106116c22883f91d4247ec0294111804e026407d8057017203fc0188225035a020c22d845d053203040de845107f23a8407e80532b12585c2ee827501de05740be814d0f6e04441608a2306ca18444ee9142837b0a6445c8f131e0a3abc77a815d006a17c4158828a81bb412c0be409986060dfc1bc83850602026417f81e3004e020c22d80ff0056117400c81bd038a076c9208cb5190232c463489b306661bfc1fc84fb13e226bc06e41db8f923a34717889b1906321c6318a1f200507165f68bff1fce301204cc30105fe078c041845d01320fe407d837901de057467b830307f2020c044822501fe117493d85ff239608341228fed0832137c297409981f60bfc0f1808301fe0b0c1bf830300ea026411281db03c603fc17f837924f60c0c03a834f06fe11740e28e0b07c629f483541c581de020c07f84010f6e38aa04cc1e3010628040e289972bfa026404441d790d20e920a7c02f0222020c17f86d90dda1e5434b80ff01de04041018923152904463ca802f0d2e020c07f80ef0202080c08888ff0e6a075c185893e822300bc080879501de080c1c0808301fe00ac14e81110fb62f5c4538615029d044614e87950d2e0e144c08ff50616044448f8ed0829f0fe405c810101de03ec04180ff056a07fc34b829d005e1e541ae820309f629ac0a7805708b600ac72889a3114d07fe05c845b01fe15fc0bf81fe81a3015c22d845d01a202ac6ae9240856b03fc013814f829e44fa091c7290655037623d902a8107013c1f680b907de03fc52483ed07de02e402780ff01f6020c78882970769020e193805702460fb41f780b908a2013c17a845b1d42117402b845b1db20eac0ae82b101823d7c08080fb005a03fc06e861114461e54b1e808309ce0bf415a827b1be10c9e09183ed07de02e402782f5005a03fc09c42f581fe292a091c3ed01fe048a146c791051a2fd2161c4ef054f1b6c98941d792561eba0d1c883034622320afc2f502be015c180802b08b62ccc471415f8602057c16183ed020203bc07d805708b600ac69b82a703ae14dc39a8741005e133cb4c877d09560832161c0fb053211448fd415f88b600ac07d805706020fb48e4801905ea046c0af813b099e487c6218e2f189d057e015845d003206f40af87df10861fac64083cd1905021604293ed1b0105367b890a70866426a07ec3c1079e17ec0a680fd0586381a153c0b9078103f607f83c1054e0f041e785fb07f6113c21f862481cb039407e4325807e0444a61431dac0e408218dc6531eb90c663088517293502ee009800b2985012602480ba858f0c0c163431381f64722183c3fd07f2048a17ecedb1e7256fc75b4221843a088455e419183220002167c633059d0ba60658584859f1e2432e42c787f200b2162d3931da90abe0bf85370c4e3f0214fc51723b50a4e3c285170a01070e73b81c2850f1c4437c8a3e84e313341ad803084c30d2400c425f825a281a123c2971e2108ce528838680a7014c8e442198d620d6c4c9420b8a360cba102c1932d950806096968a83c702e475a418ba52e00c20b3c459028608b40c4818b001e05740b3807d07fa104415c86e082cf343c22c81430f4e08b427c8167031605541f8815d089a0ff48fd96171fa225bc20c84df1c5206d636896c0835706ac266822a83571334018888b202a01ec0d596bf12a20b1a0d5d317082500de01b948e82d322541528f24822b0fec8da410b9d82124c77140b98216117405c82710881042e05c80ff0062117431380b90b861dbc0b482010f2a15b4b2b8981021617ec5068057022a06ac22e86270f2a08cc015811125e203bc49c82c68357170c22e81e3127d045622e90988217117479981690c4e02e40da8201122e16a42e187950c7a2604b2b856d0ede00ac228855728de0e141bd80ef02020454af781112ac2042c0d589008403114422e862701720e042e1845b0056133c0b480ff070a1ccc49486bb094e238c59d84f10a0a07ec02796e48173015c37987330e7e08cc015845d005e02e422e876f0de624a401783010e921ccc181891d0d6210fc31285fb141a08120b4c16908ba17da0b4c3f9088103963da827904ee3aea002c0c1000a0b62060c45b02d100160b4829f0182304c0028b23027a0394090820f02d2300428f837517d24b540c9838b0fce0664065844d181505a660080e50a3e3074157800516460484107838106ea30945f493ad24224b52072c13f052600147bf813f180205a461280e50a3a080437f820a82d304fc600850b2c723072072c0051646086409f80c1182604f43c3839f108e20f40b48c1d01ca13ec29385331832122ca3f820186f22fa20b4c8df180103960728c2309ba04fa072c0c11826001459180bf151a2fca002c02b05b2001405fc37f027d00160158abf180202fc60e800502d2309205fc02b157e30040d680bf01ca091c100844d1816032c53d819304bd091e6128bf319f636c2072c1ad00562afc1008c010422030460982471832113460580cb080a039498e84d8848f08bc264894c800b0e0400241b38a4621aa060c247183a030459184bf04c2343c27d87a700562afc3cc813f042208bc1c0835706ea30944a38be90366046c37f92d518464dd44a5426181822c8c94e814919be0c046d0424784c204fc12392dd17e5)) (q (ReplayFast.packedGroup 6 0xbae00a82ea876b005477f43ad802a1c421d5c0150ec10e960078dd28743005437c42f9802a0be20bdc01502f50e7e00a861881670054059439d802a25fa1c1c0150ef10db600a87d6826700540994369801e401a1b0c0151e610d7600a8d9486a7003c2084347802a54321a1c015299508de00a82368673005454e432f802a2b0a193c01515790c7600a8a928627005455b42f5802a2b0216fc01515650b6600a8ace856b005456842af802a2ad2147c01515a50a2e00a8aca85130054575426f802a2a82136c01515e909ae00a8aec84b30054579424b802a2b82122c01515c9089600a8aba8443005454d41ff802a2a7a0fec015159107d600a8afc83db005455641db802a2a920e2c015152106fe00a8aae837b005455541bb802a2b1a0d7c01515f106b600a8afa832f005454b4191802a2ac20bac01508c105ce00a8ad482e3005455c416f802a2bda0b6c01515dd05a600a8adc82bf0054573414f9956065c63440af805e345c2438ed1060e02bc6f1402f9da20c1c0a78f15005e3b8a0a7d0a90639053600a82d882730cec07480a9068a2a9a040c21702e201cc09c8081181a2f545f08a8f0f9904e610b807301ea02045ee8d8f08121f42088c89502d223aa07dc797089e250205ec45d070a02f207ac45f1d4903ce0a380252b210306657836480f300fc079807902e6530a040c49513b5018e65a946915cd0096012808106fe116403180c1025a088c60f8bf10f1a117455e806d07f6113c3828c090c9a16ea060c459183e2fc43c6845d00da36f422780fa80c70094040837f08ba018c060861901dd030622e80250102018c327837f051e04b41118e2f03fa2592031c3fb089e018c012808106fe01b4016838502d611a4a8340b9843e4f6c92f402581de0dfc01280b92712020400788e309860302077c3fb00590306096807b018102e605c83fb00c502e60408459099e00b41c2808106fe116422780ad08ba0bac0368a6101ea154c288889b114a476c4658849074203bcaaf8adc810300942f483fb2da233b43704063825a018a012c37f001e017497882bf004a02040b7807d0e950206012845d001e01741bf808100c500961fd810b08ba003c01283e104ae0a5c02e837f010219ac05c802d02da33ca05cc10b070a0dfc27d845d08b201b40168cf30266298405c8f7a821701742f4879d082503be56d8c9701de3222080cc1f17e2290c6108be704421a3c37f8e3281ff3fbc7aa82a3205503ee5f88abd0b76302207cc259038e06ec0fa408f83a6023c84740ef81ea541a052c0a527a903ae37f894a81bf04b4a9040c189f212ba05cc0f523b502c61ad84cd133e0fbc266903881070a94058405780ae020c13680b91e3a09bc1fe8f66817309bc13683fb07f23c82041c05704de09b412a80831ece0fec391817481070fe41fe8ec880af095403a83fb00ae09d404183f913ea05d2041c07507f6015c13a83f920d101d6144906480af042c76b402f84d63bca013cc911b7d005600a8303004d00ae00c8121003d009e0158057002a116c07f80310d2e133c1c08027010607b43a380f911c6129c0c84027861e005600a80b908b603fc015802f07f2133c09c8015005e0fe402b83810172009c1bd8083005601d447180c124f60c4a060c02b00ae0e0400a88e30172114407d8299018101d600a84510172015c1c080ff0d76054c9c48a4501f60a5c52e80c0805f005422880b9004e015c1bd838101fe00ac22e803101d6037c180927b00ea379c17780ee802b015c017808301fe053c3ca80310602040439a8923037e1ba435686b10029040607f8057029e00c418080830111009e02b80270056116c1c0950b005e03fc22e8019003e0404018814f1ef637dc0af85dd0222248c0a6415f996238bc641414d80ae03fc018814f07f203ec0af81ae820300ac00c802708b6015c1c0950b005e020c07f83350602040403a85cf07f237dc08889230111044634f8b4d20c213eca788c8082030c0402b800f0106053c4ad81010dae1abc3568015875a00547cc410180ae1e54017810107b61df2080c057029e341a077c057005e1174077810105be41aa06ecddf118a3aba060c45d01fe00c41fc808308b600ac0608cf301ba0db2075c08301f633da068c615102102ae3ad86a080af009c041845b0056117405580d10182336c5e08b69041e015c64a878707420d0c423884110e2204c05c8451198249046588d010152148c1568cd1086e0a0c2018a6706250346055802708b600ac22e84512482015c07d950b01d6044416480d1003d04460889241029a1124157414d8666207c2918bb482233264662881f196903ae5f88b2118120d0cb0e40d19902143465140ab80ae02ac0a6802708ba03ac18b94190a36226c955886d1196034464183bb01524b3c249843881d700ac22d950b08ba03ac5d0801f09aa18cc2288b9c81d7044495540ab804e00ac02b80eb01562c446ae8ba281d711740758c9c8157009c02b802b08b6542c0a6845d0f7e154c452884926aa11742288c8b01563df20a6c027027e05340d6805717ed06b60158b2706864b7c28c8c04829b009c09f9419114a21246d8805717da04fc22e9253018103ae07592ab0a36044628b801e81d711745e4824b1971034622e80aa813303ac5ff402781f6026402b80b90222009c07f803107f2) (q (ReplayFast.packedGroup 6 0x3604019826901920adc10893b8826b182c45c81351d5d04de14b8ef4826b3c1401a82971dea0a8c1ca412997fe30140b8899927662f9201bc147006e061208bc1530d7621bc09483f90696487c1c0837f022d04a61a580308233024413e80fc822f0bcc076c17f0a6e07ea055c117122204a2046c7890bba0d240b087e10fc6230c46b80ab0d95021e7938eb7085a3ce2034c1110b2204c202bc4b712de282c4a940438086321c0348019014205cc2268c7b01961e6400f8459190618cca008bec808701a400c805718fa010c0504069810e05cc0348c7b019601cc10b8057278e31f2043c15705c60282034c44d0141015e07680a102e61134a5a8c7b0792015c642845919061c24691405781da028412d80190976015c00f83d102a61aec09096d30c560d3c63182db12e254d4643405781da054c050854902e602341148019042e04d43cf9543097a12d40a883c9023253dc0348057010e116463d93df190504d60508549011a0064642813508b2320a09ac0a102e641bc09a40ed988602840b980ed0032015c08682170276058c3f087d324be04d62268c7a8247228403540ed9886028425f822f01da086464240ed81da02843cc801f07a205cc22c844d19061da463d40ed814201b46d0833506b611642268c85190631ec75985dd036102860b98c81029a113c63d8123026a32143c581372a0e227c03687d328d6028463e825f01da007a050c135190a04dc44e88d1190205342278c7b02e61e2ca83821f0d4a02846438e931bba09f43614135829a113c63d81731902087c0b4806d24be1f4c44f813482d309c4091413782e63204a8081368247015c00c81731902087c0918c7b24be1f4c44f8ea5026f321409ac1731902087ca2594e50a9a320c64384fb0d2e07843858a788247113c0a641038c5e21da076c0a317d9028664081732a02227c3e9946b070a007c0518d36808705cc2268c7b01961e6400f84c9045e253463f819508b2320c1e8804306b60d346428c431d660e340a088c3033d010e2268c7b099211646418799003e0f440b9804300da0ff494987691909010e264822f129a31fc2328173089a31ec0658799003e06541e8804325da310c09a838d039223e2042c51b25f2226c46587e9113220dc45287850716520ca39819326721bfc92880a10e4a19d409b81690332031c04240b381d20be40814053870205340598381099a0e1426085e9053a0fb4029829d017a0e041c282370d2e1e543b587350e162c5c4c081230a0a0bfc11d40538bd202f426684c1040e1a5c3ca963d09f6014c3ed8019003e0f0462681212ab1014e2668237040e0fb41fd844f0bd2199448e806b00a6139c4b740b3870a0e0426684c1027e03b42f4829d1a6e02cc5eb8b1917b63882076c005070a04fc1c084cd09820fe414e8bd716320db4090807317b603b411f8bf08383028c3c781c0814b084405241f78c9e0a3206dc785053d025604a80da83e71dcc0f941e18cd6486a08ac1151e8d07660ab828680ff07dc03f41878422061a0d1ce3700d500e63ce803882cb08540f041018682206202bc81d02e5014622c815c80430d8c096805700a207641bc838509f64dbc93480210446281c1ad834d05fe0cd43cc8101040e19bc33288b1093a477c2b380cf056504064d08165020227bc1d54057866a04b4503814d06f21e6417382ff1e6e190c103822307da19bc7158057009222c416e80df01260afc26f84fb03460b0c3dc42e78cda0532159cfd71afe0a94897423ba0ee08ec4c28f9d090e115214dc21504220c9a0f8c1f11451019e0338f40851300145cc80a305b1091649d814c842728f47cf42078cd6189c1c083b483fb260c37a41f98676007c60180a3048907068f181e71475003e324800e831f0d340794169871e03240c7416597ea307c61388cf1805057e00c807302e103560b280d502be22940fa816f1e520dfc0c840d581aa09bc0fa81fd02be05a41d78843105e1f7c46c829a81ab05940b781f502d21e340af88d9111207f406a86a70382130c96f86c702da120c47c41c182d205940b781f502be22940fe80d525be00b427d816f06020144794819082cb057c46481f508b206b42ee8459035a0b3c226828882bf07f406a81f51092057c0b48d25237e0ebc109816f04de1e640c8415f82ca05bc3f8837f03220cbc1ba828f2922057a0b2c1fd01aa0594137837f032204ec13787e51a7905960fe80d5074611640d681f5065e1774264832d02861bf401883fd0959035619f81f4809336240e081d903a6012406a88fd00a1035602486930cde3cdc321835d02ca36240ec81d303f20fb4503830312ba24fa024c6930cda000c337832b1e6e0e0c0b283a31b120d7c17882e7040e035415f80d9134a0124159959685cf1a4c79b86430746255418f832305cd0cae22c869285cf0eec173832a87bb1b6c8d8400f801e191a09cc00f0a85005600a8138805300540144063802a018a080c01502010ba600a82e88093005402443db802a380a143c015050d068600781a087ab0054455418b802a062a0d5c015035504be007812e8677005419d4227801e089a126c00f04990f3e00a8a1a866300541984103802a040a1e6c01520290f1e00789b6872f00541cb43c5802a1542094c00f02510dbe00a836e8783005478f43bb802a18b21dcc015191d) (ReplayFast.packedGroup 6 0xdd414a8f11008233b413282f3074900861658381006e1a1c14b8020806f01f4116801507020fec1f8802508b20024001835303120c2c1ba801f000619ac32780492a0624840344029802e0b2c3d283fd07f61bdc01b838100430fec1fe802508b205fc29b8c92802b0e041f8802508b20024001866b0d190026227800880270e6c42387d51c5e21d4979824a80130054004800308b200e400983a3004200a427d8519027e488c0c1815a80430d6c19a83271812307c5f880cb057a0f2c01080e880530d6c19a92df17de0c4c5fa80cb043e1e2c97d8a3b113e03a43e9925f00430c0c03680208027005401d802905ae002422c8039066a004c8fd80030cd62c641b680730cca4bc415882fd123a0fb4b0b80908077116401482eb002a0cd4004817d06da2c6403980f5181215ec5f8402988b2005419a800908060d641a582cb005202041824039866a0e8c75040159142002403d806b04aa00ec22c84030062133400a8bff02e22fe460195012c2a22945e6884905964f740214015807601ec0188009002619b403582d308b20054337961709ce015c01c8177011603b203dc03b000619ac03f83fb0336002401d8003002619b403f802507f601b403d812f008a47ec044827f05a601f41b496170116026c3d281551219026e53a8d308117574c1bd81f301f502261fd80030cd6042c2a2407f804a01b400f845923f600242018bff02e22fe414d81a524be2f343e982cb0356211402193dd180500ee336800900761164012813f053601fc01d8009017610742b8866d0026000c335808905964dac2a2408987f602240858cf300590226001827e8077002401d803302be00ec01980130cda000c335958904f60c6a01dc009007616e4336845919e60e041bf8537002900ee00480130cda1164018805300760054076837f1f0d00ee004806b05a6116401880530f3a585c01c8536806f17249b5401b97fe010c0b880b917f1004e17f8012802b000c33580888027004c1fc81088027013c009806b05a6293c00d8031006e00240018459002a51e401d808b06fe13d418680df049a33cc3d7408b809e000c335864f027e0124044c119086900ee385830d03c10056027801300d60b4c00d8031006e19bc22c80092c2e00e429b87470616005201cc06b121e0dfc01c803b013624645eb403b80660db40398b18807304b411181a2806f19bc26b401b801a006c2548252802b3fd4095827d1d8d004e527804f061a01041298569083a0fec00980bb025e17ac04440098d9a00dc05580150cda4bc4004802507f6113c0d592930dea02ec1c382f700750026366866b0006002433680ab14b9002600a80ab0012005e1fd89688013013c00a80ab006201ac169808b0012002c00994ab0071002600b80ab002a00c4027806b05a6022c004830d0071022e2e091e10b46002c1134015815602f401883f9015602f43668037019a013c186830b00060a6400a80e701e204a4053808a825304cc0c7817a81e33dec0c795f081cf000c33580ff1e820e4424980dda2020a8c8de4015861a0c2c0278003002a022c7a040cd800619ac3368a5c817b1b34001866b07f63c44366800301560a6401b8025002a0fc422783fb061a293c119870b03c2137c7cd40ab8d9a000c33582ff012a1b34335800305fe19b40ee8a5b06020c0c104811104f6124c245861b0c020fb43fe95ba806f0b2c79b866d0d9a000c335803714ba1b343358003006e02561fd8f10806f11641658381009e0dfc227803719da0c3404a83fb0ad2107417780bb11b614dc04440378596013c3d284590cda00c40358263074e0c2c18682f305a200dc5994015802a07e41a2804281430d14659409f99660f2c1254065818e039a024c99d0251000e0018049004a1ada001c049000500464aa95648007000c35b837f00620fb40358459089e19bc35b92f1057e004412180650142446c4a7832912a9019605e809f0266298406682e900c900461ae8383089e00c41f6806b0cca19bc35b8011017a099c48f85670c060284471812d124e0942050c03108b2113c04f80ab014238bc659824b02f2328a055c3ed0cd63dcc2df409b99e603cc69840839c5e0f3a03fc019089e009400f845900da05c45ff8bf924be1f4c1fd889f1d4a5064601929318090116077803380663c141f6802c806b0a5c32b40338066081c7894033806a0c2c1de807f008a3c3c76a8033091a00ba03fc03503a603dc0184045806a0c2c02280831e1201fc0164045806a01140164083877a037401a809b0c0e35f41878de280ff3abc76a8555010500d61de8001006a000478280f10c160b1c09a830d1daa01fc14b83f480ff3c1409b82c7026a01fc78786a302760004212848906ba3c24b4b8f0a80ff123c2408001005a3c2c07b867f00fe071c47a80aa82774e4c78241379e0a3c546f18493091a000478781d1005904d67828ed10616000418680f189263c5201ac0dd1d5e3c1401a85930c1622e42498489091e00b478a8f0b1e1e19fc1e1884d23d647b409a8499094a3c1c07882971dcd04d623b82e109a21b7478440dd9d5e3c142c9860b11723bd409a8f1501ba0a8c42a8805061a361c76a41359d5e3bd41518f050c1622e409a800106160b1209ac4931e0900ce30588b91d5e04d412a8f05006a164c1e1884d10aa47a43e58137054a)))) (q (q (ReplayFast.packedGroup 6 0x1c038805b16c501c604e851727e9001e04e800711022264b204007813a009c288861527a6087c3c792f901a2476c51d8877113607ac06280c700e21d6c318862f102621b40468439086e16340038403012e128a013c09d043e24c402d8b271a82184414287b3113a226c589888510da10e421b8403014a10ec8fa83c907ae2c7c149802709aa07ac06280c70b2e1d6c318862f094611fc0388006814b027410f805b164e0a1444f88c30c221e3ca2a8b1c80b7037c02d86110c2a2c9cada85a080b7152404e8d8901d2004c1038497014a04fc5898519059a0f1406c889b10da10e421b83bd0806016a052c09d29fe15240098511013a125c580892d0876087c3c792f901a2476c43b8a3b113a226c3ad86310c5e07ac06280c700e222144368439086e1634201800723ea0f241eb84a316110276054807504de02840e280190a460c7407980a5013902a608e807504de02840e280191b120c7407993ef0152027400781ff0d1e3f2418385dd1f89047608e8221014207141c092dd032d047605081c504420c7404e831704dd02960cb83970665021605292b51d6501be037811d258d01be97c889b0fd2087c042811f25a90196037806480a31a9c19f85dd1459001e1d88051082a001c413846f0ff5023611c823d05550146236846b260100ae1588016801f0e8c00784c70285003e00787a70746131c0ea84071ee60a84018816711420ff4077805906c249bc675890d0369003e26383a300a20c3c007898d03f900960ab8075073a0494347802506fe00ac046412580ea00b665d802d0f060dd41bf8c6d003e034c7a740758702005202dc0b319ed016608483fb00b20fc403a405981de0fec1f882791ecd004602c805b002100fe01f83552985048e1a4904c82130c34084404180820cf4043410d83fe0cf40dd410b806e028c034410985fe0fec0848143002904261fd82ff1b3a0fc403680a10216095c1928108821700546ce82ff07e20fec0368061061604260228f6704e63f8a07dc0051a3607dc1cf87ab02d503d6588861300d503ce13786130139000e001828881e3000c12240ed8006075a073c00307b5037e00183d481a7000c0a2400580060012066c00305c902f600183308177000c1df40b980060dba059c003077102b60018b608157000c86b40a180060d1a04fc0030685027600183388137000c16c409980062e62048c0031681022e0018b2c8113000c5af408780062dba041c003178102060018b6880ff000c135407d8006096203dc00303d901ae0018b0c80d3000c0d74067800606b2031c00318e1015e0018bb68093000c5b3404380063362020c00318c100ee0018b4a8073000c5e4403780062f1a016c003196d00a60018b70804b000c65c401d8006336a00dc00318f1005e001815c802b000c0a64013800605d2004c53101a5000e00b83ed002e005400983fb05fe19ac336800300120b0a00bc0130cda19ac00483dd002a000c67b82ff00360fc413d80168037000c335825c80270054009835b002a0e8c021833508b2006c717824a8037005419a80130746010c2278459003a0094651801b0196130c0a4809f057a01b410080b2804b005419a80130746010c22c801d00064b7c27d801b0986056cab5801e803b38bc659401b802a0e8c021821d08b20cd43c68d25108e1f0400d94691951006e00a83a30086087419a8d25108e1f043c68459089e00740318025003e006c65180cb008620d45ff40258026116422780150746010c19a80092a0a0df47178847043a0e24651814f019606740a0834d189d007600a83a300860cd43478d82803700541d18d6f0085004e22c801b0032005419a80430106010c1758019002a0cd4009401b87460056012801d0702116400a801b02462284001864f0cda0b2c014801f005a098c14b837500920a641d3830d0616019cb0f826103f100b601480150cda00741c0845901d900a61bf801c804b00741c087a508b2005409185e905960b44186802186fe03b200ec459002a006c0218031003a133400c8021010600ca010c01d0036005401884cd00861164ada82c8803b006c0218459003a0284ada8042803b006c0218e2f002a00cc00e801b0086113c22c8ca304960f3c65980cb00320af407980b2803b19b400d804308b2005409182551142382c00e8401006638bc12583cf189e087400c84cd098632cc6548e691a49007600a801b2be20494086401b8012000c335801b23920fb4016801b803609f43358009003a0fbc1f683dc803b000c335866d054d006e004866b0006005437583ed002f000c3358086802b006c00a83fb002e02b4016401b87f60fc40048028802f01f400a92f107f60fc400480030cd600740d0801703560d4c67b8015089e009422c806d0006006caf8837b06e5005e1fd801d0342005497883f100120a4415c82bb06ce236c9608017005257c4077401787ce005c16a83c6803b0054978802507f60fc40368009070e008415c8029008a0fec1fe92930cde00541f8866b2be22084176814b25821dac09c82f32aee0072014c0030879008600a83fb004a0e1c1f88009000619ac67b83fb07fa4a4c00a844f004a1164036800300860084014834500370a6400d4029a55e007a010c04301324aac0508298802b0b2c1fd8009000619ac00a802901de008405d809d0b72) (q (ReplayFast.packedGroup 6 0xa41ba804b003900a6136805302dd00760518381199e31d4662813d0716064c0e5400b803a1e040178047008200041fd800b00fa148434780a30422241c1ba806280171afc00b800d0c26177401682ff0052009419f91e1015607bc1d4837505e6002c10d86df13362cd2014c61300b90076017804100520e0400e40298bba00bc0208017070205bc051821100b63314014804c80b70dd4025404d859e3312023c6bf005e01040008dc6808300040208047009a016c30985dd06920176347818c80b71e0410781210d1e0d240358c3d00e601fa026c047008201d402d80670692013202dc047008201d40008789041e17741a4812100b6225c0b680730696011202dc3490bba1e241078101112e315a023c4c9000d01062648007001e01d4107804100d207d409087830a42184c3938375056901061fd80a300e60104027804906160c347588047260901061fd83a3001a102a017c041074600bc264800f00ea0dfc1fd805b00ba2f2a02dc075006601c402d8b1100e60642038c00700e601ea017c4c9001e01d41bf83fb066a5b54017805d840e00341fd8037037e2c3c3098073004a3b4c1f98307020a0792017c68f066a003419f8349005e2c0c07a82f3004a168c0764041802e00041bf800d07f62eec0208b0b099a2f0c02e8335067e2e4c33d83e880bb0dfc04185dd0f12591c46a88c30746016c5e2837700960b3c5da405b840e184c3478025060e450a020c37f037a020c0008bbb07f601cca428bc300d60dfc0418207001a0cd419e805317262f14434861305e63b4a000c37f0982130c25d8001000e01040de805d009b01cc035404186fe13042618001000e010401b807b0f16007c053851123b901061bf84c109760004261800703b201040df801f0bba1444068404186fe0004103800d2c82227c3e9801f1b120fe405386151eee3f1413a80e28003130c00080068053032c9c24001898613041bf8001009a00a41a4872a805300a4020810b02c9013600693b680531e3c0908515257622743ef81c1021a200c0dd400189860fec090805b06fe081c00683a3000200a41d483a706160dd42de809303d2013410180ae80d70e8c022405b8976130c260800d066a4e240918f6e809700347f6927b1c4900b6103800d07463b4a012c207266200361038297002a01ac04084c9001e0124038800d000e00b41f985ed004900b603580810992001c007804b0092016c0388075001a296c36080870bda00b2043c3ed0103021c040803080e301c4043c297040e0124025809480e301240258081052e081c0358071066e056400340818096012419a81e3002e0ae402d4071852e081c0258049061e0442025c07527de01ac00a82350f4e0c2c00780bb002e0afc160804f052e01d4024830d013e01c4025943d06fe02040fc80d31f91012e027806b0092005400780bb061a0c2c14b804b013e01ac00a800f052e042403a80490532021c36080d31035021e0358049013e0054007829705321b041bf81f881030204360804b81fe124c025408183520204043808913b2080c4eb4089854609f408a4087a1ca122410190f2810303747e34079802a0e8c2ef4071821200c2035c06b07ce027c310406b801a004c8fa801680bb2c2c1a48bc280970e44109400d802a01ac006805d009616dc1fd830f061a00541d18207002e0b041d483a702b2001c1f4818525465a944b785670e5e249a02ec015001a081c18683a30062093c123404b802a003418383cd00960e8c018805d0825012e0258015001e003434b80170582081c2db80c100d604c41bf817e80d70dfc6c4404b861a00360358017057e0b0400a804f0142003412985670ad20e9c18583a907020dd4025893f1a1608340678329020d012e08989c709d2083419480ce801b01ac00a83a902120e8c01880170582003405084d70096013c05a81090062012c00684d707021db2035c049002a16dc03582070752044402d8a5b0d820cd41bf838100f224ec977807080f3081c0fc80d304f23daa038c20700b60cd49488a5c80d716dc103805b066a073a02dc351002901260508d88807717740694029811e0dfc07b80790061009e5c78bc5224e00e200ccc2704823082003c019000e009c0408049005214441c2806b000e001404e802701024aac01d80490052029c1bb87750121012604e8007004e020410f8207000a029c142820b0a2e036c30b8293113601ac03680c30192032c436808b011210dc325840323ea02cc07383d900623c647dd81c32359009e04e8007000a029c03a93ef0052185c01380870f02016c0358d890422148c9bb81b7012201244a4868f11ce3f2440a82f706120ab202dc37f000e009c043800500ea00a430b809d019a00ec9b0884111964f02003c09d0142023404b8007160a01c403a8b4e800f001c046809d0142016c585807107022db2038c7830a4606cc46388e92699016e038808d014202740748075001e2c3cb14805b04221e0c1ba8b4280e30234038809787320052046c6110c2a01d45934071813a02840748d8900e2081c2ee8fc507f20ff41d94071814202745828075169e06cc474894880b701d45b94027801e0052003c09d000e029c10f805b164e13543ab8314800f005c2a48013004e185400383d723ea100c04e80710a224be2038c89b10da144421b4007804e) (ReplayFast.packedGroup 5 0x45042318311225500ae00a810906160fa2014c01502120c9c0398033067a0d245ee80d7183d006e00a8c21000a00a459084cd183e17741fd802b067e1a3c5ee801b061e0fa2014c015000a30843c1832700e60fec0198ed1067a0d240148bdd183e03c41ba837f0d160d94800813f0df63bba017c109005d00d61809038805f0fc4016400b8016172a00bc951002d00b600596c08057002c82d40298582005a00fc00b20fd006e005908c8027002c1418d0f089a47ec27d8dfb003e061c05c4011a102002e103800b00f2027c00b82b10092002c01a800b0492039400980110065004e005827904ee3bf44698f428023002c12480e504f644fc46990d480170054009835700da002c13c804480170ff4005801b001a081c1f8801107f600a2005c0170562006c14b801306ae081c1f8801100da011413c83fd22de002c7cf401b80260d5c10383f10022092400d83fd06e206042a2823080370fc412483fd0ef5004e1f8803f07f6081c008806d06420114009801b04f209241838a5f005306e49c9401380da0c840228279040e0044124801b060e1dec8b78f9f052e438401588d28023004c0088902802700541fd803d05f603e43fa879902aa005c12787bd0025009e039932d27b1009602484c709920fec00083f90aaa0fb40138007089a01d41038025086a00a40168005065e2fdc61384b1181d00b6002851d0c223f044f9916b204e03ec18080fc80530e8c08c4027861e131c1f6855507f201242648001002a001c0028075040e0dfc012813f086a147c090803b204d00665938019065d009622680bc803b1764307865880370ff402c400b91a64382001c1930f06146c0374001802a0dd41c0800106fe000c26680ad0016007401c80670036028c102401d87f6000400184cd001602b400e802503ea0a3c0c992cb02360fa406a4025814607c40f396ca803b15241bf81911796007410f804b09b62ee2005c37f00160094a04851303b606fc37f868f11d90096309821527061dfc544868f0569002e00594191136232c105806901d6026a005c099006e043c03d400380020dfc1d080170096002ca7285130f0a226c3f488cb004a001c001807b00ae01c4a8340258c2613fc7be828b27062e5a005c0250f1e002c0c88b110caa2ee2012c03900ce006c28a80a30ee90076013819080171e3c28a92bb104a001c44d828f0242213a001d50902424b540014001805e0104005801d004a010c03e84cd01460004003852102420382012c02f0082002c00e83fb0002184c04f83f90049007610883ad099a09b2000c00b005e0104000838116da133466e4001801600bc02080170002))) (q (ReplayFast.packedGroup 4 0x6c0188109003a000c1168127002e008409c80090032001c17a4019800a177400f4009802a005c0188109025a236c03081a70011001e00a803101de01b40aa80bf000a1e3c01183928007009c00c8029000e00540028375048226e44de8beb000602fa013c01500620d8437a87a106fe24dc0c58ceb005d007600a801b0062042400e80170042307c00580ef067e2f7418781548043005411696bf0f42077c05888b1006a00b200ec01500622c84077833d06922f74b5c8c1e803700541c0801b000a081c010804f004e007419782f50bba00a40ab802b09860b7c112833f076e011489f8281222a0154307805e8053001417a8207013a0aa43088170803b04240029641113a2344014802b09860074613805117c50076002801d06320dac601401d800a590444f88c3003a087c3e98065113a20bc442878f0bba174c4dc8be1182a144c0a088f90d521aac0e684672a0e0f4c30681028053001c00a8073006602dc08b84ce804f006c013832f099a00541bf813f2832226c3f4851b0536027409092d506ea0aba013c01b099a00541bf813f0536001c00a80052c82227c3e9889d0fbe0dfc09f8121004d00861fd80210029006e00a8381000a30843c1801b009e00a459084cd183e17742618c110d1e1a9436188d7110e00ac5ee833f11f2) (q (ReplayFast.packedGroup 2 0xfc47888013003d001600a8003001e0dfc03a8005027e009401886fd01de0ff42268007065e309c6028085181d001e00a8143040e0dfc09f800506ea003c003800b061e059c00886110b71001e00282f517d601dc60140038006000401883fd000200c4084800d0dc1000e001822b07f2000e00a8381002a) (ReplayFast.packedGroup 0 0x1507460054001800f06fe00141038001028600c437e806d07fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35417 : (runProg 6 (evenMask 217) (s35417,get4 s35417 0) p35417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7129,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4450,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1868 100),(R (R Z5387 u86 86) u102 102),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2739 113),Z6459,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3716,(R Z7285 u44 44),(R Z188 u84 84)⟩,⟨(R (R u20 Z996 20) u24 24),Z4710,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u42 Z2141 42),(R Z5721 u102 102),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2952 113),(R Z6683 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3976,Z7487,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4906,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2351,Z5996,Z2351,Z2351⟩,⟨(R u63 Z3136 63),Z6812,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z609,Z4174,(R Z7803 u44 44),Z609⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5082 u86 86),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2538 113),Z6172,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z6942,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R Z7164 u44 44),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),Z4504,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R Z5414 u86 86),Z1923,Z1923⟩,⟨(R Z2800 u102 102),Z6548,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z249,Z3762,(R Z7338 u44 44),Z249⟩,⟨Z1083,Z4750,Z1083,Z1083⟩,⟨(R Z2214 u44 44),(R Z5791 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3019 63),Z6708,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4032,Z7663,(R u42 Z472 42)⟩,⟨Z1376,(R Z4948 u86 86),Z1376,Z1376⟩,⟨(R u42 Z2367 42),Z6031,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3198,Z6845,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),(R Z4282 u86 86),Z7837,(R u79 Z656 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5145,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2570 113),(R Z6216 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3297 127),Z6999,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7187,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4552,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2002 u40 40),Z5595,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6584 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3828,(R Z7390 u44 44),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),(R Z4797 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u100 Z2276 100),Z5832,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3086,Z6731,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4076,Z7686,(R u15 Z531 15)⟩,⟨Z1404,Z4999,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6088,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3219 94),Z6880,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4310 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u42 Z1730 42),Z5187,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2624 113),Z6258,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,Z7032,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z7249,(R u65 Z126 65)⟩,⟨(R Z964 u84 84),Z4628,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5650,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2888 104),Z6624,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3874,Z7450,(R Z375 u40 40)⟩,⟨Z1251,(R Z4872 u102 102),Z1251,Z1251⟩,⟨Z2327,Z5955,Z2327,Z2327⟩,⟨Z3111,Z6762,Z3111,Z3111⟩⟩,⟨⟨(R Z589 u44 44),(R Z4128 u86 86),(R Z7759 u44 44),(R Z589 u44 44)⟩,⟨Z1447,Z5034,Z1447,Z1447⟩,⟨Z2503,Z6132,Z2503,Z2503⟩,⟨(R u63 Z3247 63),Z6909,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4356,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1846 100),(R Z5350 u86 86),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2678,Z6314,Z2678,Z2678⟩,⟨Z3436,Z7062,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,Z7134,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z4458,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1875,(R Z5393 u86 86),Z1875,Z1875⟩,⟨Z2750,(R Z6475 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),Z3724,Z7289,(R u1 Z213 1)⟩,⟨Z1032,Z4720,Z1032,Z1032⟩,⟨(R u42 Z2145 42),Z5730,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u113 Z2958 113),(R Z6688 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3990,(R Z7623 u44 44),(R u1 Z426 1)⟩,⟨(R u90 Z1330 90),Z4915,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u42 Z2355 42),Z6007,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3152 127),Z6821,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z614,Z4188,(R Z7808 u44 44),Z614⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5086 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6194,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),Z6972,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,Z7169,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R Z4520 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,Z5439,Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),Z6556,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z267,Z3767,Z7342,Z267⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4759 u102 102),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2219,(R Z5803 u102 102),Z2219,Z2219⟩,⟨(R u63 Z3036 63),Z6714,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4044,Z7674,(R u90 Z491 90)⟩,⟨Z1387,(R Z4957 u102 102),Z1387,Z1387⟩,⟨Z2384,Z6038,Z2384,Z2384⟩,⟨(R Z3202 u30 30),Z6860,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4294 u86 86),Z7842,(R u79 Z660 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5160 u102 102),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2574 113),Z6222,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3316,Z7012,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7196,(R u65 Z68 65)⟩,⟨Z864,(R Z4600 u102 102),Z864,Z864⟩,⟨(R u104 Z2009 104),Z5606,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2850 127),Z6594,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3832,Z7395,(R u15 Z308 15)⟩,⟨(R u88 Z1216 88),Z4837,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u100 Z2286 100),Z5836,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3095 u44 44),(R Z6743 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4088 u102 102),(R Z7736 u44 44),(R u79 Z545 79)⟩,⟨(R u20 Z1414 20),Z5008,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2454,Z6096,Z2454,Z2454⟩,⟨(R u94 Z3223 94),Z6884,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z709 94),Z4322,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1765,Z5191,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6272,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,Z7036,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,Z7254,(R u65 Z130 65)⟩,⟨Z969,Z4640,Z969,Z969⟩,⟨(R u42 Z2087 42),(R Z5676 u102 102),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u88 Z2898 88),(R Z6656 u44 44),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3878,Z7465,(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),Z4879,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2338,Z5963,Z2338,Z2338⟩,⟨Z3115,Z6769,Z3115,Z3115⟩⟩,⟨⟨Z594,Z4140,Z7763,Z594⟩,⟨(R u94 Z1479 94),Z5051,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2526 113),Z6140,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6914,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4364,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1853 100),(R Z5360 u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2690 100),Z6344,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3452,Z7070,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,Z7148,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4468,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R Z5404 u86 86),Z1894,Z1894⟩,⟨Z2767,Z6483,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z227 65),Z3738,Z7295,(R u65 Z227 65)⟩,⟨Z1064,Z4733,Z1064,Z1064⟩,⟨(R u42 Z2155 42),Z5743,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z2992,Z6696,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4002,(R Z7647 u44 44),(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),Z4920,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u42 Z2359 42),Z6014,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3163 127),Z6826,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R Z4266 u86 86),Z7812,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5118 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z6199,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),Z6978,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,Z7173,(R u1 Z40 1)⟩,⟨(R u79 Z792 79),Z4532,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1942,(R Z5479 u102 102),Z1942,Z1942⟩,⟨(R u63 Z2811 63),Z6563,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z272,Z3774,Z7359,Z272⟩,⟨Z1129,Z4767,Z1129,Z1129⟩,⟨Z2236,(R Z5811 u102 102),Z2236,Z2236⟩,⟨(R u127 Z3050 127),Z6721,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4057 u86 86),(R Z7678 u44 44),(R u90 Z502 90)⟩,⟨Z1392,Z4980,Z1392,Z1392⟩,⟨(R Z2397 u106 106),Z6064,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3211,Z6872,Z3211,Z3211⟩⟩,⟨⟨Z693,(R Z4301 u86 86),(R Z7846 u44 44),Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5164 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2593,Z6228,Z2593,Z2593⟩,⟨Z3322,(R Z7022 u44 44),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z87,Z3635,Z7201,Z87⟩,⟨(R u90 Z910 90),(R Z4608 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5623 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2860,Z6600,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z3860,(R Z7429 u44 44),(R u79 Z334 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4847,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2295,Z5863,Z2295,Z2295⟩,⟨Z3100,Z6748,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z556 79),Z4104,Z7744,(R u79 Z556 79)⟩,⟨Z1426,(R Z5021 u102 102),Z1426,Z1426⟩,⟨(R Z2478 u40 40),Z6106,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),Z6893,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4334 u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1787 u36 36),(R Z5323 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,Z6280,Z2652,Z2652⟩,⟨Z3394,Z7047,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3677,Z7269,(R u20 Z153 20)⟩,⟨(R u20 Z978 20),Z4680,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2095,Z5702,Z2095,Z2095⟩,⟨Z2912,Z6667,Z2912,Z2912⟩⟩,⟨⟨Z390,Z3882,Z7477,Z390⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4894,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2342,Z5972,Z2342,Z2342⟩,⟨Z3119,Z6777,Z3119,Z3119⟩⟩,⟨⟨Z601,Z4148,Z7767,Z601⟩,⟨(R u94 Z1483 94),Z5055,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2530 113),Z6155,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),Z6920,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4424,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5369 u86 86),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2707 49),Z6412,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3458,Z7080,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,Z7159,(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4484,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),(R Z5409 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2774,Z6536,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z238 65),Z3758,Z7305,(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R Z4742 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨(R u90 Z3006 90),Z6702,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4014 u102 102),Z7651,(R u65 Z452 65)⟩,⟨Z1364,(R Z4941 u86 86),Z1364,Z1364⟩,⟨Z2363,Z6019,Z2363,Z2363⟩,⟨Z3175,Z6840,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4277 u86 86) u102 102),Z7817,(R u79 Z645 79)⟩,⟨Z1606,Z5135,Z1606,Z1606⟩,⟨(R u49 Z2550 49),Z6210,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3293 127),Z6993,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R Z7183 u44 44),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4542,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1950 u40 40),Z5506,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2824 63),Z6571,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3817,Z7385,(R Z295 u102 102)⟩,⟨(R u88 Z1156 88),(R (R Z4790 u86 86) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2241,(R Z5815 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6727,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4062,Z7682,(R u15 Z517 15)⟩,⟨Z1400,Z4989,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6079,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,(R Z6876 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R Z697 u30 30),(R Z4305 u86 86),Z7850,(R Z697 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5171,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6246,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,(R Z7028 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z7234,(R u65 Z115 65)⟩,⟨(R u20 Z925 20),(R Z4614 u102 102),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5643,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6615,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,Z7433,(R u79 Z346 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4855,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2317,Z5869,Z2317,Z2317⟩,⟨Z3107,Z6756,Z3107,Z3107⟩⟩,⟨⟨Z579,Z4120,(R Z7754 u44 44),Z579⟩,⟨(R u90 Z1433 90),(R Z5027 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u104 Z2494 104),Z6120,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3239 63),Z6901,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4346,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u100 Z1797 100),(R (R Z5343 u86 86) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u20 Z2660 20),Z6290,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3417,Z7051,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3686,Z7281,(R u100 Z174 100)⟩,⟨(R u20 Z985 20),Z4696,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2131 u106 106),Z5706,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6675 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3894,(R Z7481 u44 44),(R u104 Z394 104)⟩,⟨(R u90 Z1322 90),Z4901,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2347,Z5991,Z2347,Z2347⟩,⟨Z3123,Z6785,Z3123,Z3123⟩⟩,⟨⟨Z605,(R Z4156 u102 102),Z7784,Z605⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5076 u86 86),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2534 113),Z6163,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z6934,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4436 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5382 u86 86) u102 102),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2731 113),Z6444,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3464,Z7114,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7131,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4452,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R (R Z5388 u86 86) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6460,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3718,(R Z7286 u44 44),Z194⟩,⟨Z1023,Z4712,Z1023,Z1023⟩,⟨(R u42 Z2142 42),(R Z5722 u102 102),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2953 113),(R Z6684 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z3980,Z7488,Z406⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4908,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2352,Z5998,Z2352,Z2352⟩,⟨(R u63 Z3137 63),Z6817,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z610,Z4176,Z7804,Z610⟩,⟨(R u94 Z1542 94),(R Z5083 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2539 113),Z6174,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3266 63),Z6943,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R Z7165 u44 44),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4508,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1929,(R Z5415 u86 86),Z1929,Z1929⟩,⟨(R Z2801 u86 86),(R Z6551 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z261,Z3763,Z7339,Z261⟩,⟨Z1086,(R Z4752 u86 86),Z1086,Z1086⟩,⟨Z2215,(R Z5792 u102 102),Z2215,Z2215⟩,⟨(R u63 Z3023 63),Z6711,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4034,Z7664,(R Z480 u26 26)⟩,⟨Z1377,(R Z4949 u86 86),Z1377,Z1377⟩,⟨Z2368,Z6032,Z2368,Z2368⟩,⟨(R Z3199 u30 30),Z6846,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4284 u86 86),Z7838,(R u79 Z657 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5147,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2571 113),Z6218,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3298 127),Z7000,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7190,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4590 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2004 104),(R Z5599 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),Z6587,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3829,(R Z7391 u44 44),Z300⟩,⟨(R u88 Z1165 88),(R Z4798 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u100 Z2277 100),Z5833,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3092 u44 44),Z6736,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4078,Z7687,(R u79 Z539 79)⟩,⟨(R u20 Z1411 20),Z5000,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6090,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,Z6881,Z3220,Z3220⟩⟩,⟨⟨Z706,(R Z4312 u86 86),Z706,Z706⟩,⟨(R Z1735 u36 36),Z5188,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2632 113),Z6260,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,Z7033,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,Z7251,(R u65 Z127 65)⟩,⟨(R Z965 u84 84),Z4632,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,(R Z5654 u102 102),Z2083,Z2083⟩,⟨(R u88 Z2892 88),Z6627,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3875,Z7451,(R (R Z376 u24 24) u40 40)⟩,⟨Z1254,(R Z4873 u102 102),Z1254,Z1254⟩,⟨Z2328,Z5959,Z2328,Z2328⟩,⟨Z3112,Z6763,Z3112,Z3112⟩⟩,⟨⟨(R Z590 u44 44),Z4130,(R Z7760 u44 44),(R Z590 u44 44)⟩,⟨(R Z1470 u30 30),Z5046,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2510 49),Z6135,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z6911,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4358,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5351 u86 86),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u100 Z2681 100),Z6328,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3437,(R Z7063 u44 44),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7135,(R u65 Z20 65)⟩,⟨(R u79 Z753 79),Z4460,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1879,(R Z5394 u86 86),Z1879,Z1879⟩,⟨Z2753,(R Z6476 u44 44),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z3733,Z7290,(R u65 Z221 65)⟩,⟨Z1046,Z4724,Z1046,Z1046⟩,⟨(R u42 Z2146 42),Z5731,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2965,Z6691,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z3992,Z7629,(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4917,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2356,Z6008,Z2356,Z2356⟩,⟨(R u127 Z3153 127),Z6823,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z615,(R Z4254 u86 86),(R Z7809 u44 44),Z615⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5087 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6195,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),Z6974,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,Z7170,(R u1 Z37 1)⟩,⟨(R u79 Z789 79),Z4522,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1933,Z5451,Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u102 102),Z6558,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z268,Z3769,Z7356,Z268⟩,⟨(R Z1099 u24 24),Z4764,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2225,(R Z5807 u102 102),Z2225,Z2225⟩,⟨(R u63 Z3037 63),Z6715,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z496,Z4048,Z7675,Z496⟩,⟨Z1388,Z4962,Z1388,Z1388⟩,⟨Z2390,Z6040,Z2390,Z2390⟩,⟨(R Z3203 u30 30),Z6861,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z669,(R Z4296 u86 86),(R Z7843 u44 44),Z669⟩,⟨Z1659,(R Z5161 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z6223,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z7013,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z7197 u44 44),(R u65 Z69 65)⟩,⟨(R u20 Z876 20),(R Z4602 u102 102),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z2029,Z5607,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6595,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,Z7396,(R u15 Z309 15)⟩,⟨(R u88 Z1217 88),Z4841,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2287,Z5853,Z2287,Z2287⟩,⟨(R Z3096 u44 44),Z6745,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4092,Z7738,(R u79 Z550 79)⟩,⟨(R u90 Z1421 90),Z5009,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6099,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3224,Z6886,Z3224,Z3224⟩⟩,⟨⟨Z710,Z4324,Z710,Z710⟩,⟨Z1782,Z5192,Z1782,Z1782⟩,⟨(R u113 Z2636 113),(R Z6274 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,Z7038,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3671,Z7255,Z139⟩,⟨(R u20 Z972 20),Z4644,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u42 Z2089 42),(R Z5677 u102 102),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6660,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3879,Z7466,(R u88 Z382 88)⟩,⟨(R u90 Z1264 90),Z4882,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2339,Z5966,Z2339,Z2339⟩,⟨Z3116,(R Z6774 u44 44),Z3116,Z3116⟩⟩,⟨⟨Z595,Z4142,Z7764,Z595⟩,⟨(R u94 Z1480 94),Z5052,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2527 113),Z6148,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z6915,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4366,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1854 100),(R Z5361 u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2695 u84 84),Z6347,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3454,Z7074,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,Z7150,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4472,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,(R Z5405 u86 86),Z1896,Z1896⟩,⟨Z2768,Z6487,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3739,Z7299,(R u65 Z232 65)⟩,⟨Z1065,(R Z4735 u86 86),Z1065,Z1065⟩,⟨(R u42 Z2156 42),Z5746,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u90 Z2995 90),Z6697,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4004,Z7648,(R u65 Z447 65)⟩,⟨(R u90 Z1338 90),(R Z4937 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u42 Z2360 42),Z6015,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3164 127),Z6827,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4268 u86 86),Z7813,(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5123,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6200,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),Z6979,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,Z7176,(R u1 Z41 1)⟩,⟨(R u79 Z793 79),Z4536,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1943,Z5486,Z1943,Z1943⟩,⟨(R u63 Z2814 63),Z6564,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z3794,Z7360,Z275⟩,⟨(R Z1151 u24 24),(R Z4786 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2237,(R Z5812 u102 102),Z2237,Z2237⟩,⟨(R u127 Z3051 127),Z6723,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4058 u86 86),(R Z7679 u44 44),(R Z507 u106 106)⟩,⟨Z1393,(R Z4982 u102 102),Z1393,Z1393⟩,⟨(R Z2398 u102 102),Z6067,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u94 Z3212 94),Z6873,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4302 u86 86),(R Z7847 u44 44),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5167,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6231,Z2594,Z2594⟩,⟨Z3323,Z7023,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7228,Z88⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4610 u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 Z2064 104),Z5628,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2870,Z6607,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3861,Z7430,(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4848,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2305,Z5864,Z2305,Z2305⟩,⟨Z3101,Z6749,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),Z4106,Z7745,(R u79 Z557 79)⟩,⟨Z1427,(R Z5024 u102 102),Z1427,Z1427⟩,⟨(R (R Z2479 u40 40) u44 44),Z6108,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),(R Z6896 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4336 u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1788 u36 36),(R Z5324 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u20 Z2654 20),Z6282,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3395,(R Z7048 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3680,Z7270,(R u20 Z158 20)⟩,⟨(R u20 Z979 20),Z4684,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2096,Z5703,Z2096,Z2096⟩,⟨(R u49 Z2920 49),Z6668,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3884,Z7478,(R u88 Z391 88)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4898,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2343,Z5978,Z2343,Z2343⟩,⟨Z3120,Z6778,Z3120,Z3120⟩⟩,⟨⟨Z602,(R Z4153 u102 102),Z7768,Z602⟩,⟨Z1499,Z5056,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6156,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),(R Z6927 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4426,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1858 100),(R Z5370 u86 86),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2717 49),Z6435,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3460,Z7108,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,Z7160,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4492,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),(R Z5411 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2775,Z6539,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z239 65),Z3759,Z7333,(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),Z4747,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2203,Z5750,Z2203,Z2203⟩,⟨(R u90 Z3009 90),Z6703,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z459,(R Z4016 u102 102),(R Z7655 u44 44),Z459⟩,⟨Z1366,(R (R Z4943 u86 86) u102 102),Z1366,Z1366⟩,⟨Z2364,Z6022,Z2364,Z2364⟩,⟨Z3177,Z6842,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4278 u86 86) u102 102),(R Z7833 u44 44),(R u79 Z646 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5139 u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2551 49),Z6211,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3294 127),(R Z6996 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7184,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4544,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5507,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6579,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3823,Z7387,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1158 88),(R Z4793 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u100 Z2273 100),(R Z5816 u102 102),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3063 127),Z6728,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4064,Z7683,(R u15 Z518 15)⟩,⟨Z1401,Z4990,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6083 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3216 94),(R Z6877 u44 44),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z702,(R Z4306 u86 86),Z7851,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5179,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6248,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R Z7029 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,Z7235,(R u65 Z116 65)⟩,⟨(R u20 Z926 20),(R Z4616 u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5647,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6616,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3866,Z7445,Z349⟩,⟨Z1235,Z4857,Z1235,Z1235⟩,⟨Z2318,Z5870,Z2318,Z2318⟩,⟨Z3108,(R Z6759 u44 44),Z3108,Z3108⟩⟩,⟨⟨Z586,(R Z4125 u86 86),Z7755,Z586⟩,⟨(R u90 Z1436 90),(R Z5028 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u104 Z2495 104),Z6121,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3241 63),Z6902,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,Z4348,Z719,Z719⟩,⟨(R u100 Z1799 100),(R Z5346 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u20 Z2662 20),Z6292,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3432,Z7052,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3688,Z7282,(R u100 Z176 100)⟩,⟨(R u20 Z986 20),Z4700,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2133 u106 106),(R Z5717 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6676 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3915,Z7484,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1323 90),Z4902,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2348,Z5992,Z2348,Z2348⟩,⟨Z3124,(R Z6788 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z606,Z4160,(R Z7790 u44 44),Z606⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5077 u86 86),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2535 113),Z6164,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),Z6936,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4438,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5384 u86 86) u102 102),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2732 113),Z6448,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3465,Z7115,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R Z7132 u44 44),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),Z4454,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,(R (R Z5389 u86 86) u102 102),Z1873,Z1873⟩,⟨(R u113 Z2744 113),Z6472,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,Z7287,(R u1 Z200 1)⟩,⟨Z1025,Z4716,Z1025,Z1025⟩,⟨(R u42 Z2143 42),(R Z5723 u102 102),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2955 113),(R Z6685 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3986 u86 86),(R Z7573 u44 44),(R u1 Z414 1)⟩,⟨(R u90 Z1328 90),Z4910,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u42 Z2353 42),Z5999,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3140 63),Z6819,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z612,Z4180,Z7806,Z612⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5084 u86 86),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2540 113),Z6176,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),Z6945,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R Z7166 u44 44),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4512,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1930,(R Z5416 u86 86),Z1930,Z1930⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6552 u44 44),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z262,Z3764,Z7340,Z262⟩,⟨Z1095,Z4756,Z1095,Z1095⟩,⟨Z2217,(R Z5793 u102 102),Z2217,Z2217⟩,⟨(R u63 Z3024 63),Z6712,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,Z4036,Z7665,Z486⟩,⟨Z1381,(R Z4950 u86 86),Z1381,Z1381⟩,⟨Z2377,Z6034,Z2377,Z2377⟩,⟨(R Z3200 u30 30),Z6847,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4290 u86 86),Z7839,(R u79 Z658 79)⟩,⟨(R u94 Z1645 94),(R Z5157 u102 102),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2572 113),Z6219,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),Z7010,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,Z7192,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2006 104),Z5604,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3830,Z7392,(R u15 Z302 15)⟩,⟨Z1174,Z4827,Z1174,Z1174⟩,⟨Z2278,Z5834,Z2278,Z2278⟩,⟨Z3093,Z6738,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z543 79),Z4080,Z7733,(R u79 Z543 79)⟩,⟨(R u20 Z1412 20),(R Z5003 u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6091,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3221 94),Z6882,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 Z707 94),Z4318,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1754 100),Z5189,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2633 113),Z6262,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,Z7034,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R Z7252 u44 44),(R u65 Z128 65)⟩,⟨(R Z966 u84 84),Z4634,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2084 42),Z5659,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6628,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3876,Z7452,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1259 u26 26),(R Z4874 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,Z5960,Z2329,Z2329⟩,⟨Z3113,Z6764,Z3113,Z3113⟩⟩,⟨⟨(R Z591 u44 44),Z4132,(R Z7761 u44 44),(R Z591 u44 44)⟩,⟨(R Z1471 u30 30),Z5047,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),Z6136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),(R Z6912 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4360,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5354 u86 86) u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2684,(R Z6331 u44 44),Z2684,Z2684⟩,⟨Z3439,Z7065,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7136,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z4462,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1892,(R Z5395 u86 86),Z1892,Z1892⟩,⟨Z2755,Z6479,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z225 65),Z3735,Z7291,(R u65 Z225 65)⟩,⟨Z1048,Z4728,Z1048,Z1048⟩,⟨(R u42 Z2153 42),Z5739,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2966,Z6692,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z437 65),Z3998,Z7644,(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4918,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2357,(R Z6011 u44 44),Z2357,Z2357⟩,⟨(R u127 Z3154 127),(R Z6824 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z616,(R Z4256 u86 86),(R Z7810 u44 44),Z616⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5093 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6196,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),Z6976,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7171,(R u1 Z38 1)⟩,⟨(R u79 Z790 79),Z4524,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1934,(R Z5473 u102 102),Z1934,Z1934⟩,⟨Z2806,Z6559,Z2806,Z2806⟩⟩,⟨⟨Z269,Z3771,(R Z7357 u44 44),Z269⟩,⟨(R (R Z1100 u24 24) u30 30),Z4765,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2231,(R Z5808 u102 102),Z2231,Z2231⟩,⟨(R u127 Z3045 127),Z6716,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4049,Z7676,(R u90 Z497 90)⟩,⟨Z1389,Z4963,Z1389,Z1389⟩,⟨(R (R Z2395 u102 102) u106 106),Z6055,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3208,Z6870,Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4298 u86 86),(R Z7844 u44 44),Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5162 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2576 113),Z6226,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3318,Z7014,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7198,(R u65 Z70 65)⟩,⟨(R u20 Z877 20),(R Z4604 u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5619 u102 102),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2855,Z6596,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3858,Z7424,(R u15 Z320 15)⟩,⟨(R u88 Z1218 88),Z4845,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u100 Z2288 100),Z5857,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3097 u44 44),Z6746,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4098,Z7742,(R u79 Z551 79)⟩,⟨(R u90 Z1423 90),Z5010,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6103,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),Z6889,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4326,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1783,(R (R Z5318 u86 86) u102 102),Z1783,Z1783⟩,⟨Z2645,(R Z6276 u44 44),Z2645,Z2645⟩,⟨Z3392,Z7041,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z7256,Z141⟩,⟨(R u20 Z973 20),Z4648,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u42 Z2090 42),(R Z5678 u102 102),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6663,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z386 104),Z3880,Z7467,(R u104 Z386 104)⟩,⟨(R u90 Z1265 90),Z4891,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2340,Z5968,Z2340,Z2340⟩,⟨Z3117,Z6775,Z3117,Z3117⟩⟩,⟨⟨Z599,Z4144,Z7765,Z599⟩,⟨(R u94 Z1481 94),Z5053,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2528 113),(R Z6151 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z6916,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4368,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5364 u86 86) u102 102),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2700,Z6348,Z2700,Z2700⟩,⟨Z3455,(R Z7077 u44 44),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7151,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4478 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5406 u86 86),Z1897,Z1897⟩,⟨Z2769,Z6491,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R Z7302 u44 44),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),Z4738,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u42 Z2158 42) u44 44),Z5747,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨Z3002,Z6699,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4006,Z7649,(R u65 Z449 65)⟩,⟨Z1341,(R Z4939 u86 86),Z1341,Z1341⟩,⟨(R u42 Z2361 42),Z6016,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3165 127),Z6828,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4270 u86 86),Z7814,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5129 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z6202,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),Z6980,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,Z7178,(R u1 Z42 1)⟩,⟨(R u79 Z794 79),Z4538,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1944,Z5503,Z1944,Z1944⟩,⟨(R u63 Z2815 63),Z6567,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z3810,Z7361,Z284⟩,⟨(R Z1153 u24 24),(R Z4787 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,(R Z5813 u102 102),Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6725,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4059 u86 86),(R Z7680 u44 44),Z512⟩,⟨Z1394,Z4987,Z1394,Z1394⟩,⟨(R (R Z2399 u102 102) u106 106),Z6071,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u94 Z3213 94),(R Z6874 u44 44),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4303 u86 86),(R Z7848 u44 44),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5168,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),Z6234,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,Z7232,(R u1 Z92 1)⟩,⟨Z917,(R Z4612 u102 102),Z917,Z917⟩,⟨(R u104 Z2065 104),Z5640,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2880 u40 40),(R Z6611 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3862,Z7431,(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4850 u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2312,Z5865,Z2312,Z2312⟩,⟨Z3105,Z6752,Z3105,Z3105⟩⟩,⟨⟨Z562,Z4108,Z7746,Z562⟩,⟨Z1430,(R Z5025 u102 102),Z1430,Z1430⟩,⟨(R u104 Z2491 104),Z6112,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3237 63),Z6898,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,Z4338,Z715,Z715⟩,⟨(R Z1789 u36 36),(R Z5325 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u20 Z2656 20),Z6286,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3397,Z7049,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3682,(R Z7278 u44 44),(R Z163 u36 36)⟩,⟨(R u20 Z980 20),Z4688,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2109,Z5704,Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6671,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3885,(R Z7479 u44 44),(R u104 Z392 104)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4899,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2344,Z5983,Z2344,Z2344⟩,⟨Z3121,Z6781,Z3121,Z3121⟩⟩,⟨⟨Z603,(R Z4154 u102 102),(R Z7782 u44 44),Z603⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5073 u86 86),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2532 113),Z6159,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),Z6929,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4428,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1859 100),(R Z5371 u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2719 49),Z6436,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3462,Z7112,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3539,Z7162,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4496,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),(R Z5412 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2776,Z6540,Z2776,Z2776⟩⟩,⟨⟨Z244,Z3760,Z7335,Z244⟩,⟨Z1075,Z4748,Z1075,Z1075⟩,⟨Z2204,Z5751,Z2204,Z2204⟩,⟨(R Z3012 u106 106),Z6706,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z460,Z4020,Z7658,Z460⟩,⟨Z1367,(R Z4944 u86 86),Z1367,Z1367⟩,⟨(R u42 Z2365 42),Z6023,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3182,(R Z6843 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4279 u86 86) u102 102),(R Z7835 u44 44),(R u79 Z647 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5140,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2568 113),Z6212,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),Z6997,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7185,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4546,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,(R Z5589 u102 102),Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6580,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3826,(R Z7388 u44 44),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),(R Z4795 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2274,Z5824,Z2274,Z2274⟩,⟨Z3068,Z6729,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),Z4072,Z7684,(R u15 Z519 15)⟩,⟨(R u20 Z1402 20),(R Z4993 u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6084 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3217,Z6878,Z3217,Z3217⟩⟩,⟨⟨(R u94 Z703 94),(R Z4307 u86 86),Z7852,(R u94 Z703 94)⟩,⟨Z1712,Z5183,Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z6254,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3335,(R Z7030 u44 44),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z7236,(R u65 Z117 65)⟩,⟨Z960,(R Z4618 u102 102),Z960,Z960⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5648,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6619,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3868,(R Z7448 u44 44),Z353⟩,⟨Z1247,Z4858,Z1247,Z1247⟩,⟨Z2319,Z5871,Z2319,Z2319⟩,⟨Z3109,Z6760,Z3109,Z3109⟩⟩,⟨⟨(R Z587 u44 44),(R Z4126 u86 86),Z7756,(R Z587 u44 44)⟩,⟨Z1439,Z5032,Z1439,Z1439⟩,⟨(R u104 Z2497 104),Z6124,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3242 63),Z6905,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4352,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R Z5348 u86 86),Z1817,Z1817⟩,⟨(R u20 Z2665 20),Z6304,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3433,Z7056,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3699,(R Z7283 u44 44),(R u100 Z182 100)⟩,⟨(R u20 Z990 20),Z4704,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2134 u106 106),(R Z5719 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2943 113),(R Z6679 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3922,Z7485,(R u88 Z396 88)⟩,⟨(R u90 Z1324 90),Z4903,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u42 Z2349 42),Z5994,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3127 63),Z6790,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z607,Z4168,Z7791,Z607⟩,⟨(R u94 Z1536 94),(R (R Z5079 u86 86) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),Z6168,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),Z6938,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4440,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5385 u86 86) u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2733 113),Z6455,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3467,Z7116,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3508,Z7133,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4456,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1874,(R Z5392 u86 86),Z1874,Z1874⟩,⟨(R u113 Z2745 113),(R Z6474 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3722,Z7288,(R u1 Z201 1)⟩,⟨Z1031,Z4718,Z1031,Z1031⟩,⟨(R u42 Z2144 42),(R Z5724 u102 102),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2956 113),(R Z6687 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3988 u86 86),Z7591,(R u1 Z415 1)⟩,⟨(R u90 Z1329 90),(R Z4912 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u42 Z2354 42),Z6006,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3151 127),Z6820,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z613,Z4184,Z7807,Z613⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5085 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2541,Z6182,Z2541,Z2541⟩,⟨(R u63 Z3268 63),Z6959,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3557,Z7168,Z35⟩,⟨(R u79 Z787 79),(R Z4518 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1931,(R Z5417 u86 86),Z1931,Z1931⟩,⟨(R (R Z2803 u86 86) u102 102),Z6555,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z263,Z3765,Z7341,Z263⟩,⟨(R (R Z1097 u24 24) u30 30),Z4757,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2218,(R Z5794 u102 102),Z2218,Z2218⟩,⟨(R u63 Z3025 63),Z6713,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4040,(R Z7673 u44 44),(R u90 Z488 90)⟩,⟨Z1382,(R Z4951 u86 86),Z1382,Z1382⟩,⟨Z2378,Z6035,Z2378,Z2378⟩,⟨(R Z3201 u30 30),(R Z6858 u44 44),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4292 u86 86),Z7841,(R u79 Z659 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5159 u102 102),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2573 113),Z6220,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3300 127),(R Z7011 u44 44),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,Z7194,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4598 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2007 104),Z5605,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),Z6591,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3831,Z7394,(R u15 Z305 15)⟩,⟨Z1181,Z4836,Z1181,Z1181⟩,⟨(R u100 Z2285 100),Z5835,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3094 u44 44),Z6742,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4086 u102 102),Z7735,(R u79 Z544 79)⟩,⟨Z1413,Z5004,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6095,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3222 94),Z6883,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z708,Z4320,Z708,Z708⟩,⟨(R (R Z1763 u102 102) u106 106),Z5190,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z6270,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,Z7035,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,Z7253,(R u65 Z129 65)⟩,⟨(R Z967 u84 84),Z4636,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2086 42),Z5661,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u104 Z2897 104),(R Z6655 u44 44),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3877,(R Z7463 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1260 u26 26),(R Z4875 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2330,Z5962,Z2330,Z2330⟩,⟨Z3114,Z6767,Z3114,Z3114⟩⟩,⟨⟨Z593,Z4138,(R Z7762 u44 44),Z593⟩,⟨(R u94 Z1478 94),Z5048,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2525 113),Z6139,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6913,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4362,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5359 u86 86),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2687 100),Z6336,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3451,Z7067,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z7146,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4466,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1893,(R Z5396 u86 86),Z1893,Z1893⟩,⟨Z2764,Z6480,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z3737,Z7292,(R u65 Z226 65)⟩,⟨Z1063,Z4732,Z1063,Z1063⟩,⟨(R u42 Z2154 42),Z5742,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u42 Z2977 42),Z6695,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4000,Z7646,(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4919,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2358,(R Z6012 u44 44),Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z6825,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z617,(R Z4262 u86 86),(R Z7811 u44 44),Z617⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5101,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z6198,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),(R Z6977 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7172,(R u1 Z39 1)⟩,⟨(R u79 Z791 79),Z4530,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1941,(R Z5478 u102 102),Z1941,Z1941⟩,⟨(R u63 Z2808 63),Z6560,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z270,Z3773,Z7358,Z270⟩,⟨(R (R Z1102 u24 24) u30 30),Z4766,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2235,(R Z5810 u102 102),Z2235,Z2235⟩,⟨(R u127 Z3049 127),Z6719,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4052,Z7677,(R u90 Z499 90)⟩,⟨Z1390,Z4964,Z1390,Z1390⟩,⟨(R (R Z2396 u102 102) u106 106),Z6063,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u94 Z3210 94),Z6871,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z689,(R Z4300 u86 86),(R Z7845 u44 44),Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2577 113),Z6227,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3320,Z7015,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,Z7199,(R u65 Z71 65)⟩,⟨(R Z889 u26 26),(R Z4606 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5621 u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2859,Z6599,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3859,Z7426,(R u79 Z328 79)⟩,⟨(R u88 Z1228 88),Z4846,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2291 u106 106),Z5859,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3099,Z6747,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),Z4100,(R Z7743 u44 44),(R u79 Z555 79)⟩,⟨(R u90 Z1424 90),Z5011,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2477 u44 44),Z6104,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),Z6891,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z712,Z4328,Z712,Z712⟩,⟨(R Z1786 u36 36),(R Z5319 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,Z6278,Z2647,Z2647⟩,⟨Z3393,Z7043,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3675,(R Z7267 u44 44),(R u20 Z147 20)⟩,⟨(R u20 Z974 20),Z4676,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u42 Z2093 42),Z5684,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6664,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3881,Z7475,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1287,Z4893,Z1287,Z1287⟩,⟨Z2341,Z5970,Z2341,Z2341⟩,⟨Z3118,Z6776,Z3118,Z3118⟩⟩,⟨⟨Z600,Z4146,Z7766,Z600⟩,⟨(R u94 Z1482 94),Z5054,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2529 113),(R Z6152 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),Z6917,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4422,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5365 u86 86),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2706 49),Z6411,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3456,Z7079,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,(R Z7158 u44 44),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4480 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R Z5408 u86 86),Z1911,Z1911⟩,⟨Z2773,Z6535,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7304,(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),Z4740,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u42 Z2159 42) u44 44),Z5748,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u90 Z3004 90),Z6700,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4008,Z7650,(R u65 Z450 65)⟩,⟨Z1343,(R Z4940 u86 86),Z1343,Z1343⟩,⟨Z2362,Z6018,Z2362,Z2362⟩,⟨(R u127 Z3166 127),Z6839,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4272 u86 86),Z7815,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5130,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6203,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),Z6981,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7180,(R u1 Z43 1)⟩,⟨Z810,Z4540,Z810,Z810⟩,⟨(R Z1948 u40 40),Z5504,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2821 63),Z6568,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3813,Z7375,(R Z294 u86 86)⟩,⟨(R Z1154 u24 24),(R Z4788 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2240,(R Z5814 u102 102),Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R Z6726 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4060 u86 86),(R Z7681 u44 44),(R u15 Z513 15)⟩,⟨(R u20 Z1399 20),Z4988,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6072,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3214,(R Z6875 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R Z696 u30 30),(R Z4304 u86 86),Z7849,(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5169,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6236,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z7027 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z7233 u44 44),(R u1 Z104 1)⟩,⟨(R u20 Z922 20),(R Z4613 u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2066 104),Z5642,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2881 u24 24),(R Z6612 u44 44),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,Z7432,(R u79 Z343 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4854,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2313,Z5868,Z2313,Z2313⟩,⟨Z3106,Z6754,Z3106,Z3106⟩⟩,⟨⟨Z565,Z4112,Z7747,Z565⟩,⟨(R u90 Z1432 90),(R Z5026 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2493,Z6119,Z2493,Z2493⟩,⟨(R u63 Z3238 63),Z6899,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4340,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1796 100),(R Z5341 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2658,Z6288,Z2658,Z2658⟩,⟨Z3399,Z7050,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z172,Z3684,Z7279,Z172⟩,⟨(R u20 Z984 20),Z4692,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2130 u106 106),Z5705,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2930 49),Z6672,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3886,(R Z7480 u44 44),(R u88 Z393 88)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4900,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2345,Z5990,Z2345,Z2345⟩,⟨Z3122,Z6783,Z3122,Z3122⟩⟩,⟨⟨Z604,(R Z4155 u102 102),Z7783,Z604⟩,⟨(R u94 Z1530 94),(R Z5075 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2533 113),Z6160,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),Z6930,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4434 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1860 100),(R Z5372 u86 86),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2727 113),Z6438,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3463,(R Z7113 u44 44),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,(R Z7163 u44 44),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4500,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R Z5413 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2778,Z6547,Z2778,Z2778⟩⟩,⟨⟨Z247,Z3761,Z7337,Z247⟩,⟨Z1082,Z4749,Z1082,Z1082⟩,⟨(R Z2212 u44 44),Z5752,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,Z6707,Z3018,Z3018⟩⟩,⟨⟨Z470,Z4028,(R Z7662 u44 44),Z470⟩,⟨Z1375,(R Z4946 u86 86),Z1375,Z1375⟩,⟨(R u42 Z2366 42),Z6027,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3194,Z6844,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4280 u86 86) u102 102),(R Z7836 u44 44),(R u79 Z648 79)⟩,⟨(R Z1629 u30 30),Z5144,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2569 113),(R Z6215 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),Z6998,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7186,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4548,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),Z5594,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6583 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3827,(R Z7389 u44 44),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1161 88),(R Z4796 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2275,Z5828,Z2275,Z2275⟩,⟨Z3071,Z6730,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z525 15),Z4074,Z7685,(R u15 Z525 15)⟩,⟨(R u20 Z1403 20),Z4998,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6087,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3218 94),Z6879,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z704,(R Z4308 u86 86),Z704,Z704⟩,⟨(R u42 Z1729 42),Z5186,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2622 113),Z6256,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3341,Z7031,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7237,(R u65 Z118 65)⟩,⟨Z961,(R Z4620 u102 102),Z961,Z961⟩,⟨(R u104 Z2076 104),Z5649,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6623,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3873,Z7449,(R Z374 u24 24)⟩,⟨Z1248,(R Z4870 u102 102),Z1248,Z1248⟩,⟨Z2326,Z5872,Z2326,Z2326⟩,⟨Z3110,Z6761,Z3110,Z3110⟩⟩,⟨⟨(R Z588 u44 44),(R Z4127 u86 86),Z7758,(R Z588 u44 44)⟩,⟨(R Z1445 u84 84),Z5033,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u104 Z2498 104),Z6131,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3244 63),Z6907,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4354,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5349 u86 86),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2668 u36 36),Z6312,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3434,Z7058,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3710,(R Z7284 u44 44),(R u100 Z185 100)⟩,⟨(R (R u20 Z995 20) u24 24),Z4708,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2135,(R Z5720 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R Z6680 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3950,Z7486,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z4905 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2350,Z5995,Z2350,Z2350⟩,⟨(R u63 Z3128 63),Z6791,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z608,Z4172,Z7793,Z608⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5080 u86 86),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2537 113),Z6170,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R Z6941 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),Z4448,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1864 100),(R (R Z5386 u86 86) u102 102),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2738 113),Z6456,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3488,Z7117,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35417 ok35417)
