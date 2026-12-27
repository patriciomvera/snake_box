import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s32711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 891813887195267128) (lf 57349)) (node (lf 8486322024707295297670) (lf 7600896311467144855576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628109) (lf 14965571596) (lf 7315628109) (lf 7315628109)) (node (lf 112434676557187077582389300) (lf 1098976173398310920) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887797112474236461060) (lf 89619861667856) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638464533) (lf 12080021544) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 122609103093796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 134148203560972) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 981894680869027912) (lf 3691192343) (lf 3691192343)) (node (lf 136901614280857) (lf 7379562420672666271798) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892581) (lf 1004411580903374904) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 8117396136133673811988) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 98965710602256) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 119860592590926) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 1099005865245966440) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 1099005860212703268) (lf 3506479) (lf 3506479)))) (node (node (node (lf 729663413244969092) (lf 3309929) (lf 990893080339775544) (lf 729663413244969092)) (node (lf 58827831894059) (lf 9150485864056349065240) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 120952655151116) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549813) (lf 111056580591624) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973581) (lf 10939990040) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 918844280247222312) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 134155384815652) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 1098987168514752524) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1253401) (lf 14631067738) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 7896125300132025040954) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 1004423676470984774) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 1044916484659019796) (lf 3260681) (lf 3260681))) (node (node (lf 1237135) (lf 9150485859658302554128) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 122610311200831) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 7247855624) (lf 7584210991) (lf 7584210991)) (node (lf 3440955) (lf 828753598149492774) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 3228021) (lf 1098989367538319434) (lf 11208351879)) (node (lf 1581201) (lf 9298275989428408090648) (lf 1581201) (lf 1581201)) (node (lf 1728595) (lf 122605478952980) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 747678904554258444) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 109962102112296) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 14630469672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1044957720237375526) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 801722100888141844) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101165808427158) (lf 83572547584016) (lf 101165808427158) (lf 101165808427158)) (node (lf 532543) (lf 117660629778496) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 990907373118521426) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 127550328487972) (lf 3375385) (lf 3375385))) (node (node (lf 12953329817) (lf 702645107438092312) (lf 12953329817) (lf 12953329817)) (node (lf 7047159881) (lf 105015306240008) (lf 7047159881) (lf 7047159881)) (node (lf 7584211053) (lf 97859890610184) (lf 7584211053) (lf 7584211053)) (node (lf 3342663) (lf 101160975794218) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 7896134290838605381660) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810643) (lf 105013293449236) (lf 1810643) (lf 1810643)) (node (lf 136905775456441) (lf 120952453365772) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182836931263069331460) (lf 1116992774085738550) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35737953542169) (lf 7084369478396991160372) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 1004403883919212594) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 801722100888190996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 810727101253877776) (lf 1286173) (lf 1286173)) (node (lf 2105537) (lf 138551887888456) (lf 2105537) (lf 2105537)) (node (lf 108807751488355205353373736) (lf 12818677848) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260709) (lf 990900775847247908) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 10200875032) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221707) (lf 122610311200776) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846332147) (lf 97859890659336) (lf 16846332147) (lf 16846332147)) (node (lf 3195219) (lf 8117396152626348228658) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 909828285704781880) (lf 155659)) (node (lf 31338833174537) (lf 7379562404179991855128) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832738507) (lf 122607492284428) (lf 14832738507) (lf 14832738507)) (node (lf 13724936103172250566708) (lf 101160975794184) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3154239495) (lf 864780748316999696) (lf 3154239495) (lf 3154239495)) (node (lf 11363446580124630417428) (lf 12214255656) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 999917328870719638) (lf 12818513956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 97863783038988) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 1135017068199903304) (lf 5838921751) (lf 5838921751)) (node (lf 9150449853405433594008) (lf 109963377180726) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1925351) (lf 101161445818424) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 8117459186528457113620) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 7527109330774125920272) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 119861129461846) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250187) (lf 134148204101727) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 909818389160345638) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 1098979471933669432) (lf 2483101701)) (node (lf 25841409253391) (lf 112160387203096) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231057) (lf 127558314950668) (lf 5302231057) (lf 5302231057)) (node (lf 8121147495) (lf 1098993765584617480) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035172900632860393480) (lf 810737553593761820) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 13422362664) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 801731999512805414) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050869) (lf 120952453791756) (lf 17249050869) (lf 17249050869))) (node (node (lf 48929945329673) (lf 1117024659922944112) (lf 48929945329673) (lf 48929945329673)) (node (lf 1532061) (lf 131953878499386) (lf 1532061) (lf 1532061)) (node (lf 2007269) (lf 1098987168514957382) (lf 2007269) (lf 2007269)) (node (lf 3195149) (lf 801731996492808228) (lf 3195149) (lf 3195149))) (node (node (lf 1826959) (lf 8043699229632225706000) (lf 1826959) (lf 1826959)) (node (lf 1035945575865450695) (lf 14965374984) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16175194347) (lf 81366679191560) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 91266713583654) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 1098999263142838360) (lf 13356032135)) (node (lf 1466419) (lf 10469310492) (lf 1466419) (lf 1466419)) (node (lf 12470512453668972421186) (lf 1004411578487455764) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 891794094777597964) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 11678277678) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 6715425586424339398702) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 1098969576328912934) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105567) (lf 990873288056274964) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 6420169578360718196752) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 138551351017536) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 1044957723190165586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 891810587452260388) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 7379400274593406222360) (lf 319523) (lf 319523)) (node (lf 12101532535098123534344) (lf 108858027065352) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175194345) (lf 5905874952) (lf 16175194345) (lf 16175194345)) (node (lf 3260747) (lf 1098987168514752554) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (node (lf 6863008549520194945170) (lf 117658213859356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728661) (lf 1099000914557960212) (lf 1728661) (lf 1728661)) (node (lf 141303956185273) (lf 801731996492808204) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12147925139) (lf 12483584058) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119897) (lf 7527136372163099492404) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827031) (lf 1004418177570586674) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 1044916484390076436) (lf 8658067521) (lf 8658067521))) (node (node (lf 10477894764999764770828) (lf 918813493921382416) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 680003) (lf 9150512914241415659596) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 134148203995224) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 990902974870536228) (lf 3309863) (lf 3309863))) (node (node (lf 56628540153895) (lf 6715425574329711493144) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768011) (lf 12818677768) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880243) (lf 5905924104) (lf 16577880243) (lf 16577880243)) (node (lf 3342675) (lf 8117459203021131530290) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 8117513249515194957880) (lf 1204357)) (node (lf 57728185999397) (lf 8855301930079440338968) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449731147) (lf 122609103093772) (lf 7449731147) (lf 7449731147)) (node (lf 16980549875) (lf 1098979471933243400) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 1134996725959720976) (lf 13892722831) (lf 13892722831)) (node (lf 12416622771) (lf 963872580610506792) (lf 12416622771) (lf 12416622771)) (node (lf 66526426882121) (lf 122610311200804) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 945857082320945164) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 13690830915) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 113261912113206) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 1044940129259290680) (lf 1925283) (lf 1925283)) (node (lf 3416479) (lf 8560199058696801173524) (lf 3416479) (lf 3416479))) (node (node (lf 1319063) (lf 7896071233846752313360) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 138552827412566) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314408036) (lf 91262015340552) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 6789203551122010554406) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1220741) (lf 3285391) (lf 1098987168514900038) (lf 1220741)) (node (lf 11142328850567594819598) (lf 9298086838244058185752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583932489) (lf 134153237331980) (lf 7583932489) (lf 7583932489)) (node (lf 7986798679) (lf 134148203937800) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 900809546141335580) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 963882476215304232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 1004411579695415334) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 1044956066809085964) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210772) (lf 684626310882066448) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980123829) (lf 9150485886046581620800) (lf 16980123829) (lf 16980123829)) (node (lf 7047274535) (lf 122609103208522) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 990883183660941348) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 113259361976336) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442438) (lf 122605478772744) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943823) (lf 909808493555515400) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 9003001991155533185062) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 9003056064037875679324) (lf 40133852274697)) (node (lf 32439284424723) (lf 7084369465202851627036) (lf 32439284424723) (lf 32439284424723)) (node (lf 14698602707) (lf 105013293285396) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 1098959680723648524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944596496403) (lf 981883685752750132) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136309) (lf 109962840309806) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 111063492804650) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 747678904822841364) (lf 2056415) (lf 2056415))) (node (node (lf 10537361555) (lf 7379400270195359711248) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 112163608428616) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 1098993765584724050) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 97863783039012) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 9150287705672744402968) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 115461539381256) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 134148203511816) (lf 7852679251) (lf 7852679251)) (node (lf 3490127) (lf 111057922768938) (lf 3490127) (lf 3490127)))) (node (node (node (lf 111061010333835) (lf 3506559) (lf 111061010333835) (lf 111061010333835)) (node (lf 8929061901273685835922) (lf 138548935098396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007189) (lf 14965620772) (lf 2007189) (lf 2007189)) (node (lf 1121531563521933496) (lf 990883183660941324) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12147957909) (lf 963875884313002048) (lf 12147957909) (lf 12147957909)) (node (lf 66524279021593) (lf 8043699249423435006004) (lf 66524279021593) (lf 66524279021593)) (node (lf 942181) (lf 1004423675128807474) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 7305712375291212873748) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875768844) (lf 6862972500923845558288) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1876169) (lf 9298122895628379537484) (lf 1876169) (lf 1876169)) (node (lf 9150666052579048063176) (lf 120959097733212) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162411) (lf 120952453791780) (lf 3162411) (lf 3162411))) (node (node (lf 88859811084653856798556166) (lf 98966247473176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173263995018) (lf 134153237331976) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 9224480056519836713138) (lf 134148203560968) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178841) (lf 990889780731117618) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1044936275599753272) (lf 1335431)) (node (lf 10920940896786378440740) (lf 7600959361861928157208) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 131405532717199) (lf 12818513932) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114405) (lf 990900775847247880) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706439) (lf 837759151089598488) (lf 13892706439) (lf 13892706439)) (node (lf 16443154611) (lf 927847081589604392) (lf 16443154611) (lf 16443154611)) (node (lf 1549304248486510664) (lf 7248535588) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 68727732084845) (lf 101162317971468) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159239) (lf 14362632278) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957909018) (lf 136351656640566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315726437) (lf 945864779774967878) (lf 7315726437) (lf 7315726437)) (node (lf 3490055) (lf 81371108933652) (lf 3490055) (lf 3490055))) (node (node (lf 1269911) (lf 7527172381168909221904) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 136355548954736) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314358860) (lf 108856348868616) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3506487) (lf 801732000385220646) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3539313) (lf 9003056051943247773766) (lf 4764803079)) (node (lf 1581231) (lf 119856968712216) (lf 1581231) (lf 1581231)) (node (lf 1513271052682756168) (lf 122605478903828) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16712130775) (lf 127550597431304) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 10940022812) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 963883575726948392) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 122606687289382) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 1099005860212703244) (lf 1007727) (lf 1007727))) (node (node (lf 828750302635278484) (lf 7084234350616960499728) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2072757) (lf 8855355995265201438784) (lf 2072757) (lf 2072757)) (node (lf 16577798375) (lf 1099000918181838922) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 97859890659364) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 131951059927056) (lf 4362346513) (lf 4362346513)) (node (lf 4899528713) (lf 105014500835336) (lf 4899528713) (lf 4899528713)) (node (lf 16040714415) (lf 81371108376584) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 909824986230177834) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92487031319406406267060242) (lf 109961632350236) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14698569875) (lf 1004423673115541524) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445145505848) (lf 101158828146700) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182728842672787832836) (lf 837769597188259894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772715033) (lf 117659421818926) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353229) (lf 127556167467050) (lf 16980353229) (lf 16980353229)) (node (lf 2023615) (lf 8117315071340380995604) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 8855139796094808195088) (lf 14698111123) (lf 14698111123)) (node (lf 1441222253865320480) (lf 9150548940839411433544) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 108807751488355205487820872) (lf 122610311200856) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 1044936275599491108) (lf 3522847) (lf 3522847))) (node (node (lf 10773348921001831055364) (lf 900803493189976088) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416455883) (lf 12818513928) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255332435) (lf 990883183660941320) (lf 8255332435) (lf 8255332435)) (node (lf 3260753) (lf 134148203937834) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9887580933094851559428) (lf 105564055560256) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 819754091852234792) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587159) (lf 122607894986788) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615731) (lf 97859890659340) (lf 8389615731) (lf 8389615731))) (node (node (lf 6641530511650192507012) (lf 1116998271643877440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719513) (lf 119858847760436) (lf 106115288719513) (lf 106115288719513)) (node (lf 843811) (lf 97863783407666) (lf 843811) (lf 843811)) (node (lf 17248952513) (lf 9002812830075578630164) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832378013) (lf 95667175669776) (lf 14832378013) (lf 14832378013)) (node (lf 15369609349) (lf 138552156323916) (lf 15369609349) (lf 15369609349)) (node (lf 1117024664621465800) (lf 1099000919389798492) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326251) (lf 1044956066809085988) (lf 3326251) (lf 3326251))) (node (node (lf 819750800901554310) (lf 7896026202248525037592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5167996941) (lf 81370235961356) (lf 5167996941) (lf 5167996941)) (node (lf 68727329415221) (lf 97862440861704) (lf 68727329415221) (lf 68727329415221)) (node (lf 3293529) (lf 990889781804892210) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 8117459206319666413624) (lf 155653)) (node (lf 31338833174565) (lf 102264782405656) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241755149) (lf 105014500835340) (lf 6241755149) (lf 6241755149)) (node (lf 13724936103172250681396) (lf 891813885987192840) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1171471) (lf 783705504496336912) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 864791188308672552) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 115461539381284) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 828760191729549324) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 13422362659) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184537) (lf 7527136373262611120182) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925349) (lf 1004418177973239864) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 8560117993903508357140) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 7084369458605781860368) (lf 778273) (lf 778273)) (node (lf 56630151028807) (lf 131955220676686) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742763) (lf 1099005860212703327) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 134148204101668) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3342697) (lf 9003002001051137835064) (lf 1089541)) (node (lf 10994736874783047434250) (lf 9298059816646293913624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 122610311200780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 1044946171204288520) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 18143082815497) (lf 1080953530968047640) (lf 18143082815497) (lf 18143082815497)) (node (lf 16443154581) (lf 927851479636181032) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278219) (lf 105014500868134) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227553884) (lf 111056580591628) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13745439023113) (lf 16107462768) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581243) (lf 112162668904506) (lf 1581243) (lf 1581243)) (node (lf 7852564517) (lf 1044957722384859206) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 9003056024455457079316) (lf 3293449) (lf 3293449))) (node (node (lf 1564823) (lf 9298059812248247402512) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 12818677855) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960527) (lf 134148203315208) (lf 7449960527) (lf 7449960527)) (node (lf 3506491) (lf 9002839861568947552294) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 1098993765584830546) (lf 13355835527)) (node (lf 1974465) (lf 900805692213231644) (lf 1974465) (lf 1974465)) (node (lf 63228026216531) (lf 1004400583371014164) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 81366679191564) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 112161125400616) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 16107044904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 105014501408806) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 828743699055018004) (lf 2105595) (lf 2105595))) (node (node (lf 101165808427156) (lf 9150269686876188377104) (lf 101165808427156) (lf 101165808427156)) (node (lf 516155) (lf 119859653066816) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 1004423677276291154) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 7248101412) (lf 3408153) (lf 3408153))) (node (node (lf 864779649611399312) (lf 6641530511643681980440) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 5973286921) (lf 122607492284424) (lf 5973286921) (lf 5973286921)) (node (lf 7584194665) (lf 101158828146696) (lf 7584194665) (lf 7584194665)) (node (lf 3424585) (lf 990893079265738794) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1812045835) (lf 3506557) (lf 1812045835) (lf 1812045835)) (node (lf 133602810945683) (lf 113260167282716) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443482323) (lf 81371108990996) (lf 16443482323) (lf 16443482323)) (node (lf 141303956283625) (lf 127550328438796) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99516071190675) (lf 1135007172595253302) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524816023605) (lf 7527091336166825705524) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 1004411580500721714) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 828743699055067156) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 837748699420753936) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526433) (lf 7896134317226884448332) (lf 12953526433) (lf 12953526433)) (node (lf 136905372803303) (lf 7248535640) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 1044943972181000228) (lf 3309861) (lf 3309861))) (node (node (lf 25841275035655) (lf 1116976278524985368) (lf 25841275035655) (lf 25841275035655)) (node (lf 129207314800843) (lf 127556167467016) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 101158828195848) (lf 16443662547) (lf 16443662547)) (node (lf 3227987) (lf 8560118010396182773810) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8117477220718175928376) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 7527136356769936703512) (lf 57728185999399) (lf 57728185999399)) (node (lf 14765629642) (lf 105015708942348) (lf 14765629642) (lf 14765629642)) (node (lf 139104933028083) (lf 990893079265738760) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 900809545336029200) (lf 5301985295) (lf 5301985295)) (node (lf 11363716797751741530148) (lf 1116992771199516712) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108007568553951382) (lf 14965997604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 1098976173398310924) (lf 16846315739) (lf 16846315739))) (node (node (lf 84023517546404981246148614) (lf 927853678659469379) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1116994424628740248) (lf 9150485880549023481910) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990887) (lf 122607895248952) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 891794097328144404) (lf 3293443) (lf 3293443))) (node (node (lf 778263) (lf 102264245534736) (lf 778263) (lf 778263)) (node (lf 47834057990151) (lf 9150566962934502342742) (lf 47834057990151) (lf 47834057990151)) (node (lf 137454927306954) (lf 134155384815724) (lf 137454927306954) (lf 137454927306954)) (node (lf 3326259) (lf 91265371029542) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3260781) (lf 990900775847395398) (lf 1409392645)) (node (lf 61026049810471) (lf 9150503878454858579992) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948873) (lf 12818677772) (lf 7583948873) (lf 7583948873)) (node (lf 8121147479) (lf 120952453791752) (lf 8121147479) (lf 8121147479))) (node (node (lf 10738606222) (lf 819744752848519196) (lf 10738606222) (lf 10738606222)) (node (lf 65424633258007) (lf 1117002666804314152) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825607806998102042) (lf 1004400584578973734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249050845) (lf 127550328864780) (lf 17249050845) (lf 17249050845))) (node (node (lf 48932092846101) (lf 1135039058432458864) (lf 48932092846101) (lf 48932092846101)) (node (lf 2072763) (lf 9150666026733141884986) (lf 2072763) (lf 2072763)) (node (lf 1892455) (lf 1099000917913403462) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 828753594659684388) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627507527822) (lf 112159850332176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 963883583378350214) (lf 81368088477704) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175194343) (lf 801722100888010760) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 1098969576328855590) (lf 3408193) (lf 3408193)))) (node (node (node (lf 891803995751956615) (lf 3375481) (lf 127550597431384) (lf 891803995751956615)) (node (lf 32439284441139) (lf 7379481341585722294300) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470404365078690807826) (lf 1004413777510744084) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077785) (lf 81369766199308) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 819754099167117364) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 100067235512366) (lf 35737953558581) (lf 35737953558581)) (node (lf 1567320846287716428) (lf 1099000915765919782) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2105535) (lf 1044916484390027284) (lf 2105535) (lf 2105535))) (node (node (lf 3959644179) (lf 6715317483540607893520) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 7600977402648716738632) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 115461539594322) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 97862440861732) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 7600761203478323494936) (lf 352291) (lf 352291)) (node (lf 15638012103) (lf 122608834625544) (lf 15638012103) (lf 15638012103)) (node (lf 17248952553) (lf 120952453365768) (lf 17248952553) (lf 17248952553)) (node (lf 3293515) (lf 945866977925742634) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 119857237147676) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443400341) (lf 105014500835364) (lf 16443400341) (lf 16443400341)) (node (lf 1153058410315284712) (lf 828753594659684364) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537345173) (lf 1116994973108994106) (lf 10537345173) (lf 10537345173)) (node (lf 35737953443865) (lf 105565196386356) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 105015306551346) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 81371108556820) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875818004) (lf 963849490866176016) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1679561) (lf 9298086866831360507980) (lf 1679561) (lf 1679561)) (node (lf 132506789388489) (lf 134155384815704) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375401) (lf 1044946171204288548) (lf 3375401) (lf 3375401))) (node (node (lf 56627600613383) (lf 7084360455804573614104) (lf 56627600613383) (lf 56627600613383)) (node (lf 1053962173398221003) (lf 7248535560) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846315731) (lf 120952453414920) (lf 16846315731) (lf 16846315731)) (node (lf 3359063) (lf 8560181060790966075442) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 8560235107285029503032) (lf 1335429)) (node (lf 57727112224777) (lf 9150449835259330035736) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644899552838074382) (lf 115461539381260) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662517) (lf 909835981346619400) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 734172511369134104) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 12482723880) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106505241) (lf 127556167467044) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846119099) (lf 101160975794188) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 13825761358) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 117659958689846) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 1044957721445335096) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 909808495837659156) (lf 3383707) (lf 3383707))) (node (node (lf 1319055) (lf 105562780467216) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 131956025983066) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429734148749317144652) (lf 2818670600) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3408183) (lf 7748434242956652068902) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3441009) (lf 8560280150977884684358) (lf 1105927)) (node (lf 11745419407) (lf 117657945423896) (lf 11745419407) (lf 11745419407)) (node (lf 5167980561) (lf 134148203995148) (lf 5167980561) (lf 5167980561)) (node (lf 7986667575) (lf 1044956066809085960) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 927827290380066844) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 13690830888) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 945860936248999974) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 120953527566348) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252200188107210760) (lf 6420151563962208682000) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1581213) (lf 7600977398250670227520) (lf 1581213) (lf 1581213)) (node (lf 7986798663) (lf 1004423676739420234) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 1044926379994693668) (lf 3490065) (lf 3490065))) (node (node (lf 4362346525) (lf 9150512881256066826256) (lf 4362346525) (lf 4362346525)) (node (lf 1646665) (lf 12818087944) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 81369766199304) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 1044926380263669798) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 1098999263142969436) (lf 40134926016521)) (node (lf 63225878470707) (lf 7600923335263932383260) (lf 63225878470707) (lf 63225878470707)) (node (lf 16309215443) (lf 81370236518420) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943288) (lf 91262015537164) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139004465171) (lf 12080930868) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558569) (lf 112161863598126) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853149) (lf 12818513962) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 6567788569145960087572) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 7600761199080276983824) (lf 10537361547) (lf 10537361547)) (node (lf 1441187619047669792) (lf 7896134315027861192776) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66528037642281) (lf 1099000918718709842) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 1098976173398310948) (lf 3408159) (lf 3408159))) (node (node (lf 29139809902597) (lf 810731499300388888) (lf 29139809902597) (lf 29139809902597)) (node (lf 99739700883462732043010058) (lf 115455096930312) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679219) (lf 91262283989000) (lf 7852679219) (lf 7852679219)) (node (lf 3178833) (lf 1098989367538040874) (lf 3178833) (lf 3178833)))) (node (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 9150666010240467468316) (lf 1482805) (lf 1482805)) (node (lf 134155184259220) (lf 105015306240036) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153058410315186360) (lf 1044926379994693644) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312389) (lf 12886237248) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 112162266251316) (lf 106115288719541) (lf 106115288719541)) (node (lf 876647) (lf 1044940128856637490) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 801722103438393364) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361557) (lf 7084333429808762830864) (lf 10537361557) (lf 10537361557)) (node (lf 1646725) (lf 119860458373196) (lf 1646725) (lf 1646725)) (node (lf 1117024664621465828) (lf 120953527591004) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 127550328864804) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120682653817520134) (lf 7084369463003828371480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212746) (lf 134148203995144) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2007157) (lf 828760191729549320) (lf 2007157) (lf 2007157)) (node (lf 3211609) (lf 1044932977064869938) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 101162318233656) (lf 1204363)) (node (lf 10920940896786378440712) (lf 7896107267041817853976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998051014) (lf 6376062988) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641205941) (lf 1044943972181000200) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892968591) (lf 864780748853870616) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573461) (lf 963875879145439272) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549287205854838808) (lf 14966161444) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 70926889558125) (lf 1098979471933243404) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 1080981569252753494) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751532957843482) (lf 105565599039546) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852597349) (lf 1004418178912763974) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 1098959680724205588) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 7896107262643771342864) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 138554572243056) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 115454223941640) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 9002812839971183280166) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764852231) (lf 3539315) (lf 1098987168515063878) (lf 4764852231)) (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (node (lf 1513252360850833424) (lf 860278798225293332) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16712130743) (lf 1099005860212703240) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 13825065000) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 990896932522786854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 134148204101644) (lf 974959) (lf 974959))) (node (node (lf 87971199107220) (lf 7526956208386795044880) (lf 87971199107220) (lf 87971199107220)) (node (lf 16980025501) (lf 9150503900445091135552) (lf 16980025501) (lf 16980025501)) (node (lf 15638257863) (lf 115461539430482) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 101158828195876) (lf 3293461) (lf 3293461))) (node (node (lf 10805813401) (lf 136349106503696) (lf 10805813401) (lf 10805813401)) (node (lf 57730333745223) (lf 122606686879752) (lf 57730333745223) (lf 57730333745223)) (node (lf 8855513644349823500462) (lf 1098959680723648520) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227975) (lf 1044932977064558634) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816619602099) (lf 7600977378459460927516) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309182611) (lf 1044940126843371540) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955257345633878072) (lf 108856349065228) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182836931263069331474) (lf 864791194952532022) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279136297) (lf 131953073193006) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832738461) (lf 127558314950698) (lf 14832738461) (lf 14832738461)) (node (lf 1958111) (lf 8560036929110215540756) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 9150287701274697891856) (lf 12550627467) (lf 12550627467)) (node (lf 1581241) (lf 119860189937736) (lf 1581241) (lf 1581241)) (node (lf 108807456308923179341512744) (lf 127556167467096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 101162317971492) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414891845003001860) (lf 918817891967893528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129206509478091) (lf 6376062984) (lf 129206509478091) (lf 129206509478091)) (node (lf 7718199347) (lf 1044926379994693640) (lf 7718199347) (lf 7718199347)) (node (lf 3293521) (lf 1099005860212703274) (lf 3293521) (lf 3293521)))) (node (node (node (lf 81000833945388945089052676) (lf 136350381572163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 29140480991253) (lf 864790088797028392) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 122608834625572) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615723) (lf 111055640805388) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 131953475846196) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 122607492759602) (lf 942187) (lf 942187)) (node (lf 1157563659344281792) (lf 7305739396888977145876) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14832345237) (lf 9150368766067990708240) (lf 14832345237) (lf 14832345237)) (node (lf 1876101) (lf 9298239989218691383372) (lf 1876101) (lf 1876101)) (node (lf 1117024664621449416) (lf 127556167499880) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359023) (lf 120953527566372) (lf 3359023) (lf 3359023))) (node (node (lf 1035927981531652258) (lf 100065759117336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625469003) (lf 122605478772748) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867061) (lf 990889780730806280) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342681) (lf 1044932977333436466) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90119) (lf 3277149) (lf 8560181064089500958776) (lf 90119)) (node (lf 22542605918217) (lf 8855274908481676066840) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315496973) (lf 122606686879756) (lf 7315496973) (lf 7315496973)) (node (lf 13724918087124272316468) (lf 909828284765110280) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154255887) (lf 810737552788455440) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864341) (lf 900819985864507432) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 115455096930340) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 990889780730806284) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 13423108168) (lf 3691175955) (lf 3691175955)) (node (lf 864792845495992472) (lf 105565330604086) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990885) (lf 101160975851576) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 828743702544842772) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 100065222246416) (lf 221207) (lf 221207)) (node (lf 43435608825863) (lf 136353267253326) (lf 43435608825863) (lf 43435608825863)) (node (lf 7181262891) (lf 1099005867393450088) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 801731996492840998) (lf 3227955) (lf 3227955)))) (node (node (node (lf 872488965) (lf 3178861) (lf 1044936275868319800) (lf 872488965)) (node (lf 10994736881380117200906) (lf 7600977376260437671960) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231113) (lf 127556167467020) (lf 5302231113) (lf 5302231113)) (node (lf 2023543) (lf 1098989367538040840) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 1116982327987077144) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319124) (lf 963880277192015912) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626072694859) (lf 122606686912550) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599029) (lf 990902974870536204) (lf 16980599029) (lf 16980599029))) (node (node (lf 48929945346069) (lf 16644333688) (lf 48929945346069) (lf 48929945346069)) (node (lf 1532085) (lf 113262180548666) (lf 1532085) (lf 1532085)) (node (lf 16443580645) (lf 108858899685446) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 1098959680724369428) (lf 3326217) (lf 3326217))) (node (node (lf 1826967) (lf 7600977371862391160848) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 12817891336) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 81366276538376) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 9002956955159259398182) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 1044956066809086040) (lf 11208417415)) (node (lf 1974417) (lf 918820090991149084) (lf 1974417) (lf 1974417)) (node (lf 50033618214931) (lf 828743699524943892) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 801722100888010764) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 1335336) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 16643981352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398229021) (lf 122606687453222) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 891794094777729044) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 9297843639466133225488) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 131954281152576) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 1044950575089516626) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 134148203560996) (lf 3424537) (lf 3424537))) (node (node (lf 1335331) (lf 6715317487938654404632) (lf 1335331) (lf 1335331)) (node (lf 7047028745) (lf 105015708942344) (lf 7047028745) (lf 7047028745)) (node (lf 8657969261) (lf 108856349065224) (lf 8657969261) (lf 8657969261)) (node (lf 3162443) (lf 1044936275599491114) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 9150512887853136592924) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832787605) (lf 122605479493652) (lf 14832787605) (lf 14832787605)) (node (lf 141303956283577) (lf 7248052236) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268876947) (lf 864793393975787578) (lf 10268876947) (lf 10268876947)) (node (lf 31339638497305) (lf 7527109350565335220276) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 1004413779524010034) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 909808493555695636) (lf 8658067577) (lf 8658067577))) (node (node (lf 18143888187405) (lf 864770297587630096) (lf 18143888187405) (lf 18143888187405)) (node (lf 581699) (lf 8043708269816829296716) (lf 581699) (lf 581699)) (node (lf 132506789404873) (lf 14966161496) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326245) (lf 108858899480612) (lf 3326245) (lf 3326245))) (node (node (lf 56628003282983) (lf 1134990677302902808) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416439435) (lf 127550328922120) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662515) (lf 108856349114376) (lf 16443662515) (lf 16443662515)) (node (lf 3277139) (lf 9002839868166017318962) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 909828287046959160) (lf 1106053)) (node (lf 57727112241161) (lf 7600923333064909127704) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 122607894986764) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 1044936275599491080) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956875) (lf 10939924496) (lf 9731956875) (lf 9731956875)) (node (lf 11363716797751741530132) (lf 900822184887795752) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108007568553853078) (lf 120959097602084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 891813885987192844) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 13690830883) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780440) (lf 112162400469046) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892515) (lf 990893079467360312) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 9002902902068126203924) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 7379562399781945344016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630151012359) (lf 131955757547606) (lf 56630151012359) (lf 56630151012359)) (node (lf 68727060930637) (lf 81365202731016) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375413) (lf 1044926379994726438) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 1044943972181147718) (lf 2483134469)) (node (lf 61026049810447) (lf 9298077831044803428376) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302198289) (lf 7248535564) (lf 5302198289) (lf 5302198289)) (node (lf 8121147447) (lf 127550328864776) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 837759151358033948) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1135017065582231592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 860288695038050342) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549853) (lf 7248478220) (lf 16980549853) (lf 16980549853))) (node (node (lf 48932092846089) (lf 1135043456478969976) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581237) (lf 7527172407557188288576) (lf 1581237) (lf 1581237)) (node (lf 7449944167) (lf 1004418179181199434) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 945847186716147748) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 9150503874056812068880) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 105013292728328) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194319) (lf 828743699054886920) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 8560280133385698639910) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541129293831) (lf 3424633) (lf 1099005860212703320) (lf 22541129293831)) (node (lf 32439150206995) (lf 6715425576528734748700) (lf 32439150206995) (lf 32439150206995)) (node (lf 12470512451469747699730) (lf 945837291984273428) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077753) (lf 1044916484389896204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 864790095440904244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 7527109347266800336942) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839492372788972978204) (lf 105015708942378) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2056439) (lf 81371108507668) (lf 2056439) (lf 2056439))) (node (node (lf 3959644171) (lf 6862891436130552741904) (lf 3959644171) (lf 3959644171)) (node (lf 1564855) (lf 7896125307828606435400) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 115455969452114) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 990889780730806308) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 85772107743256) (lf 417827) (lf 417827)) (node (lf 15570903238) (lf 111063492804616) (lf 15570903238) (lf 15570903238)) (node (lf 140753663541480) (lf 127550328438792) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342667) (lf 111056580591658) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 131951865233436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2007261) (lf 122606686879780) (lf 2007261) (lf 2007261)) (node (lf 9445854497302812360888) (lf 891803990382395404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516071190661) (lf 1135009371618508858) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524816023593) (lf 8043681235024925491252) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 122607492595762) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 1098959680723828756) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875817996) (lf 9664004112) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369609417) (lf 117661435084876) (lf 15369609417) (lf 15369609417)) (node (lf 136904835899593) (lf 1044956072647655516) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424553) (lf 990907372917112868) (lf 3424553) (lf 3424553))) (node (node (lf 56628003266567) (lf 7379508360984463310872) (lf 56628003266567) (lf 56628003266567)) (node (lf 981897982156300426) (lf 14966161416) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16846315699) (lf 127550328487944) (lf 16846315699) (lf 16846315699)) (node (lf 3424599) (lf 891810590002561074) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 945857084065988664) (lf 1138823)) (node (lf 57728185999369) (lf 9298023787849274884120) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 115455096930316) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 945864778902454280) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706443) (lf 810737553325326360) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025331) (lf 900825483422728232) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426882073) (lf 127558314950692) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 990893079265738764) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 1080977171206242382) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 119858981978166) (lf 67623924949035) (lf 67623924949035)) (node (lf 1089999768121016482) (lf 101162318291000) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3408135) (lf 990873288056700948) (lf 3408135) (lf 3408135))) (node (node (lf 1564833) (lf 9150449830861283524624) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 136354072559706) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408012) (lf 97859890413576) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424567) (lf 8117369124431514189862) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 9003002008747719229510) (lf 1006706695)) (node (lf 16040452263) (lf 8855401009271242670104) (lf 16040452263) (lf 16040452263)) (node (lf 7583932433) (lf 134155384815628) (lf 7583932433) (lf 7583932433)) (node (lf 16712130803) (lf 120953527566344) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422740499) (lf 927827290380328988) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 1080976068271767592) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1004418176765280294) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 1098999263142838284) (lf 1056863) (lf 1056863))) (node (node (lf 101715094462613) (lf 6641512492847125954576) (lf 101715094462613) (lf 101715094462613)) (node (lf 2072769) (lf 7896125303430559924288) (lf 2072769) (lf 2072769)) (node (lf 6912794663) (lf 1044957722653294666) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 91266713174052) (lf 3178773) (lf 3178773))) (node (node (lf 2214797329) (lf 117657408552976) (lf 2214797329) (lf 2214797329)) (node (lf 5973286983) (lf 6375637000) (lf 5973286983) (lf 5973286983)) (node (lf 16040911055) (lf 990873288056143880) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 9003056034351061729318) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 1099005860212736104) (lf 40134926082057)) (node (lf 92487031301390908245950482) (lf 105563585773596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 122605479329812) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950812216) (lf 2818867212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 1080962877555081268) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 9298077843139431333934) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766861) (lf 14965997610) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023663) (lf 6789149498030877360148) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 7895909104260166680592) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253865320504) (lf 113263120072776) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 62129453998121) (lf 120959097602136) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 101160975794212) (lf 3440927) (lf 3440927))) (node (node (lf 55528894308389) (lf 819738698689347608) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 122609640030216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896979) (lf 828753594659684360) (lf 7986896979) (lf 7986896979)) (node (lf 3211601) (lf 1098993765584617514) (lf 3211601) (lf 3211601)))) (node (node (node (lf 42333143932939) (lf 89620667195420) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638579237) (lf 918829986595848232) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 122607492284452) (lf 1761367) (lf 1761367)) (node (lf 1153058410180968632) (lf 91266713174028) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12147990677) (lf 12885450816) (lf 12147990677) (lf 12147990677)) (node (lf 101717107974297) (lf 113261777895476) (lf 101717107974297) (lf 101717107974297)) (node (lf 942183) (lf 1044957721042681906) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 8560090972305744085012) (lf 17249018097) (lf 17249018097))) (node (node (lf 14832345243) (lf 7527055287578597376016) (lf 14832345243) (lf 14832345243)) (node (lf 1876173) (lf 131955086458956) (lf 1876173) (lf 1876173)) (node (lf 1080992019110461640) (lf 122610311331932) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260715) (lf 7248478244) (lf 3260715) (lf 3260715))) (node (node (lf 100617059360903) (lf 7379517368183718068248) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 134155384815624) (lf 1679437) (lf 1679437)) (node (lf 68727597867123) (lf 891810587452260360) (lf 68727597867123) (lf 68727597867123)) (node (lf 3227993) (lf 1098976173398622258) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 1098979471933505592) (lf 1335435)) (node (lf 10920940896786378424328) (lf 8043681219631762702360) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 999912930287337614) (lf 14965997580) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114357) (lf 108858899480584) (lf 16712114357) (lf 16712114357))) (node (node (lf 7600842263877932630150) (lf 918823944382414872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622741) (lf 12885426216) (lf 12416622741) (lf 12416622741)) (node (lf 12691900403601495359512) (lf 134153237332004) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 68727329366109) (lf 108857557303308) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 1117010366271782998) (lf 14429905047) (lf 14429905047)) (node (lf 12550824091) (lf 109963645616186) (lf 12550824091) (lf 12550824091)) (node (lf 7047258149) (lf 108858027212870) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 8560280123490093989908) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 8043681215233716191248) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 138555109113976) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211047) (lf 5905678344) (lf 7584211047) (lf 7584211047)) (node (lf 3359035) (lf 828753596807315494) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 111057922883658) (lf 4765048839)) (node (lf 1974447) (lf 136349643374616) (lf 1974447) (lf 1974447)) (node (lf 12396716463577138528272) (lf 1004393986301149204) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577880279) (lf 134148204101640) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 1116982328255512604) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 14362001448) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1004423674323501094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 747678904554389524) (lf 974943) (lf 974943))) (node (node (lf 828750302635278484) (lf 7600743184681767469072) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2072733) (lf 9298077853035035983936) (lf 2072733) (lf 2072733)) (node (lf 15638257831) (lf 115455096979538) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 111055640805412) (lf 3326229) (lf 3326229))) (node (node (lf 10805813393) (lf 138548129792016) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 12818137096) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 91262015537160) (lf 1974385) (lf 1974385)) (node (lf 3260743) (lf 1098976173398310954) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100617462112403) (lf 8043699236229295472668) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605361377491) (lf 1044916484390510612) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 115454224138252) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182836929063844724740) (lf 12215148598) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 136351119769646) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135028616763637916) (lf 12818677802) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1958079) (lf 747678909252026388) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 14698111115) (lf 14698111115)) (node (lf 12953526433) (lf 131954818023496) (lf 12953526433) (lf 12953526433)) (node (lf 108807751456828358694338600) (lf 127550328922200) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 1098979471933243428) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927598900822020) (lf 927825091356852248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113813212455051) (lf 14965997576) (lf 113813212455051) (lf 113813212455051)) (node (lf 111830139851395719213236274) (lf 91266713174024) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3342673) (lf 134148204101674) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9887797105876965343236) (lf 734170311808974864) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412517) (lf 900818886352863272) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 111063492804644) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615707) (lf 5905924108) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910035) (lf 918844280247222307) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297241) (lf 136351522422836) (lf 136901614297241) (lf 136901614297241)) (node (lf 942115) (lf 1098976173398679602) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 7748461254658811691028) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 9297942718657935556624) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125358017413252) (lf 117661569302606) (lf 125358017413252) (lf 125358017413252)) (node (lf 1925227) (lf 127550597431391) (lf 1925227) (lf 1925227)) (node (lf 3408175) (lf 1098999263142838308) (lf 3408175) (lf 3408175))) (node (node (lf 1035923583015338118) (lf 9150404799263056248856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688525) (lf 12818087948) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528306044981) (lf 1044932977064558600) (lf 66528306044981) (lf 66528306044981)) (node (lf 3391835) (lf 9003056040948131495986) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155655) (lf 3293533) (lf 891813888537444408) (lf 155655)) (node (lf 57727112241189) (lf 9150422813661565763608) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468941) (lf 12818137100) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724936101522781798452) (lf 945857082320945160) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301739535) (lf 819744752043212816) (lf 5301739535) (lf 5301739535)) (node (lf 64324987297813) (lf 918834384642424872) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 122609640030244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 1044932977064558604) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659591) (lf 13422362691) (lf 5838659591) (lf 5838659591)) (node (lf 1116998273120780468) (lf 9150449851752004452406) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876131) (lf 105015709204536) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 9002839851673342902292) (lf 3260675) (lf 3260675))) (node (node (lf 221199) (lf 7084387473004291375120) (lf 221199) (lf 221199)) (node (lf 56630687899719) (lf 138552290541646) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943819) (lf 134153237332076) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 828753594659717158) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 9003056044246666379320) (lf 1409359877)) (node (lf 1433647) (lf 8043699234030272217112) (lf 1433647) (lf 1433647)) (node (lf 7583948877) (lf 127550328922124) (lf 7583948877) (lf 7583948877)) (node (lf 8121147507) (lf 115455969345544) (lf 8121147507) (lf 8121147507))) (node (node (lf 2214731789) (lf 1134996726496591896) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 981894675969933352) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 860285396503117862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 1044950569250865164) (lf 16980599005) (lf 16980599005))) (node (node (lf 31337759285257) (lf 16912769148) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550840477) (lf 117660227125306) (lf 12550840477) (lf 12550840477)) (node (lf 1908965) (lf 122608834936902) (lf 1908965) (lf 1908965)) (node (lf 3178765) (lf 91262283989028) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 7896125277042280857616) (lf 1564815) (lf 1564815)) (node (lf 127007486173319) (lf 6375440392) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449731119) (lf 747678904554258440) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 1044926379995103270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 120953527566424) (lf 13355901063)) (node (lf 131954281660560) (lf 963856087935942684) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026183699) (lf 1004403881905946644) (lf 63228026183699) (lf 63228026183699)) (node (lf 9150697582724241866934) (lf 828743699054886924) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 138549404860456) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 16912449576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 1098983323579875366) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 81369766330388) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 702640709391581200) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 136352327729216) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 1044950569250971730) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 828760191729549348) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 7084252369413516525592) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 122607894986760) (lf 57730333745161) (lf 57730333745161)) (node (lf 13577380161132323242088) (lf 111055640756232) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244363) (lf 909835981346619434) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033271307) (lf 3359103) (lf 5033271307) (lf 5033271307)) (node (lf 133603213631667) (lf 9298086840443081441308) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007251) (lf 1098959680724262932) (lf 2007251) (lf 2007251)) (node (lf 136905641238713) (lf 134148203511820) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312403) (lf 963872585778118714) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119913) (lf 7379562419573154644020) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 945860937054306354) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 81369766379540) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 900799095143464976) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 113263388508236) (lf 614467) (lf 614467)) (node (lf 136904835915977) (lf 134153237332056) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162407) (lf 1098987168514752548) (lf 3162407) (lf 3162407))) (node (node (lf 30239321546759) (lf 95667712540696) (lf 30239321546759) (lf 30239321546759)) (node (lf 129206509461643) (lf 127558314950664) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880275) (lf 111055640805384) (lf 16577880275) (lf 16577880275)) (node (lf 3293523) (lf 891810588660383794) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 945857082723811384) (lf 1138821)) (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302214727) (lf 122608834625548) (lf 5302214727) (lf 5302214727)) (node (lf 136905641320629) (lf 101162317971464) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956871) (lf 1116982327450206224) (lf 9731956871) (lf 9731956871)) (node (lf 11363716797751741415444) (lf 918836583665713192) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9076798001593970114710) (lf 120952655151140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 909828284765110284) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 13691543628) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120764056) (lf 9150503894947532996662) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1990891) (lf 1004423675531460664) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 909808494495481876) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 7600923328666862616592) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 136353804124246) (lf 56630687883271) (lf 56630687883271)) (node (lf 110016824881924623630630988) (lf 2416017416) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424565) (lf 1098969576328478758) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 108858899628102) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 113259898847256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948817) (lf 14966161420) (lf 7583948817) (lf 7583948817)) (node (lf 7986896983) (lf 7248478216) (lf 7986896983) (lf 7986896983))) (node (node (lf 1812111379) (lf 864780749122306076) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 927853678659469352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 1004403883113906214) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 134148203937804) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84626873552489231146975240) (lf 5756068777307456864272) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953493661) (lf 109964048269376) (lf 12953493661) (lf 12953493661)) (node (lf 7047274567) (lf 111057050468426) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 91265370996772) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 7896134284241535614992) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575462789254) (lf 81370235961352) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194287) (lf 891794094777597960) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 990883184735125542) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 134148204101720) (lf 22541666230281)) (node (lf 63225878454323) (lf 7084360458003596869660) (lf 63225878454323) (lf 63225878454323)) (node (lf 12470512453668770955282) (lf 1004418175557320724) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 81371108376588) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 963869287243235380) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 105564793733166) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853197) (lf 122608834625578) (lf 14832853197) (lf 14832853197)) (node (lf 2056431) (lf 1098959680723779604) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 7084252365015470014480) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 8043699260418551283784) (lf 1564847) (lf 1564847)) (node (lf 62129454227497) (lf 122609640243282) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522845) (lf 1044932977064558628) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 8855139800492854706200) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 122609103093768) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 7248052232) (lf 1990771) (lf 1990771)) (node (lf 3359055) (lf 1044946171204288554) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 136349911810076) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810581) (lf 12818137124) (lf 1810581) (lf 1810581)) (node (lf 1153058410315284664) (lf 91265370996748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268876933) (lf 900825489529700416) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 109963242962996) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 990889780932476978) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 6789203541226405904404) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164980977407000588) (lf 1134986279256391696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13758963845) (lf 9150548943038434689100) (lf 13758963845) (lf 13758963845)) (node (lf 136905372803273) (lf 1044957723861254236) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506473) (lf 115455969345572) (lf 3506473) (lf 3506473))) (node (node (lf 56628540137479) (lf 7527082313574408159256) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053955576194228362) (lf 134148203733000) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16309182643) (lf 7248101384) (lf 16309182643) (lf 16309182643)) (node (lf 3490135) (lf 9002902918560800620594) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 990893079266000952) (lf 1204359)) (node (lf 10920724715757726105608) (lf 7527172385566955733016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 113813078204559) (lf 122609640030220) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 108857557303304) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222791) (lf 819744752580083736) (lf 11745222791) (lf 11745222791)) (node (lf 12148170901) (lf 918839882200645672) (lf 12148170901) (lf 12148170901)) (node (lf 66526426767385) (lf 12818677796) (lf 66526426767385) (lf 66526426767385)) (node (lf 2072701) (lf 1044936275599491084) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 981902377450422358) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909034) (lf 131953610063926) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 1099000916973879352) (lf 1876069) (lf 1876069)) (node (lf 3457287) (lf 1044916484390453268) (lf 3457287) (lf 3457287))) (node (node (lf 1826977) (lf 9298023783451228373008) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 138553095848026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788191944845590604) (lf 101158827950088) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3473719) (lf 8560090982201348735014) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1044943972449714246) (lf 2617319431)) (node (lf 1071961176664227982) (lf 9150548914451132366872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583899665) (lf 105013292859412) (lf 7583899665) (lf 7583899665)) (node (lf 16712130791) (lf 1098999263142838280) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 963859940924637212) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669491) (lf 1117004865827602472) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 105014501244966) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 127550597431308) (lf 1007735) (lf 1007735))) (node (node (lf 101715631349909) (lf 6862873421732043227152) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482909) (lf 112163071557696) (lf 1482909) (lf 1482909)) (node (lf 16040927463) (lf 111057922941002) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 1098969576328445988) (lf 3195157) (lf 3195157))) (node (node (lf 4362346521) (lf 119856431841296) (lf 4362346521) (lf 4362346521)) (node (lf 7047028807) (lf 14965571592) (lf 7047028807) (lf 7047028807)) (node (lf 16040911023) (lf 1044916484389896200) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 1098969576329019430) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92487031319405306755432466) (lf 8043681221830785957916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16309248211) (lf 990873288258060308) (lf 16309248211) (lf 16309248211)) (node (lf 113643491687329514818043960) (lf 97859890610188) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83417800140907063963435012) (lf 1135006073083625524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 113261375242286) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733389981) (lf 122610311200810) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 7748380189865518874644) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 85771570872336) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 117661166649416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500509225) (lf 120952655151192) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 990893079265738788) (lf 3490079) (lf 3490079))) (node (node (lf 10773132748219717271556) (lf 864774695634141208) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99740291233316286277107722) (lf 5906096136) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986896947) (lf 91265370996744) (lf 7986896947) (lf 7986896947)) (node (lf 3244369) (lf 120952453791786) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42333143965709) (lf 100066497421366) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 11677319208) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 105015708942372) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 1098969576328445964) (lf 2056315) (lf 2056315))) (node (node (lf 12147925125) (lf 1080969474624847936) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297269) (lf 117659824472116) (lf 136901614297269) (lf 136901614297269)) (node (lf 843843) (lf 105015306715186) (lf 843843) (lf 843843)) (node (lf 17249018049) (lf 801722104780570644) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813397) (lf 7895990169053459496976) (lf 10805813397) (lf 10805813397)) (node (lf 1679493) (lf 136353133035596) (lf 1679493) (lf 1679493)) (node (lf 1117020816129425608) (lf 1098999263142862940) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309867) (lf 134148203937828) (lf 3309867) (lf 3309867))) (node (node (lf 127005875364007) (lf 7527091320773662916632) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315497035) (lf 105013292728332) (lf 7315497035) (lf 7315497035)) (node (lf 66528306159669) (lf 945853783786012680) (lf 66528306159669) (lf 66528306159669)) (node (lf 3277145) (lf 8560280139982768406578) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335443) (lf 3260777) (lf 8560280143281303289912) (lf 1335443)) (node (lf 32438747488267) (lf 109961363914776) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 120959097602060) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549861) (lf 1098987168514752520) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 963859940656201752) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 1116998268757737512) (lf 16443187381) (lf 16443187381)) (node (lf 12691900403601495359512) (lf 134148203995172) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020102025499227619436) (lf 1044943972181000204) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7896026202252887867526) (lf 1135024764781297750) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845856947) (lf 7600977394952135344186) (lf 16845856947) (lf 16845856947)) (node (lf 7852630117) (lf 122608834773062) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 990873289130475540) (lf 3227913) (lf 3227913))) (node (node (lf 1826971) (lf 109960827043856) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 9298276037806919712880) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 127550328242184) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 8560118003799113007142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79187223900077411688054791) (lf 3195253) (lf 990902975944425546) (lf 79187223900077411688054791)) (node (lf 16174817455) (lf 138548666662936) (lf 16174817455) (lf 16174817455)) (node (lf 1513271052682723344) (lf 105013292908564) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16577880247) (lf 81366276538380) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1135024762163740712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1044940128051331110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974911) (lf 81366679322644) (lf 974911) (lf 974911))) (node (node (lf 101165338640532) (lf 7895891089861657165840) (lf 101165338640532) (lf 101165338640532)) (node (lf 1135012671697354908) (lf 113262583201856) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16040911047) (lf 122609640079442) (lf 16040911047) (lf 16040911047)) (node (lf 3277079) (lf 5905924132) (lf 3277079) (lf 3277079))) (node (node (lf 10805780625) (lf 9150666003643397701648) (lf 10805780625) (lf 10805780625)) (node (lf 57729259986953) (lf 14965620744) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856946281) (lf 2818867208) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 909828284765110314) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605869320014209028) (lf 3441021) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 133602945179827) (lf 112160655638556) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970954113170) (lf 1044957719029415956) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775554745) (lf 5905874956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182836931262867980292) (lf 1080963977066709046) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 6863008549512073887796) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 14966161450) (lf 1826911) (lf 1826911)) (node (lf 1827007) (lf 9002758786880050085908) (lf 1827007) (lf 1827007))) (node (node (lf 14698373275) (lf 783705503087001616) (lf 14698373275) (lf 14698373275)) (node (lf 17248559289) (lf 136352864600136) (lf 17248559289) (lf 17248559289)) (node (lf 108807751488355205487591464) (lf 127558314950744) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227941) (lf 108857557303332) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 981868287690604568) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 120959097602056) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 1098969576328445960) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 828760193877082162) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9887797112474035109892) (lf 734172510832263184) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412501) (lf 918833285130780712) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 111057050353700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615675) (lf 127550328487948) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910023) (lf 963880282359513160) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184565) (lf 138550545711156) (lf 136902151184565) (lf 136902151184565)) (node (lf 106994141370981130044981282) (lf 1099000916571226162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 828743701202665492) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 7379508356586416799760) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 9150548944137946316878) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 127558314983528) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 127550597431332) (lf 3457327) (lf 3457327))) (node (node (lf 1035927981061849222) (lf 7379535382582227583000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 6375637004) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936103172250681444) (lf 97863783038984) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3490139) (lf 1098976173398786098) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p32711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431e2a390c6a1db161487650c98bde432289ec5210e9142560e89094a15f0d0c857482986ca20a2859c4e7216508de1a78236884713ac21144b789ce12da833c1d120cd1076275841c883713ac20d442189d61082160c34d05810b161a682c4858f0d34163432186960c820ffc1cf03fd07ee0e781fa8403073c100426983a209a2136c1d104d907e60e781f8891f13a4247448d89d21232245c4e909150afe1a682be85870d34161427183a209c2135c1d104d509be0e8826e890f13a4243448989d2122225fc4e7097d12ee27384ba8973139c25c44bd89ce12f2895c2fd2255423e274908ea01f0744807513b8a4a188a3a2c84f0e8944e6088913781d604ea3a9c753031944d629285732267142c311478384aa1e0c42a883d0c0944c63d682170edb213c3b647ef90161fba3cac84f0f2941ee83d82548ed71dec3b5512f8e762112896c0490a8e0ec204bc09701260082895c34d0c76044416149f5a25627d44ec82d5150927d617589f4a257282458082d9152944a60899118a24f06cc892c14702d51d3e3da874ea24714f42bb51218b5616a428a511f869a044415f484d909e213288ed11d223e275c16b89d4a23f0bbc16e8a82a23b0bc416d82ed13e5446e29e857295171b1436686ae93fb2a2c4fe511989d219041cf848ca22f288402789a0960f160c03284ff0446205c3bcc7a70ef12a2e58382eb05aa2a2a583ca9f05b22c1a4fec9fd13c60b4c50951158a8a15043704255839a0952889c1bb027142a637990a893eb27d41698a08a22314bc01c910f8aba0174886c8210e472024391510b839e14f40fd5109810a08c2883c6e50bf61a82882d0f72201440e2db85b30a29127623b849ca203072c0328224a1ff125c5ab50fd892a124c5af50fba1f604b40948e46a1f73a4c0938e4aa1f3160c0e5806521ba089487bc7710e4d43d636686c30ce543ce37386a0a1e3044c24550ef831e066409d50ed839601ac11250eb831e06640a050e9816600bc143909121cf422406e473b90121cea872c5cb0b921b8239ec7a70e79438e284850b0d2941a62a39068a1c31b4c36786cd03ee0b1c0d08236a1bf1ba41ab50dd80ca427a86dc5210b06072c032874904461dc43ad50d98ba602c406e825521af433439a50d58d061bc437050d389d613a41d850d18cc219a437050cf82520372866c8550f05432e0df8143812202aa09fc13f0322050a864c0cb08bd0abe1a282aea18f0acc83450c582aa054c1f650c38f521dee434877aa18306540d380aa8e9721743a546838d0a1a0c28a50bf8b0e16ea0fec1cf03f941a60e79068a17b16241f783eb003a1a2c28a50bb8a4a185c2b950b98a4a199c2b950b7829212a285ac5a103c208c220fc4eb0136107a859c68b08ae12ea858c11103820be40a050af8d02053c18c50ad86961a44854c5a90dc14266273834b0d261b82846c03106f9403e2f780cb04d9402627f90990b2d342617582d91605341628e81da905314d401e83968f8b055c0104739840a1c760ec870980b61c163ae870190ae1c7201ac0350a4e406201ace0921521c04804901b0a2e3d5410981d90ebe1c144148581006a170c2c846ff8242017201ace091eaa084c8548517203607643b087090e721d6c37f87df0dfa1c048048529203a3a4c0338581038e0d9c6828d090d3a405c230846f201e3bfc2e880b3211a1f1414380350292113a33ac6890dc119c633a86c50ce142a60148f54a14b1bcc3574701a14a3824294901d0a2e140c7aa901b042642b41f78e93081a084c0ec875d0e021f541e28405215142b61fa8409202e1a742e181d909de42ae388875e8e831fac4348740a15302942e1843ca14f084c0ec50a59c123a4c01280610a2e3d5480d821303b2428e3af87050e56427a850c69d080e165a84fc025080a4276052807ca13713fc84cc82510aa203284bc69d0c0d1d260e3802d03b91d0e2c085928e27160c2c94711909220a201ac0df01ba002c0d780ff02da1d243a587130e221d443a1818d006a04ca84ac5ed0d2609ba849c0b301bd4246291828703b9423e322811d091542360e3846d08c24074807828701660774845c0df21131d84842c8310e711f16290802d038e0d9c1ff9085203a0a1c0ee875b0ebe1bfc38287c50e5620a41ea908780fa10bc2c9508586ce119c236900f202e128c0b383fd07ae01fc841c7c510aa1c9a840c65d0cc61b8283fc1030c5604cc428c6590b331d1c40588508b2b1a1c25d44ef8b3213bc2ca40bb817604dc07c40bb817606ac09a80f887f716041fd8596a0fb13cc2ad40bb817a02ec0d5507b8f06215441e441f8b72107a831c1d10536418a83cc4eb083d1efe40487bea0ef21543e247b78dfe1eda3b8c8550ee141d61ad830ea0e7044c0d547e58e121f9240dc52f07291f2e380881a8f0f1c243c347b98e021ee2386c70d0f951d9e42a87668f0b1e143b9c8490ee541c608b811b004141be08c8115004141b62738091011e008422c84bb097216241f7506b821e04340105069809207fa1acc34106b1419e14980bf04d9419683282e305960b7c5455065a0ca2c1c1668a9ea0cb0b441738a82a0c702fc2f2826c83b3071c0ec5061817e008282fc42b16cd417621984251361416e218842716a9416682b9059004a00a471f5059a0ae36940168d8ca0af009c015802f1b1d) (ReplayFast.packedGroup 6 0x48441a6834915fa0c1c65682d705b629ea90ac6cb0db219aa909d20b194e0d341a4827504fa32b466383070cce32dc5dc83c7197d48469058ca706960d341a48c6b04ea09ec13e8cad1876331c182830701d6483e30b833ea4170d2c1a6920aa41b084c13e8cbf0cce331a905c26b237a179461d8cc7050e31aa904c30101e204f223fc49508fd481e1a1867f101d48163d98816a4072d745aa842f133d45fe2f6917ea40319fc35151ff805e075a8fec077036205b28fdc6110c3e440a8fcc199097d47de3f284fea3eb044c09d51f38052083c291828323e3017438281daa3df057c34984baa3db1bc430b866ea3d702340478020a21344241ab51e9828e19fc18c51e78c860b1a158c63302120ac223fc1030c5611fa8f2c7950f41478e16e81010c5a0ac28f0d1e1204a193c82a51e18c96194481450ffa1fa28f450f8491146543f687e90ff171d477e3158654818b032406281aaa3bb114424351db836e1ba41708356a3b326ec2148b84a31f02642d6918ea30f01448c35137837646c489b51d789b605468b48151004147562dc809b084144fe04a913ea35f04248d751d38f3e1eaa8e8c68122b5473e4dd8b85085a2d7a2bcc5790a0215ea3ccc1090c6606343cc82ae81df03940778020a39b114424551c7a38e056413451cb806e07ca8e3d00f238e09aa8e4c0d5035e05aa8d0d1a102d5471e2f684baa38b077c12482c682a30544073817ca387040c0c651c1830e0c628dfc24b215d46de08491b6a37b02fc13451bb823a12328dcc113091946de27183430c66092c15791b58f36205a8d6d1ad2367114436684baa363136c0cc9140a35f18cc15751ad88a212e424583e120e146ae00b80f8a3530f648d347198e3204ca8d3c6c30d8e469625e91a3833641e28d0c74d0f451c663a2871886370c6c25487a70f45467e0cd84bca33b1144847519b8eda086a8ccc70b0eed465e3d381490cfa063423c84a6a32b1d2c0b65193a21641a41e65191822204f28c7c39d084146361ac918b82da46263a687b0901716f412340ff8d02202a07ec0ff01fa09543c3870682a705440a98020a30f040409951858b2e460e398882ea30318f4370517f8bd21b82117c5a7045d45f62ae917b8f961d728bcc4bb0d9a122a8bbc14702d945d636a8236a2e7051c33f831aa0e713a483951718dd20d648b7c6a322db20c43d5516b81d604fa8b4c0f302f9459e0d08138a2cb1a041e884a8a2c70d5c3a38132a2c341bc162515f8d2612fa3a7c74f10c9457630886aea2b7053c25451598326068409d515782220b128aac5af0b99454e29e81fca2a3040c099514f8dd20d628a6c547075d452e0cd80aaa2930524263867d0951451e2909145a27a450e8558596a28306ec075817ca27f0f74038513982be1a4c25e511d8732108436a848ca22306cc3778358a2131ccc3d850e98c3e1aba86fc13f02220c1a41cc7b31071436617583528e8f1d1c3d850cf87820f0c10e50b78b4e08c2854c67d094d42860d08140a12f1de43aa509181ce008283fc70b0ea1204e0c68812a0db16b42105061837644da682c1bb22712c1e2d685cc93fb0e642464873823a19148478453058e032c1374871819617bc137486f8d42147c351486d811a41b2435c1cb160d21a61df911090cf073486c473980521ce242ec49520fd216e01390ce90af147c84b48558a3e4282427c1d120c11a1634290a890930d1c8844843a23a27f241bc34121bd206e0e390e89017138485b480986ca206a3ffc02f21211ed60e38d0483af071c0eb422f868e08ba112c1cb0449088e0e5822287230d941c8439786ca0e5a158c345056107ce0e481f283e307240f84231868e08c21eac36707a90ab61a282ac862f0d0c18b41db838e076a0eec1c703b909660e6825884af073412b435786820d5a1aac34106a90d4e1a08352889b0da4226439386ca0e4a1cac365072911261b4844888970da422544a989c212a239fc7b50e7d1ece3da87b28f4b1ed43d2479b8f6a1e6a0c6c80b031900fe405803e8e9b202c3a647d190161f423d3c80b0ffd1cce40587328e8f202c3a3400b8f4e002a3b2c7a70ec91cc63d387308e4b1e9c392478b8f4e1e2a385c8090e15201e40488068ff320243fc47db90121f6a397c8090e5d1f9e40487e68e1f20dc3874835906e20d23bfc8370efd1e3e427878e8fdb213c3f647c3909e1f0a418c85d10b51ff642e87fc8f3f21743cf480f90d2203a38bc8690e2d1fae43487ea8f9f21a43e7479d90d21e723c8c8690f21042e418810a907720c44214805906220123fbc8310fed200e42488028faf21243eb47c790921f1a395c8490e551fce42b87f28fab215c3ea475790aa1d5a37ec8550df91f7e42a87de8d8321bc360481790e61b0240ac86b0d81204e43886c0902321b4360480f90ce1b022eec83b0bb913fe40984fe901b204427f4759901e13fa3abc80d09fd1d5640b84fe8ea3205427f418d8eae063239fc75903191c663aa818c8e2f1d440c6410b8e7e042a01fc719007d1c5638a803e8e1f1c5c01f400b8e1e002a385c70b00151c1e383800a8e071c0c00546fd8dfa002a18cc34306310c6e1a1831a8957138425544a789c2129a23fc4e308fd1206271848088271394209505f8862417a1e9c36707a50f5e1b383d6889f0da4227459589ce1652878c4e921e1)) (q (ReplayFast.packedGroup 6 0x15d42bd850b0a6e09bc18f90d0894b0ffc2c0852100ce071c5f78bf306d21c9c398872f20ee20bc3b192af07ae164c2cb92b1094612942de86e70b3e43cc71d857510b214ac40785d50ea1421e0338581210d4b46137831125a14b4e29d83aca5a348cc6f852cfa11644f2966c3ab1b894b2e206840f25930eb46e252c7875e36ba3c4c7e70f114b1637a866b25871b542e652c18c961262958c51d03ba076413d8281040e38047088ddf05664ac428581fea4f3146493c92bfa2f6076295ec4050b86164a040c405014a020295dc06707fe01f2957c0670b024aba95cc29104de0c449198da8a56f0c449198dbea56b0acc0ff51cb8a62472a959c52f077e1572941c3c525054ac6139828104da0acc70852af87fe0f52956c2b304d94aae873913ca55300541f752a790160d341a48207040a0c1c3338be2a54b4a7432a41e984aa43343ad41e78392079c0f4907ea547453c38b87a8a31b06cc8c652a18172176c227529f8252017294ec7b310a54a6e1a6834906094a6641d882aa52f1bb432a88530f660d5a94ac6ed06ad4a4e251844ea5231bf439a528f8c0a44bc06f528d8eca1ffa945c50b0a0a15da944c34b069a179414a826a80af00dc0938056a50f09142ba52858c9a1812941c5c30ab54a062c18854a4ff128c1eb527da156164a93cc52f0b8649e293dc34f0692091a93cc3b70ab549de02d910d0ab5428e03290a2a4eb1cbc84f4cd98b063362939c52f0ab549c6416872f24b9202e405926f8dba1b2c936c34f069243042e68246a4d71ddc3979234a1db0d3c1a490c1048d320e05980dc98e702c40598c73248e320a84bc28303b516162c2909721d949a608191df24cf166409852658b7a156a5dcc5d31771486690c8a78a4c700e402e52618a1e188a915c1212455497e13582690a16005c100525d80ca01f292dd17b0ab549662c18756a4a7494c5b6480b9876202a92bc00d06f949562c283d4a4a72ddc24a8a28a4a302c413f8cc7249f44bc42d4cc78a3609fc663524d872e13d4226524b8fca1ef28bec51d22fa1ed2924c52304fa076a920c495136921a628d864b10d148ee272808b031948b602e921d8e021d740ec521b8c3a19aa8f1c0b104f648b2663c5d32485330e2918d8080eb1d6c3b186fd0e7601d406f4cbba0ba2d54214899e99471b4c0ce846718d711b425d4c3b869a0d3c8854c038ade19aa405ccc31806490463591e31976328c61d880b04e644f43af871110aa0a8c66351e3994611bc61d50878eb61d8c3af90770e5e1c4484383d4996f46240b54cb3825a0172656c52f0721329e052805a994732cc90e875b219a1d8441d880b04e631ac01787630e76037c06e921b194632dc6634ca3994606cc40582732476181c30286e905de0d5c65687ad05221e5465391e304a9486e635921b1976148c2368cc6a43b31ac017880b04e648740ee521b98d6071c65b8cc70ffe32dc663923b101609cc3b0883b249132de6598c6b005e202c1398cb719860a7c2908cad0256486a924c8571985490e32586048c031d8441d8600994731ac90e9243198e31ac4058273194600bc0ee87630e7632cc06e880b053e32b40958cb6a48748ec635880b04e6328c01781dd0ec220ec3b1873b2486492291dc5d32476329a924cca3196631ac017880b04e60d341a4860501ba4924581836b196e125c5804cb3816602c46599247194d492640582730c0a31ac01780dd24920b74656524998d600bc4058273069a0d2430280dd0c9204841865243a486300a923c34b069a491606585ef04e1490e2028cc2a4770d2c1a685cf0ba209c40658cb29947300c61d880b1986490463582a3198e148c14b8ca704e644f491d92430ebe1a743888593194644f43b1872f0eb61dc401690db2202019491a83130b4201f40d8884902d61d343c05243a48231ac4058273227a48ec8a152418b06328a2c8c7110b2148fe0eb923da46201f291dc40708de32ea91cc0dd225e181291bc5e504d548d6032807ea467160c88052318e561d7a56fc5d315bd48be3258afca45b037484487b4a45719241845229877e14bc01c8396a44f00bc06e908903b5484e238866ea4231b2c36c8672a41b14ec1d7520b8bb602e42264cbf8256037256fcadf03b52ee641d860490170d2c1a68349242231ac4058ca704d6403c8de920b0bca32cc61d8ae114f2331c40d812105d648a2405cc6b24221b2c1a686d90692202c663827d15c229e45dc8cad05da19bc57e4bb9869a0d24635880b198e09f42e99227060e19245dc802924452b7e3028ac990761d82405cc6b244e0d341a48ac904ea484c6568305060e04843248667177232fc014920d03b20d3c1a4880a95930d34908834f15920d2c56f8c6b244e300c6618ca3005a44f4110821f0ec61d7c39787112456101c2368cbaa4570d2c1a4859700fe1a5c0b0833ea4530c14656522798d648762908cc2a4370374842876103b9485e2e98604a4230d341a4921b060a31ac90b86492422068c1a58195177204ec01491bd194e487465f8667198e489629185d324471814910c847243f1d940ee521d98d600a465b834d0692486c1828121242e1924908834f0a3a0f1c10987b510171d8c3ae87230f96017c2b0809f1015486e65692110692486c1698aeaa43748445405219a4320b4c16c89eaa433274c16a8a7aa42f) (ReplayFast.packedGroup 6 0x1d843ef883b089a181423a8db308ee192c6d7920d1b6d041e07f85230ba200c401181071b5a0a0c0ee8761107607ac3024107801e00c403a80b701fe148c2e8837706e60dec01180130022003408381d90eb61dc43ef844d08ea36cc23b8daf075e142c100410797622eb40f685150bda4ad40838da683db148c2e883690a1607b41f88db1052214ac28581c704de0c442c28da883db1744250844f0fd21de410040b781fe148c0e380750ba20ddc1b9837b0062008c008800f001a0da400480b9016602dc6d581ed0e4e1d6c41281dd03b209cc1418dad07060fbc1f890951b720e24285852b25721dcc40685831b510e265d88bad071236dc10392b51b4d0e262ba85770b5a43421c1c52303ba0a0c6d6827303b236c41c18db8870f14f495a438397622eb42c083ff257621542c9807f036216f40b5857b0e9636dc1ad87ab0aaa444459641ed801e00c403a80b3017236ac00480ff0a46071c2e8837706e60044006836908821dc483b87df03da0a0c6d68db92572142c2f4838707e236c42c083ff255e0f5c3ab840d088a0eb46d7848707062d321c3c5d106e600c400684a1089211d41d78daf08ee36ca0f6c5d10a46008c01880b303ba1d8441d860503da07ac6d641ed802200c405980b91b561dc40f68201a57236e20f6c0310ba2148c01181dd0ec220ec302837306f6142c32482011b6507ae3278db280eb03fc2e8837306f600c401180110afa14242878075017202cc6d58da50a4607ac3ad87610ee220ec6d981ed0c0a1924100c64b0aee36da0f6c27304de0c448808da883d7148c5d88bad0a1e14240ee8273050609bc1368dad063e0acc6d381d9020f081c6db85770aea1724868407581fe0804287857d0ba20dcc0188023002200341b480751b4a36c40e3852300ce041c3ad81dd04e61764141826f04da36b418882b31b52369c88081d90b0a1ddc0f5870a820f14242be83690fbe1d5c37e844d08ea0e3c963407581fe0804284857d0ba20dcc00680751b8e019c2ea87e30f8e0fe496583d480eb03fc291807504fe07342be85d100460da43ff881b0eb61d8c3b090cd0fbe1d5c39d883b04aa113484986070c0a0b743c281650dca14bc42e4075820e07b438a928d0e2a148c143810703da0804284857d0ba20ddc1b98023001a0da43f488470eaa11343028475075e1e141c78389070e1ffc03a8b4b0b62106a3c2c373001a142423a83af1c2e125440d4715820e373a314c06707fa49fa2eac373001a11342ea8dc883db071c6e74107820e07b40e38dbe83db147c2be85d106d218a40f687568c53041c3ad87ff1b7d07b60838023040214242e88373001a0da43ef844d08ea0ebc0f686fd071e3714709838587fe147c84387fe83db019c6f341078046147c2be85d106d2072c0f681070ead07b603281cb0046147c287857d0ba20dcc008800d0eb61ffc6e0878522020c441378273052207b46e1410780ca072c3b89101020e088a100c50f0afa17441b9837b0062008c008800d06d20e1410082490c5236946e78dbf0166147c0e580650f0a4404111831104de0a446e181ed020e1d5a0f6c0311b4a008c39a80dd02563722083c3690fbe1bf4227844d020e02240f6838f215e1e7c38a4629840209240068011004600c41bd8373070a15f42e88369038e148c40081dd016602dc3ad8761175e2eac6dc8da90ee21d5c41d90db2202181c30285a50cfe1b943148e25902a2fbe3cf8318840300c41008801017202cc6d548018a460034008802300620dec1b983850ba207743b0883b0c0a181c37281c70afa0da43ad87570fbe1424227844d09c211d433e83af10022fbc6f284771bd12fbe31881c700ca436c37e83470b4a041c04481ed071e1c3c36048019bde3874032838f0df908060068011004600c41bd8373070a14242be85d106d236946e78dbf1b8202cc28f81cb00ca1e1411182271b92175422687e90fca1e2c00584ff04aa07b415382011b79175623a84770ba91e16284857d06d21ddc3b987e70e1620342268475071e175239fc2570f0a48ca1c2c3850bb3176413e827f1b4917666d582871b810e16139850f0a1217441b4826f04da0c441a583851b4a373c6df80b3050a072c03292331b861ddc15987e70e1636f4226803d08ea17561d78dc4870b16242c385090afa071c143852305062ec46dc8da91b5a48cc15987731b4e203429885d91b6d03fe1bb837306f600c40118011001e00346dd8dd117ea2fc41c28e251c7a03fc3ad913d256209cc13d82811c763804708857b0baa14242c385890bb117565f88bf507de0fc42d6909521a215dc285853904de172c84c40ff806236ec0598dd11c7a0e1471283770022003c3b887df01fe09cc13d8e010baa0fc4250844f0b9e4b422eac50f25a10496188923281ff1f7c3b88023006236ec0598dd11c7a0e140e38bef17e60da496792ab02ca058c0b38e31024a37c4032923321b61bf4044818d0e7e1e8c40085d501fe113a1c2c3851c79176686885768bab17642ed8318870b00c46dd8dd106e60dec0118011001a148471884a5070a44f2252c3ff210d0e1603383ff0a4202cc252807f01aa0a04708827b1c0209cc2c081c717e22fd41b492b11c7615ec2de8593104a20b483b86fd0ff24abc20685d50aee0eb43248e1f070a12722eac53d0a76377c01e8e1e8af7))) (q (q (ReplayFast.packedGroup 6 0x1cbc388807f00c20fcc2be92bc971700b45bfc85d177d2d2e05f80f89353460c84f485d8a3a429a400c4e909d600e401b84459a4e44b466243fb87f611bc22247cd8a6214bc227cc6d225a31ea222c3fb1896111422186c90dae113c2368c6918aa19ac325846110ba11dc627444f87763152223c461189d111662583fb088631242228c6509d613a48968c3d176200dc106802508c2313c0e4806706ce1f3428c8581088e206494144478dfa111c3ab444588861b2436b84e718aa11b4634866b0c962e521fdc3fb089e31642228c4a8f9b13a427585310a5e30f48968c48888b0ff463484430d921b5c62a866b0c9611141e38bb0889f0fec3e68b4b089e0ff423484430d921b5c335880108d226a42518445078e2f524d4c4e7172920062738d3f09462e52227c7cd07f62d2c1fe8469088620043258d3f0946113c0d4819709ce2f7405580a51351113e25181a9032e139c1b5844f17ba02ac052899c889f110c2ab844e900313a42738d6b1aa6128c5c4880116e52dbe5b7864d0c96342a5b7cd6b0ca2345a5a5c4431a722dbc5a5864b1a612dbe36486d70cd52d2e2218d3108060f04222cb5f06d62dda1c5c44507161bf2596c4e909d632e48968d1e91fb13a42758ccb225a34aa1c7c4e909ce0e3a431c0bf04dd1f361fd8d3300ce1f342218d790a361b2436b84691a8619ac6ac864b10c60f1c5f048638f920d9c27484e709d6217423b8d21225a32f45f081c9006e08342ae88190dfa11145ca485d89d2139c2758b8b16b22dfc1b583d116dd1f360128be08f9313a427585310a5e18a665e912d1a410fee0cb819f08e23164625817d18ca0fec2338c4e87f7160425186290f9a1f2483b87790fca20949508c430a5231042f284430a321b2436b923307f60c4434b829904d6188c19f82fb0ce50a6e2f280bf053609ba423c4e916ad110e4238d5f088611c462f812917cd211e36486d71abe19ac5f38c29088606a42748197015602940f6481b86d62692406c2f110b920061b5849116b51e16287845e8e971cb484280d8888730a464a874b18be35fc221840708de35ba221c4430e96317c075874b18be35fc2908cdb0b06200439387310e5e1dc441787632466165c89e83110f092006016925d014a2f9a3c2c2730d2e0cfc1ad8d13050609d46c28cf5017e1dde2f2826e8e97033c22185e9834a065c09d44b188121372221cd5f0eee17a425884e909d611bc236846108120dac62f8d850e9635246148d7f1a6a110c1b4844508ee00ac03385810a3e348c89683a9075633042958033039241fa221c4e909ce110c2e98d49219233d23bbc6db0d9217343bb8a29084e28ea3bbc4eb145d1d2e2738a388bd335bc27385e90e16065c0cf817d08e21d2a3b9d16d0d3d1d2e6b78d850e961a746bf474b8bd228fa38ac4e909ce432233ac4e909ce13ac1d483ab0a1200541f945e98bd219d436886c90d5e0cd430b830e8ceb19d42f4470da25e181a33ac6d10d920a7c35745e98bd21b4436486af0d921b5c2f4866d1b0a19d451f89f10bf628f233acd6f09ce1c2c0cb819f01ea05f22f4cd6f09ce17a44f886750c421c2e4e68a39098e28fa33ac5e913e2344c0d286d705320cbc1618a0f13f60b5c30e8a3c8bd312c464a8d13034a13a436b84eb050209d462f8cf520c6357c23582c5225a352423b8d22845f022c11745d5858a09aa258c4b10db61b242e645858e561c7a2bdc46f027513fe3958702896306a4274819709d62df45c6842f015626d2254c6ef06a912868b686a080bf487402f444f89d2113c23ac4911579113e6af83d7878a2f721eac64909d243f21c7c0c108bd0e3615983048713125457b438584820c3a1c1c28703b50d76607912d1809095e13f90ae840301248a6418f8dea19ca07fc6f30ce902de05885d304fe037486b825680eb063c8a5403b8076372401d80311b4a03fc03a8201050a370c2ec827301662ecc5db85d106ee0044007844108e602dc6e383ef07e2128425884d3095e134422787e90ef20d7495b8dce86bb09a419f82b7056a0d741af81ab08321b8205bc0311b4a02cc2e88373004600341b48067016e1fa43f187e50f8e373c28f8581255e0e0c0e58dbe87071034005838309fd02de0188da50402176413980b30ba200441b4844d016e175423b8dbd0a1614ac6e281c904de14ec1888dcd1b7e146c2c242018062369405985d106ee0dcc007800d1b9e08043f3870d089e1134250847507e2371c6e492af08ee103496642019b9e147c0188da5016617441bb83730046003c0068369108a18146e481071b9a08046e38385089a175423b853b1b890e161ff858100ce1fa43f187e50e7a1f1c06e92af092e103447e87070ea20e0e295838d2591080605985d107e2128422787e90e7a037424b840516a107b692089ba820f146c92140b780623694059844d0baa11dc2a38dc4807701d407f80b7020e00ec14385230ba20ddc011800f227a1d6c3b187610fbe20ec2278605094207ac1f881c7070a388201dc023016e03fc2918107050e071c2e883690ffe206c3ad87630ec21f7c39d883b089e113484986070c0a1384081816502c6059c372867d03d618ac351885f10c61fb43d384810952019c385803b17ae06320f5c73b0fce037424a844c820f02dc07f85230ba20dcc0188023001a041c2ec81dd0eb6) (ReplayFast.packedGroup 6 0x1e662718798a50b146c94250c38372430a5c5c51f1715015e1048056a50714649414081804a0202953c5192579478e01791e2a30f06d48c3486784fe219a6bfc51d1afd48ee01681d89a6b00bc69a4d4984fe352207fc34b01fd0a8615092a6a3970d1c91d5165829e45928b4c4db22d143a626c90e8a1b306d486c50b5868e42d28a7c20d239533060d9914e8fff071c3ff4b5996b23302965c0650b06088a964c3dd012a10728ddc64523754b1e29b85390dc14ade26992b6a57318b415752b788a24ac2949d29316b5480e9219202a563055425d5293936e10b45c0528d85020a146e8527f808e0eaa92cc199032205f2921d243085a10dc5c15243936210ac4dc52418b0e0fca917c53f0759487602181aaa0bb41744d5842d16cd47de8fb89b9086226aa8fbc43708662dd28f8cb3f085a2cba8b6cb11085a2c228a6c08b0b4e104a861c353218621228a5c1bd011e06aa897c3b91ec507c629881f09de33bc413e827b1e193bc677882871fdd43f687e8ffd050e3bd287ec27d04f63c8a688c80b040e080c68850f3a2fe09ba86bc1b70261227e44f8514a14f06cc0dc81b7125d200e40187e2a12b092c1464d5f8b62145260bc6c70d9e1aba602c6f10cd529760de814294b718743384a1b836645da12ac5d304a90ff6143827f18e90e2e27c8365032e067c27384eb0a96119c50d8c1d1a7e0fec01580cf08da05f46ac8167180a357c1fe8d3107da33540308d650396101c03f8a5d14b60e2c39343fd89460ff452e4c058a960fec6ac8167076e301250dc467182e286c2368d42943711c427c847708da152c5fd84f90776305c84a81a509d2065c09d8be102520dac50d509588da308c2748b6d197f10146ba4c1789f20eec2748197033e139c2608c1708ee32fc238817d1abe2db42628b889abf13a45344cbf88ee13a465f4c178982119c0cb819f0a96305c1fd80cf02fa033c0b381a5032e04ec6af8bd4a11702cc949508788ee482a83dc0b3016233a2709c4e909ce178c22f4dc78bca188a6d8c02f2116076a6d5c27b17851fae3f5884a9a6b0a040ed4ca5853e41d25accb59197130161b58a5896b3152c6528b5907f63012662c4c714d1329627c836506ba152c65281cb180a0fec69a8cc50a32160c2368461199632d405984770ba247dc2264d358a9630141fd80cf197a065c0cf8c0502fa059c69a4d5f8252273269ac40306d6297a5acc4f90776033c0cb819f16b232f4602817d02ce29625acc4f907761b2427486d70a9611b43358d3516b2118423b8cb49a9302c42e9907b198d34d6665864b1971344e1ad8306997f0dac5ab4bd7884e2aea27cc4f9089d21761ad838c889f13a4275844e89f3152c6af84f916591f36014885c8f930acc18345e9a11235ba27ccd0f0252084c0678197034a04ec4f044f78052208c3b2885c888b02cc65f435d8a6214bc687835d04261f321aec5310a5e0d746a485e90a961f3413d827d0f922fea1aecbd70a5e14c40d286c9032e1b5c2a5835d19be0504339812d1a690d765eb852f0a62069436481970dae152c22280cf025204ec1ae88fd0cd6192c4f1435d8bca14c429787151a4611140598bd70252009c2f4827309ee13e429584e909d636ac89690d31a2600cc38d835d0dfa01946524dab99620acc13680172569111629785310a962fec22287c988e223f2222c54b0f9a00a42228bfb17ae13b427a864b03b21d8441d8b8b0f91352627484eb1a9117a629785310bd22cb26bfc21303b533d600b81fe8bd336ac29785311afe23f43258cf50dae152c364866b0bd22fec0788a3c8bd336ac29785311afe23f432586d70a961b2433580cf0bd228f26d5cdab0a6214bc2a58d5e9b5714bc2988daa9aff14bc298854b1afe317c6d5c1291a1d35fe6bf87cc9b0b1c0439b4d7f8a6214bc68783c709da152c014821303b61d8c39d872300ba001c62f8d6f805e03726afc3fb06b91f2623787c89a93338c8968caa9a6b194451e4d2389d213ac65a912d1a35344e27484eb0752434c1d9803300b9343e27484eb179644b45dd4cf58be614bc29886c90dae152c335922f1659337e27484eb1a0244b4657435d89d213ac1ae4cdb806e48b2653c20704262eea3e6c4e909d61f3264ac03723e10e261c489f098bf11c45fdc3fb17f5310662790c9188530a60e5851924b12f9e136832096ff04c43a3835687f70fec61c8b7f07f6110c638846f192211a46438c8b17ce11c46504be78a32192c2e8928125322e2a5ebc5310a5e2cb25c5c69d0bfd2dfe1fd8c9a9003174430243fb87f6110c5bf8800888b13a427585310a5e1112400cb8b005a2fb4400821310ba1d8c3918ca6977f006c07c4b8b876619d469383bb1ac91ce601b873896ff2dfc1fd8bbf09ce13ac1f5850907da005422185830a3a2f5c5c5875e97af160c016851d03b2217410392bd00ca20943b88223044e07f45dd4bbf87ea2dfc2c1802d088614745df92350e6220bc95e4bbf87f62dfc20483f50b06019401684430a3a1b6c36485cd0b864af4412882d105e1dc43978765044649740ec8227013e0844123833506b6343c5df8b9a97570d6c1234b8b8e224af25bfc3fb188200b466f8443175611bc66b8b8b0db61b242e685c3177e13bc417876516fd2efe27384c717252eae203846f19ad2e2e016851d09ce13ac5c587630ebe)) (q (ReplayFast.packedGroup 6 0x2403d4bd795862f5c55953b9a7722aa29f3c2ed14792c669f582d305da2c629edd3e727b6084c1028faca80715040fd53eda7da4dc2582cb0505b2283a9cfd39f168d500654a8aab05ae2a129ffca9515560bbc4ec47098a3a0efc01c8708a7fb367c1058d90950f276c54b82d5150d4fee078813ea7f32adc54b82d7150d4fde9fc8f5b27ee373a9fcd3f927ee080c6ee53f99c1e08147d053f7841e082479a53f59c5a375c1038dc8a55702c495553f3a1b637a29f8ce2f1f5208147ba4ea3880a0fdc75150f7a1ba43dc96553d7a7ae3ecc7bf82051c714f5e9eb8dcf040e37729ebc21327ad4fbe70483c520314fb641c939aa7d72d1c16d8b04a7d32a7454482d7158949562158aba80d701ac92a53e79bb2372c1038e32a7cb398c1028e72a7c7083c1028fa2a7c3082479b507f807a41fa9efcd91040e367a9eece63041a394a9edcf79041a3cc29ecc9db156e0bbc54b53d79e6a08347bf53d590761dd2382c02900b21c140ee53d38a3a41529e5d3d11bb637346de820b1b85376e9e582110406376a9e5d3cb1c194f469e882150412083c79953d1a79e3cac1068f58a79f084c1028f9ea79b15040fe53cb840e37529e4c20722f937de2e885d31bed4f1e9678f8ea76b08149da53c58ba6181a9e1cded040e374a9e0c5d10c0d4efe078813aa77b38247aa82051f39416e82d8b5088eb11d456253bb861a0a4498853b993c2125c56253b7a76e08341098f26a76f3d041028f8ca76b00dc38453b39d8e049c7aa470980521c240ed53b1882a42fa736c039006e39b291fc065247d4ebe29081daa72f160c032918500f94d569cb9354a75b2d1459b8431165d4eae0a3918ca01b3a641fc900c8caf1bb432b8356a75318ac9b0505ba0b62d729d3ca5914362c729d2c1b711414e8e5979301a6022d129d0c51d25e94e7e5a08495141d2c5e58b82d514754e7641a85c6a7371bbc2e35399832206840555397836e06cc4e6474f8cfe051c3a786a2a72b473426e539397322e142158b5e8f271e4c95c47a5868618b4168824b102e1e6c3d29391a5724e3e0c28318a71b1344357538b82aa450232bd29d0cad4e2694e92daa70f1e7c8f44bef807a07ca5bfc49516fd1e4e5f78792a70b1634900538388522e0a9c0c5fb0dca06e4171883723bf4a748ef5107a20e4b6a9bfc1b7035e253a9beccbb20ba2662984c32526114dee31682d726c14de61d2804aa6ef06cc9b051f1a3e2264a994c6d52652357a9bacdc907723d7a56cc49515b13a7674e83bf1d55457636786c722b94c6e016931aa6e7287c2158a2e9e3b3c747bc827b1fed4dc63778356a6df2e6451d849517194db629f83b0a6d73b3413f8f50a6d3024420e53678dda2d129b2c27d1ded4d8e2138a62a6c31bb496f535f811e012a38ec0290e394b8637692e0a6bb00a438481d6a05b11542454e17a05a0f141db8e16a05b38b41dc902ca6b746ec87f53598a7e0ea298bd31714514d5e8159045077e38aa9aaca0f035e29525bfc10316fd017e290805ea6a72d1459f8427166d4d4626484c716e54d0630f8c1682d306cc9a0918902d1116e36786d50be2116c010534f86420cfa9a6c58707dd4d2e02183aca64b047499282c6a693133c25b531581aa06bc37285fb26291fbe3f787b0a4cf499c32c50d789a6435a9a3c1e105614d1636386d518054d0e29b8574a68306cc1ab413181aa06bc1ab87ad0f621d143a68130a62b04043169314a67f0b8457e51cb828e472a99ec4d121654cee16182c1023207f299cc6cf0d8e136435753378d9e1b541339331a6620b1a952c2ef23b617ec952533588a6122a999c467090d4cc60cc8320a65f115c1ec84b6a5e7073c0e882c082634bcc098532d8a6e15ca8d0d1e9028e4682995c5370ae14ca61cc87069abf16d46af50d788ae4ac22ccc59921ad2dfe0db80d516fd4c9e245848702360eb2992c1d10bde1452991d08f06094c86847830ca63f09fc7a5531d808e0b1a98dc52103b14c66838848c8cb7114c87846578cb61acc32b470788a6121a085c10b0e0d441e35b9106a62f2d4424b8b768e9f1d3c0b5530b909a20c42fd930a89ff13fc03f5315a4ce1952989cad308522b5a988c11d058d4c3e36386d50cd54c3613e8e44a60f0bec33650fd836a25b27a4d0fd1e924c1c7c052e382e24b8a985c69f0d6e1952984c27105494c1e13f82871e9d46d61a28633236a0ac2982cdcd04fa37f2981cb5d092e2e623a0c7410265120631584809e9343f47654ef19de23d22980c42b167d017e014805e9c4738e471183ff1b3d4bfe01487cd077e00e438452fd8266166432a52fb823a0b122c8c5910ebd4be6769827d1dbd4b7606392dca5ef06cc41b47fd8ffa1eaa97ac02d24ba48c40ec45d981aa04ba0b8c5d91b7609ec700416f82de05fc0b852f3830a05aa917d187009216e491752f185e22842977c04503fd458e0db9162a5db09fc75f4f499ece3b1413f8f48a5d721c416352e988aa0082973c4d50d5d4b960af8320a30f01240fe48518c5a21448c352e38bb23742970c1b725bf0d5c94e8658a5bb0c7413752db8dca17ec32a52d99d7a1efe13f8f288ed31da43df8828a2a312548a852d7817e09b296ac64d209d0316062845ea5a3030c13652cf81620952966c84b0ca921b60cd886ca57b00b496752ab805a4aaa934c49524d1) (q (ReplayFast.packedGroup 6 0x31341438c84899b355c1e08b4c8877127c3fd85c309ca10ec1e084cd0ff610142008461184110ee3fd843b08022d3a21dcc1b17b6127c3fd843b0fb220146198b4f88c2355a21dc4e5078a10ea3fac09900411f5e3eb87f4969b355c6a08cc90f76112221dc0a508751fee6b18beb093e13cc271864b09321fc43ef84491a9a1fec3b2846918c6327c64c47db89ca13842718b8907322e02004c00900f11f4e142928480f701ec29384f30e9335741e18be489e70f041e28bda80f7127c03d8c26899b10e43ec87f7199110fe37a85cc81031bd4a20407b8102170c6168c99005a1f4c0b0851709c62fac6b182130c9601ec2018d730e921d8c3fc849880f70294272843b0fba1c943989465000a01ea040c7d30a2e139421f84390fb620840408c9917d6358c109864b0ac1020627284390fb220143ee873102c202042668b4c810305845a784f301022ed25a7cbff169e345221fc43f080a10045ff8d1518422d3e143817b17f110fe2728c99185a100c6b987490ec61f6c67c843e8e931d24143817b18c5133627084f3099a30825a6c4e11932323c266c69d09991f4e2728b4d19322ffc2e1840508721f4c3ec9077100a319c63f837116a210246198c8e969b32b461684e109c60dc41ba8d250fbe112460a8461184210045a68451169d349627187f12582306a68acba70052084c9d7875d0f9615843258c1a995b145c2798cad080635cc68a8749050e11bc6314d158a2e13cc65684031ae61d6c3ef846108923532656c51709e6139465687630fb63452656c51709e6139465687d31a2b10ec67cc0a517d532b628b802d1ad234545d185050a02137c3db9077195a319c6928d370e9209cc143827d18c633e401880bf25ba02ec1b88827882e4d2a279c4e50b86101421c87dd0faa1f6c3b28827104244f42c984ef09e617ec2ac4c278a4e309c1ba8d769afb11bc62e4d778a4e35f4202837116a135a610890969a5341c42444cc989c64b0264fc2871afd319e27284e128d511262e884e109c61122401c4e109c617446198803089130ce27084cb8d3a132a5f9c4e30252126ca3387bb8fbe1fc224fc49f1b121014619449fa8d2327c6338bf3093e1f643fb84e31ad204a424d449f893e35dc6c1449f97e651a4272849f0f761f5c21d80a51865127e5f9946909ca138c950852717e651a464f8c6709ca138ca3685bd08721f643fb849f224615dc664853b105234a224fc4e30c9235a4094849ea8db51b42ba853b1a5132b627284e3195951be1088d34a8db139427183910a5615d2a35c06707a5519e27084e30166112a950c3cb254135de2728d69078210e42e18d88993f11bc64f4d518f6e48a264fc469193e47bc6bb84e116e611a464f91ef06d62fcc270946716b533f631c90f0993f11a46a88d891866327c67e9469a8ce2fca67ecd7709ca10ec0528bf2993f1f4c3ee87df0eca33f4139913d193d4a866948039072533f627084e30896112495080ad0b9e09bc67e4d779866100c2378d76a8cf0f0c6b440698ee201a4112814b0df95196012805aa8c710bc57a546199762d42a2fc34d0c761b82428c49710a120360da804f1019516e024945aa8bb15a42b1851492c3258402889d292ff27b4027897ea8b7151c1d6493580aa014c49a54598c821232a2bc3bd1de1515628485030aed514e8bf826aa447148c91154519486013c4e4544f84961e628fec14923f9179e2f585e70dc12a8631e86e10bd6123a50bc53d03fd266650b8999009e2a82a26c5e10bbe1b828efc1b90dda477c1ab532f8d164cba3c4c5d3017209543c4844ca89715bc2e650b781ce03cc04b4d0b811642da683cd0b1a0e06aa424c5a703c22122a24c6370c6a1452a23c62b092a1962a22c3010af1510e17e9156a88318e4335543f8c7227f61cc89fd287b0684210543b8ade063a957d2bb21064aba240c103092a1202a1cc5670ada1a0aa1bc6f10d5d50d671f827f1cad4bb69768f38a86700741f84d5b901632241038d5aa86318e424651b7859646daa17c5430dc150b69638570a85743bc0be5429839e08da8bad175058d509e02183aaa84b06e41ac50aba46248d2844d0ab0e25035e84480d68caf06e432b54238aa219629c7c3af008641e23c9c58907d5060624681ec82ff06040bf8792855f1eb43d487950f3a4e3c15754218d861b34337541f8aca15ac34152eb823a46ec847918725d541362b485630d050386088830e81b70e2c221400381c2000c06d5031a09a0efc818541d85d60b4c4fd540194aa2d242638b42a7f32b0456384c71491015e0138056a6ff06d49bf53358c7a4cd29b3c6eb26cd1c1e31e87069aff00a46bf50d78d16435a32dc63d0cb54bee32292faa30f151c8c3519789c2465a0f5c0b303d503f608080fc961f4fe4587940116752c3e16982ed161d500616d8b02a7b35004585cb0b05b60bb4580522f8a8248ba23ac47515512c2e58582d316613a3e20283f71d1d28ae9ec941d14562ceaa0ec2ed05e2282a515c2eb1455506e49294199142125448c54178a6e149c2ba54158436504e3b687aca823161c1f55325a64a423aa07cac5157a12544f053a1a7423f5aa06c77b2169502e1cc91ba970b12545c2505fa0be10945ba540988622b0a212d05f084a2e0a099c1330e8f1d1c1a954078d9e1b542479405833212ea9f5c16701be) (ReplayFast.packedGroup 6 0x10e627184511232116422b837308c2357c5f5842107ca1fd20c0c7fb075a0ecc1e9843900f6127c27284e310060f2c0c08bdb1a7a1f5c68e418189c61fec1d6807b08720f4c24f880307961f1c1b58b6d076613940c087e108922f4c68c803907261ef43fb849b025231342378d41080235320c0c4e30ff60eb403d843907a6127c40183cb0f8e0dac5b683b30fe6126424d864908b616d429c856508422e340d08091086a060222dc4e312320f2c3458b4d0c920dcc271891907960f8c1f2851508b6463c2b9445b89c62464010815921664cf42378b910bf62bdc131845b287a0332401c3b309c635741e68be51a8e2fcc1cc839d0736317448c868b08de00c45da84bb07ca1d223fdc3ad07a610e403d84e509c62df448987fb076611441b983e9073e0f2c3458d5d17ca351c25b8bf31af91fee272891309c62df41d683b307a610e403d845106e60fa41d0839f07961a2c6ae8be51a8e2fcc62e846f097601bc3a4c15900411c1e11d8ad688a70c0409f43e988a21c1c8ee84890d9a19040cc90710a2a0fa425f43ad89ca114c5aa83ad09091176345845d0a2a0f7c25b4485890a0ed41e18bc8890b34741dc8bda88bb11743fd43ad89ca114c5aa84e316fa1d2424283ad0ff718f49934749887214ec3a443ad89ca114c48984e316fa0f4c03d83ad0d161454006848506fa0f7c9a4448588a20f4a229c3d308a6114424247e3a8b214523edc5ad268512162718b5707a612141ec87fb087201ec3f18d5d0a761f6a3fdc4e317fd1f8e1e9848507b2138c5ab845307861f8c2308bea8fc70f4c24283d909c62d5c21c807b0fc61f6e1d780430fb51f8e29d8be4890b138c3f18b5688a70f4c271845316ae12141ec87e390062db2242c4e308a62d5c1e9807b090a12fc0cd87db907e41e2242c3d3176a138c2298b570d9e41e404889b50866207a229c3d30f8e114c36a86cf082a47e424544538f8e0e8c1e9807b0fb6068483c83d9090a114c345448587a61f6c0d0907907b210e403d84851aba0df40098be507861f8a242c7c70fb612141e981a120f20f6403d87fb10a21f8e1ec8b510226287c3f192b7273229644cf807718362fe40948ba690a3137c0d186e12732172c8fb47fb80f6114a3edc7c707460f4c03d848b0d9a18f420b907907c60f6428a845380260df220bc19b082e12fa1e9c43900f6139427084e308a62e245c083d30f8e1f6c1d18b5b18a61fec5d7848b01221b1431c89b7086e2142629c4e108a6138c5c484e517021f1c3ed83a3087201ec36a86c70b5a13cc2ba866a975f138422984e3171213945c087c70fb62d6c1d183d3124210e403d90790ff6122c362863d0c7214541ed8b73086221466428b928ff7138449084e3171213945c083a30d061f6c5ad84df0346044c24290d514721b845ca84970de615c46ae47c78912121c0d086d508410f4e270892109ca2e042718b8908a601ec1e987db265250f424444f389c22e545ad84e51702138c5c486d50b5a43c49958a39092e35721e9c49f08a613845cb843909c62e248478b1516b60f4c5ca85fb15f21f1c23984e5170213cc5b984dd086629744db44f388a611cc20484f28f8f138406780f114720b743fd44f389c20f4c5ca8b5b08a6138c5c4908f162a13945c084390d6a13cc24586d520f2064c048813b136e28e416e885089e70f4c2708b5b09ca2e0403d81a120f213cc63343d389c2138c5c484530c72122c1e980cf08e62ebc20487c6975f13845ad8b7308664e644db43d388a613842718b890c72122c5ad892109ca2e0403d83d307861f1c5d787e3a11a00c41ee90708f8f13842718b8909ca2e042298639090e0e8c24581a100f641e436385ad0aea51021e9c4e108a6138c5c48639091624842728b8100f6127c69e8c5308921f8c3e384e509c242341bb83f520e201841ee83d31a5d32b68b78356993f46241ab4c99a8661452642c5770b991fee24b87fa98ff0e6c2da842098cf10e43a44c638b5a4134370445389ca13842718b891702318c5ad8c67074a114c0488095136e10cc5b984e11242138c5c4837725d1114e2708c6316b6114c5b9843108662e4c12289b688a713942708b8118fe41e42718b8918ce0e8c490807b07b6114c28a4c7f89c2138c5c4892109ca2e0403d8c7e98cf13846318b5b124213945c084e3171201ec633842118ff114c6af4c6789c224842728b8109c62e2403d81a10122516424689b70daa18f4219841b0a2a0f6c5b94c6389c224842728b8109c62e2403d87db08aa4ca420d842100da0264619c373004130b61ed8514984f106c20e86d5184306842474c15833612fa5ffc41b26d216b44da843717192fae20d841d0d9e467a5dac4b709721b3c8d144a5894a44f25a7c15f22bd2d3625f819b083920fe271891909ca2df42708b890d9e16b46af8b8d08ae10c425b881f899e2db2345c68b0d1e1452402c5ad20f1200e2188433171a09144da47fb8d7a060c0c586b524cd1f6604884208faf00e4224924b07251f5636a8415091d13ce2d6932a899b14e431e8514887708ec8c34439893e1fec2e184e509c610ec27984cd0802200c69e83c10c9610e43eb849889e710ec27987fb0b86127c27287d91a7a11243f087d50872101460d47d9893e192c3fd85c30a3633243f887f70fe61f7c40f883f0892156427a846f0c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x35e42918c2309d213ac0c48205197a44b469083cf184606a40cb84eb014a112c05583f9081e206a225c1a9032e13ac055840b26f906260338367089200b40e381d90eb61d8c37e87230e5e062462c83fb0a4e029402d807d07660fd48464317862e112627484eb006e00e43144317984632fc18b441988ee48a218bcc2319ae01942338d4306d20e440c48316872300b40e387030e56427218bc47118b1062605980b103110abe221820701b635e40c582af050e488c3258d58855f0fec611418b8ba617440c4ccf10e2a350a0c2c6e905c620dc3d6930b0f5505fe28e82130f9a45ec959414d85a2092c316867f0dca17ec157841902fe1e344258859106e425414592db0ca61a7c01781c70a32062c3d091e9215e0c6418b8187030a06240a5814d0b064ae43d287970f3616fc29684490aae084c103839101b21cd439b87f3093611743ab86fd0bba11dc3874391892a11741c887bd0f721f94225875888bb22ec19988f487230e443f487550897112c2ee43918ef2002c111870f0b4e0e42224c02f03b21d8c3ae873b0f96036424b855a831717ec33f86e504960b4420c88590d3e18b442586530a961e3414582af02fe20dc3ca82ad2572081c0c587a50b3616fc5618a9d0df217320bfc2d1049605fa20cc7910f3a4e4220bc69f0d72171a20ac639090d0fa630c860d0a290f4e6ca8da304fa363a0c1c53b075101ee1e9818309ca13845c0891309c62df41f48415073e1a2c1d0807b08a211b41b984bb02bb05743a44415830613945aa83d31226138c5be84e1170201ec228846d082a41749cc807522f11056228837708ba46b4320819923990fa6272818307d212145aa43e9830613941e9891309c62df42708b8106e60fa20c1c4150d8a105c0c186c300f611448e6819918d5105e27183d31232060c20b84150ff6469c1f18515121e2e3437984150ff6060c361807b0832119c958441987a6105c03d841509c61fec48c8183234e0f8c28a890f171a1bd43118b91103e29a20c1c4e1082a10640c184e317121b1403d84491472119c878444989c20bc45604183882a13842718b8903060eb45ad41838832112442987b309c2060c2799295168513ce20a84e10df22e4c21b8241136d112603d85f30d7a1ad432a83c10ca5106620a8419082e1b1c2708921172a1bd4a1f8b9316b60f4c218843716e626dc0488449185a41e220cc4e109c62e2220bc41700f6178c28984150d8e1b1427084e3171210641cc8b5b09e6122c84790f1033206440d08b15147241e41ee90710c261844306916915f22e5c5ca8a6b05d2125c98a44f3882e138420a86c50d8e01ec2f184e3171210641cc8b5b0a0a143c5b98433136e024483c83f1001e0df220bc07b0bc6105436386c3082e0f643fd91ef09764ac40cc807b0c22184c2f286c509c64cd45c88b6d14d22bdc59384c919de092c19f8b1306be0b0a21cca59143e035457744178836105c83c44199842108220ac7fb100601ec27084df0832248427985df07320e8c20a8b5b08720f4c28a858907b62dcc2198431136e2e4c58390c1210251522efc80300f6119c3e344f389c21064490880300f60f4c2798c270836178c6af44f388320f4c3ea84e1100601ec2f986bd09be060c0c586b507322d6c3eb86130c2218342f185df0cb62be45cb8b951472125c95282e916864bf41a483c509e61b823ebc41907a613844908d5f08321384401839916b60e8c3ea892100f6137c83c81a701221b844db8639086e2e4c3fb851528aa2c1a3eac80300f61b3436790790342119c2454419900610642288bb48833200c1ec87d5033610648d987d68fab0f641f1880300f611243ea86cf0bc210841cc883f13fa01ea3eac8030faa0e642108451280d1f5626f807b10061f5422483e310a227f6294851490a30f6441fc0130a0e0df23eac5e3097606640ce87d52899200e03d84e109be138c5c489190ff6200c5c886110d0e187c6af91a507c6145441f84210a86328c370483f89c601ec4018b9109c22e243fd86870336119c25d48038ff6138c2708b8900f6214427187fb09c22e2403d883f09c61fec40189fd171a2db42c6890f123213845c4807b09be0f8c20a8ba30a52513428a49fd89c62e345b68435136a02442c684e1171201ec21086cf1ae6119c26492b114d1243e27084e3171216d448783d916da10c421a8b57136a0e6c3ec490f89c2138c5c4883f00f5200e3fd84e309c22e2403d880314d20cdc48c85ad0fee435c0aa88650d2e188c2b18b0690cb1a2c28a83e30979200e03d86970ff60584401881f04860cfa40fc29905460a7c271861d171e09cc2708b89065a2d0440f84c916da21461ec883f88ce2ed240fcc571a1a323c67782ef05da47fc01780b121cd200e271807b09c22e2434b85ad02c2200c3fb87fb123244e484c83e328920c94311480389c613845c484df0c26177ca26909906920cfa3fdc46d00f50d6643287b306b11fde29285cc8fc34a7432947d78122069c0d084df0dc21f841d183990fae0f4c34547e1891e12cc20d47d7921e2414219888c893f2094389445b962e2d1222bc96d086a2b0a224c5b50746108221cd44d0bc6177c0d1848a87a714a403d43ad8d8e1b144fe41818606091a03dc7fb075a0f4c03d84e3030210e41cc839d1232116422b83730042357c1f2809520f1) (ReplayFast.packedGroup 6 0xa1c3ff802f01ad128637484a106a903fe07f81a120c103fe0c980ff19fa11a48fa48818d1a1a44a2e40ff99ae16b437a82fd06060c041648091034e020c27588810b9a198458a80ff11a623a41a189211172246446e814919e2513a440c5ad0dea173468a83f519ae16b42de809b05fa02640fc8303060202440d380830c9213ac86886670ade158c67583af07b60cfc188868d28ba007c0e8845f1162234c4808881118f37dc70085db1c51220627d88c70bf2242468e888092133aec73388ff1ced24060e881c51202346446389fd12121a7468e8e811cee160c47f4d218a6a0e4268ec3c3111524260e881c512123a247f683b5111702944454909805209f481d90431d7624247ee49fd9a3a27f47a84d1d8d3a399c87c8f4493fb39947a18f651ede0094484c065017227f2463c8c71122014c4844d1983a207141e98d1d1a3236fc6e28dcf1ba236f41b285350b061a7428f90089a3b07446ff8e010d3a249a68cc02d04fa377c71e8df11c3e38a42c1852100ca0d9429a80b9072124060e888811b3a37247188df9005a09f491148819a3224047d48ead11023dd268ccf8b1e7e39f4440c205014a2202480c58321f2397c73788ff840a3162458c40911623f5c7158ea921f2411a458c8b111df0f0c1da8e189163222c47788b1121223fc48081b11911345666b85ad013202540d384eb1a2a43442b78563075e106c2c483f09a2b16b421f4d0d836606c44c94cf983a21a4c1904cf1836606c44444cef86020cfa675c5ad0dea026420d944b075d335e2d686f5034e13ac66b90d10b99335e18183010d0e1a4c19f43ad875a2c1a669d0a706a533260f08dd498071bd46014cbf8682052495147598c760b1233dc67b0cf21d622c2c58500b132f675f8ee104fa3bb2659c78704b1328e17282f115f932462a994468f770b349a3449d893a11dc05c85db0f761132647d1c92312476a644c341232e1ec46604c858c7619ba635c1b3029205aa350c67d0dd21a82633d1d323d1318e31d82c0893f1dc424f4c5d9fbe09f480e4c598052148493e81d897df14d45f74c57a7ba084c9f24c539efa3d3413c8f5698a301dc8bb4c4d8b5a106a613c25b0bbd308e3bb8871018e1652610c56f0101306e17e91909833474c97b414d951a05345564bff80de0fca541c2e1059e2a0a5fcc2e914f52fce322932497d73c6c763827d1de52f9636185f097c31bc43394bdb883e15c25ecc50324c1135626a859497a701b42c54bc98c7240b230ac6d50d8e19ca1f3c09507cd182e30586150a2919367b9864d1eed2ed696a904a8f1b1bdc3c64093869e024c03781aa975f18ec16344ad895a13725d3c429167d196e32d8514974710a455d4ba1812202341f74b8fa62625e25c6cf590c963d725a9c227230d0f9e1f39078969b398c0b38eca8e831254081874109012d0e2d6936c964f18e42454b1785b62b8258ac6f118c52c4e3229310960749ac9194ad78382464247ac24b237e47948d74629825a498a27ec03709f915c6314912c89fb082465944f5a21a15721cbc50b0a0a15c2039c4af0f25002e09480b306d200ac01c83bd08ee23d427e84f5072e1f0439e872500160364039805891eb04a4059802b007211dc22688f50fd127f61b4803908ee002c3f4844c921f1cec00148f58e7a1c9406c807700b122ee04384e50f5a1ec43a28733031a04bc428c163015120fe31d9442903718ac24894228543084c97f407f98323584669806519120a84016881b0ec61cbc202807e903732246b0883f1016068c0d38195033a0d341a4881b2636359c1018d5b1a0e199c183484b88da05f2150cd611832322429086d3109620fc1a4834b02c20cfc36586af10a2355434b81a3034e06540ce834d080e059c8a2859718a220bc8de876519d64c6c13a82a11a0d206e40d913c90a3160c669484b82c2306441f834906960cfc3568d671ac2147c34b8c89005a206c0ee8761107611849e08d3a903720fc1a5834d103520fe6b08cd3191209cc60c913d0ec61cbc86e8bd8903f09cc34b833e83df43340e485d301621d5c37e81ef04a9206e143827d18a246f4675480389d246023fdd17f04e112e62e880b3247105660ac845909711fde11981fc8faf02449cc911c8fab28ec5148427145d1ee63748149098e46323d2c63f058a0b1c12f830e8f37082410686588f231b9c9c2478d85f618ec33944a58a4212923bcc5090a1e09bc99d45e38f1e178a3a4c62b240e212ca23470394162c0c1678ae88d7b0bb497844a5805a129235ccea31d5a0fe481e46b58a12140c2b946558a1a141c2b94629a11e41a2309d1bb230e4bea2f1c2e30bf60a322efc63b05851776293853b079615da2ccc6ed02061664a2345bf840e478a2adc52124fa4c6a279c34b069a0a4c1344485836e06e44a0445d8b06165a034c0691921112e8c192348893072c03286fc8723072483f431786d643fa157c4e909d60f2c0c1406980d22f820c4c40f076a11dc5a9406998460c5c6bc8523031234cc034802d03b21d8c3978cd721ba35d20c5c0a525e901a666b80650316148c224802d038e2e8427484df09d60abc1028cbd225a34841b280a508960fd41c8807d1aea1c9c2c19397214643e487b80690eae1a6c34c913d049a16942998e24889714f466b84e709d60fb46ba801503fa089c87b4189862e)) (q (ReplayFast.packedGroup 6 0x1dc43978711246648d42c9867f028e168437390b50efa0aac9c341d3a466092c89e410b816a073c73580a51ba902d60e98325016a091446481e103a6042c0f181ef11920d1c0e881cf06720cdc19688e311da22fc448937f11f62c4c0a3808506a6247c23e87b083c70ce44718f4d114d042e0e988c903c2078c0f7832d0216225c44d887905da22920f7c0b505d6090c6ac41e3816a090c05a81ef03a6078c2b786f50b9a18749a241e383a602d412288c9066e07841a381d1039e042c0f188db115e2224408889b11f22c4c6788085009e23c4271871883c723240f081d3016a091419b810b068e07440e7887f214e1ec40f188e1114a223c47588bd162602140a3847d1239078e0e980b5048a232419b887f0f5a21343d481e102161ba40e881cf06262c4c114889303c622da114c6e90452078c48c42298f3a23241a385130a0e1444286889f1132138c315867f045645ca0f1c103092a18ac3cd40b583a623240f181e1044e0ce419b832d064a091c1c8829d10ee19543a48f4d11b6238c45588d911be3b8437481b31982051c2d08229043e1ec405a87a88e9323240f08877059207440e7830d16261d2443e892b114e247c4968553036e12549d4487d80f6073c0e88b130e921ba41aa87ad0f52213443e862511174e64163487d8dd221f4451891b1252040c24a879b8f36458a43ec8c90b42481c47588e7192222623a4c8c911ee23ec472889b11f223c42d086eb0aa6138c3a447cf9a8223cc3e781cf03a20d4c03d87a927320b1c312887d1256229c49685531ae521f646486e911d2248c2d09206872323240e981e10a0e14341c8857310ef21e446e4391839e4f2a0f7c1d30a0e143468c81d3119207840f7810b9e9a237205ac67f0f3a0c647a68877024223241a381c5039e4f2c82c830100f62384903818d0c5602d408541ef9192078446e81d3039e4f2c14e90591dc234cc03293d70b060a7c6a1850700260df413988c903ca074400c850d16260ebc714824510fa0e441038519254e37446e08dc51b4a20941b281ee90fb21f4445439183a237f46e68e3b1b6e386c29085d301620d941c84e29803214340e781d116260ebc2c183f51192089c123809f24ba1cc4397882f0ec64a9c89e89051a7b44bc6e64d198aee0c4c43cc1d1039e0bdc63141d383a60d6c479831303a621e4446812f86b62324113812f048d212e2d68d3c825f0b240dc83530f521e743d8874d0f5a21343a281cf03a22c4c46989191a320c3c4508baf009e040c0cc8191025e033c06a92e3109622e268cc1cf03a2044441f82c7124a189436286cd0daa1bb42e6854b0ca617cc2fd892706560cf46b186af117223a449084c104ae449a43cc1d306b621e4189830f27322eba44ac595067d21e618981cf03a2044416386d50c4a091441f86551626074c16480190a1a21e41d787d927261bb41aa87ad109a24142ab86590922246243cc0190a1a432c1d883cc83a7074c189c8c903c223720e9c8c903ca089c0e881cf0a1a2c4c88f8c63057e4cec71480fb0c4a1fac12282410caa4f4403d8313112a34644748133119a21e447c88f103a623da44ac65511920d1c0e8889b114a226445186ef095216842a987a9101e3f1418a8fe28fd7073c0e88c63223e141c28693cb0ae6090c11083139946226c16f8894844307440e7911f18c601ec15f80fb1c5223241a38221114a23e444788eb03724364042804f0f62378c6f98313031908860e781d1223e2c4ca0c81cf2779074e2a986eb1f8a3f8c74b8f590fd6088403281d29e9b07440e782f5223d38a6464822703a2073c2868e289de70dac26e4ee1839e3a8e9db93c31b7d04ce0db81329d130d6c1824e29857e4cec0cc86cd06413896589830c84b3176c12c4df79016324c1058c76975f07440e78bae9bb706e41ab4d898dd2480240dc6eb1035358e343938c984f4174a304b7f9ac6376a212c3f508492c563768b7e82af055c58a4ad785ee309a17cc2f915ad360e28e946e9afb133c99743e78b620f9a279c0bf09e5025e11388c9012d35e601593ea81fb073407e4d77a0be416a6bac02d247d2dfe1778b7e9ae70bbc9704d6985c64dda098c2e10261359e27191b48f330d143cc4d63841e4f3a384c2130e11358671a81291e3d35767d782051c69074e0ea81d3049e09341c84d5b812241e26acc2c903a2073c16c82f111b6318c47c4719892a040c38c4781809e02a23bfc24306191b0688f889a85571e043bf818d05561b026abc5a5218520464728147115d08b611688109aab09f49124d4d898e472243fc6e9284a330443f422b8456203a3e7d3a511e513960aa84d3228111f627191c2882713943e792070e2e11f42094d4784123cba6a1c1cf06b64f2a6a0c1d1039e2c4c68c82f505ee506a68cc1d1039e2c4c88f8c6328352326464823d1a3134f637a944a9a771bcc2e64d37827603c41834d199a6e232468c8923122610bc4464d378476232241cd39b107212a243ec05300aa21f2699c1cf1a5f315c9ef8d8e9a4b39ac72c82051b2d34760d0823687a319fc26183d122b5346604d85b928513456437849f893e4b2a67cc4c70d4133ae0da804f025d057e0af8cf899af41348724b1584ca0c824fec33921960c3a484c20d04263cba3f5d4470fd61202480cb6114b2131c5ad48b18a621474103855c81af) (ReplayFast.packedGroup 6 0x174c1148f271ca63cd475e802b0a3e088411584b91e62118479642299aaa04bc0168e40816f07440e78e691f323ca42028f851da600ac85587fe807f192405a81d1039e00fc05b82291cd23e647c28ed308d211bc7c98f950ba20882114c649039e174c0f48f271ca63cd475e822108de3cc2110d28125322e2a0f4c1cf1aaa00b40148d90816f02e405a81d1039e3cdc7cd8e771f6e3e3c0e990dd1bbd00fe05c80a7059202d446481d1038a073c11580b706720c94180803f1e6e3e6c73b8fb71f1e042c017913d01620194080875b257a1f7c0b38fb108c23e947d58369241604a437e82b108ee02243878796807f192405a81d1039e07a401f8e691f323ca42028f850056160c8a392230d3a17447ca84611f2500fe05c8101014e0b2405a88c9038a073c05885d3025e3c9c7298f3500ca00ac28f8605107a21043ef871125023cc42308f2f1e5a04a41b4920b042e1bf423b876f011200fa0f4c649014e0d6c16480b5039e226c44c88a7112633043d687a90eda1e748f480b10ba604bc0bdcf2f0432085c9278106816f08ac32482a706b60b240e881cf1d122334454812103660d4c3d687b10f2a1e9c15888cf0c72044c67e91cd0882234408580b71ca639a4097c02f1aa902de0a4802b02ce129c35b8681016e0ab2085c22b03a2073c79b8f9b1cee4aac7db40b98216029c05c82fd11b902e608580a7016a07440e7812f01723cd47cc817b04423b720bdc0b5039e39d479a802d03a23e643248d5508e23eda05cc1cf03a2029c05a810b025e007c00980b91ca639a40f48e4101f20cf40bd8e7108e239dc34e827d11ad07a605a81cf03a239a4729810b014e04bc11040b98216029c05a812f1d122ebc0e781d116260d6c0f4822904a6096415581cf03a22c4c289801f0c2e0cfc188815f08be0b6c7698ed11dae48cc05c85db19661dd216dc02d03a2073c13d84051f0a2c0c0b3846d1f2909660e881cf1e523af405882ab241e073c0e88f291e4e144c00f831102be48cc22f87751e5a1e1c12c42ab88da4962129c471045308a4450422b83a2073c1158f3704f63e6a115c1d1039e0a1c3df4229814e08a41ad88f2845302d40538e89175e08a411580d5014e0b240db83530f521e7445c8329067a496426988e9124e1304490867f04ae1282115c1d1039e4be475e4229919202d405382c9036e0d4c3d4877b1a161eb43a28e89175e03ec00f8013019e03e4675891314ba22320f4c10b014e02d4469812f8c9207440e7827310f20a7414f822903d208ac0978f288217042c49241ef89520d4c49481b9048a223a097cebd1e6e02c42e9851f0f05042e053835b059202d40e7810b11b60c1c376835504e60a7414f87ad045207a43b6822b0432085c79b864b1211042e053835b016a2324113810b048e16f40978273053a0a7c11481ef03d307440e78e531cd239040f48e76845307440e78f351f323b747db81e9816207a43ff41ef839e10140f78f271e6e36f42c1851f21ba460c2c941ef83a2073c290913d0eb61d7c86687110e263e149e38ed083d3174c0f4412f911a029c1ad812f11e5042e0e780b5013e091432a81ef02163d347708d3327ae148401685830a26074428381cf080a4e5c92e86970e621cbc311882f0ec64a9c89e8f9704fa3ed2110c27b11a5042e12280a706b60b241878339021507be1228655014e0d6c16480b51192073c799855311ee1bb41aa87a90ef6342c48a89fd21960c3c085c3250f9d029e05a81d1039e029c0858f2b1e6a08a40f782450482195479985c311be24a488f86bc83df029c05a81cf02163cac11481ef04420bc41768253065a1fac465425383a2073c36088da8443073c57e88e1111e3d34452804f1b7907be05380b5039e042c795822904e60b9c3f588e08217029c05a81d1039e07bc11082291f22042c05a81cf014e07bc11082291f4214847c385831cd607447c888c9044e44f43ad875f0ee21c44919825305560b6c1238655065a3e7c2a988d485b7073c7c385bd080a1c4a155c8c9038a2bf4447887b065a1d5c6ab88f884530b3416d82d315fa0cb447c41ef814e02d40e881cf013e091432a81ef042239cc7cb8f8d1f6600b420282750a420774918925c83df027c0e78e6b1f4207bc1144221816a232411381cf05561fac139832d048e4fdc2de82210a42083c6e98d91227a101484442ab814e02d428981d10a0e073c47082ab04860cb419a88df0caa232c31185531f2e09f417390268557232444380a711c202d4113851303a2141c0e788db048e0bb40dc83530dda3e447358fa121861eb411586bb0b362134139827d1f46194c311854b1a7508ae290802d119644f419c8337065a0c943b1875f11c622ac46d88d90e5e1c4466087a90f3a45cc115809f048a49742c688de845723241138887048e01dc2de8712814f073c0e88c63014e23720f7c1cf03a23e44795872f0ec644f4085c27b04fa3b542388fa2814f02d40e881cf014e042c7958f911f0e39ac7d0802d03de074e393872f0ee21d8c0e94229839e3cac0168f8703df101492e410b814e0b34169810b048223ca085c885065a2222053c10b016a073c0538e53041e3642053c8c9010a029405382cd016a073c11481ef1bb908a60e78dd283df101403d80b51192073c6de81e38b060d1c0168521227a451c3ad87630ebe))) (q (q (ReplayFast.packedGroup 6 0x359227dc4df06d61b2436884c10d5e13a427d8c691ad611a46a9858f88ee0ed45ab44fb8d3a0e062748b9109be15342758381170d0e3e2748b9109222d821b3c0a703e231b461c8ca119361a741c7851f09be0fd41fe84fb03921e62053c1f109be0fd40538ca118da326c28f81c90d3a13ec3a883671902163c63d879986ca21fa2c7c4df06d619d21b3cca10ea2072464d858f06cd1d462e885d3110a321a2c7c53507fb0abc63d436786ce13ec650851f0ea21d5c3f3883d2116215c643871507f913ee2c18c70814f029c29085231b15029e06780a709f61c543b7871519fe02c401781dd0ec61cec06f8167186913ee0678798814f033c26080a7088211ca053c4df06d60a1c01781f109be0fd4053869d1112215c30484fb0c9215e42de858f111b487c4174889850e00bc91040a7805e033c6a788890e2a174c05384df098213a427384eb0c924a2ca2a845f00360fcc205488989d2139c67d90c91a9d07c60f88b58871f173c2e8838f190d07c622187190982065c0cf81f118020fec0b380cf02fa21d426f836b14862edc1e38c8a83e3137c1b58443040e07c436484e90dae19ac23a8d6a83e3110c26f836b05921b2436b81f10cd630743258b5f078e2ea2443c0cf050e00bc0ed876110761e6438a8c09198e30723ccc4c108e507c6221820706ba137c1fa84c109d2065c0cf83fb02ce00b4067828702fa36c40ed8007016202bc3ad87630ece1cec39781f103e6000c6bc8085036a1e6453448858e2a31d243fc535201121f66838bdd024e315243dc44310ea036a43bc12902562f1a43ac1df194e08345db47f1a192340a3e7c02f27911e0e6b58c8b19da148c01780b10ba64a3a387cce908ee338a26fc70f09be2c8c19583290f05137e38787cf15e613ac5b3887b13561fc4274870f16da1f3c579887b135621dc5bb862b09ce2dcc340834309d62d9c26f85a710ea090c59b81b905c61bb4902835690f7139c5b9868109d62d9c2748b6d034a1b5c122823b04822dd45698b371566167c04586ef05be46dc2548b0d0f521dec3ce8231238a42ba43bc70f09d62d9c43b87f195a608f43f848778e1e13ac5b3808709ce2dcc0a783430f9e2bcc2748b6d09be169c43a8243166e2acc0dc82df06a6430c3d881df03c206345868103107e28a243ac70f09d620465b387f1885e2dd23f5c23d15a51f3e19c83370f051efe6a9827d19d11e1e3c38d6a8f3734c42518d3e8f2f184428a478784fa33b23c1c70f09ce2de45b984c714bd1df6676827b19151dd66a98287190d1dbe1fe8c69187209f462143fd87fa33fc13d8ca08ed306940cb84eb019e04a409d87d48e9300dc01c84f88e7f2b1c2fd8ac48a2700e428947198a361474650470f8802100c61746c189b2185c54546bd858a0b1c17a826e8c7b1b5436385b50b62181c337461b9a2237da307d36b050e4d92229c0f108a5181e30d860f0a2916968c391ba8ac32df45aa8a2f0ade2e122afc3cb266a4d622a6c36b16c1144e23b81290166126c3f887b70fbe4932288c095013203ba0e2c1c5022e1222271c5250cce371a253caf309862be2070c0e1058d11f61438eee87231a1c97343158c7219ba12cc7cd00521d6c3b1875d0ece1c8c3e5914f054e0962189c67d098e128216dc1491a990ab626381e8855706c42648c5084b31574915805c82cb0404081816484a700fc462424b807e230a116d06b027508ae023921c845315b42b385148443437c8304219837a05f20f7c1df222a14f406d41e9829242a43fe92f683c7461c20f945a83a710bc4b641c5890e46ec31e826c8003000400380dc82f71b54363866c82cb1da45f7415f8ac213b42af410b804e4a7a06bc53f285d02e61719389106d02de31d92ea816b50d473340a7a44635541438c42807f07440e780b5014e0b241ad80b9054e00fc2f9829f1d120c1c05b8617021622e40758edd1d7a3b4c7208ed101ae074c016824b062a23cc91a88d7080e1282085c161021502de05b80d70c2e058414f82c902170cfc0af88f30be606cc1a987ad0f561e5441882b102ca33e4085891e82cb245c085c46719f9035e45c832911d102de14f80b702420a7c06b824b11a5035e0e881cf1cd23e642028f85005648d4396908508ce03640598f92816f0c440b0920e807f02e415380a706b600fc1868121060e0a7413982c9016a23240e881c5039e042c05b8edd1d7a3b4c7208ed10b06147c89e81e90ba61d6c3b0875f0ee21f7c41d87112466181c940867f0dca3b6423080d71dad02de053835b01720a9c183829d064a0ce413982c9016a073c05b816511f224b447581ef0f5a1ea43b6879d23d2174c11480b102f5059605b80b9054e029c1ad830d02420c1c13982c9016a23241a381d1039e18b410c8e691f323ca465484051f0a0ab40b28583228e078c3ca86e50d3208b210cc0b1043217a43ff42198162174c46481c5039e3c9c7298f3500561cfc0b385830a3e037418a8f310e6a1cec3ef88450c0e1b942308f2d01af0da490587570b4a359a05bc0b9054e029c1ad830d02420c1c14e8325066e0ce413982c9016a073c45788bd10ea22b445f80b700061bb41aa85f504a21cd43d680d70eda3c9c79a82190a9a30a2085c1cf021500fe05c82a7014e02d40e78649007e058419b8e89024203ac110810b82163b7a110c1cf016e) (ReplayFast.packedGroup 6 0x29c27484e702ce00ac06c85ff01661fc4670467583de110c0538c790cea32843a88c0107f6059c3e98285121e211233ac4df06d607bc05381a50d9213a40cb86d708e219cc09e90ff191517fe05380b101ba09dc13f8d1689f707bc05386c90dae19ca235cd6f015a41ec14c826c8717321c6418c3883df137c1b581ee855313a4275853b076107be05381a9034a065c0cf84a30552341c68083b50dae029c274819f035206940cb82a91a0e07bc09e90ff23da130433a41ef814e128c1548d01033e06a40d281971a0e07bc65786d7058a1b241c584fb0cde11ac8318d0319c2163e23b88292496482a27dc38b014e0aa40cf81a9034a065c68384e921fe04842ff86da8717029c25182a91a02067c0d481a5032e0ed468342a985520e2c1da81ef055213ec2c780a70dae069416286db23da1b4419a8b0a8db722140758a1e871713ec15481ef094632c463d820307161b4627484748b1f029c36b86c909d2048490990fe89f70aa425180a7098206942748197033e1b5c09e90ff23da13ec2c7817d0ef913ee36b80a709d20aa40cb81a5027a43fc8f684c1033e139c0be870a855307bc2518d1f197213ec6458d6518aa0a04017820309d2139c29093af0eb61d9c5f782a919da432469f80b31b62059c60e44fb819e128c68f847109f517fe26086d10d92176e23886ae8b7f1874337458f9a3e04ac62444f989f20b9416f8a0889f327641708a9483e306a40d28197033e21f20f7c1df094607c42df81ee83e3149c89186d7014e1b24337861d03be128c0d481a5032e067c57784f903de07c46838c8b0502315227cc52722460e2e05386c90dae484a0f8c5bf014e06940cb81410d9213a436b90ff0cde18745778a1f16ae2aa443b847705ca311c2358d0283df029c0d28197028234045968d0f025a0f0c50f40a783de07c427484eb014e44b444786db1a56148c0ef84f908861e1432484e71a4e1a741c5882b107617fc3cc85d119c6432468d438b83e213a427580a7225a223c36d8d2b0fce349a0f8c4df06d607c21c0c303067d07c605384c10da2069436484e90dae0e2c36d81f1088619ac2ed838121fe418435788848703033c1fd8c1c83e30e042c78aef077207c22c7c0a70db607bc2c78bdd0f2e0ed43c3458f8b1e0ee43c3c4eb09ce029c159838b20ce143c29e92b5002a0fcc23488408b1f0e2c23480a70db607bc27487870f7e0ef42c7479797ea09f45e14785814e1e0e29391228db7077c36d80da87170e040d2819702760e2c22180a709be1304274837522461924333847308821dd43c18aef13e2124c57b478383de130423987151ad631540978cec871706940cb813b03de029c0ef84c10d9213a436b854b071619ac23990ff0f0a110438a8d6b17ba33b43cc8775159235fa36dc5250cce448a1c0c0a709be0e0436d888f06ea448c22187830f0b1a5c2608197033e176c33a478387021b6c44780a709be1a5c1ba9123088603d42ed88848db7137c1b5829d07021a5c3c186db18a91e0e1c0861d0f0613040cb8697033e0ef433a478397ea1a745f6477d876a22121c0c4c10da21b2414f86af07011b7e29e85748db7192426f829f06d60a44139878302c216fc44245db87760efc5ee45bf876a0ee45ee41ef8bb607bc64585bf18721304239871518ea02c465087511936215c422873b10b62eda0f7c0a703be137c36f86d10d9207ba2edc0a703be137c36f86d10d92176c0f7c1ef01b6149c333836b0aed176e26085bf08e611043ba45bf9916029c0ef844f09be0dac2348c87176e11dc1de884686cf1e141f940a786ce31b444780a7034a13a40cb84e7176e00dc645847108ce30e409d8c870166009c09490ff0c2e199c385844310f6058427fc3c700ba361406c44a389d213ac0c14367814e0d9c22181c709be0fd42388467055e128c65c8c551a7e347c01e802f06d202cc66a8c1d00ca059c27f44a386ce110c05384710cce223c0d284e9032e04ec87f436786ce0f041eb4367814e227c067888f0982065c0cf84e709460a542ed836715da03540be8a5686cf0484233802f019e0e2c10384c109d2065c0cf83670b7e43fc30b867582fa22121b3c6750f3604a41b345db814e223c44f80cf0716081c0d28197027627622dfcd1f24f23592251c467019e0e2c27485db0b7e33b467484a30e1e2d5a251c1a5032e139c33a813b19ca128c50e45db88ce137c1ba837707160d742ed86750db60f540948dab0f9d1b6e273879b16b5176e83d802f0a3a0e2c103835d0a96071c36d86d70a92228c3be8d3f19da22843da8db106d2176c00c875b02c21d5c442857d0f2d228e1ae83d511621f3c40c827b0f6e33a44148ce2914341ec0d2819f019e03340178207038e1df469f8d1f0f6a0da401e875b120a1bf40308020913f152c62f80a69133199c6524891987a08145d8488f86d6137a444cbdd17762f54414c47710512216273890090ff00b4911477589ce13a43b790c90eea313a420c4e9071e103c6988d2d0b1f11dc5ab438f89d62d520f8c1f117b90d9e5ea84a3179d07c61da8aee814f07c42c780a7055e34aa053c58f06ce029c36486d109821abc0f884df0a460dac1578c491a4e11a434e8d1b1a3e17441c785ff10821c443f3cccf2502303a3ccc52304fa4f122c7c0a709f7137c274836b09f631942348d4f0b1e)) (q (ReplayFast.packedGroup 6 0x36c001806908c211b46a98ca118d202cc23b802902520e22053c3c30352067c08380db000601a41c38495014e11842368d53194231a4059847700520e2606e88fd0e6e1c0424d438783de08fc197800300d213a4519812908de000c034833188da31a2197c1a5032e4efa11fc0db000601a40d284e9032e08fa083c19f035207bc06d800300d206942748197020e08fe57e857b0711041e0cf81a9014e0eac1c981ef09d206940cb813b020e0f0c1b5832f06e2503c1988213040a110c1fd823f055e32c42898c3c820f036c61c8c87004e04a4059838b0e6a1cec3ef8845089a041c23b838686630f0c0f783ab072606940cb813b06d60cbc06d83311872321c63a802702520acc1c58c6d0e6a21d43db844310520ff2198c1ef07560e4c0d2819702760dac19780db0426081422183fb055e0cc4059885b0e6a1f7c22684770e1e0acc658433198860acc448432f81b61194197833102522fec62782af189211dc3c482a706190cc6014830d0492036c0d284e90dae13ac15382c710ce44b46278c4908ee1e22197c00300d2139c197833109b9119606d8c39190e009c094838b0e6a1cec3ef8845210e041c1c3c38718f5111e1ad830c883314142b943ab83de0f0c06d800300d206940cb84f10ea2174c2e884470276119409483ab08c20fee2238465025200a46748cb51a460acc1b8823f0886084c434423f8a7a15cc885823f061907be1e180db0d921b5c0f782f7083217cc1fd866b09e2173c3a885d30ba2159c223846502520eac24c829119d1126627484e70e2a117c67a8caa88cb13a42738c40888f000c0348465052633a220cc00300d2111c2378418888f07bc24c856f088d126636486d7243510665fd866718d10fee36b85f318060fec053844718710fee32480db0052488a0f7c64903de199c2b783fb055e10640538c69088f0dac3b44419800601a420c85d1014e11841b58769189d106629180290786036c0018069034a065c30288450ff2029c09d8419088e036c09489f08833036c20c844f825212e220ccc4908ee12621fdc67501b606940cb80cf025204ec4f841ef8d921b5c0f7866a871f00a48be41a987861b2436b81a9089e19ac30e84de83530f0c1c781a9032e0fea1c7c3c3071e106400180690352065c275840f182202ac2048c2689bf036c577444f81b60694274819721fe04ec0788aee8833128c1e181a9032e303c1fdc0ab014a267a0cfc1a9034a1b242748197033e1b5c5e384df019e04e41fd83b31a0e43fc1de8673094634021fdc4df178e31e41fd8877033e06a40d281971a0d0fee01480db07f61c8484283931906340a1fdc0290936337c01c8059014a30321d5c029040a32521c9c00308c201a21c3c2af08850aa688d82c68217454c11e911a81b707bc36880db014e042c01982a9194231ec5db844f1872009c09482af08860d7438c820d078e192c88742a9814e036c1c382af03de0e4a085c0a701b61b440f7810b070e0aa41c9cc49050e34aa1c3c0a7072600a43c286d103de1b2427486d7088619ac5fd835d0e32084c1e3874921fe04a402e872506d6208c9328768821713a42758ca118f62edc2278c3921a60aa41d5852b08860ecc38c820d0c9613d408540db83de000c03480db08de1dd206dc7870da2000c03480db077a11bc1c940db8da21e1c3cb80db070d0e4e0f78bf5050e2ec21c3c1ef000601a4221841917ea0a1c2378bb081b7000c034846f0f2e1b4441485ff0f0e11dc0f780db0ede0e1c2078393006600e43cc438781b6000c03484e709d60fec1438c3d18961e6c1c343fb83de000c03484e709d60fec69c879b802a10241f64799870e22221fdc1ef01b60fec67f8bf5199610641c384428f2f029c36884770f0e1e140f784e90ede1e5c6348bf5025228ca3cbc0db04e60a1c2918bb10f2e217461e479780521f043b2820503b11e1e36885ff03de000c0348ca10ea2321c23b87870f7a1f9422680b308de30e23c3c6d1176e0ef42ff8c8707f631d43c280db04e620a442e8c6c8f0b000c03481a5032e15ea3bec029040a336a368c6d1014e315236dc96d17462aca368c1ef1ad60a1c645410b90ea2edc3a4810a893700a401b820500b907c60f8849a8ceb029c61c45ff800601a4220846308ca1dd227dc5272235036e06d8c7901b607bc68b828709bf000c034846f188d11ae1de858e87f709240018069014e11b43b743d7801a46aa0f8cc8708ee113a0f7c00308da01a206dc0a7000601a423680db19420a1461c40db85020a0c63440a7800611bc034400381b611c405381ef08862dbc27d81ef0006048422184df09d20dac87f83d716bd036e053800303de2fec06d812b03e1036e26f836b000604840f780a70352069436484e9032e067c36b867307f5000e0f780a709be06a40d286c909d2065c0cf86d701b6000c067836b0ce604f41fdd0ff1a0d000e0f78c5f0005036e0f7800318be029c36b81a503de000c06d81df058a110c33a82070a3a34d414092270ec602b439d8e1320f6179423540038cea07bc05383fb17f6000c68b8c0d0bfe42143b087fe800707bc1fd8bfb088619d428e82110502360c3b1873b0006059c4438c3487f7137c1b581ef0dae029c364866d0cea110c2748b6f07f62bf407890ff07ae28821fdc1ef019e0fec368828318691b460538c0c8bff) (q (ReplayFast.packedGroup 6 0x172433087368b4b16945894aa18d861b3c2e648cb8b56232a48ac91514120bb451047fb8a361fea130c26104ce0c1253dd44108ce2c9a3f2c1fd002a1f9253cc19900e241ba52bce0b203e084c7ab48d9837a43049cc807501560e4c46c413380ea0862080c101026528de4f08a9d05aa2a224fec1e11a1527e654e8ac51526292437693aa93c72b042628a488fc71324524444d889a1f8a4e9cca313a60b7c1738a1293a7274c57e48e1822e23824e9c2f105da27aa115d065045524b6335829f0c2924ae30b943692531b1496143b18a120ec2493d06f20d60c323fdc20d0ff5249614c8dc6924739fc7218e791a923a02490c3c51b89247e1db83b91b99247648e9037078a387248ec3b7077238e248dd3bb061d24661b59252922f0e84010491585e20bac59848d391a640bc1e18e1c91a70ed44694913a6ea0f0c1da8dc4921f4234237840a91fb0d3428a8869070e4cea47dc3651a4123e69f38a0e91ef3a3c80648f3a8b60ea493f91e691e32c4ca2d91ba91db43fc9ad945b162523ae4e989d705c6278a474cf73042a372243ac1fb03f2140492b422b84562bf41768b1684b7096c16346478a72191a08fc639023d21b643a886c91cf21a416348e58b161452471d40f11c31154244468d8d221a3411448df871642e246ec9e715b22b7246dd12323cd21f6549867f158d0ff629286a507f90c86190868d10f9236604691d691af1b54363866e910f14eca2c41f1869607bc0f8888691ab162c26648d3877238ba468c68d0641233e366858b10d123369818a3a8d271a4c97248cb8b520fa49a248c387ba41e226fc6f709bd000e00183ae917f13f40fc48bd8d9a0c7c16348b98252383a355c6a70d5522de43481ee915f1b3418f82c2915b3d747a3827f1d8522ae16282c705220c3a454d30f0c2a181c18248a78de20eaa451c287016907fe19881fe914306c44b6489f857607ba448c1c3061a0ae40d541c5a01e0712447cb4f09b922260668020910f1a3428a48039006190428a46e197d61b8498f8f76910b3a746ce487d8d22145243dcea90ca23ac243bd1e1176921d687d8d8d02563672355c6ab03dd21b687d8d9690d3190c31f851490bb07b44a0415d82ba12f22dbc62d13f116ce11388c90b6e16cc42dc3e9261d215e2c481ee908f080470b48458cbe19940f74841878e0eec6cc470d8bda1a522ffc193034217fc09c40df8e1a037a41fc6cd0d8619b241ec1bb20e520aea2482ae8ff700dc29892768ff3054c0d547f386d6480a3f8d10524b91fa637887e78d061aba3f2c68b07e51f7e23384888bd317a48ff47d38d1612da3e7d24505490e0e291802f07051f163e28efd08c23c023e2c46f08d240423e0c5210a463c923dfc639264d1c6638c8afc8f7b0fa40d2479ba4ba11243934799870e09b23cbd157107e14e42bb4789970e10ac5cd47878856298a3c2caef15ea10ac57d477589262e423b7c5c926850fce2c483f28ed3199c14f8d128ea3090c18346c18d820aba3a4d41506ad15362a68b87085a26f239ec68b09791cde1a5888103dd1cd6438913921911c66577849115ed031606284728e2b05741f080708e1f07bc357834b067d1b865f5828704f63fd236bc15b0f891b464b6842d15751b26269886c8d0b47ac05546758326459a302c34d022206aa2ffc0e301da025a2f7cac3155210ac4b687d91575179e26693188bb30f8c3478c15084515ee04b823689fb011402081aa89eb032c2f792ac89d700ac0b3909289d309fc96744e7a0e203cc92c44df8c764c1a25cc1b305c21762251c3ef07da162425d42d785ae128c09681291d85128e6e1812b1b490b5e9d98dc88457419453c8afd05ae29ea001c0030455035e00180d68937000c66b44998006514a049c0030125119600187fa889b000c5504443800643ca1fec00328590fee00185e687ab000ca2643ab8006517a1c9c00322950e2e00192c68713000c8724387800645fa1aec0030d090cc60019114865f000c86842af8006435211fc003210107c600190ac8177000c05d41ef80061b820d5c003035506a60d98c9f224d031600185e701890696a24866e82c702bc0b180de833f170c3894197a3b22dda06dc245184d029e89e802d247901a628585050ae9018629a87568007000c034846d00c22f7405381ef17e9029e1d98061014e0b240d286c909d2065c36b814117ba43fc0cf867280c3029c16481a5032e0504001806909d2018409683c301b611bc1c38a3281b7029c0d4820f01b6000c034852323e6001c3a48039244e110c157846f189106a633a8bb7004e322c1e180a7025a036c1c98c87088a1cdc38087f309fa07c2053c0a717ba0186645802901b6000c03484e709d606a460e80a5047e34c420483ed1aca018403e9231227908fe06d84a51ac906a660e84051ac9041e3ae87cb24e5029e0538106833f0ecc0cf4107820e17cc0d481ef976e148c06d800300d211bc2308bb117aa00bc2e880b303de113423b8bcb1a1e0abc221835d0c9621d48be41ef8166174406d800300d2139c3f487df0e7a20f406e90930c0a4f040b083d50d2e3bca0d4c00300d2069436484e9032e1b5c1d9846f027643fc335819f89460ed45e54107800601a42368bf4814f06a40cf8107000601a4053846f03de08fc197800300d213a41c48a3702520cc21c4c3c3070f) (ReplayFast.packedGroup 6 0x436833826d021a04ea63ccdd11f02083479b4a398d9a1b5436c8802946747548348c9a93f731e457948f593f628cc50188f5147131e663c8afa9a0303ac88942159b1e08547314cff841e08547bc420b841608546ec4cfb96ee12445b64cf9a0d6012a58bcb1717d117fe2ff823699eb02fc2214cf18bca318a5dec50925512c5e6748bbc8c6f18dc58b4ceda0f231dc04c83ae995f18dc6574ce58dea094c35e84428237046c6724ce98b06336a672c09926f12e56219896c8da31b445544a79834229e2263c4c717292f765ee8b2e99c708f48c34ce18c22187c28a4cdf8dea18542e64aab98c60b32552caab13b212545524bf5910e14542668bf499b7148493e81dc99af38441438dac96772cec59b4cd58d261372573cae7152a29f41718aaa94d329a452c4ccf83422c9a021c3af0306010c1ed907885a7118420542cd859a0b4c90c4ccba71e060a65fcac5153a0b8c5404cbd880a38ba2c8c59103b132e679d8f87040a378a65ac0771a4932ce23490f0996306540d18140995f1b3431a88e49663064c85040038a76000a573cafd16620b9c5734cad9b2e3a5c1098e588b7707bc1c585ba995708347d04ca9a30e3e72653c4210132454a651c4051a49057e2e1815e96072c0c9de4ca190d20b1264dc5b919352c5e31c83ae93ab02944b348e9962e23a410889d4993f37241df8f5e9937026c11b49eb93d64ff410a82091ce5326602789aa945f28bc9294493955227842498abc990321a41604ae1a676442a541c5250ae527ae74b8d97041a39aa304cbdb0799180e5ce8495172113c630484f10c0527a61b58ab293ab083c71642d395062752166c2cd15c227ac16989e895c30bac16c8ae096072c0c6404c95a7c63d72648cd5f1ab5323e08a8758944313f48a94779a2a6005c3bc49ed898e26da244c48904010ba61748ca314420b9c4f64489a11e41a424384890a8a4bba645c6f507553226233908e990f184c0fc918703f6046ca2c42e985d22aaa641ce0b0d3a383a640cd471b91031e063826e97ab2f545a84c7b8f32403c05f847298f310d44c04c779abe106a63ad37106ae4d9c5cc4c71a3aa091a623ccbd188e09ec1438fbc98db3fc478a827b1ee11a5633283d50d2927ce8f789f298d349641634c65980203543c34ba7886a4e0a59dcba7132528be517885c966b2cd450584951675317e20283f9207d315657d8b63884e2bd2512cb6916c612545124b4396861732628c85719320e6c62046958d2a2112627ccc727aa4b2a616c5b926d905e61cd8c2c82eb05e40ba81aa97b72f6c8c348cf8daa233a625c5012265031e06180c68a9316ac2a44c49a04e2a1613e8fe2829b2a140a68aaa8cd718ec33549d593aa0b2c4eb421982aa0862623d2ed1e890866269821885d329f417489d898873c0c7ac827b1fc52a0e1728a829883215c1f54c3d8292323a61cc85707e127ce958833e859b0b9416f82cd13e5300e2c38589065e1ad242bc58710ad216e2c385b510b530069b98a3a97f3357c3ec4a9f8b061fc24e9cafb28c62602458c8b10a3a4afa27ccc0109f2300c57348eb93a623ac54f82ef267d2a7e5fc8a9e986b1a9460a41ff875607fa617c40507ee3a92496c6d50d8e24b260ec85d086a4dba3f1c7e3158d22de1a688b698331424281857497ab2f545144811902226aa60ac6cd0d8619aa5f3c42115771b5436785f11abd23ee2e980b100ca160c47d44198a1610623c3ca590f0e29b2543cbe7150d074e56181d315752f266af8420922b24549ff4bbb956e276c24a8ab08e7b21a439e4737927626b424a89a68d7b1bd439b419f8a32067a1c7c213071d18a61de86288bdb044435e44e1836613820b1c02b02c51766290845c8b330bbc2cc45b18bda2eea271c5b10bb10a5614a84e2822f045c5e4433183be0cc245dc1b5117530462638c8889c3138465f4599892a1662607c64525d52c560dd942a952f107c8c34a2f88524764517849516f9027604e81aa91cb094c4724a7f85ea455a522c9db152e2adc5588a45162a29fa5f3cd0917cd300e17589ec91f323e46014c0d8ba603f246dc8db0aed2ba65748c0d05c62bf455b4c0d952e0b9c59d4ae994fe2bf45744c0987d60fb42848b47802a07f247cc8f905d60bc45a34c03953a2b1417789e0980313e453e4bfb958e21f45f5473da5e6458225fc4bf08c21cf25fac3fb0915031e06381aa97db4aec8c1874297cf282c16989f682b7006c0ad8be6889b044c8dc86d908992fae3748cac82df46240b7483796c229645978c1917d51dce3748773106d2fae52c9173163907a651f89cd14721c2c0f44bdd941e124c5a04a69939a124c5344bd589262db25e7d0710915239689088e4979719148dc4bc7849247a2401c80303dd2f0e826832e97770c7c1354bb780de0fb25dac56b0a292ec618f829108852ea68c3890897470e6c4324afd85be0bb457e4909a7ea24247d382051ee52e2e1db8e1e970b06f40554b6fa4e21c4a46ac6ed06a903b636688d481c703b4071802096b316a42d583e8969f4ce469d4b2d90162cb4104820317652cb64058bc5040a31da58bcf552032084c7044b0b8b220772581c20f0406375a57bd34115ed2be60ef81fb0663202c1984af7a2ba4482576c08d011e03ba56cd1870a764c741d745a58bf619f425040c5869a16940624ac98dea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1c7e643bf8a760f2c2ba41cf839e3e6c7a98e01040a00dc74580a51ffe14847a6871c839f3ffc7008e8b0c523ff41df8fbd044e3d4c20290db04e6073a314cfff077e089c7de8e8b25961dc4412819e877f18a47fe83bf0b863ffa1dfc6291ffa3d4c7008107230e3fba083c51d04261f341df81068c533a2c7008629039e10147ff46298c523ffa394c2f70bbd18a61398f53227a1d8c3978e0121ba3ef20e7cf5300523ffc3949187039e3fbc7f2820f26361d8c39186291fe91ca67ff822721ee3ef20e7c1cf1ea63ffc290872906b6091c7de85bd13521c4a380c5c915f5073e0e7823b22a6461c7f78ff5077a1c04394c0651f791c0600b8033001a06fc04f8f53005201f439487010d0a01640de812907ae3be27a6c3c31fe93d1e8ac90789e6f4c6448bc799122d121624283569e6b1bb4329409d813a22fa4b4c05112d1164629085909e67149c36f445da46a460c22e40a1830e02840b64b8d971a19443278f809e63403c8f791c69e5b094c2e58527079614ec1fd851510ae120c1d7804324ad3cae87f80ef22b1047e1d5811e81bf174c05880de9c3b06dc24a862b05de4a5a25bc4b71c3918f631e84209e5306fc12287d505d64d4a793d2f30582179428a45bb90ae16ea780c349069a210a77ec2a5269d2aae55588ea9de7235c9964a03939a28fc6338a029ddf2b1c5498a4918cf319c6604ee1966e06dc5144ed9966e28a41708af295c70b541708ae28d471ba43514ed783de0adc24c4da7805248b2580c19b1b4d0d161a2834116013b4e15d81fa9d4b174c3004e9d96aa022c5684e9788a213125f2c6c517c93a3e0188e789cff233c1634e798a4e0df2632c1bf048a319229fc53f27612e2e73c83c5171539e681c83b91c7539d65b3822f15a539ce7378d9d276a397a738c245168939ae6ca84051bfd0e461c883f30d5d2e8642b8ba09cd31adc3294e378a42450c98d4e29a5c63d24109820d25b231e270fc0d7075d387626293da9beb14846fa4cc5998a2aca283c50d0a0e15d2307c60f1ffe3e0c13d8f2499ff36e41098ecc94af01bc1f7420b99fe295a104c20b1c6608247d64e1b9a5e2a7c751489f846a227a247ca39091d29b69b18a6c96cb18749844143848a050a270cb2f16aa2b4452c8b5b09c22d82599cb6516660ab45b543b1802a0ec225acbc117e235545d94367840208dc64d93588287050c6bb40c9819201bc25a83669a5341ac077813c912b47bc44a4b919a522e42270c08b09c137de291871c9beb37747bf851f1f01377628e851b0a323e0a6eccdff1b9e09f471e4dd79bb23712694cddd1bee0ef46fa4b919a522e446eb8f7297232e4413e8df9077e3f9a62acc5515e5384e82a827d1ff506fe12981be9bef4c1471d4df59ec640e413e8fea9bbb0eec1e38b911bb337d413e8e1e9baf09f47f94dd59ef2414413e8ff69ba73fa47b0827d20693316a048aa8993f0dcc8354b91993e0f1c1dd8dc487ef0fdc0354b899c7636dc1438dcc8923131c2488b91198a2e226d8cf7b1e3e09ec7fc4d85890a36140da89929b572b0c559858d158d369e0d080cd0fe9362e2e588569a33261468c896c9b0b121450748bb809e22ea2dbc62b0b6d2f3e9ed8d2f080e4f5a3ccc01b08aa2f3a0e2d1bb038909a613487989aff05cc07c4d7986420cfa6b9c16722e1335666a833e9adf372c71b827d1bf535ae2148af49acf0a7c33391349acb0ccc19b830e94e3054c4444a6ba16613162628a5f14e2130c5354d598372442405449f980ee27e26abc6cf09792c16a0e8b0499ff33fc71982111b95354ea2486730ace1ef2617c06d17911ed63da851d24b50176391800700b92ec62008c2e8c831b0c5d8419f880a067a1cfc641073d0966106825888270d0c209454d8a9a309a076c6d501d912fe34584be8fcb073c3f243fd8d520ff2608c1b318212ec63678bb09233246487f4b1996324fa2080c2d5020121de164887694df0e7437d44c7898e29ba6a7c25f10d20b148818d1c9a1302946ba439d873a2bea5dfc19903423422544c00f177d03ce079909085bb2b1454482dd13c118fe285863f267528e63628a389a9b403c2394d4980622d2a6a3d023202e192c80f44c5a6a213121cfc39f090d350e11982c687370e6c2da841a9187230c5774d41a5c6515c370488f911e0cfa27ec41f230e13f269fc7f51abe41e269cc87108e534d60948dbe95db47dc5764d338a221082694d0311c6103060608d289a6331dc40848c1807e2302695cd2b060d0c7618e833e99f332340b38c36972f0adc18f81ee95f71fd421048c395f610dc4c04269869609a237dc0210fea230a1afc35f0df5133626691b8898b2de42628b96973b33e401044c7898e2e72576caed16ba10d44cf4d2d8566497a695c86901c113f620e841b01324f3204ec4fd057202725d3c9e7009e29da408cba71021349e71d82051f69348e10982071bbd34866db8d1f840e369a68dc3a3237534660f08978974f2e9c4d8842713711fd604a87f49a2f115c5594aeda3ee2d420dfd399037e02ac576813a9a2743fc4844d11a4a62422070c0e1060d343e7a78f29041a3702684c07120e11806291860103b9341e0528bb29a0741bc1634aff9936091a3f7c7ef09010aa643482a8900733f4847830684db1b1413644a7894e2bfa1c6c293071909b636686d51005) (ReplayFast.packedGroup 6 0x15449d457f8b862dd2296c52d0afe4022769c04f143d073605881cc9d9f06cc94a4ea7a532331a752d45112a11fee1e287fa8e4b029401287250e620164002909e80c30d940304e8b857222fa068c0d10f3539ee2d082309cd30b640f0821a9ca30bdc3ac4e01869a19141ae46b18d6239a26ddca8b1809369e2028d6b9cc610047588d6b08023ac46d38e011c9a36ec3ff4e01880211bc7584df780da1fd41f7439580720ef41ca4dbb8a4207ac7554da788da3ae26b5c4611d4d017614c8776805f00bc1c1922700ba1d8a400c5211001353e0e28734900307ac3ff400180021c120f5c76110761d8c01782870ba207ac4004715803a1c5218dc68106352e860d38ba08f3300443cc439d80320e72289c3bd0a250c2e36a830a8fef01043fb4d3d83a2353a676cd5f19d91de63bc910a808714ec0214715802a1c521cec00d0739332e29d8cca9a5b0f646ad460b8c1650da472c51507be2392632c02d19b530be6b58af2829b053453e492187e230bc1f5491f9a7a247c49043b7876e40141dc8e0c876f0edc1e28e0296f706fc1824b3d8486090457647898f122d8226fc61d09bd2ce692a824515851d1e9b88b5c8b6b31943c244b9836e1d1c25c44878c3215b433841638982102c26240af815e4a440b142dd8b6a121c16e841b07460e9c29d8d5b083e2ce45d54aa59a5e124a3a0c16714d1150e5af86ed165d121e2da90790326068409d841b074614ec2a3839b1a260b742da90790326068409d841b0746356c1cd82c906fe2aa455e8ac513c2121c028896c890f43f43a042dd8b6a41e40c981a10276106c1d185430a76151c6ad839b083e1434284850119422cf49e582dd090e2a945a1c3c307823832243d3cb05ba382480c84871d252cf60c786730dee091a59cc6f51685093612686ef0dd22dea126cb390dce2cf2019c0331a5a36ec12683cb1e1a00e478d8ecf0f8235fc72845858b0a4372126cdbb1e360f0c767824d155101ae03590830c9d362e8598864849b34b46dd8527049a081436f8ede9a5b36ec7928f231ca23b3c3aec2130f9a1d743e583c51bcd31661ff8bec8893460c389424d9dda3c942c180331b7616f4728840518b23b3a019cdbb00663c1c1078ece806709340198f22849b36ec1098ece806711247928dbb1d9e39447768521049a101405290dd25ea00cc39344499dda3c941138dbb21ee39421c2c1bf0709093687c8dba80671dc418880651b7600942c18205014e3b7c139853d1a5a073c8c38033049a3c341b284489807362c6014d5184e60c3a0bfc213007200a46d381d90e3a05fc08381b50eb61bac9348d509bcf14742e1840520fa156a27bc4f72505360e13a81ce9aff02941e1871c99b32d842648a588f6b14c43da47fb814a1fea5a6cb4d1ef12bd602586d6885b26042168af499a3066c0c9817c86cf080464d942706cd321688d86b519012fbe37a866e969733646bd4adf8916246218dc14f063529be2308e60830306fc0c049d584a6345c53781d290470dac40844c3958e130c559478b817a35fa3b3c1bf061d1d56708827d1be51c2614b815e8c9f00b492e42558b06426c38941e78b863d620e6c5d3039a079c3aa878b04a919060d791ca8c7f06fc47c4629837e283a295c25f0c7d088e7948bd6806700140198223044e07f2243c3c513a9047e36a86cd0d8a0034008811e888b1b3436283311da50c2e36282b704d10bee7db82051f050b4637b82fb190909b637682ed25bd07fe87a861503fd0966846847283e709b424341db832e2cec17686da82bf02fc0e881bf0d0a05dc5a5405b9e7a09140f98f891bce016c1d98f330c523f3a02dc1f31f12016c21d8fc680b7016c0ed81f31f12084c12c405b85a209cc01c802903b606fc04f805b0e4a208c0af8fcf0a3a4acc324838482bf076c0f9815f1f110b460ed81f31f12027c384825883b7027c7df81db1dca0a041688fcf1bce083c18583b307963f1c01c935c86170b447e781f31f12091479942d19f7e076c7728281005e360c3b1873b1bce0b447e984671f9a11147e542d19b0619043b041db9f7e379c0ed8fcc84b3057c7e741f39bce081401b82591f9e0b44327830b1fa6199c0f9430b813e37da0f9c029006e027c102805b0e361d9c0df8245217214ac0f982a7061609cc9ae464f9f7e08140df8fcd025a2782168c3c31f9909661028029006e06fc04f85310a3a0f149da805b04e61c6c39287671046453c2ae82a70c920b441858fbe82bf091429e90b91fa6379c0df823b22160a9c1598fb91e7a09643ad90cd09d2057c77241db88e23f4c3278f3d05062b7c0ed85231dca1d84234883b10023f2a56fc6410ec2076a320cfcd210a049c14280011e7a0f0c8f9438d84fa3a920edc52300520a0c10781da84b3148c01481dd0ffe09f47728fb906b60e320afcf3d1cf600b414e835b04b23e241c6830f1f7219240af8fcf113235547e9415f86b60a7418786491bce3f4479e82130f9a1d743e58fcd078e057a12ccde71e7a39ec0168fd10a420a741ad8037040a07643ad87670c823f3c298862904b119066688f3d15be3ee405f86411bce081414e835b060a0c3c153863b0cd20eac5f783891f8e0f2ca0b4adf853a379c1ad8029040a38047e78899061e3f4c324852304fa2b7a700cde7053a0d6c31489a98a62147401b82588c53)) (q (ReplayFast.packedGroup 6 0xdc76b4741806e387a39ec037113d1c8e01b8b968e1f00dc67246ff806e33d236ec03717e91a5601b8694818f00dc06346d9806e31ea001c03700051b4e01b8c3882eb00dc0ba46cb806e3142360c03710ad1ac601b8c408d5700dc5e1467d806e1aaa1fec03707f9193601b88908c3700dc422460b806e22fa303c037107917a601b86c08b0b00dc41540d7806e035a24dc0370935126601b849888cb00dc2324443806e110a1fdc03707f50f5601b83d4872700dc1c9438b806e0e2a1c4c03707110e1e01b838686bb00dc1ae432f806e0cba157c037055d08fe01b823e817700dc05d41ef806e07ba0d5c0370355157601b86f30d0e0e2a298d1cd08a2501227bc03704a642941ae8ce084eb09d41408ef489e70a0c01944eb955225b421b8ac2896b461c9e687d8894b28ac53f8b0e81ef004407b8b6484470914111445d8e7a210a211c09501e5036e06d8d7687e3399c6d182051ced0efe1b18137061d0e3e01b85c919c90e0e01b88df0d4a359a1a7d37116e90d361779294869727bc16589f686932b8c3814309806e06ec3fc42718c724732136c3d9084507ae2d691d5194d076664c8ab2834f1a7401941a3807216120cec527077d01ae207806a832b19fc374819505922faa0cad2010e9e2164067879d178e0a9209cc5ad19963132058c55704d901fe016852108b901e6358869e80af2e343268f54806f02c403c803700ae1df40d186cb032a1b643398461091601fc09e90fe816311bc03cc079006e068c36986dd0d96065436c8349027a11c407880eb0e1d01e603c8057006e186c3be93b900fd01e601b8057242100de09c80b108e230dc639805719262ecc5fe846d19f2202c106803700f201fa058c0b1174a04e4236819508e206740be86d90346119c24580b1032a01fc3be81a3175a2f7c09d8740816304e4405820525121df423880570346065436c8467091601fc09d90ff0c92069c62d8cf3025202c413d85e8834f00a410283c7116104e609c81a717e2361c02b8d81101614c410384f6834f04e41388057061207ac5f180291af62d2c0ec875f0e2209c402b81a71ada215461241a780ae11bc2308c5b034e01fa184c13904e20c245d2834d175a0a1c1a58be8869b00b4405820709e62f04924827d0ec220ec5109216869700b42e18405162d0c2609c8029101600dc103853104e2015c1a6834900fe48541e3864b071e1574139882106121c8c37f413997fa327402b8c9310162ecc64b8025027109c602b851d198507ae02b880b040e08145f140b1816202cc67341a783d6351209cc5c30ff5015e8608056805f0a1c0174057834606541a6867d069e015c0d38ba5175a2fa41388409179a1294570828702721da45f84271834e2e9402b85270efa0df4236846100762f420d3c0570cfa0d3c82c880b040a069c290827117ee1184609846d00fe07640f58c3084e319f40d385211016081401b8d7f00fd069e405867d040a015c1a78c6108da118403f8d871a96148c0f5838280af0d3c33e82530a4e1df4405834b0dba069c0ce834d00ae0df45768c27001e00442de842120f214ec6c583f10afa143c13884b5040a13ac6b88cf718563374630840304f63422275c4eb080a100460f44eb91fe202a25ac0570efa149c1be800f034e1b740ca8c2720f2094c0ce84210a76362c1f8857d069e003490691f515da16f433e9059174a2fa457081d7880a336a02bd27b0696102c2de83f5032a0d3c0ce817d0cfa4164129877d0da61b740d38349096a2cb4368842107b614ec2ee860b067e09cc3038b1703ae3bf43b192470e761c8c02b8ce91a9635c461584eb18c1015e4058c07187e33340528056896b1b4c1a68769214a19f420586d30dba0d2436c8195069e06740be86cb069a1da4387829120b2094c293877d1016068c0d38adf08420f6c29d85dd0a2a19249049335096a01fc102849295bf1df440586d10a9a08145f48bdf0d3a2fc21a7c6d306960d3c1a4847108de2b7c12390a5053a0cfc075929a95bf149c3be81a30d961b64238908d08d201fc658866f07ea2b7a33ecc97034e1b7433e907917fa341c5d98c6f080a4374398882f178a10244d54bc597fa1df40d18195033a1b646469281193a11c4233817d19f201fc09d848b14d119f664b877d184e480c0d186d3032a0d3436c867d08122f14852892b08ce1da4245814121fe01fa5e2c77d184e19f4204854d0efa0d34646869d193a1da459686d08cfb1df461392030b7a32ec29381a3032a1b641a4890f081601fc09d84c108c2133c26d84d909164a4c2a68bdd14d23304374867d0f721eac4188d07186e415c63e886f17d92b865d68281050e2f1444c8bf08efb30ec615926f18761df46058cb121da15bc780477d98762b841d9880b069a0d248768bfd0ade148418681210ef930ee8768ae1014a43040d186dd0d9606541a686d9069217341e5856f00fe123461d885c95c31b743658ae1079649b2570cba5034e1b7421081a3032a0d3436c834900fe12341e68be9080a2b842b78919187734dc6584ae1a1820362510c64b00fd208e61d8a208e972db44da842916f91cae29e8ae08e3f09cc143827d1c8e4b5c74144ff8dea455206cc823240501e6013812909fd00260b38e34800f002402c8005000e1d2c03c40098e421c7c842872b0012036249dc99900a6) (ReplayFast.packedGroup 6 0x1e7e0f7831f08851dae8c393da8e632e54554469ba63645ec6f345f9852e4b5a158cb1105622df22cec2831b0514ce0df89e089f704a43ea4117883641e466581170fe9112e29c838887f31f6c20d431990921dac734418b924639f20a5c44b0e2501761de8828808b391c6d68f051d861484202818b1e0602940128ee3153e019486e90f725ea0c440538731044e08144178ed50e26454c88585bd002e011427d85df00ba052a035c3f900d5062e782875d1d85052e0198523049236b40a5818b080a3c120a5c0650066148c6d680a5005a071c622820504263b5478188511df60d9401c8f050b06101484f90f9272e1e6c39387310bf21a6434d814b105e1d5c18c87130b3a14cc3cf881490a3338c0ce4841961e312a0b7c4c902de3302136c53b071609b487148338cba1b0453f471d8e3a09bc66b471d9b864a346d24005814a148491d871d0ec6001493a4465866e11923a9c5270aed1196232824311d511962e485cb04a60b242b185690ea61af4419823d108211941c7c5c904a61af42e58499191e0e3a420c2c9048608f499d82cc90671d4c1648832907f2c1451b48338c3a172c33747538c76090c19b82cc8d5342cc354856d0ace2192354c3cd06e22e8a336c04f035e1eb43d887450e6606344288cea882f46543a940798dce105c42680790ca6218435d939c882f1b9c419885f082d16fe37983710fcd1336129865b0a76133203ec6c70daa16fa033c09f00ce01f22afc7b3102d12c612988ca88cb07ec3bc88fc875319b441f80818c762be2021d0f12641003635483b30086046c30e86f50102003418a80192419003604086f50ac615a417b855f04a6198435e800d065e1a2c3558649022e11942af8337053a41641d4876908c2058c5378e851aaa3ad21d4c643096211ca006c55f075248340068e7902721da420487fb853a11ca021c043075e010c35483b30ff60206040820115491fee1d986a90086090c6718d2f092618e40c78c8906090ebe4208e9f077a367a021c04302370f0c1da8d9880871aa42b186f507660ebc3fd8043241a18e445886c10c86119c08d48b18ad2157c37a82530c72158c53f811b916219ba021c5690abe41a42b186f504a6003408d8e7900861ef4458c24306091fee2b4855f0ac61d0637a825325a60ea400680470c724c9c73c86dd0e1f1184360840a8abf094c89085ad25a6011c2af43af8d5215a42b183b3075e16a42d6922f17e64d621d7c6a9076608f431d82530d7a158c6078ad9075e005c38746a98e820ecc121823d21fe1fec30988430d511fee1d98243061a17749ad474f86b60a44712474187664ee487f823d04861b4c186935b19c634ba369cc8727951aa62ee83c3076a380a352c42103421232321d32709160684402461f9a6622c22edc46f0bb516560438c108b2333ec5a844f384a61bea251c1ef0d161b4a216c12b11710ff626c8c268503255c4f689bc84df0a04279426b885a2bba00cc019001a149c1e5853b033a177473c86f511ae0c5402187bc83fb1dec3ce91c11cf507465368a5e81870a6430b80c3070a09aa061c6170c3e0ff42f2829925ba1ab435486a503a209ac1b58467048a06fc12085950b22423c19e832b047609bc4758017018607f465086b52796503c52289e3202d0ff635686a512560a64251874f161e0adc32185e505321aa4352826b048a06fc1fe90ff065609bc00b8741048a027c47485ee8e9f09ac35481bf0bca0a64352874f06561b541378017018607f4162835b11551d3e0e891fa8c870a64847832b10e1164614c84a3865648da14dcc1d123109ae2c885e505320cac13584a3161e0af414d833515fd164614d80d889471ab429485e505320cac137801103a2357c611801b248216441358871211e005c9b684a307991646205837c89470a6c35286a9071642ea14dc5e505320cac137826b10e20a6c29492dd0d5a1aa4352833d03a244841d58b0f0e9e22dc2be864300220df415e86450b7a030c00d8697066a128c1e5813f11d641643fd886d05ae233c58185912035233e48c88e3080a4fda3fdc13f0ff624644e688e3196a21723fdc13f16063bfc80b87fb1d25128e0e88b070946233a321c26b0c86074489083ab06d615dc4944b2d8c76126a0fec33103f92c5e12991209027089c464910280f701ec4094b1580f6481a3a9c07b0ea5063603d818c8e2f01ec38b481780f6205a40ac07b1029203e03d880e961f1aa435281ee861304441844ae3a0463d5c13e8fe095c311a487584ba95bf0acc57c4a7f8a4a0f5428a41838a761efc0c14a39871615da510ca3923b927de03a807093df0b245158a870c7650ea4e0c333048d019e032806700b523fe9cc87588707359c354838291bf383c2028d96917f39642028f5a9163456421048ad9542429244fc00d002a08b2448c0eb16292166034863517dd02c60dc80b090af07bc34386b08fc31bb43f08ece908b199c29388450de621562bb86a5071521163338578907b399c0b38f7c88fb22b423e8033105709ec0e7447d84fa11f2405c52110151f36412882f0ee21d949658fc51bc61f3479d40099b7200246d04821828e0c62405c51f1eb91c7e74d871f1cb11fee0b389c08ff30acc2d84037806e3a2a3bec03718051da601b8f2c813b00dc04e41f3806e07ca0ffc03703fd16ee01b85ba8e9f))) (q (q (ReplayFast.packedGroup 6 0x221215ec4871aa509a613482bd0f3d0a1613c82851d8109de1ec84fc84c700cc0e7827708f909863988ab282b3094c901837507b205646be83771a7d07460c881a1018d06a66b58eb682d3217c4bf8a7c82bf0e645fc413384c22342092c129008903a611e8c86800b03a400283cb125201246718243026604940564133894a2ba2092c049000a0f2c1228ce3047a049455992530c260e645c78a2903b233245864125827e11c4550804901d611bc57088ad098a4f2c6a38ab6800b091402483cd0266090c002813f1662033c238846f20da11a407581971676297c09286ed135602940b48149028e2dcc8f78b22800b09141e6804902660014293854b04a62acc92991bb06e6115451489ab16ce076458683190fd504ce121824513de076c598906c81d3036c2d680e9084201245988243262e28ac05640e98092177467193cb156501f657b8d3a809303dc0998049079615bc1b9861d0496057c0e8847301ea03a403e8afb04c6001452f80cf082a508419c881100ea090419284bb049a4d4c26281a90f8a400c23b8b2083a303dc09980490c3a092c0af807d08a60dcc2b783cb08d20cdc15280cb15f60744131c1ff048203620ffc22310210746002804509f620520afc0f702660f2c230841500921874a10807d08a60dcc19c856f03fe1b1437b815f045217c4131825f15f62a1c408939904760cdc0e8415f83fe1bdc36280f702660f2c23084150092114c19c856f02be20449cc823b066e088c0e8cee1156607443ea41ff81ee04cc1e58461082a11bc024861d284201f422983390ace15bc29387bd0756057c4088241054a3b841268a8704922cdc1ab87ad0f2a2db48d78b0c82bf138c19b84dc8267296c024c1330ce211c409f8a2902be04cc3388471027e03dc1e68615087e345c9e5804903fe1bdc4d58ed9009e383c2bf8e0c82bf04cc3388471027e03dc1e68615087e057c1208ed9087602b402293cb085a04a455a85c31c19057e099867108e204fc07b83cd13b610ec9e5413381ee149c1e5856f0db206fc09987d5113a1f640488bc90c1a3bca099c0f70b121b640df8ed9000a3b842b3856f0796149c099803108e211a477984150fb22cdc5598b7518aa4dc43d6879504762b4c11d8b6d0f762c340af863b267504ce0df8ed9008a04a4579804501aa1c7452f846d02651b662c480f70ade0f2c63888108b1303dc2b783cb0482204468b89fb0b1228a417286d9008a03541998a5e8db303dc2b782411a2e27ec1e588110b1228a417286f70a4e11c42378ef305a21b644d5804f0ea91626293813f166211c4779842086271c0c06d40f78626149c07b86c70dea036c57687d90a764a1a07bc3131cf2004c747852701ee119c30680db1256357c1a485891066517429d87038fb22bb21a4cd5f05ba207a07bcb3d06263a3c09f8e790cde0c5431a863b17aa02b407b8348862719c4294847108ce18741be846d001e004c59e86710c2e04fc2f990f50e061b1476c813f015a01145ea8b270a62139c2628a5f1c1620a418947038c2a43d433983ab0c720d245ea80ac88c7118c447434b850a0a0c76643498e060d241a542c38d9a22bc16182970dfd26662b28bb492d3172453f41838796060a4b0c135026e06aa49ac7f5004224d483c48cb8a52179458b45af8b5e16ac2d68b47269914764658c8a870f147457141259b86383c708851f0b7a365c46f802d0b9617246f1871319d22094139871d0eaa1dc41c3812510c524ee8a993cd0b9924d603781aa925718346af823e84b743fc05641d183a24d4c12683570f521dec3d88b6715a62db468581e1020619040ef8b0d04b62c8a1d8c3eb07620fb242dcbb118be3aca350caed189a309a1acc6e906b21a821cbc39722751f1e8c39403084101463e389e100a22aa23e3c04f00a6287a20ec41d10b6108222ac7c72652115457d492387b631da47ec031027d0a560618294903f41e46678cec8f374f2c9dc477782224b42288c2530a22201222dc45b086e26144c982d5128119e63ac82cc8c4f343452a451d8592167462940ad9c1202b40029018815b406c7aa875d1d2500d631386790bea1b9440792cc800b3d5470488fd033a400401c83651d26029428e901b000a09cc49140059c123d54014881f006a0014581911b0cba3f0420280a521ee43e43cd8227062202b43bb872a8a3b382474980a50a3a3d5447e80351de6407480d892304e6317414380451f8202fc87b90f9044e0c4412383610885248e20280a700ca3f0247ece932036101470480a5004a16f47aa852116de3f0240fce091d264fbc1dc80a52002067480d823d080a461c7aa8b030a424bd47e0451d8476382401a809f1eaa207c47e901927de0a8428e90010e7232a247ec245013e1b7c0ce9343160617ba40fcf551d260ecc40f80052035208e2388044903f08ec03a88fd1606208c0de901b1eaa09047048e93013e3f042908405004a019487c9397014e0c4440f48fda0323d5470483b3013e14741508739200210ec7ce47558eaa370a0bbc17302ee06aa471c6ed0cb2214c3d98dda919f42f45db83ed28222f4c0d54313941628b41898a269173266449d896913b522c6871838a90cb1bc46b148618dda1ba45cf485f926a2582428c245033920a60938129202d205646f8e0b1b2e059c52f47db80ea12ea261c4c31581) (ReplayFast.packedGroup 6 0x1794114861d0d821494063933b0bca4bcc1238c9106d601240ff88f6818f197414a933b0bca1abc162819103420c8c06346af8cba0a541918778822b187432e82950a4a1b7c162811518c6198c3b7879e8d33197414a85250d321dfc35786df1a3a0b12357c525052a1a643bf856704761abc3ab80d88eff204c11a8cf08eaf026c83c46af844e232432e8663052a149441986c1046a3c9a34cc22711921abc2b3866304721a6411a88330ead1d966e48e2f27e636723abc2950cce1874166836b11ee0122357c5250dbe1a6611d8c9b01b119ee2e4932c8ccf0a541c1c471027d033687780cc852b0a541c140cd84a62e7483580cc8b63146c0cb4295853e0a5228dcf35253a4a5214ac2950a35161631587e08a3722641218667060e0444129852511b6159428d8bd90d31146e23885251132090c33383070222236c1b585851132090c3338307022204ec0d691590d5a149446d8565037e094ca0f84f70c4a0b242f9854b06a61eb44268f350a36065a2c2c8990486199c183811122b2149446d836b113214941218667060e044446d81bf1676146e1e5906c8a1b2c0483645058a422c2a226d1bb0efd06ce0dc81b312b10a4e1028edc836b06d428d426d85260fe41368525000a01242b9844d08ce0e7a226c471027e0124207d25301590fe629283f90aee14ec29b826d0526001418943f984da0a4c024426d86d611c402283f908da382c2078d9702ce02b409f844d0cc61974360890514b20fa430b88d9065233442b1853704da1fca226c5250bba51542bb850d08ce07cc87f440f87f20dac70284710a4a11342ee85771c060b742078b54889b0dac23883f91c0a149448284670c1a0d245aa8183081e380a1fcc36b0076102c05683b51c0614ec2ee86630cba094c36083e88527383c200846d1c1500ee2368d97007610241498e111c1e149c4878045015a20046e1403b8a4e0df401d829388c2381a08fc3b3023e1e0c08f823d2216094c596411f848a094c37983b30b921414149844d07f215a42b1904d28ba229c3f4849b0672090c19584990b1610240248e8f1cf204fc131811f0cf2217c46f43f98a4e0ecca2a85c9089a0a4c12286f30b7a1a5c51c85770d1214ec1fc83f504860ce448986cd04a60ecc469852109de20bc3b2858503e617d48ab8b31045616c421080ad04d60ed41e18dd68beb23ac12d458588d221c482c826303b90fe61d985770a761bcc51c868728aa1724129850512420ecc1fc8576889b1bcc292823f10a90fe629d82450d4108fe129904d047d0a4e2e482530d561bcc1d9829307f20d6c22686a70abb149c51c444d84a61aac28286f30d5e2a2c34394551d1e39e429385dd08e6004422f844d12350fe614983b30b92094c35594550a0a1bcc2928a7f0aba14ec49085c9076651541298a7f0a7614941fc80da85270ecc42285c904a61aac37983b30a4e28e434484d90d9a51541ad8293067211cc43880e085270a4c14e8d2a8a0b142c28785050b0a4a2a0d8c1b106a61ec43a6807701423562240c63522a200e424045a380ee1eea28dc0850f0112063748341288e120470e862b0a3649cc29785f510321f2c3db87570cf620242d188168f8f02344fb47b5853e2c3c19f46ff85fa28cc0c0429385261bfa211c099084633423b9c77316c11dd67558e5f0f6a39ba3b9c775147d0d8e5048c6713fd070e1b181c28e7f4fe439f8493164e4ee239fd0451ee24e8475442618ffa098234cc5cb12d117062e08699102d1cc60fc80410f8d1b6637c8b06835f1bdc0d741518dee0692047c1bd0336023404781508c7318e448b4635836e1fbc94a45f18c6a17c235ec25d01991aa68c381ea8d3f094c33086bc8987250421b8a3a8943051c33f807a88ff101474d447d95f6036222bc6d90ce22b12228c52127a510b60df82451199085610a8211041e367a142c67f0941098e23e826305060a121a6cd2718f106bea24867282ab06bc19e81af066602e605c8337035d02e60d78155158e0fd42618457153a25b40dc8a81069a1adc33b92b701721b6c425873081732b1405c84e5281d0d36563815508ae2a0454e815512da06e41fa86db0e621004425873f197e1dca0aacac707ea130c0d784c107ea09146628333048a2b0c37381bf13c20fd46d588c502aa2a741a686a917ad0d36562834d0f5a1eac3f6883108a247bc43e869f0be61cfc54080f508e506be3f18335098229244f181af06722a744508687118a13042438ac5197e1bb41ab87ad109a115c3798af7214a07bc2f986250ca6152c03e41af848206fc4f081af037e121c47c8ac5153a27841228687085a1eb43f687db08a31104228847f15791ff61228cc48f8b33043fe91488f7b27944ef835913ad138e27185148f7713248c592f68f33210c18680ac8eab10ec1e64715a7323282381c33f27ee32e41888a9e8cf319e447542a98d6a0aa2060c01b01810946129889e820b094408292b88db3478443b80ac8cab174c0304589a25238041b8865a8aff167462e44e38d22162a25dc5210e2500de0cc803680c3072403044b9801e1c52252c6ef10c1121e30b886488ef030c492434d836e0d3222ac01f0f310e7600b839c84ab094c47240af83960952031c063015d113e013844e88a71954642442d86a231d220ac2e109710ebe1648aaa814306c40504319875e)) (q (ReplayFast.packedGroup 6 0x10247a3422da3aa1cc20c1c11708da4c3a08bc5270baa1dbc2d882530c221aac12985b1065e149c30885630d161754237915921de08b400184dd08c20ddc20481170305000e0dd8607000508b612985b1065e184430185d508de456418183010842179c0dd822d06ee036a308c5270baa11bc8ac81bf04a601a40ce8bc92405180e2d8832f0a4e175417e8303060206fc007801506fa285c26c91370bce176c12345e784a6220419f45db8036003c2bd45d5879615bc2d881bf01b216de8ea81808b6311bc09f45a386ea196a2c2c53121fd0f5e0a3818c8407080c6ef4393837e0e4c1eb4577a5f60a44589431d835605dc18e82c68aab383c8128cab08ad1546285853d0ba914961228b45037e09145cc82ef1475123ea2a85dd091d144e73282131d6d143667f8f2089f749447c1449b848a2e6a241c603147d11fe4fe8b0c88fb167c2d0870688c70b84022445d94d6188a229c5510aaa2b121fcc1bf13e90ebe14e9074874313141b58900872f11c433840198032177202ec7b700b90e060758380871f0a7418583630cc200c45d5857b0036340c0728e8886df222c5bd43638cc20d6c564849b067d0c2e1ad829d0a4e00c42ee876706c602fc18582cb265a15ec5d54363853a0d6c187813501d600c407086c50d9a176c9a7833f03362bd21a4c031053a1e2c1ad8471180a0b5660a934e859f14840ee40018ffe1d8c39d828702520002165c5c90b961e7a162c35b05220acc3e483052216500c21f818084f31c8c19f4229887e232c962421980ca466496542158dea1a7c583401f803e29a4056400b91be07cc230800b03ff11bc022400b80163a442898e8c83e707cc2028403204107ce74c84011d29002e20290070016405200cc3cb033a006431b8bee805f202c02288bf11be11fc0948ca3005d05a60a385a282bf3da47bd83ff1cc103e610a8cac818f4f8464a407988420362012cf4b04f23dda00fc01f149e270c16a8a4c803f007c4e382cb1389007e17082cf14a100761b18a22802701e419a8025018e15e41b582950a4a0094063911b03fe4bec00e81f304da02b403c86110c42199c2f9854b0432004c0af87d5052a09b405681291045004e009801f01f205a210cc33d00f107fe03c833d0cce0074012829503e602b41b59253018e4dbc11d88dd0b424e7c292911b0a964d549f684051a4a503a0f9c0790c42009433388ea803b094c00e80c7004a14942b982470a76475440880250a4a031c2b9853b0d6a15e4333829507ea0dbc2f381f303e324640564079804a149423b822903e201e40ff8025018e06644438a8283ff152c2f98667004a086411482950a4a031c88d807925f602b413682c505460114094816903fe11dc00e837320e23cdc3ef83a1090622220b4c893113622940b48896858b11dc311833f266a06644684079852a09b405680c7004a01e40948045054644d203cc0250cce28f414a80ad045207fc10c80250a4a11dc063911b0cce17cc2a582c50dd60d2432988530f66235450a836b00f2163459a43498c4a0b042db42c5939e28d42c28a108453031c012832d2269086601280c704320cdc1cb4219804a149423b801d018e446c2ee846706e611b4238925919a2012c079c25314e1011e0bb804701e507ce06380250cce0a5429286b5223611720f8c0c7004a199c14a852508a6210a00ec1f3048200940f8801d0036003c0638525265a11f20f9c21903e6199c00e801b001e031c01282950a4a4cb488d88430e2a15ec1234219818e009435a41ff804a031c2bc41f3852a02b40f8801d004a199c0ff83f512320dac292945508ce07ca0ffc1ff052a031c13680ad0cce11c427d804483ff07c400e801b001e031c0128525265a2bea0f8c0c7004a14ec54140f9825203e402241698c5a1f82063c24504a605a40128467018e172c2e483d508e20f2c1b9850d052a0dac00282431332076c47b86c10c4a031c14a8025048a094c0b4846708e20f2c1b9850d06d6090c33385f30a9602b41368045025236142d88a0e82d300942928476818f009433382950a4a15dc89185390a76090c06384770581031e421933304b5009630e8295004a199c2b78245047a19742b181ff26761cac12985250cc617240f8847104860e24345883307aa119c1d783490f7e0fe406388f502d107fe14a8025047a094c29286630cba17242b181f114fe18743bc838e818f0a541624025804a0a5412082530cba198c292860d018e2bb415e86c1079634c2063c02506460cd412086630a4a0dac2ba88b1099e0562012c0c70d3219743318667052a091c0ff8025066e0b34056826d037a4e6403a836b01560e4c0468ba111ee28a4125812901e60112012c61d0cba0a548f68667018e0b340ff8699048e0cfc14a826d013e1974331860d06d6094c114857d0d82118c1889139098a3f0c8108e95201600941ff87f083ff1a6412380c70a4a15d460c80690a0e1abc29d865d0a4a1dbc58786670c3a0b340ff8329043107fe32e8b0f0cc60cfc84c81fe8d5f14942ba865d0ede2c3c3318699048e027c063910b0cce0a542f983f50c3a0b341fc80ad04320ca484c935508e2416402281290e161ef43818d248433187433188b1067e11c410c42c587f2049405641ff852a1494024892111ed04561e180ac818f0a54331865d0d3204542b3933b25e6) (q (ReplayFast.packedGroup 6 0x2ddc64385fb018d07f60df88eb059a088c33c8baf0b6213f43ec86c70b0e0af20c0c245030207c49a981bf0faa06dc181817b047602b40fe824d06ae1ea43bd824517ae06fc024891916ce2b4c309847e83fb07cc46f812903fd07c61b5801e83030c0c00f81fd03021f5c1fa81bf03e1060600f817b060607f40df8a5d26aa09cc122823b0fae02b4241925326de4e7c46e940f0b1a07cc47b88df0302168481493ed095a11bc325854f202a113c02241fd94b6094c0fe430382f6007c31f8a5b0ace4e6411d85b7060616c43ac8ad70bbe46ec3fb8249170a0d7c1a28eee86bf18a459f8b49163629545a08acf23d2040c32087a2868b06fc1758a0283fb02440fe430390f20c0c2b685b117f10c0e11d852a83fb0f2c31e417b82f60ce40df88eb0de206fc166863b0cde004c339417b803e0dac0bd81fd0497002c05641fd803e05ec0fe80ad03e610ec1e5846f005f00bc2aa41fd88da07ca0bdc1bf067a007c5148a5f06722bcc06a804508e206fc19e817b1452297c06a80451512092c018846f15163cda0bdc049037e103a0a1c2eb1989007e4608143060608ec0df801f04b609142bc81bf0da60e6a00fc01f087609140ce93cb1551007e0fe88c10476091400f86170de20d140bd8c1906be1f6419c93a308c6149ca24921286bf0914a0b417b848a027c0bd93cb0bdd0d1688583a8803f0c0c0fe823b00ea4e6400f910b14b60e4a00fc35f037e0c0c1eb81fd068a09145ae80ad003e2f74249877322221bbc06387b327ee17045ab863316110d7e18181fd047609145ae809f0c3a060c2f787d906be2b445848e9d28190f5e9cc943083fb0c0c11d80752732091431d875903fa3ccc5f041fd8bbe09243ac81fd15ae0e4e0df81df06be1dec21c8ad1008a342c1c984b516a90d7e0df9355048a1ea43a38b2e83fb06fc9aa8b2f03be09145ae86ef06ae1ea45b08b1d0f3a19fc8f481fd14950c0e9cc81bf122a0fe427c85df15ae092419b8339003a2cbc17583028687091404f85ef0fb20bac9d142a1a00e0a84812420386860f5a063d3cb0026031c70882031ba1031e9f180c683030fd423685e903e611b4294847108ee0a7c31185e106be090c0c0435f8a520a7c311846d06be0f540df88110b7227ec5768477052a11c444890ef079a117429f8bb11b6117a62368ca503e5133672584051e3112ae65e8d9c882334bc20293d687fb0a443fc435185221fe456f42fb85f638f2040c6f5031e43d411e808085c7004c494423f85be0b8c562413d89b6036a04cc6f3013204f449485cd154216ac27180da827b0d040dc813d06a209441ab87b10f521eb44268099047e515429384cc847f152c379824507fa473c0098d63214a4a4c33b8689163a053c5ab87a70c56203c32c8b55010e10440c684790955026609e81b906a209441ab87ad109a17a43798b070a96094c2d685dd0842026404a8f2b047e2d7c3158b568c0716b42ee8b31084117a609e85e90d9a1bcc58385ad0bba1a922f4c6f30aba2c1a11fc65916bd04f63798253027a16b4583823f0ad2158c08b87e8827b094c06d813d0ad2158c82685e901b61b542714481836e4a543d6884d0fda1d143d99151009e12022f8c3d91aae34b22f3c253028723640de81428a27144c6d045d58a4239ca2dbc1bf107d118e0df8245180216d423187848b6b09142da406787ea019a1ffd2bb07fe16048c245b1887623fa00ec01d139115662b78cde89ef155c3a444e389b213da211cb0701b50e6e9dc839791f202b203ec25300f90e0e2a582c90ca2063c56243818a5211da181c30315190db667192fa84a32cbc5af8915037e09449ec8ae705920bb4368826106da4bec6718bca86db0db410091570bba24a21b6c5ad04a64b24210809901c619d2181caad18ce290a128cb5f05da13aa114c4af09b9074e2618a1e82f3108c83c4141952e106a09ec43f258a094c5ac4079821a04dc03c84710ce206fc12988d724060064699410f92a226344d187c5133901e6238810d026e064c0df867111ae0f2c03c410d827a11c4087810d225608a409e8141079a41a41d9830108d203ac1818117037e094c60a930f286e17c41c089f307424f6c68b81d306da05e41cd84e2845308a40878141079616da114c1bf01b1050608781bf0281060ea0b930e830343bc448934e827b06fc087813d02831bfc901413d827609448fa810f021a44ac129813d052a0f348348181185a176c64f413d827a159c0878253022e149c33487e7112243bc1818301021a35e209ec117112243bc08783030602043460a9437269d043e09f8397021e043459883cb0a4e06fc129846908e22f9c06c410f91fa04f473c8141282e043c09f414184a6006c00b8d28827b0e0c338410d8306043405f811708e211a433888d70a4e04f412c810f806206fc12980d90282043c37d413d8306043423888d70ce206fc12983cb1a660362086cc1b0452179409e8301021904f611485e5027a18743bb4229827e306c08b83011a99045e2d88117030706fc37f80d8822f060c08b82288307060c2368559022e10fa228c52308a115662ea83b30306045c2d882fd060206fc23785591e8e102468b89fb0bce0f322acc6491022274c0e983f51e92183c6ee85c30bce3bc42978559103a1c443898c468bcf41a471445d588de06fc0c1920315da) (ReplayFast.packedGroup 6 0xc9411d8649053a41640df835b26aa0a4401c82c9048a02240358e17230e2424662803b02f6356c54e8ac710fa4fe402e8bea80d70f0c1e08e3b1bfa35546e6405d811200e403a803b01ee06049fc405b80b61d5400f81bf06b60c3402e843b2375017604481bf21fe211a02dc01f037e008c1ad830d052200e49cc82450e9e0b1c36a805b0112050c87f803b158633146ad8d2d08a610249fc904480b70f3400f8023037e1d3c1ad82c906fe0dac02d8ac5157a2a7431a89e080b706fc2088d10804700e400f835b0ece06fc744863b004608ec19f8311048a0174162806700b62f5c1b5803a80b7007c122803906b60cfc1888767037e3a2431d80230476016c02e82c500ce2b0c9aa82c900d60ecc1b58ab314ee14cc07e85a1153a292454093ed01aa3b346dc89a91db901ae00f8245037e0d6c9aa803900ea0b246628a4915022a744f08ac706a61ec43a6818105b62b02033d3d70822034202ec01f06b61d9c01c807505a9016e00f81bf0062016a011c01f037e008c82c805b8e120d2201cc01f037e02dc19c8e890072185ca1b8c35016e4e6430b94370d0e305c31d8baf0de20cac122943910a23ccc3ec8313058e102c221801b07e500e605b801f037e0ce4744863b27322ebc378864904761a5c35686a70cfa061c02e805b00ba007c122809f08de505c1e585270766068c01c8eeb1d9a3c2c6dc87c100d61ce47898edd0b7611840f840398a6e091404f80d300ce07f47ee8e3d2076413c276803900d604a482080590b761c6c20687b70729034e04f8f831b9e3d0c7ba8f650396019409483650072001c02c871b0e421bf441d80d309e107f600f809f00ce38f481d904f0e7200e40948fb70e0a0d443074067848a0a1c3ff86010ec6173c3978d5f18aa42fc03341a3813e3ab47278ebb1cca3684098c52300010176237905880b70ce43568187016e007c0df8e890c7619f429b81a30d4e4e645d7823b0de2192434b8245013e11bca0b8527076601740198131080a4e5c1ff8ebf1b52016c39c85bb08c23b440f8c351157504c600f809f1c7e363439c8e4106a20e34722405d8d2e08ec19580b70c921bc419c9399003e06fc7448baf0d5a061c31d867d0a6e068c12294170796149c1d9805d08de04c40f881fd0b0607fc14387ff0c0214143af85cf0e22357c5b1859683ff368c0948eae83e3130434b809f080a4e5c1ff805b0812297c24380d515e20c6c5724131813e017c20293971a6a3cfa02fce5f0252363a02ec46f03e204c402f805d1cbd04c600f809f006638fc6c68e490e7200e4720870506a24c3202ec01f037e3a24153809f00be399c6c78e5b10ce00e472b8059058a21c438d8e5300ba397202fc01f013e04c46d18ea100be00e41f8870506a220aa098c287026107f604f8e431b263a0472a80011cf907c60df809f080a4e5c1ff8a290812016a0d1c09f0a2e148428f92871ba23ddc23783cb0066399c7a283b320b23d9c09481a2830f1ab405b801f037e0ce4744863b180902de05b801e811309140448b5c82df10c404440fd8b86369a068c09f1c3502de19c83848113007c1648245048202249d181bf180206dc9b887a90f3a1dec3d8874d0f5a1e3c5aa859f155208ec74e8ad113fa08c458481df016e1e240688b5701fa0bdc0a140fd837e0914600810303be036c9cc8aa9003e09049d1890505922bbc1c2863b058e23641248787087207f420a40d1803e036c9cc89050aee0e1446c824515de06fc600878705b609c45ad40b781b608ec568807516aa06fc1228c01067a0cac3c38b1d0c82040c5ab85771626092443890af09aa2d6a044ca5d003e0b240df824126aa2cbc9b887a90f3a1ec43a68a59143e08ec044827301aa0e14182863b01a2121c30b8b5b065631ac58e80b7098242bc60b82490fb208041b740d1803e06fc120808904e60c1452e8a59143e035411d8ad10b422aa41649355165e4dc43d788350f521dec3d8874d0dde01d45b082db16b646740c08b5716a2040c0b78cd9080a10548e485c7030e0834118408984762b442d08a5d003e0b240df824126aa2cbc9b887ab10621ec43a687a90dde296450f890700ea027c5778339053a0c945b0883720b22c7410f8c67162a175c07e82030112034426084c903e22402068cb1d14b2241c89293a70f2203420fec205051107c62f88b508303133c2f8417b848a060c6964143848a007c2bc81bf0e9e344a098c1bf13e100ee59c8aa8805f3d741099026803f0914120801f076604c40178579007500be0988241003e0914017819d00772d0c056402f826200bc120801f076606fc122809f076e149c28380690026505c5fc85ef2602300402a8e110076320c2058789067a0ce437883911512118a098d3990482007c1d982450c7e16dc3ac85b11e6618540df824506861f6460040f7879e06fc1228ac324aa171452e83d9153a27845248ac102621f145408339158d00be07b8245037e090400f802f086228ec1d9826100aa237a07bc245037e090400f802f086228ec1d98143275900be0178241003e0ecc07b402f8482007c1d98245275a06fc017817b14524c5c17780ac82f7090400f83b3086210b429280ac805f09145bb84311731007e0c0817b003e4e6411d81f103fa02b40ff81f3001611bc236843b079600ba0ffc1bf00922bcc9298ab316f2))))) (q (q (q (ReplayFast.packedGroup 6 0x13560008a2e89a7000446144cf80022bb225fc25315f512d612987f4893700044fd4493800213aa241c2530db90c86129832088ff0004368447d84a633b223bc001171d065e000819688c7000436d445d800222e2221c001222d10ee00088108873094c45b40ed84a603b2218c2530d5510b612984be8857000439b44278002345a212c001167510561298926881f094c53c43ff84a62b221fcc00110b90fce000864c87d3094c45443d784a621a21e8c2530fa50f0600087f2876b094c273439b800234321cac00112d90e4e0008cd2871b094c1f4438584a61a2a1b7c253216d054e129815286bf094ca1c435184a651720f6c00103d90d3e00092928693000492143458002480a077c25301dd0d0e12991d6855f094c157431b84a61a0a123c001048d0c66000897086270004441402184a60082181c00112d50bbe000895e85b700044a342d580022592166c00113150b160008986857b00044b142a9800224da149c2530a2909e6000894884e300044be424d800225d2122c00112e509060008978847700044d74231800226ca111c00113610836000893c840700044c741ff800225120fec001137507c6000898c839b00044b341cb8002267a0dfc001136906f6000899a836f00044dc41a3800226920c3c0011355060600089ac82f70004498416f800226120aac001134d053e00089a0828700044bb4133800224ca08dc00112f50406000894081fb000449f40f78002250a069c00112dd03460008982816f00044a740ab80022532053c001125d027e000894a811f00044ad408d8002255a044c001137d020e000893880eb00044c8406b8002264a033c00113290176000895480b700044a940598002257201dc0011311008e0008996803f26dc000c001007601641fa81bd003e0b240df824506e6297405587d504a61b2419e802326a60ca40db83530f621e9c02d8b9317362e0c1e88b2880b7007c164800114ba06fc02c83f5048a1f540119353036e0d4c3d7883500b60cf42a584270dde11f45c3858d0b8d016e02d846100760f34000805907ea091452e8bd70ae2104202dc001037a02ac129808e80b300ec1b58001037a02ac00f805b011a29741298245059206fc1ad8ee126a60d3c3d8834100760dcc04784d3010628a46b283290c7201645b6405b800206f40558a5d04a6091400f82c9037e0d6c7709353069e1ec41a0803b06e61a1404784d3010628a44708b6d06520166081818d007f2dcc0a78b228077179c0004039911a1762011c35b003d000611d803b037e007c000824126aa008c1228ac30a9600e41648a770b422a746d593ec80770dac01f8325003e0a7482c81bf000209049aa8023048a2b0c14a80390592027c2bc8089198a292401d842b02f62a74563887d15262b049fc86ef27562fac95787c4807f007c01182450002090414a8039037e1d9c01f8cc5149200ec540817b153a27845638ac127f230f201fc01f04821d9c9cc8b7b175e0162000c2410002007c011829500b609cc148829d007e192417b823b2216214403a905900d6019c02e84051cd6355471e407580ea373c28f8dd080eb14842918e3c80d70fc46c78d8d025e3652033c09f00ba07743b1872f24ba37c46d4812f1bc101766e78dbf1ba237046de8da511f6371201fc03f0482008c293805c80b7016c01f824100b1000602d803f0002016600f802304762dec42893990a4e01742b3803900ea06fc122833f0d1a04cc190832f02ae357c16290bf26be1f1c6194001804600fc293805d003e0a7482c82f7052209cc14a885100b619241d9809f0476442c033806b000201642ea8e5e80b3027c2028059040a029c0328f8a80b33ddc7af8f3f1e5e3d2c28f83650b06019429a81cc80030ecc04f8129016e39b41f880590a3e00043908bb91cad02de09481bf080a0dac514406b803e0a741488273013e00cc28f806b0b060244032840521ba029c3938ec11d7a195476240919c82081471f406b9da2081475f4067803e008c01f852700ba0bdc03a803900b608ec885856705220c8414e9059052a214432481bf26aa0ecc0d182fb27e201ac033809102520a4c7664091837e279a035c1bf048a027c738849b00d604a40038167032a2812035cef71aaa3b32033c1bf003e008c14a854b00720b2412285a110720dac59b9353080602449b48be7141e12b46b0405d803e4e640df8245061e0c3414882a880b7007c0118089048a01a4120803f052a06fc42885271e66505c5fc8c012746109402a805b04e60a4414e905900ba244c46982cf0eb61d8c866872f00ce38c46fc810109d1019e04f83b5023649746f2405d9b660ed46d7405b803e008c12285790cc219a4120803906de09e45bd4023807201d49cc801f037e091404f80230a520d6c14f833f070a11c41888133060a41645d7805b00ce10ec1e68bf9011216d4600842500aa0c644698a9f1b51016e00f835b00460a7c01c833f08ce01d40df813308da47bc1c29399060a2ebc294865f0cca091404f8ac300b605bc39f405b848a0f341b586cb19222f5a011d399003e008c148805b0e52192414e905904e6027c11d805d232601ac9eb8d2f1d4610446fa806524ba029c3968c791772343a035c05d003e008c19281bf06b64d5401c89e9048a2b0c00f82c902aa03f45fd8a9c80bb007c011805b125a) (ReplayFast.packedGroup 6 0xcfc08b850682fb094c86280eb0376045c0be425384860c3c18286f50c761ac436083ef14ae003c00d830904a6435c06d835115421472184c243061e1bd4182863b0d820fbc00d86b1006e0c241d5885721321e7c0398c69067d0c26121830f0dea0c1431d86c10b560e342e4852e806f090c11e8c09088a00dc0fc82b30d260c2428486c106ba1fdc37a833f061e05d49c54309847a30240fc82b30d26090c2d783ef001e005403691530a6a0c2469d833e8a6b08f41f7801522a616bc21f90748a5f090c18783050dea19aa296c005001602b20fcc1fb177a07e2295cce3079910ce219806a89cf0a049fc44cb811a161c2e2937b02dd124618783050ad21a7c99b8b1688af23c44794107820e4112224c6f5047a0204885863b002619ba140c90100a60a02206c5c5081a11fa21ecafd15d510361768586820f40ac71581071ee1037e0b3869d01bd0d7e30b835e87770f1c1dd8e18862f0c5c26a43bd880a112486e427d86ea0a4a136ce33077a4112127c11708e5075e26c833e824712441d040d5850e011203fcd971c1e370c2908de301aa382c46f802d024601140b3807f0296320c2e18e1104da3832091cdc31c1e14846f1858301aa382c46f81230a9609b47088c832502451c71b8825105a09f43b8880708d2006488084cb1c0e380c85785d100c2466c3d041239b8600b47078de30b06237c70685c3033e075c2ad88250f9a09cc5bf8771044e11a48c391011c0e380c18883690a5e30a42e7824f10c637ca06ac46d08de01147088e0f1b8611847038801015900ae09180d500561c5a1fcc56f25890d7ea1b835f18690fa68d88d0087372e9c120416fa2da05ba10ac5ad04290b0e36182c28273025409c426d852a09b213fc503073500de0c88036804f14642964007804e001a0acc159099d09561c2825481bf09fc06f40638a6a124a015c02b00c50f9e69e84e685871b3c16143e590b24a2a1d6c5c90ed10e6e28785be85f3198c2da410d866e04346828306821b0be40dd856f02190be600181bb021a15e2110c3b3000644dc267413d81d60882001c33705f2224409e86f501d603fc2d68b07084243bc0014397a0da09ac2e28587069e16942a642f981d6090c11042c18b8a09ac2fd854c811b0e6c04685b6857f10dc0354269846a09a2012c0ad0afe009212ecd4908e507de0fb8246845b136c23941f394660d120f4d069045906d607882f881c717843488292818301e409f40b98b520fa2005c3cb001502561b5884b0182025412185ad073a456483685dd01c6338c4948d3b18fe04fc090840d0b7a02e418380e106e60dc419f826504ce00841f38292817341641d98273036a0c943da8291017106d64848775036a0e5205cc1e914920e5455980b913f107a682c93d71a5e3a8c6fa840519d21c4c0f98d0f1b4a31e47538dcc81c70cdc11040959096025436c83ad01c60f3467181e910960e5a0f4c3f91232503c4f588f9014a237a071c0950db20f341bf884b05920eb406085bd07660c3c139905906d6338c07192530822503a071c909158a1dd407181b5814a3724716869b1c5d038e0bd82d50c6a0c0a04ac84b0bba313412180e3061a41b40d081eb0f4a17041f1857d0a0a0a54187856d012a066c060905923aa502c13982c90b5a16f41d98373097e097435e85330882118454583370742092c9cf83f924a62374a0783530f6207a43998d61080a06d2125cf71208e075c75440e38496090c425836b11f2038a125c84b0bba31341218409000a23e412541f3814a1c943ee843c821716f471a8dcb19d237aa071c1f30009030601882bf01821be437986c30b5a0e740718095100a16b41ce80c10d861bcc37c82bf1096038c075810b00de44fc1f284dd098a177c0028471041607cc22b8ac5080a21ea071c0eb109e008407180bd269d0afe08580c10df21b142e583cd19c64f2c42583ad281e1e6405682c1052e23aa085c0c10df2212c14e830f053a030437c86f30d8616b41ce80eb026a04dc19f80310b7614dc05f934e818300c442585ad0b9a0e742b5810b0616212c2d685cd073a15ac08582430bce1774836852b034202fc06082bf10861e6400589188bcf16b42e685df9096180a2b6c56b109617042ee85be84a715b405d417f846a091a046c1b90119043e6da817f1e110006000810e82f3094c0bc45a384a6168a247c253091d074e00081d28a9b00042a641b3800206ca023c253008d0c2e129830a86c7094c1b1438f84a600041c741af84a606ba0a8c25302a1175e0008baa838700040e144c38002130a060c2530181056600081588b13094c2c445d584a62e722e3c0010d41171600091ce8a3b094c28e45c184a626622dfc25312451076129841c8b77094c49a45b78002189a0d2c2530349116e000845a8503000414045b584a620ca0ecc00103b1128e12984a28b63094c2df426b800209aa14dc00105351686129861e8b3f00044e0459784a62882184c2530611161e00091f083b700040ed456d84a637da2b3c25311cd036600080d88aab00043a5454f80023a9229bc2530dad14d600089d481c7094c071453384a6340a04ec001013914ae1298700890b0004242452584a63caa28bc2531cfd145612987e68a0f094c3f4450580023612278c001130113b60008d1889d7094c5df415d84a60572273c2531901)) (q (ReplayFast.packedGroup 6 0x15a443984a3001e005400d920d097d016659b8433165d00de1b1830e8057008c04a823d0d52172c14a85ad052200ac36081ef006e0d442b485eb04b100de223891b11562b64a1e402b8cc214e43a94023806e056c1648243066e06b49aa80db076600ac01180590a9615ac2b78565217a0e2431284250ac24d840cb405980b200ac011805b08c62f3c5b34059847a01641f7801522a600ea02cc23d02b611143be803a807b01b403783f28057036c0d6815b006e0a7c610874f088e338c8dd402380b6036c1d98243006e0cdc0d6935502b60a7414f823d06720c941648273079e008c2a5802b085200ec208806105b605ec16a80d3057a0bbc039810306821ba42d3808b094100ee29580da805741649aa8b3714be28a41a083930f621ea4399877b02ca00ac043866d009e02a4081810b00122dc40b381a68057093401d815502061902011c0db035a056c01b829f047a0ce4192833704860b2402f80230c4a1afc0158b3714be28a403b8393088e1eb43d4876d0ef602140ef88ab01f622ec0c0862b02a900ae01183cf006e056c1218337064a0ce414f81ad01b6017c9aa829d047a10a401e802b00ba18ac319808f05ee027a01ec0750c5618cc03382f701a100ae35f86bb0d6e1acc16483930f521eac3ce88310056050c18c8271062618c4317814722e61324351886f10d64632015c7b10fa21ea4045802b01fa07fc15481470825008e1e7803702b6090c19b832506720a7c0d680db00be016c14e8291047a0b24139809108520164011813303fe0aa404183470b4e1ba497b867f0abd008e164805926aa00f41228023058a01d41a385a70116132433f81470206105c03d84050dca3dec8298f1f025e3fe201ec2c900b24d541a083930f621ea43d587d10f3a20c4015831904e203dc33f814722e6132437486a30ade463486d8f7880571dec045914d1a160d9401e81df082215bc0f6802a80b309e40558059016e0d1c2d3867f0dd2157c1c94091806e056c1218337064a0ce414f81ad01b6017c02d829d20b24d5416482730b7a2cdc52f8a2907261eb43d8876d0e6601dc10f8087009e02a40858009043a059c6748da8810b342c10d804f049901de01b833714be016c06d815b053a416411e82730b7a0bdc2b781f927ae3a8c6748b4c80bf4d54164806100e60fe402f40738c560fe45624061957e2a6c1818a91148e05a4558405f958a4d54030405b81b6090c01b8337035a4d540ad82c900e602142a5856f0712111c312864500b62b1402f806180c210a459b8bbb26c101860bd82d501220c0a02fca9913ba024455c405b810a17242e5807301b615ac0d6815b0ade111c21c857d0712191411e84450c4a00dc2a584c107660a741219059066e4d5414f829106720c9416482730b7a065402f805b00c228341068a3102d22802030c56f0a9601841018231012208ea030c04f00ee39ac1f88d911b42363c1e585d30a460b3c6cc80610eb5016e4e58a6514a6299c53088b500b622cc240405fa6aa10a407b805f014e023c05b809100b903de0a182450266046c048c49526c1017e2149355068e169c045805f00ce020c01182c500ea1b9408184a080bf022c2d3834708520ecc1e783930f621ea43e8877b229a342c230805f01ee07fc15486ed1629017e01e83650056017c735858f1b361014713405f8252081404884051d9900ae0e484cd09560814015805e832b4d5459b8a5f14520e4c3d887a90f561d343ce883104ca068c0458195043f06042159360832b1eb43b6834104e6013c336821d0206336c5b881951641068e0d18a2511c62da2042c4c101b60ecc0ad8037053a090c0d69059053e0a4411e8339064a0cdc1648273079e16f41298b3714be28a41a083930f621ea43d5874d0fa21dec3ce883102ca0994117890b03462dac58f80850cda319c8b98285043e3032132cacd15aa19fc8b98d8914361ba468a422f879e16f4685822f229a077c0f283651a5e4f5c6fa83bd08c2231c05741658fa22a3c53a8aaf0c82342c0b2914c84a7118c06d852b082106b60ad803705ea08f419b8243059202340d68b3706a61ea43bd846308ee2c344fe8b66835b00dc19b8243011a056c18082f5047a0ce419282c9084a11dc0cb92950f621ea43a6877b035a13b46858222835b10a45318b2505562e1a0bed3d721b63a8a0adc15b02fa036a01bc0db035a00dc0adc15b0b5e4f2c23141ad806e05f62b7852d0486076a0adc43f0b9a1be40ed846300fe08f49e580f9000a461c20280a5054222fa01bc23d04a6056c3a88111006e43140dd81ab00da13941f640378486094c0ad8751022200dc164817d07d60fb4a088bb70a12140c287800f003601b446780bb035a036c132845f07620b2c26e86ad0cfa189415b83cd032e1094231854b0a360b8c61784f085c716f462392e30c1e17f41de88a301210b2e06d83cd052a11ca132c24304a6056c3a8817d07d60fb400d803710062c4c32291bb1c023a5c25682cb0ed6118a0bec15b048600dc0be832b09a21a1c8528c2305c603820bec24302b61d4401b833f0d26099415b82cb01b60b241e7808d032e109423b92950f621f4423183cd27ae34bc1bf8405229a2d9a0adc24304a60bf40be815b06120cfc34981171e610c26243815b848605f412982fd07d61e4c1f694110a12140c287815b0c36) (q (ReplayFast.packedGroup 6 0x9e002823d003e14a4007800d004e185c06187510222145c8c383cc804f007c23688910a5211c4121833f006e188c6e390ef11a1007e00f802380b6118a00fc00f003e003420884fd0075007e0028243002a003c00692c5027a007c04a88050b2245642348802803f297c007800501b6118c1e68af3003e008c013834d218e3d22013c00f000a0034019802718f220f42308bda804f084c0b88207218e377a00fcaf3002a003c06d83cd258a065c231800d0c96008c00f8f11050e3daa011c00f01b60f34550800d08d211bc2b888ad096d007e82c80150c96003c00285bd171217f47a490c718ae4f5c0528c58802b005400686b8802b001400f801505fa2c341218b37030e2acc0078005059210fc27f859b15a607848614015830e007c00282c904862cdc0138095032e008c08981b9252a1eac41887ad109a003c4948aa10086110400a8b79006a22442609107009500d652f9395055a14c45b94015800a0b2400f8243166e009c04a81970046003c0dc92950f521dec37991550b120052011cb6d000a007c1218b3703720b2494a8027012a008c8ef85f3006a2de4379832b1ac61ea43ce87b103720d045b38b73164600fc0438257031a2bcc08482f5161900d60028243166e06e41649295270200d2025c33715e500d63d4877b003e001457982f5047a0052013c00f030e2acc5bb8b510aae014c716402384862cdc01186ed16ed008e11e8005003e090c59b8341059216f40118003012a061c559891116ee2b4c5b381b91bb6169c3d4877b002a39d468582f503ca2bcc19e8b790bf6061401a86570a3202ba011c23d000a007c1218b37059202341ab87a90ef6008c17a801584862cdc0c38ab316ee2b4c586862d109202c400a8b668047008c0028243166e0b2404683570f521e7452f823d06820c1c486891116ee2bcc02580330bf617dc5bc86f30656358c6078b2316e62db434088210c56203c1248d69004e183a025c23d003e2acc007800d0096144406d404b97520f32011c00504862cdc164808d06ae1ea43bd8471001e00342de8f171e323c3c72585190e8616047638ee7104a156c103849f20ee342c1fb401f848628a40ec800f000a007c011830e803f003400f4037801e008e37a85cd160e12c406d401f84e600662de8e2f1b3a38846e4858118c9003e007846f001e033c00282950a9600342938e8f076602542b2856f079616c4234819707a2006407a80f10742216c5148243084a0c342cc91bb0aa90066006800f1d1e1594293846907a2001414a85b10ade02541d98019048600143a883bf032e033c164800d084a0c3c0758605074202340a2885b252a32dc52f4019800a003c747856f0aca1fdc185400f801e02541e5856f0aca41642e585c9000a0a5400683730032007c1fd84610b8216c42be8023062e00dc02c804b02c60cdc253404b8b960014006868f097a05741c481990336012c323873d0889016613987350dc100de2de824b1e2a3dc414390488047003c2e485cb003e0fec2e0857d000a159414a852708c216c42208019012a0ecc82c82c9001a16f412190ef021a109421683a12192216c52f8b33004631b41254023830e15545b9859516f1007e00c800f012a15bc0cb83cb0aca149c2e48005052a152c164800d08e61304011824321de0434212842d011a13741a092950cfa1ec4312874d0f4e4d8401b80590446007c8b2832b059901662148a6323fa2e0201bc74d030e297c050855516e605240c6816d08f611e40528e148047003c04a856f032e118c2a5800d062e1ae45148243084a061c376880d0aa9006600783cb0a4e003400c80ed23710066002800f0ade0f2c226400f8a4e41642e48005001a171c06d826103c6177429d8ccb100a45641ad8661055e0684245846102f200dc74b8273001e2ec46ae815e801f11740854005848600140078095001a23dc0ed8559001f003400784fd01b5003e0068005001e004c00c85c6801f1ae447b892908220e0c0c782431c460f0c128400d80b2008c11e86a900b2003c01180950b5a0194210800d16060982032c53b0bba0be400c400d8046025400780591d1e04fc1218005034209849fb84051a4a003412889f51ca213e202cc00f0046025402c93cb04c1016611e805880c346e49dc405980460254007805900c2338c48f8081078601fc1218875190e4d6c23a813f27f610f41088471050638ea030c023012a09840118095001e090c9e580f90102094403f80a503950166011809500b1016e04a826080b3003c4748260801f008c2d6800f087e008c00782c9012a16b42de824304c201645508b071a761b8c02d8751061e000c04683570f5a0cfc3b6831100be104469793d71d4600542c18065044a24243b890cf104a12ea02fc5ad19c60acc210805d83364d3a02dc00f00462c1c37185ad1a7624a404a824300b2098416485bd053a0d5482c87ad0eda016c20881e919c60ae417a935b091a385c5ab8b610396241c4818b5f0902287a02dc273012a0984164801500b607a467182f526b6385a02dc5bd27ae3a8c4848ce9219d00ae1dd826d2065005604a8b50801f008c2d68095001e090c0018015042a10c46774015801e008c2d685dd0b41003e1218023012a08f435485cb0b5a003c19b8339005608a4197855c801f008c2d68095061e0c1424885630cc2) (ReplayFast.packedGroup 6 0x540168783000a102403e801f00060bd49ad8e17237616f4083823d1aca240414f829d03860f6423980c9013900b6002837706ea000c1798015005a14cc20a88db125100b6002837706ea000c17a8015003e4d6c964847f12120a542e585c911b606440d0840f08120f8411b829d0189007e00a800508ae007c1bb85dd12520b1c29981a107ba201200fc0050572078c1008547266a0f6c13e401b8006006c139800507ea16f46ce8dc91c5e00b46748de88037000c17a8015000a4d6c87f8645023a423c22a933505a6006c47685ad1a360f6c1d284f306f60a4a00dc2910007000c00d803e800708f400d8003002a321c01b401b800600543c1823d0036090c0029137011a000c00a875105660b240ef91871542007c37186f3067e017c9a786930b0e11fc2e2819b072e240414084f6803f2a8400d82430006461c0029137002a1d4415982c912762c1c2e68331008216a400f833f269e1a4c5ff8163072d007e00a801b15421d4400182bb003d00be137834b1f05006e1218003047a461c09f803b0036000c00a8c87009608ac0fd80ad0a161c642fc807f015a11c40178b9116be015c3258a848097000c64390eb027e45ac00d801502220b0c234847111d211bc1058895214a048a01dc003002a1e0a00dc003002a006c0568ce30f06005470b825080370054074847480070054001801b279624a4121803b22ae08ac056813f196611d201dc01b0486000c00a879b00761e6200dc00300360054293824304561e5c475401b803601fc2de93f71a4a004c40583bd1971006e00a87530a721774056806108e9000e1218003052a0054945854b0ea20b24002803b021a0234028854300961bcc19580590bda006c00b85c90cfa102c2ee839108422f2c292805b01322cba02dc1f1029e4ea40de40598de6000c00280150ea2515436690e907ad0146001811f009700543a8803b0222000c086833f117a010e2258752807f005483a4003802a00fc0018d64807f00543a8803f048600ea01fc0150ea20014088824312522a841638059007e016c2058051115a152419f804b02ae099c2d683db008612fa02dc0cf002a0014204803509b2012a02cc0150ea204444948381058d00fe00a8751007e0b24121808d022224a4163824900b23a8c69793d7000a0fd42de8df50e2620943b8923306222d3c19f4059802a150c5628a7d039a2a5494a80990f5a178c5b0403f807e00543a88111000a16f449482c7070201442378409006a1714135847f0aae4f5c6978ea3171237d41de4051802a1d440888929058e0e045508243000a429419f815704ce012c1bb800508160f6c2d684f3074e09f2025c47f0582008a01fc243002a1d440888005007e102449482c70a920e045508015000a42945c5833f02ae099c16085ad097e09fc021c379052500fe00a80050b7a247c48e8c4d081614842e2847f08de11b42ab8d2f1d460ef45c4826a80770c3c97d85f4806f090c2fa401584860052015ccfd264500660159356802b005400c843e804f185c6dd402398f2348c1a6401f89c6001200cc5a90b5600541c692c4802b172400a801f0b0e009c01b83010a0a0bdc13985630ad20cbc1c2867708620b2400980230f7e0a7411e833708e6153437484850f5620c43d4877b0f621d343d68795069e192400284c108120d64437801914d20ab43e287b918d617440c4887f089e371200cc47f000a0fd400c816f073607844fe82b0806f005400f8587004e0cbc2b48563000a08f401b87e50816136c1b14037802a161c00f80270862153437482c904d60d543d887a70f5a1e3c2b18569065e0e1434f8661002611fc011800507ea16f41b18161226e3a2401b840b079e1df4386856724b2033c01d81cf05f60fc41478521005a052c7ec8fd51be23f242358f8e8077153401d8dd90d3a35ba01dc34f0a9a00ec028869d11a6072a01dcdd323a20ee458e403789b60012013c01308fe15a437a800507ea16f422481a507ca19bc06393f70afa18ec28f8593105a1cbc013826b05be1c7c03f90dd1971009e23f844927ee031c58186f5002619bc1f285690ac6001419c854d0d3a0cdc6578255079e10241a787c511de2962011c0230dea004c18a86f50046004c23483fb06a20054002802707be4324152826304d5009e169800480471bd41fd8351000a1984387401f8ad2158c3a080158dea2c1c00f802309120052011c005075a0b4a00ac01f002a1bd458386610ac616b401186431995008e37a8005160e158c2b485ad065e0e1421883ff00260f6c1ee8409104e1c342398047071d007e00a86f5000a2c1c2b185690b5a0cbc1c2843107fe19840098c4d084209fc0f58409034203fc1a8870d058e0c141fd87fa802b1bd40028b07002615a418a81a507b604e2007c409189900362de8d2f27ae3a8c6fa83bd1a423692002c015001e001400f829d22b2003440280da801f008c002801f002a090c0078b3705920cdc04683530f521dec04a82f516ce2c344fe87ea801f008c002801f002a0bd400783cd20d2104200ac015004e005437a800f0845005600a803721fe025426a4037800a090c186801f2376338c2bb4027803e001417b82ff0dea003c55083cd0b9a035c05c401f8486001400f830f0dea003c182866b0c32183458b843e803f007c238800d004e036c01ad1591009)))) (q (q (ReplayFast.packedGroup 6 0x20400b80831a9a1d6497d81a102324834210805a8023005c0358019001a00440448d408023004400c80430cd201ac293804101120e2c23981c51a9e12cc86440118032010c3308669002e011c006806b0112029c6a0867d0021006602186690a4e0ce40208089014e0e2c19288b1013212bc20d8058802301ac2938041014e0e2c3cf831f0022032c19f822d06f9005e00b808301a6016200bc06b027e005c00c809b014500660358081049204fc00b804700fe1c740068339066e0c9400e82d7025621b46dc8da90182436a00bc04700d6005c6e48db31c620a1c06c40178152020c03580190112005c0e6842f1546475400a4017802e013c0e54017808601ac0418047003219a429380410716029c04480690cc202a400a801700c2040421791d51431005e2ed800d0dc21e7c11b831f25ba004400b80cb032645641be834303ae097200cc13f160627640408249015a02a416b812704de00a40198ee71e32392c0068019067216345b0409b825a0492023c5270026011a01cc0ab007d006629181dd0ebe1c443b1872f0eb61dc401c8d75246648d4940801880ef14e40e8855080d7149c238804700bf0224029c0cd007d011e1ad804300ee054201ed13f008d00ee2a98442806b350c0bb401b806a01fc139869d1aca0ebc192801b20b200f40d88ce922e5007e07483b3007601ac00f809f011a00fc01b88f9252a037c3d687c3013a01648ea849706fe0f2201dc01f01d200dc07882ed00be00fc035808d013e0ecc02c809b0b7203d401d80530e92077c11b40f58766003c02c80e9007e107c1ed91d500d6007c04680f1006e0bb494a87ad109a206c21b81bf0746168a074c0f101d20ecc021835b04724f2c8c383b681e30ecc03d40ed81e20032074c01f076601ec17380d5865a0032035c33300d501560298055020101ae1d9806b01aa037c6b2807e81bf027402a807a81ab0ecc11083e9001d01ae01b823f01a900de01b806b086a2cdc1b580dd965e0afc01b40db807e000c058873d01c61ed206cc03f044e1d9206ac3370019027e324809e816f4b8c7a483c70dc1007e05b801e805f00bc7ad80d5205103260648fba81af1404284853d0a8215140d7884081030a94131800d81020dac00640d39936005204fc557013d03463e78472819b475404340c9a5960cb406040c787c60cd426e40c58a3e037a060c227007d02e608a807e816f10dc0fe409f88a6027a001c00302fd02c600181f6815f000c06040ab800607ca054c00316b9029e001818280f3000c03c40a38006074a050c0030365027e0018ac2813b000c26140998006056204ac00309490246001845a811f000c14d408b8006167a044c0030339021e00180d880c7000c031408580063bca041c0031e65020600184d280fb000c29f407b8006124a034c00300d101de0018c1880eb000c21d407380061062036c003084d019e00183c080cb000c35a40618006511202fc00326cd016e001834880b3000c1a240518006446a025c0030ae5010e00185788083000c2ba403f8006091a01ec003165500ee00181b6806f000c5a2403580060222016c00315b5007e0018b988037000c53940198146468200ac0030bad003e00184ce801b000c24d40058636162c149400380060dac00240038006003c00c833b0b9600543a9800d064e22c2006c00f0036149c00c800d002a001426b938b081611941f084b304b60ed424740198486006400f800d0006005405693fb11f1007e0068003002a08f430993fb21fd006601e801f001e00642e485cb002a5154006800304b601fc11e83390786149c24185dd01f60684210859709c1007e00c800d0159003e1218aa11252003c0068003002a0064016801f27f61614056402d801a00141bb8003002a102423093fb015a43fc275848a803f0034007801900fe00140018339066e139c2058e95203e0f3c05283c50001006600a8b18801f003c0068003002a00b49fd825a801f007c00783370005003e0168243006e005400c8243000a003c206402d823a1914246800d06d90066006802d006a4fe411e8613002a090c1288019006f005400682011252455c47c4035805a00dc23f402d8006005401a803b005900f600180f1001a04fa01dc037002a090c2064037800a46a458340358412338c00a824300320942016c4c705da0bc4a0081b50e15006e00a8042801b000c19c8325002a00343c187530bba172c4588003053a0a4400a801b04860c34002915906ee12e406684590ba90036001829d20b20a7c1218005002a006c1869137011a04841648273005a00342c385c50a9a4a543d687b10f521e543a6879d006a29645848b1d0cfe45cc08280370a2635cc2864037800a0fd42de8df50e2620b439d80dd00661a7489240358592090c002801500360c3489b808d0b8a161c94a87ad0eda000c13983f50b7a155c26583c3219e38e46748dec801b000c14e9059053e001400a801b04860c341fa85bd03d200d469793d71d46003401184090a3e052c0b393da805b000c82c8005002a006c121830d226e09cc1fa847f006a0f3c20483d927f2042c01683c51d6202941ca402d800a005400d8243061a44dc54a8a4316c21f14553401f8672000a00dc0030522000c17a8015003e4d6c00d82f3005a1e0c70b803b006e0cdc01e403b89fa11fc76981ca806f) (ReplayFast.packedGroup 6 0x641138065008d00060058005001a0cdc1ad8009007e011c113829d20b20a7c22881dd0eb61dc403481df0ec220ec164803700921eb43b6800100360bdc8348007042600bc00a802a805f0f3422e4007800e014c3b2821b009a436c6f88de1198e36a200dc35b007e011c1138005001a0a7482c829f08a207743ad877100d2077c3b0883b05920cdc01b801f003600ac109804d080a014a015c04b0352369c052850d209604c482a401b808e0d6c01f8227000a003414e829f0012111c15382c9006e0004514800d0672025482c845103ba1d6c3b8806903be1d7c388876110761d8c39790cd066e01243d4879d005600bc10980530eca018c02285c30c96006a017c007009601dc027864e805701cc2894009800a0034023835b007e089c14e9059053e11440ee875b0ee201a417a9069079a0022002c00b0009007619f9175117a0172002c27300560d6c01f8007006211c400283af060a11bc3c58c15261e18ec013934f06de00d415c8236800b09cc0158047000211c41ad803f006e0b2400380eb00f2012400f83070f621d34046800508de001c00e8213007a375420381a8800b03ac52f800f026a04dc23484710062033c1ad846f01ca0dc40308097028a45d40b58003016207d403680ef0a2a024c5f280048057002c023800101020d6c139802f0a520c1465286170cca197c0418467005600fc003808500e2326c03a407188ce14a41ad8233000602c40fa82b907aa0a4c1b986c102a601c4079408586ce0022041c35b007e001c19f80db26624384071408184e600bc23385290be60d6c01f81d50592001c236915921de224444a807b060e185c19f84c506424f6c78e8c6d0a8e084c1dd810f04f637ea03dc35b022245d400180b105760c843da40779f763f6c2748ee880e741641398007031633a42e180731d7213a47264073800e170c0648e8680d33a8c9eb92cb1a5d00be0038f49042605c2000c36b005e09cc000832d007e089c023800b00cb03e4034806500fd00be000800d005e011c02cc211042601fa00ac055008d0006005805904e60054113800105ee011c004906902fa34ba000c059053a0a7c82c827308a207743b1872f06720cdc000804680b3005402c836700ee005402c836706b601cc183407780ee3a24039d08f08d201ca03bc07919fa01ce233807280b30054004d1d500b1000600f80a9002a0d6c01b82c900921ec43d3829d20b20fd402c80d30b72050400081df08120024025400196c2034c51985b9028209dc17a83cf0a9e00048a4804f143901ce006800725c63d24109804680c7176427785c31bd9014e0038e3d1c7236e46ff8cc71c5d01360038da31b1a36546638d9c808b067c6f8403d800e384a017c013001600ba009c00704c6004c029402f88e2008e003859d189100262e18da1001248d46f7401d800e37646b7840707a5004601880e7010e12d401e84be800f0044003801d00160e043c68323246d00760038011001a0d6c01783330646352485891bc800f00742f28529007e204c1138037002211c482c8467001a002c0e3838108da008c09f804701f20b7c474820b00fe01140b3809b0426015400390251f8a404c026836901660862011c0c30c360ff418f823719a20cfa00ec0630022002c01f8073056e0ad4159801d006202fc23780970af6305c18e930f077d0076031801100e60acc005801d0046011a00ec063002201cc159800d00160a1c00e804680e7403c183830500f2093a036c33f23de0e82031c011001a002c124802f019e00c405f846f0ce200fc01b8227047e01fc036823504d21b8c1aa87ad0f1e0a3403180f90416084c8128fc50f9a4a02036cb7f008d00be005871d005e09bc02282871d361d74813406b806212fc02c40698422083c6f690db1c710046148827300160cb401f8227002201fc023806581f2084c81290db1f8900461968037066e0ce41928299052e0a4400582490ce204fc02382eb05da004200ec01d0426347a030c0970175017e30785c31e91016e19a83232162007c0a6405384ea310a028cc9b00b1012e10d941300930d4c25480a0808f01b41b5807a8083002c52d40178472005a016ca1f03962aa402782eb00fd00a619686f704724f2c1d4878d01ae07ea012c3cd011e0e64043401794ee005c4f3803f0482013c012835b00fd009616c82e5001a2b2c01f80250016137a012cadd004a005c1cd40258c92009400f8ad0804b002c0168553004a369c71c402586d62b4a00ececb1db608146db4017802a002c01f81c1002e0074875860a803b4f2c53b4019865a00fa00bd0b1007d004650989d11482319c503400b8a4e005c02580730cf6007400883cb0026002c006805f064601dc040802508d20e7c1b580188017149c00b805100ca012c33d801d00220cb401f85ff046e0f9c0d088430f3244640058918802f00441e58017065a014a00bc01d0022149c00980850796003400b804900ea01b48ea839d083600fc045915302a20c8c1b082d1018e4fdc24c8401070d007600883cb06b6014a00cc0750b42023a00bc36b0023004c023808300d6149c00b8011027e020400c801d001a04fc05c8059001e024420492fb04be0b7423e401d8172028c17080dc803301ac0088019064a010c06888d701061d6497d81a10232483421080588033010c00888d700d6)) (q (ReplayFast.packedGroup 5 0x23a49fd802480070d6c0018009002600040048003002a001c0088329123e0cf400292590032197c3328a7b06ce003c20586c100fa026434a401984e634e405b4007802a000c0048007002305cc238800f261e0042003c0030012001c009c4db001d001e00a80030652002419e8b61002600146689259000e197c233848b00320804007841d00cd001e139847310e2183c97186e1000e04a450f40158036004e004801305fa00e2009c00504e604f4001c003000a09cc00a801308e235242378031182a009c3c5934e8037354400240158006006c00a800900a200fa00ac0010592077c01b8047002a44c4024401b8026000c00d8617001202a40028273007e0c1402882b300bd006e0048003000a00040548b610dce09cc19f81c3059200dc01f8047060a121402887ad0f62077c11982b305721db43a6821703561a4c2a7814509ce47240514013800a09cc1878003800200240028273059200dc02487ad0f1e004c067828f051217cc12480e5026a00fc03c846908de200c00d8367000601aa009c001059200dc02487ad0f1e00fc004800521de456400985f30a520a2c124807b0155004e004800504e6004c00e811705fa353200ec03f0f920142004c35b0011006600e803e80130084004836b01a601d2004c019000a09cc01f830f060a089c119863b05660ae401a8175001219940384021800a006413981bb01d604ec92c8117027900661ad8018803b16cc11b4019807e006464d8086803700fc18380e11516007200cc01908de0d6c00c800504e6006c010846d0025008615981170609004e01f8227000a004c971401b8006006400282730f920c1c15d867d06d6335200cc001000a09cc164835b006e01243d6878f00320d7c00d80cf05120a3c12485f3182a4d3c03c80310f15006e002827306b6006401f822700363a24159863b0012199430c80da803700041af864905920d6c01b80490f5a1e3c1d9827302420bf48779069003617cc233828b00da3dc47b0849d1ed9006e1ad8c15269e13d4239401986b600fc119800504e60c3c183801912c202f401f81f508d200c4010806f0c1100661ad800504e60c1c18787c9007e08cc11390ef00320026307801300110066294807a8027000405a860f21ee311a004c00120b237446d28d8f1b8203146e54007800200cc34e8ec8800b0034148829d053e006411380050002363c6e887651b9e37346e08da5189e36fa002c0050012001c87b80011e7e3d1475f92511e7100260008f7f21ee3d02003c0011eea3d4427d8ecc800b000471f8e671cae398c9288e5e8003002c0238001000a01640118471002500160058001001a) (q (ReplayFast.packedGroup 3 0x11c03f803b0001003606a800b806e001c0018005005a00dc0038047000a000c02a807f05d6028a004c00b0051001e0038003015d001e00380050085001e00f80050152000c004800d0022001a006c003001243ac00290b10026005c0e0800d279500260768003027d001e00085c3000d000e0058002800b002c00480472796001400b8b530799004e139805a802309cc573400f84e60ba2006c2270c1500060008f58800f00047ad4005800a000c01b804705be000403f8f591eb63cec72c81e70a320ef2002c00d0006010400680050546000c000813f008e0b5c07c836b08da28a4201820a800b00040018057158a) (ReplayFast.packedGroup 0 0xc0028007001a002400f800f0001002600580030012011a000c0a90086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32711 : (runProg 6 (evenMask 217) (s32711,get4 s32711 0) p32711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  intro h40 h48 h68 h84 h86 h88 h94 h98 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R Z7655 u108 108),(R u1 Z3 1)⟩,⟨Z969,Z4994,Z969,Z969⟩,⟨(R u40 Z1938 40),(R (R Z6036 u70 70) u82 82),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2987,(R Z6817 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R Z273 u22 22),(R Z3982 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1302,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1302,Z1302⟩,⟨Z2214,(R Z6204 u82 82),Z2214,Z2214⟩,⟨(R u63 Z3140 63),(R (R Z6945 u70 70) u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4570,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1436,Z5598,Z1436,Z1436⟩,⟨(R u113 Z2525 113),Z6460,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z7114,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4822 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R (R Z5828 u48 48) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2706 49),Z6706,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7291 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3799,(R Z7683 u118 118),(R (R u65 Z34 65) u97 97)⟩,⟨Z1038,Z5019,Z1038,Z1038⟩,⟨(R Z2028 u104 104),(R Z6087 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3010 106),(R (R Z6858 u68 68) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4106 u48 48) u112 112),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1330,(R Z5268 u84 84),Z1330,Z1330⟩,⟨Z2295,(R Z6232 u82 82),Z2295,Z2295⟩,⟨(R Z3200 u30 30),(R Z7008 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z565,(R (R Z4694 u48 48) u112 112),Z565,Z565⟩,⟨(R Z1499 u85 85),Z5674,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2548 49),Z6588,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,(R Z7170 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z751 79),Z4866,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,Z5938,Z1800,Z1800⟩,⟨(R u63 Z2815 63),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3593,(R Z7341 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,(R Z7817 u118 118),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5056,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2083,(R Z6112 u85 85),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6885 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4214 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1389,Z1389⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z7040 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4747 u48 48) u112 112),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5739 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6659,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,(R (R Z7199 u82 82) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z790 79),(R Z4904 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 Z1835 40),(R Z5978 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u40 Z2862 40),(R (R Z6751 u68 68) u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3651,(R (R Z7429 u85 85) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1268,Z5166,Z1268,Z1268⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6162 u118 118),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3106,(R (R Z6913 u70 70) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R Z485 u42 42),Z4462,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1406,Z5510,Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6404,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7069 u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R Z4770 u84 84),Z671,Z671⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5785 u48 48) u112 112),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2673,(R (R Z6682 u108 108) u118 118),Z2673,Z2673⟩,⟨Z3493,(R Z7261 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z922,(R (R (R Z4933 u48 48) u84 84) u112 112),Z922,Z922⟩,⟨Z1906,(R Z6016 u68 68),Z1906,Z1906⟩,⟨(R u113 Z2943 113),(R (R Z6780 u68 68) u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3699,Z7574,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7662 u108 108),(R u1 Z12 1)⟩,⟨Z978,Z5002,Z978,Z978⟩,⟨(R u98 Z1955 98),(R Z6052 u70 70),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2991 u42 42),(R (R Z6824 u68 68) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),Z4006,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1309 u30 30),(R (R (R Z5243 u48 48) u84 84) u112 112),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2237 u108 108),(R (R Z6214 u82 82) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4586,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1443,(R (R Z5613 u48 48) u112 112),Z1443,Z1443⟩,⟨(R u113 Z2530 113),(R Z6475 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7141,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),Z4840,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,(R (R Z5853 u48 48) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2743 113),(R Z6711 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,(R Z7299 u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R Z7687 u118 118),(R u1 Z38 1)⟩,⟨Z1141,(R (R Z5025 u48 48) u112 112),Z1141,Z1141⟩,⟨(R u40 Z2034 40),(R Z6092 u70 70),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3023 63),(R Z6873 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4134,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1343,(R (R (R Z5273 u48 48) u84 84) u112 112),Z1343,Z1343⟩,⟨Z2319,Z6243,Z2319,Z2319⟩,⟨(R u94 Z3216 94),(R (R Z7027 u70 70) u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z580,Z4722,Z580,Z580⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5702 u48 48) u112 112),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6599,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3373,(R Z7175 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z755 79),Z4871,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1812 u97 97),(R (R Z5956 u68 68) u70 70),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u127 Z2834 127),(R (R Z6733 u68 68) u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R (R Z7390 u108 108) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R Z7845 u108 108),(R u65 Z130 65)⟩,⟨Z1235,(R (R (R Z5069 u48 48) u84 84) u112 112),Z1235,Z1235⟩,⟨(R Z2104 u42 42),Z6136,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,(R Z6892 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4354 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5418,Z1394,Z1394⟩,⟨Z2368,Z6291,Z2368,Z2368⟩,⟨(R u127 Z3251 127),(R Z7049 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4753,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5749 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2645,Z6664,Z2645,Z2645⟩,⟨Z3451,(R Z7218 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4911,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1842 u34 34),(R Z5995 u68 68),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u88 Z2892 88),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3666,(R Z7460 u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1282,(R (R Z5179 u48 48) u112 112),Z1282,Z1282⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6168,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3115,(R Z6919 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4498 u48 48) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1410,Z5533,Z1410,Z1410⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6428,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7079 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4775 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5794,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R Z6687 u108 108),Z2684,Z2684⟩,⟨Z3505,(R Z7268 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z926,Z4966,Z926,Z926⟩,⟨Z1917,(R (R Z6022 u68 68) u118 118),Z1917,Z1917⟩,⟨(R u113 Z2953 113),(R (R (R Z6788 u68 68) u85 85) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3706,Z7601,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,Z7674,(R u65 Z21 65)⟩,⟨Z985,Z5009,Z985,Z985⟩,⟨(R u40 Z1980 40),(R Z6072 u70 70),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u106 Z2997 106),(R Z6828 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4046,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1315 94),(R Z5252 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2250,(R Z6220 u82 82),Z2250,Z2250⟩,⟨(R u127 Z3165 127),(R Z6976 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4607 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,(R (R Z5628 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z6482,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3331,Z7149,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z743 79),Z4853,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,(R (R Z5859 u48 48) u112 112),Z1786,Z1786⟩,⟨(R Z2775 u22 22),(R (R Z6715 u68 68) u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3572,Z7320,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3823,(R Z7790 u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1154 u24 24),Z5035,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2042 40),(R Z6098 u70 70),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u63 Z3035 63),(R (R Z6877 u68 68) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4150,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5279 u84 84),Z1366,Z1366⟩,⟨Z2330,Z6260,Z2330,Z2330⟩,⟨(R u63 Z3232 63),(R Z7031 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z588,(R Z4734 u84 84),Z588,Z588⟩,⟨(R u94 Z1539 94),Z5715,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2598 49),(R Z6612 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7184 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4879 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1817 u97 97),(R Z5960 u68 68),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2846 127),(R Z6740 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,Z7394,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z3863,Z7850,Z159⟩,⟨Z1247,Z5116,Z1247,Z1247⟩,⟨(R u106 Z2110 106),(R Z6150 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,(R Z6900 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z460,Z4402,Z460,Z460⟩,⟨Z1398,(R (R Z5469 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u106 Z2380 106),(R Z6318 u85 85),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3255 127),(R Z7053 u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4758,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R (R Z5757 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2664,Z6671,Z2664,Z2664⟩,⟨Z3460,(R (R Z7225 u82 82) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4919,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R Z6006 u68 68),Z1873,Z1873⟩,⟨(R u49 Z2920 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3686,(R (R Z7466 u85 85) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3885,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1287,(R (R Z5189 u48 48) u112 112),Z1287,Z1287⟩,⟨(R u106 (R u98 Z2182 98) 106),(R (R Z6176 u82 82) u85 85),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R Z3121 u108 108),(R Z6928 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u106 Z501 106),Z4530,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1414,Z5554,Z1414,Z1414⟩,⟨(R u49 Z2511 49),Z6436,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z7098,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4801,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5806,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2694,(R Z6694 u118 118),Z2694,Z2694⟩,⟨Z3517,(R (R Z7283 u82 82) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z940,(R (R Z4975 u48 48) u112 112),Z940,Z940⟩,⟨(R Z1922 u97 97),(R Z6026 u68 68),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2961,(R (R Z6792 u68 68) u85 85),Z2961,Z2961⟩,⟨Z3725,(R Z7623 u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R Z7679 u108 108),(R u65 Z26 65)⟩,⟨(R Z992 u24 24),Z5013,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2019,(R (R Z6082 u70 70) u108 108),Z2019,Z2019⟩,⟨(R u106 Z3005 106),(R Z6852 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4074,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1321 94),(R Z5260 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R (R Z2263 u42 42) u48 48),(R (R Z6227 u82 82) u118 118),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3182,(R (R Z6980 u70 70) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4678 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1470 u30 30),(R (R Z5648 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2542 49),Z6579,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3347,(R (R Z7165 u108 108) u118 118),Z3347,Z3347⟩⟩,⟨⟨(R u79 Z747 79),Z4859,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,(R (R Z5869 u48 48) u112 112),Z1796,Z1796⟩,⟨(R Z2779 u22 22),(R (R Z6722 u68 68) u70 70),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3578,(R Z7330 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,Z7795,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5047 u48 48) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z6104 u82 82),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u127 Z3050 127),(R (R Z6881 u68 68) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4174 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R Z5286 u84 84),Z1375,Z1375⟩,⟨Z2343,(R Z6276 u108 108),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7035 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4740,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5722,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2622 113),Z6628,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,(R (R Z7189 u82 82) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4898 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1825 40),(R Z5966 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2852 127),(R (R Z6746 u68 68) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,(R Z7415 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,⟨Z1261,(R (R Z5153 u48 48) u112 112),Z1261,Z1261⟩,⟨(R u106 Z2116 106),Z6156,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3096,(R (R Z6905 u70 70) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z481 u42 42),Z4422,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1402,(R (R Z5495 u48 48) u112 112),Z1402,Z1402⟩,⟨(R u106 Z2391 106),(R Z6338 u85 85),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3259 127),Z7064,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4765,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5777,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2668,(R Z6676 u108 108),Z2668,Z2668⟩,⟨Z3467,(R Z7235 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z887 u22 22),(R Z4927 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1899,(R (R Z6010 u68 68) u108 108),Z1899,Z1899⟩,⟨(R u49 Z2929 49),(R Z6775 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3692,(R (R Z7482 u85 85) u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3931,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1292,(R Z5222 u84 84),Z1292,Z1292⟩,⟨Z2193,(R Z6188 u82 82),Z2193,Z2193⟩,⟨(R u63 Z3125 63),(R (R Z6933 u70 70) u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z506,Z4546,Z506,Z506⟩,⟨Z1426,(R (R Z5577 u48 48) u112 112),Z1426,Z1426⟩,⟨(R u49 Z2517 49),(R Z6443 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3299 127),Z7106,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4809 u48 48) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u98 Z1757 98),(R (R Z5813 u48 48) u112 112),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2698 u84 84),Z6700,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3525,(R Z7287 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R Z964 u84 84),Z4985,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1928 40),(R Z6031 u70 70),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2972,(R (R Z6813 u68 68) u108 108),Z2972,Z2972⟩,⟨Z3730,(R Z7628 u118 118),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,Z7656,(R u1 Z5 1)⟩,⟨Z972,(R (R Z4998 u48 48) u112 112),Z972,Z972⟩,⟨(R u40 Z1939 40),(R Z6038 u70 70),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2988 u42 42),(R Z6820 u68 68),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z300,Z3991,Z300,Z300⟩,⟨Z1303,(R Z5236 u84 84),Z1303,Z1303⟩,⟨Z2229,(R Z6210 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R Z6959 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4573 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1439,Z5599,Z1439,Z1439⟩,⟨(R u113 Z2526 113),Z6472,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,Z7115,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),Z4827,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1771,(R (R Z5832 u48 48) u112 112),Z1771,Z1771⟩,⟨(R u49 Z2707 49),Z6707,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R (R Z7292 u82 82) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7684,Z35⟩,⟨(R Z1046 u22 22),Z5020,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,(R Z6088 u70 70),Z2029,Z2029⟩,⟨Z3013,(R Z6860 u68 68),Z3013,Z3013⟩⟩,⟨⟨Z364,Z4110,Z364,Z364⟩,⟨(R u94 Z1333 94),(R Z5269 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2300,(R Z6234 u85 85),Z2300,Z2300⟩,⟨(R Z3201 u30 30),(R (R Z7011 u70 70) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z567,(R (R Z4710 u48 48) u112 112),Z567,Z567⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5676 u48 48) u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2550 49),Z6592,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z7171,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z752 79),Z4867,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z5947 u118 118),Z1808,Z1808⟩,⟨(R u63 Z2820 63),(R (R Z6730 u68 68) u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3595,Z7342,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R Z7842 u118 118),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5063 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2095,Z6120,Z2095,Z2095⟩,⟨(R u127 Z3062 127),(R (R Z6886 u70 70) u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4218 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1390,Z1390⟩,⟨Z2356,(R Z6286 u118 118),Z2356,Z2356⟩,⟨(R u127 Z3248 127),(R Z7041 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4749,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5743 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6660,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R Z810 u112 112),Z4907,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u40 Z1836 40),(R Z5980 u68 68),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u40 Z2871 40),(R (R Z6752 u68 68) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3654,(R Z7430 u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3878,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1271,(R (R Z5168 u48 48) u112 112),Z1271,Z1271⟩,⟨(R u106 Z2168 106),(R Z6163 u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3108,(R (R Z6914 u70 70) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z488,Z4466,Z488,Z488⟩,⟨Z1407,Z5512,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6416,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z7070 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z676,(R Z4772 u84 84),Z676,Z676⟩,⟨(R u88 Z1649 88),Z5790,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2678,(R (R Z6683 u108 108) u118 118),Z2678,Z2678⟩,⟨Z3495,(R Z7262 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z923,(R Z4935 u84 84),Z923,Z923⟩,⟨Z1911,(R Z6018 u68 68),Z1911,Z1911⟩,⟨(R u113 Z2946 113),(R (R Z6781 u68 68) u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3701,Z7575,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7663,(R u1 Z18 1)⟩,⟨Z979,Z5003,Z979,Z979⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6054 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2992,(R Z6825 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),Z4010,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1310 u30 30),(R Z5245 u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2238 u108 108),(R (R Z6216 u82 82) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6970 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z536,Z4591,Z536,Z536⟩,⟨(R Z1444 u84 84),Z5615,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2531 113),(R Z6476 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7143 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4845 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1783,Z5855,Z1783,Z1783⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6712 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3561,(R (R Z7302 u85 85) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3814,(R Z7787 u108 108),(R u1 Z40 1)⟩,⟨Z1142,Z5027,Z1142,Z1142⟩,⟨(R u40 Z2036 40),(R (R Z6094 u70 70) u118 118),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3024 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z4138,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1357,(R Z5275 u84 84),Z1357,Z1357⟩,⟨Z2321,Z6244,Z2321,Z2321⟩,⟨(R u94 Z3219 94),(R (R Z7028 u70 70) u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z581,Z4726,Z581,Z581⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5705,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2594,Z6600,Z2594,Z2594⟩,⟨Z3375,(R Z7176 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4872 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1813 u97 97),(R Z5957 u68 68),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u127 Z2837 127),(R Z6735 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R Z7391 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3858,(R (R Z7846 u108 108) u118 118),(R Z139 u68 68)⟩,⟨Z1236,Z5092,Z1236,Z1236⟩,⟨(R Z2105 u42 42),Z6140,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3085,(R (R Z6896 u70 70) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),Z4370,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R (R Z5439 u48 48) u112 112),Z1395,Z1395⟩,⟨(R (R Z2369 u42 42) u48 48),Z6292,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3252 127),(R Z7050 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4755,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5753,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,(R Z6666 u118 118),Z2647,Z2647⟩,⟨Z3452,(R (R Z7222 u82 82) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4913,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u98 Z1847 98),(R Z5996 u68 68),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u88 Z2903 88),(R (R Z6760 u68 68) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3668,(R Z7462 u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1283,(R (R Z5183 u48 48) u112 112),Z1283,Z1283⟩,⟨(R u106 Z2172 106),(R Z6170 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3118 u108 108),(R Z6920 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z498 106),Z4506,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1411,(R (R Z5538 u48 48) u112 112),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6430 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7080 u85 85) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4778 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5795,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2685,(R Z6688 u108 108),Z2685,Z2685⟩,⟨Z3508,(R Z7269 u82 82),Z3508,Z3508⟩⟩,⟨⟨Z927,Z4968,Z927,Z927⟩,⟨(R Z1918 u97 97),(R (R Z6023 u68 68) u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2955 113),(R (R Z6789 u68 68) u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3716,Z7602,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,Z7675,(R u65 Z22 65)⟩,⟨Z986,Z5010,Z986,Z986⟩,⟨Z2003,(R Z6078 u70 70),Z2003,Z2003⟩,⟨(R u106 Z3001 106),(R Z6848 u68 68),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4050,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1317,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1317,Z1317⟩,⟨Z2251,(R Z6222 u82 82),Z2251,Z2251⟩,⟨(R u127 Z3166 127),(R (R Z6977 u70 70) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4634 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1464,(R (R Z5639 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z6484,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3341,(R Z7150 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4855 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,(R (R Z5863 u48 48) u112 112),Z1787,Z1787⟩,⟨(R Z2776 u22 22),(R (R (R Z6716 u68 68) u70 70) u85 85),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3574,Z7326,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z7791,Z88⟩,⟨(R u88 Z1161 88),(R (R Z5043 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2043 40),(R Z6099 u70 70),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u63 Z3037 63),(R Z6878 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4157,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1369,Z1369⟩,⟨Z2338,Z6270,Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z590,Z4736,Z590,Z590⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5717,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2608 49),Z6616,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3397,(R Z7185 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z761 15),Z4881,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1818,(R (R Z5962 u68 68) u82 82),Z1818,Z1818⟩,⟨(R u127 Z2847 127),(R (R Z6743 u68 68) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R Z7395 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3864,(R Z7851 u118 118),Z160⟩,⟨Z1248,Z5140,Z1248,Z1248⟩,⟨(R u106 Z2112 106),(R Z6151 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3093,(R (R Z6901 u70 70) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z465,(R (R Z4406 u48 48) u112 112),Z465,Z465⟩,⟨Z1399,(R (R Z5477 u48 48) u112 112),Z1399,Z1399⟩,⟨(R u106 Z2381 106),(R (R Z6330 u85 85) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3256 127),Z7055,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4760,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5762,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,⟨Z3462,(R Z7226 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z878,(R Z4923 u84 84),Z878,Z878⟩,⟨Z1893,(R Z6007 u68 68),Z1893,Z1893⟩,⟨(R u49 Z2921 49),(R (R Z6764 u68 68) u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3689,(R Z7467 u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z249,Z3886,Z249,Z249⟩,⟨Z1288,Z5190,Z1288,Z1288⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6182 u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3122 u108 108),(R Z6929 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4538 u48 48) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1421,(R (R Z5555 u48 48) u112 112),Z1421,Z1421⟩,⟨(R u49 Z2514 49),Z6438,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z7102 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4802,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z5807 u48 48) u112 112),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R Z2695 u84 84),(R Z6695 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3521,(R (R Z7284 u82 82) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z941,Z4980,Z941,Z941⟩,⟨(R Z1923 u97 97),(R Z6027 u68 68),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2965,(R Z6806 u68 68),Z2965,Z2965⟩,⟨Z3726,(R Z7624 u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R (R Z7680 u108 108) u118 118),(R u65 Z28 65)⟩,⟨(R Z995 u24 24),Z5015,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2024 u104 104),(R (R Z6083 u70 70) u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3006,(R Z6853 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z346 79),Z4078,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1324,(R Z5262 u84 84),Z1324,Z1324⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z6228 u82 82) u118 118),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3188,(R Z6981 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),Z4682,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1471 u30 30),(R (R Z5659 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2543 49),Z6580,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z7166 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),Z4862,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,(R (R Z5870 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2806,(R (R Z6725 u68 68) u70 70),Z2806,Z2806⟩,⟨Z3579,Z7331,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R Z7796 u118 118),(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5051 u48 48) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u40 Z2052 40) u48 48),Z6106,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u127 Z3051 127),(R Z6882 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4175 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1376,Z1376⟩,⟨Z2344,Z6278,Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4742,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u94 Z1545 94),Z5723,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2623 113),(R Z6654 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,(R (R Z7190 u82 82) u85 85),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4899 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1826,(R Z5968 u68 68),Z1826,Z1826⟩,⟨Z2855,(R Z6747 u68 68),Z2855,Z2855⟩,⟨Z3645,(R Z7420 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z1262,Z5157,Z1262,Z1262⟩,⟨(R u106 Z2119 106),Z6158,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3097,(R (R Z6908 u70 70) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R Z482 u42 42),Z4426,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1403,(R (R Z5503 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u106 Z2392 106),(R Z6340 u85 85),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3260 127),Z7065,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4766,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5779 u48 48) u112 112),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2670,(R Z6678 u108 108),Z2670,Z2670⟩,⟨Z3488,(R (R Z7236 u82 82) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z888,(R Z4928 u84 84),Z888,Z888⟩,⟨Z1900,(R (R Z6011 u68 68) u108 108),Z1900,Z1900⟩,⟨(R u49 Z2932 49),(R Z6776 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3694,(R Z7487 u85 85),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z269,Z3967,Z269,Z269⟩,⟨Z1296,(R Z5224 u84 84),Z1296,Z1296⟩,⟨Z2198,(R Z6200 u82 82),Z2198,Z2198⟩,⟨(R u63 Z3126 63),(R (R Z6938 u70 70) u85 85),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨Z1427,(R (R Z5581 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u49 Z2518 49),(R Z6444 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3316 u112 112),Z7109,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u94 Z716 94),Z4811,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5815,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R Z2699 u84 84),(R Z6702 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3536,(R (R Z7288 u82 82) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4987 u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1932,(R Z6032 u70 70),Z1932,Z1932⟩,⟨Z2978,(R Z6814 u68 68),Z2978,Z2978⟩,⟨Z3732,(R Z7630 u118 118),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3746,Z7657,(R u1 Z8 1)⟩,⟨Z973,Z4999,Z973,Z973⟩,⟨(R u40 Z1940 40),(R Z6040 u70 70),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2989 u42 42),(R Z6821 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z3994,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1304,(R Z5237 u84 84),Z1304,Z1304⟩,⟨Z2235,(R Z6211 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3152 127),(R Z6967 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4574 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1441 u84 84),(R (R Z5604 u48 48) u112 112),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2527 113),(R Z6473 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,(R Z7116 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4834 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1772,(R (R Z5833 u48 48) u112 112),Z1772,Z1772⟩,⟨(R u49 Z2719 49),Z6708,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3557,(R Z7294 u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R Z7685 u118 118),(R u1 Z36 1)⟩,⟨(R Z1048 u22 22),Z5021,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2031 40),(R Z6090 u70 70),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3018,(R Z6862 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u40 Z366 40),Z4114,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1338 u82 82),(R Z5271 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2312,(R Z6236 u85 85),Z2312,Z2312⟩,⟨(R u94 Z3210 94),(R Z7012 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z569,(R (R Z4714 u48 48) u112 112),Z569,Z569⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z5683 u48 48) u112 112),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2569 113),(R Z6595 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R Z7172 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z753 79),Z4868,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R (R Z5954 u68 68) u70 70),Z1809,Z1809⟩,⟨(R u63 Z2824 63),(R (R Z6731 u68 68) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,Z7387,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R Z7843 u108 108),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5064 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2096,Z6121,Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R Z6888 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1392,Z1392⟩,⟨Z2357,(R Z6288 u118 118),Z2357,Z2357⟩,⟨(R u127 Z3249 127),(R Z7044 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4750,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5747 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6662,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R (R Z7201 u82 82) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z811,Z4908,Z811,Z811⟩,⟨(R u40 Z1837 40),(R Z5982 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u40 Z2873 40),(R (R Z6755 u68 68) u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3661,(R Z7431 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1273,Z5170,Z1273,Z1273⟩,⟨(R u106 Z2169 106),(R Z6164 u118 118),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3110,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u106 Z489 106),Z4470,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1408,Z5523,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6420,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7074 u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z682,(R Z4773 u84 84),Z682,Z682⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5791,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2679,(R (R Z6684 u108 108) u118 118),Z2679,Z2679⟩,⟨Z3496,(R (R Z7263 u82 82) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z924,(R Z4936 u84 84),Z924,Z924⟩,⟨Z1912,(R Z6019 u68 68),Z1912,Z1912⟩,⟨(R u113 Z2947 113),(R (R Z6784 u68 68) u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3703,Z7577,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R Z7665 u118 118),(R u65 Z19 65)⟩,⟨Z980,Z5004,Z980,Z980⟩,⟨Z1977,(R Z6056 u70 70),Z1977,Z1977⟩,⟨(R u106 Z2994 106),(R Z6826 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4034 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1311 u30 30),(R Z5248 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2240 u108 108),(R Z6218 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6973 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4605 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1445 u84 84),(R (R Z5621 u48 48) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2533 113),Z6479,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z7144,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4849,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1784,(R (R Z5857 u48 48) u112 112),Z1784,Z1784⟩,⟨Z2767,(R (R Z6713 u68 68) u70 70),Z2767,Z2767⟩,⟨Z3563,(R Z7304 u85 85),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R Z7788 u108 108),(R u1 Z41 1)⟩,⟨Z1145,Z5028,Z1145,Z1145⟩,⟨(R u40 Z2037 40),(R (R Z6095 u70 70) u118 118),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u63 Z3025 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,⟨Z1363,(R Z5276 u84 84),Z1363,Z1363⟩,⟨Z2326,Z6246,Z2326,Z2326⟩,⟨(R u94 Z3222 94),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z585,Z4730,Z585,Z585⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5708,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2595 49),Z6608,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,(R Z7182 u82 82),Z3376,Z3376⟩⟩,⟨⟨Z758,Z4874,Z758,Z758⟩,⟨(R Z1814 u97 97),(R Z5958 u68 68),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z2840 127),(R Z6736 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,Z7392,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z147,Z3860,(R Z7847 u108 108),Z147⟩,⟨Z1241,Z5102,Z1241,Z1241⟩,⟨(R Z2107 u42 42),Z6147,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3086,(R Z6898 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z455,Z4378,Z455,Z455⟩,⟨Z1396,Z5445,Z1396,Z1396⟩,⟨(R Z2372 u48 48),(R Z6302 u85 85),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3253 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4756,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5755,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,(R Z6667 u118 118),Z2656,Z2656⟩,⟨Z3456,(R Z7223 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4917 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5998 u68 68),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6761 u68 68) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3670,(R (R Z7463 u85 85) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1285,(R (R Z5187 u48 48) u112 112),Z1285,Z1285⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z6172 u82 82),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3119,(R Z6923 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z499,Z4510,Z499,Z499⟩,⟨Z1412,Z5546,Z1412,Z1412⟩,⟨(R u49 Z2509 49),(R Z6432 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R Z7081 u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4780 u48 48) u84 84) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u98 Z1750 98),(R (R Z5803 u48 48) u112 112),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2687,Z6690,Z2687,Z2687⟩,⟨Z3510,(R Z7279 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z936,Z4969,Z936,Z936⟩,⟨(R Z1919 u97 97),(R (R Z6024 u68 68) u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2956 113),(R (R Z6790 u68 68) u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3719,(R Z7603 u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R Z7676 u118 118),(R u65 Z24 65)⟩,⟨Z990,Z5011,Z990,Z990⟩,⟨Z2015,(R Z6079 u70 70),Z2015,Z2015⟩,⟨Z3002,(R Z6850 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z341 79),Z4066,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1318,(R Z5258 u84 84),Z1318,Z1318⟩,⟨Z2252,(R Z6224 u82 82),Z2252,Z2252⟩,⟨Z3175,(R Z6978 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),Z4638,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R (R Z5643 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6487 u118 118),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3342,(R Z7163 u108 108),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z745 79),Z4857,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1788,(R (R Z5864 u48 48) u112 112),Z1788,Z1788⟩,⟨(R Z2777 u22 22),(R (R Z6718 u68 68) u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3575,Z7328,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,Z7793,(R u1 Z89 1)⟩,⟨(R u88 Z1162 88),Z5044,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2046 40),(R Z6100 u70 70),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3045 127),(R (R Z6879 u68 68) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,(R Z5282 u84 84),Z1370,Z1370⟩,⟨Z2339,Z6272,Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R Z7033 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z594,Z4737,Z594,Z594⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5719,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2610 49),Z6620,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R (R Z7186 u82 82) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4890 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1823 40),(R (R Z5963 u68 68) u82 82),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2849 127),(R Z6744 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,Z7396,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3866,(R Z7852 u118 118),Z161⟩,⟨Z1259,(R (R Z5144 u48 48) u112 112),Z1259,Z1259⟩,⟨(R u106 Z2113 106),(R Z6152 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3094,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3094,Z3094⟩⟩,⟨⟨Z471,Z4410,Z471,Z471⟩,⟨Z1400,Z5480,Z1400,Z1400⟩,⟨Z2382,(R (R Z6332 u85 85) u108 108),Z2382,Z2382⟩,⟨(R u127 Z3257 127),Z7056,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4762,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5764 u48 48) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2666,(R Z6674 u108 108),Z2666,Z2666⟩,⟨Z3463,(R (R Z7233 u82 82) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z879,(R Z4924 u84 84),Z879,Z879⟩,⟨Z1894,(R Z6008 u68 68),Z1894,Z1894⟩,⟨(R u49 Z2926 49),(R Z6767 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3690,(R Z7478 u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z256,Z3903,Z256,Z256⟩,⟨Z1290,(R Z5213 u84 84),Z1290,Z1290⟩,⟨Z2189,(R Z6184 u82 82),Z2189,Z2189⟩,⟨(R Z3123 u108 108),(R (R Z6930 u70 70) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4539 u48 48) u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1423,(R (R Z5562 u48 48) u112 112),Z1423,Z1423⟩,⟨(R u49 Z2515 49),Z6440,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),Z7104,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4804,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z5811 u48 48) u112 112),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R Z2696 u84 84),(R Z6696 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3522,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z960,Z4981,Z960,Z960⟩,⟨Z1924,(R Z6028 u68 68),Z1924,Z1924⟩,⟨Z2966,(R Z6809 u68 68),Z2966,Z2966⟩,⟨Z3727,(R Z7626 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,(R Z7681 u108 108),(R u65 Z29 65)⟩,⟨(R Z996 u24 24),Z5016,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z6084 u70 70) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3007 106),(R (R Z6854 u68 68) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z349,Z4086,Z349,Z349⟩,⟨(R u94 Z1326 94),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2266 u42 42),(R Z6230 u82 82),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3194,(R (R Z7004 u70 70) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),Z4686,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1479 94),(R (R Z5668 u48 48) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2545 49),(R Z6583 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,Z7167,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),Z4863,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,(R (R Z5871 u48 48) u112 112),Z1798,Z1798⟩,⟨(R u63 Z2811 63),(R (R (R Z6726 u68 68) u70 70) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3589,(R Z7338 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R (R Z7810 u108 108) u118 118),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5052 u48 48) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2053 40),Z6108,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3056 127),(R (R Z6883 u68 68) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4182,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1382,Z1382⟩,⟨Z2345,Z6280,Z2345,Z2345⟩,⟨(R u63 Z3242 63),(R Z7037 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4743,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5724,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2624 113),(R Z6655 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,(R (R Z7194 u82 82) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4900 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1827,(R (R Z5970 u68 68) u85 85),Z1827,Z1827⟩,⟨Z2859,(R (R Z6748 u68 68) u82 82),Z2859,Z2859⟩,⟨Z3647,(R Z7422 u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨Z1264,Z5160,Z1264,Z1264⟩,⟨Z2121,Z6159,Z2121,Z2121⟩,⟨Z3099,(R (R Z6911 u70 70) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4454 u48 48) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1404,(R (R Z5504 u48 48) u112 112),Z1404,Z1404⟩,⟨(R Z2398 u112 112),(R (R Z6342 u85 85) u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3261 127),(R Z7066 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4767,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1644 94),(R (R Z5783 u48 48) u112 112),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2671,(R Z6679 u108 108),Z2671,Z2671⟩,⟨Z3489,(R Z7237 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z889 u22 22),(R Z4929 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1901,(R (R Z6012 u68 68) u108 108),Z1901,Z1901⟩,⟨Z2935,(R (R Z6777 u68 68) u118 118),Z2935,Z2935⟩,⟨Z3696,(R (R Z7488 u85 85) u118 118),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3974,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1297,(R Z5225 u84 84),Z1297,Z1297⟩,⟨Z2209,(R Z6202 u82 82),Z2209,Z2209⟩,⟨(R u63 Z3127 63),(R (R (R Z6941 u70 70) u85 85) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4553,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1430,(R (R Z5582 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u49 Z2522 49),Z6447,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩,⟨⟨(R Z719 u70 70),Z4812,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5824 u48 48) u112 112),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2700,(R Z6703 u118 118),Z2700,Z2700⟩,⟨Z3538,(R Z7289 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R Z966 u84 84),Z4989,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1933,(R (R Z6034 u70 70) u82 82),Z1933,Z1933⟩,⟨Z2980,(R Z6815 u68 68),Z2980,Z2980⟩,⟨Z3735,Z7631,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R Z7658 u118 118),(R u1 Z9 1)⟩,⟨Z974,Z5000,Z974,Z974⟩,⟨Z1944,(R (R Z6042 u70 70) u85 85),Z1944,Z1944⟩,⟨(R Z2990 u42 42),(R Z6823 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z3998,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1308,(R Z5238 u84 84),Z1308,Z1308⟩,⟨(R Z2236 u108 108),(R Z6212 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6968 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4575 u48 48) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1442 u84 84),Z5606,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2529 113),(R Z6474 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,Z7117,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z732 15),Z4838,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1773,(R (R Z5834 u48 48) u112 112),Z1773,Z1773⟩,⟨(R u113 Z2738 113),(R Z6710 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R Z7295 u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,Z7686,(R u1 Z37 1)⟩,⟨Z1129,Z5024,Z1129,Z1129⟩,⟨(R u40 Z2033 40),(R Z6091 u70 70),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3019 63),(R (R Z6872 u68 68) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u40 Z368 40),Z4118,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1341,(R Z5272 u84 84),Z1341,Z1341⟩,⟨Z2318,Z6242,Z2318,Z2318⟩,⟨(R u94 Z3213 94),(R Z7024 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z579,(R (R Z4718 u48 48) u112 112),Z579,Z579⟩,⟨(R u94 Z1532 94),(R (R Z5694 u48 48) u112 112),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z6596 u118 118),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3372,(R (R Z7173 u82 82) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),Z4870,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1810,(R (R Z5955 u68 68) u70 70),Z1810,Z1810⟩,⟨(R u63 Z2826 63),(R Z6732 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z7389 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R (R Z7844 u108 108) u118 118),(R u65 Z129 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5067 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2102,Z6124,Z2102,Z2102⟩,⟨Z3068,(R Z6889 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),(R Z4250 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1393,Z1393⟩,⟨Z2358,Z6290,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z7048 u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4751 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5748 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6663,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7215 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4910,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1838,(R Z5984 u68 68),Z1838,Z1838⟩,⟨(R Z2881 u24 24),(R (R Z6756 u68 68) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3665,(R Z7453 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3880,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1274,Z5171,Z1274,Z1274⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6167,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3112,(R (R Z6916 u70 70) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u106 Z492 106),Z4490,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1409,Z5532,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6426,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7077 u85 85) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R Z4774 u84 84),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5792 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2681,(R Z6686 u108 108),Z2681,Z2681⟩,⟨Z3498,(R Z7264 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z925,(R (R Z4962 u48 48) u112 112),Z925,Z925⟩,⟨Z1913,(R Z6020 u68 68),Z1913,Z1913⟩,⟨(R u113 Z2952 113),(R (R Z6785 u68 68) u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3704,(R Z7600 u108 108),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R Z7673 u108 108),(R u65 Z20 65)⟩,⟨Z984,(R (R Z5008 u48 48) u112 112),Z984,Z984⟩,⟨(R u40 Z1978 40),(R Z6068 u70 70),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2995,(R (R Z6827 u68 68) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z331 79),Z4042,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1314 u30 30),(R Z5249 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2241,(R Z6219 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z6974 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4606 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1446 u84 84),Z5623,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2534 113),Z6480,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z7147 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z4851,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,(R (R Z5858 u48 48) u112 112),Z1785,Z1785⟩,⟨Z2774,(R (R (R Z6714 u68 68) u70 70) u82 82),Z2774,Z2774⟩,⟨Z3566,(R Z7306 u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R (R Z7789 u108 108) u118 118),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),(R (R Z5032 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2040 40),(R (R Z6096 u70 70) u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3030 63),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1364,(R Z5277 u84 84),Z1364,Z1364⟩,⟨Z2329,Z6248,Z2329,Z2329⟩,⟨(R Z3224 u118 118),(R (R Z7030 u70 70) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z586,Z4733,Z586,Z586⟩,⟨(R u94 Z1538 94),(R (R Z5713 u48 48) u112 112),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2597 49),(R Z6611 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R (R Z7183 u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),Z4877,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1815 u97 97),(R Z5959 u68 68),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2841 127),(R Z6739 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R Z7393 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z158,Z3861,(R (R Z7848 u108 108) u118 118),Z158⟩,⟨Z1242,Z5104,Z1242,Z1242⟩,⟨(R Z2108 u42 42),Z6148,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,(R (R Z6899 u70 70) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z459,Z4398,Z459,Z459⟩,⟨Z1397,(R (R Z5460 u48 48) u112 112),Z1397,Z1397⟩,⟨(R u106 Z2379 106),(R Z6316 u85 85),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3254 127),(R Z7052 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4757,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5756,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2660,(R Z6668 u118 118),Z2660,Z2660⟩,⟨Z3458,(R Z7224 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4918,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z6000 u68 68),Z1871,Z1871⟩,⟨Z2912,(R (R (R Z6762 u68 68) u82 82) u118 118),Z2912,Z2912⟩,⟨Z3680,(R Z7465 u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1286,(R (R Z5188 u48 48) u112 112),Z1286,Z1286⟩,⟨(R u106 (R u98 Z2180 98) 106),(R (R Z6174 u82 82) u85 85),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R Z3120 u108 108),(R (R Z6927 u70 70) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 Z500 106),Z4514,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1413,(R (R Z5547 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2510 49),Z6435,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),Z7095,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4783 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u98 Z1751 98),Z5805,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2690,Z6692,Z2690,Z2690⟩,⟨Z3514,(R (R Z7281 u82 82) u118 118),Z3514,Z3514⟩⟩,⟨⟨Z937,Z4970,Z937,Z937⟩,⟨(R Z1920 u97 97),(R Z6025 u68 68),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2958 113),(R (R (R Z6791 u68 68) u85 85) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3722,Z7604,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R Z7678 u108 108),(R u65 Z25 65)⟩,⟨(R Z991 u24 24),Z5012,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2016,(R Z6080 u70 70),Z2016,Z2016⟩,⟨(R u106 Z3003 106),(R (R Z6851 u68 68) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4070,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1320 94),(R Z5259 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2262,(R (R Z6226 u82 82) u118 118),Z2262,Z2262⟩,⟨Z3177,(R Z6979 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4674,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1469 u30 30),(R (R Z5647 u48 48) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2541,Z6492,Z2541,Z2541⟩,⟨Z3345,(R Z7164 u108 108),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z746 79),Z4858,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,(R (R Z5865 u48 48) u112 112),Z1789,Z1789⟩,⟨(R Z2778 u22 22),(R (R Z6719 u68 68) u70 70),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3577,Z7329,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7794 u118 118),(R u1 Z91 1)⟩,⟨(R Z1181 u85 85),Z5045,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u40 Z2049 40),(R Z6102 u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3049 127),(R Z6880 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1371,(R Z5283 u84 84),Z1371,Z1371⟩,⟨Z2342,(R Z6274 u108 108),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z603,Z4739,Z603,Z603⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5721 u48 48) u112 112),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2621 113),(R Z6623 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3413,(R Z7187 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4894 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1824 40),(R (R Z5964 u68 68) u82 82),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2850 127),(R Z6745 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,(R Z7397 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,⟨Z1260,Z5152,Z1260,Z1260⟩,⟨(R u106 Z2115 106),Z6155,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3095,(R (R Z6904 u70 70) u82 82),Z3095,Z3095⟩⟩,⟨⟨Z480,Z4418,Z480,Z480⟩,⟨Z1401,(R (R Z5484 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2383,(R Z6336 u85 85),Z2383,Z2383⟩,⟨(R u127 Z3258 127),Z7062,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4764 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1629 u30 30),(R (R Z5775 u48 48) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2667,(R Z6675 u108 108),Z2667,Z2667⟩,⟨Z3465,(R Z7234 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z885 u22 22),(R Z4926 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1896,(R (R Z6009 u68 68) u108 108),Z1896,Z1896⟩,⟨(R u49 Z2927 49),(R (R Z6774 u68 68) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3691,(R (R Z7479 u85 85) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z262,Z3923,Z262,Z262⟩,⟨Z1291,(R (R (R Z5218 u48 48) u84 84) u112 112),Z1291,Z1291⟩,⟨Z2191,(R Z6186 u82 82),Z2191,Z2191⟩,⟨Z3124,(R Z6931 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z505 106),Z4542,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1424,(R (R Z5573 u48 48) u112 112),Z1424,Z1424⟩,⟨(R u49 Z2516 49),(R Z6442 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3297 127),(R Z7105 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4807,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z5812 u48 48) u112 112),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R Z2697 u84 84),Z6699,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3524,(R (R Z7286 u82 82) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z961,Z4982,Z961,Z961⟩,⟨(R u40 Z1927 40),(R Z6030 u70 70),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2969,(R Z6812 u68 68),Z2969,Z2969⟩,⟨Z3729,Z7627,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3797,Z7682,(R u65 Z31 65)⟩,⟨Z1037,(R (R Z5017 u48 48) u112 112),Z1037,Z1037⟩,⟨(R Z2027 u104 104),(R Z6086 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3008 106),(R Z6855 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z353,Z4098,Z353,Z353⟩,⟨(R u94 Z1327 94),(R Z5266 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2267 u48 48),(R Z6231 u82 82),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3199 u30 30),(R Z7006 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z562,Z4690,Z562,Z562⟩,⟨(R u94 Z1480 94),Z5672,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2546 49),(R Z6584 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,(R Z7168 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4864 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,Z5872,Z1799,Z1799⟩,⟨(R u63 Z2814 63),(R (R Z6728 u68 68) u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,Z7340,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z113,Z3843,(R Z7813 u118 118),Z113⟩,⟨(R u88 Z1217 88),(R (R Z5053 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z6110 u85 85),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u127 Z3057 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4186,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5302 u84 84),Z1388,Z1388⟩,⟨Z2347,Z6282,Z2347,Z2347⟩,⟨(R u63 Z3243 63),(R (R Z7038 u82 82) u85 85),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4745,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u94 Z1549 94),(R (R Z5728 u48 48) u112 112),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2632 113),(R Z6656 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3427,(R (R (R Z7197 u82 82) u85 85) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z789 79),Z4901,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1828,(R (R Z5972 u68 68) u85 85),Z1828,Z1828⟩,⟨Z2860,(R (R (R Z6749 u68 68) u82 82) u85 85),Z2860,Z2860⟩,⟨Z3649,(R Z7426 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z167,Z3876,Z167,Z167⟩,⟨Z1265,(R (R Z5161 u48 48) u112 112),Z1265,Z1265⟩,⟨(R Z2135 u97 97),Z6160,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3101,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R Z484 u42 42),Z4458,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1405,Z5509,Z1405,Z1405⟩,⟨Z2401,(R (R Z6344 u85 85) u118 118),Z2401,Z2401⟩,⟨(R u127 Z3262 127),Z7067,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4769 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1645 94),(R (R Z5784 u48 48) u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2672,(R Z6680 u108 108),Z2672,Z2672⟩,⟨Z3491,(R (R Z7260 u82 82) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z917,(R Z4932 u84 84),Z917,Z917⟩,⟨Z1905,(R Z6014 u68 68),Z1905,Z1905⟩,⟨(R u113 Z2940 113),(R Z6778 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3697,(R Z7573 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3978,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1298,(R Z5226 u84 84),Z1298,Z1298⟩,⟨Z2212,(R Z6203 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3128 63),(R (R Z6943 u70 70) u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4566,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1433,(R (R Z5583 u48 48) u112 112),Z1433,Z1433⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7113 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),Z4816,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R Z6704 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3540,(R (R Z7290 u82 82) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R Z967 u84 84),Z4992,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1934,(R (R Z6035 u70 70) u82 82),Z1934,Z1934⟩,⟨(R Z2986 u42 42),(R (R Z6816 u68 68) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3739,(R Z7632 u118 118),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32711 ok32711)
