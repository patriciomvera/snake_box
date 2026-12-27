import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s24987 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112163273539612) (lf 90117) (lf 90117)) (node (lf 2751766537) (lf 7379562404179991855128) (lf 2751766537) (lf 2751766537)) (node (lf 16309248211) (lf 981897982155374670) (lf 16309248211) (lf 16309248211)) (node (lf 2056315) (lf 882780298318807048) (lf 2056315) (lf 2056315))) (node (node (lf 110510650499205) (lf 112162401181750) (lf 110510650499205) (lf 110510650499205)) (node (lf 65424633159703) (lf 7600959364060951412764) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 105012488142856) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 945837291111350284) (lf 3219847) (lf 3219847))) (node (node (lf 10182728842672787832836) (lf 8043465042451602014224) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581121) (lf 136353133035560) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 105014500835364) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 990883183660941348) (lf 3506497) (lf 3506497))) (node (node (lf 1319067) (lf 1080976070419546128) (lf 1319067) (lf 1319067)) (node (lf 13490495625) (lf 900819987475267638) (lf 13490495625) (lf 13490495625)) (node (lf 7584194665) (lf 1004411581708681284) (lf 7584194665) (lf 7584194665)) (node (lf 3482023) (lf 990907373990936658) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 105557613084712) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 981896879154085912) (lf 131403384938639) (lf 131403384938639)) (node (lf 1613973) (lf 963883576398102606) (lf 1613973) (lf 1613973)) (node (lf 2072701) (lf 9002677715489687502856) (lf 2072701) (lf 2072701))) (node (node (lf 15944059559947) (lf 927847087293972544) (lf 15944059559947) (lf 15944059559947)) (node (lf 8120623129) (lf 9298122869240100470812) (lf 8120623129) (lf 8120623129)) (node (lf 778327) (lf 122607492284428) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 1044942872669356044) (lf 3244301) (lf 3244301))) (node (node (lf 3691192343) (lf 927820693310341136) (lf 3691192343) (lf 3691192343)) (node (lf 11953940559313576148996) (lf 6715425586424339398702) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 115455096930340) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342667) (lf 1098987168514752548) (lf 3342667) (lf 3342667))) (node (node (lf 2214830105) (lf 702645107438092312) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 900825485033406528) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 1004413780866187334) (lf 16846315699) (lf 16846315699)) (lf 3539325))) (node (node (node (lf 10000343173) (lf 136350381572136) (lf 10000343173) (lf 10000343173)) (node (lf 63225878437907) (lf 9298140881439586730008) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 1135039055815114848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 747672312182259720) (lf 2105583) (lf 2105583))) (node (node (lf 13892722831) (lf 13691543648) (lf 13892722831) (lf 13892722831)) (node (lf 11585104751532957909018) (lf 900819985864507432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 134148203995148) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 945837291111481364) (lf 3490079) (lf 3490079))) (node (node (lf 10268893333) (lf 7600869285471334072336) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 864790090944610356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742795) (lf 882810541465698342) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 882796793678037030) (lf 3391835) (lf 3391835))) (node (node (lf 864779649611399312) (lf 112160386908184) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 100949364644899552838074382) (lf 8855419045659984740416) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712114357) (lf 1099000918181838922) (lf 16712114357) (lf 16712114357)) (lf 89619862126608))) (node (node (node (lf 11208351879) (lf 819754092724666420) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 8043591149838238384156) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694859) (lf 105012487553032) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067553) (lf 8560181037701221892104) (lf 8658067553) (lf 8658067553))) (node (node (lf 3422724115) (lf 1135026965952036954) (lf 3422724115) (lf 3422724115)) (node (lf 16980123829) (lf 981890277923356712) (lf 16980123829) (lf 16980123829)) (node (lf 7852630117) (lf 1004411578487455764) (lf 7852630117) (lf 7852630117)) (node (lf 3408175) (lf 8560172037099036901396) (lf 3408175) (lf 3408175))) (node (node (lf 14698111123) (lf 8043645186436697161744) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 8855401024664405458996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868452) (lf 122609640030250) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3228003) (lf 9003001997752602951730) (lf 3228003) (lf 3228003))) (node (node (lf 56628003266567) (lf 810731502253277208) (lf 56628003266567) (lf 56628003266567)) (node (lf 6510157841) (lf 8043708267617806041160) (lf 6510157841) (lf 6510157841)) (node (lf 16577781975) (lf 120959097733212) (lf 16577781975) (lf 16577781975)) (lf 900827138058944536)))) (node (node (node (node (lf 286739) (lf 107212853477404) (lf 286739) (lf 286739)) (node (lf 10920940888539839889416) (lf 8043645190834743672856) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728709) (lf 981902380201885782) (lf 1728709) (lf 1728709)) (node (lf 8255266907) (lf 74774038544392) (lf 8255266907) (lf 8255266907))) (node (node (lf 900799099506311300) (lf 1080963977066709046) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1107989974220161190) (lf 9150485866255372320796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1567320846489067548) (lf 1098953083654496264) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3293443) (lf 91262015537164) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931263069331460) (lf 9297843639466133225488) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 565315) (lf 1117005965339246632) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 6375686180) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 115454224187428) (lf 3195205) (lf 3195205))) (node (node (lf 1826977) (lf 8043708236831480463376) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1117004869988712502) (lf 1663051) (lf 1663051)) (node (lf 140753663541480) (lf 945863680263340100) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309941) (lf 1044956067077619804) (lf 3309941) (lf 3309941)))) (node (node (node (lf 7158066364012550996100) (lf 13691543592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974447) (lf 1135019266484961304) (lf 1974447) (lf 1974447)) (node (lf 16443482261) (lf 1117005965339394126) (lf 16443482261) (lf 16443482261)) (node (lf 14020102025499227619436) (lf 882780298319003656) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1206973497100812292) (lf 1080971125838446656) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3557105689) (lf 9298275991627431346204) (lf 3557105689) (lf 3557105689)) (node (lf 1827023) (lf 122608834625548) (lf 1827023) (lf 1827023)) (node (lf 3424531) (lf 1098993765584617484) (lf 3424531) (lf 3424531))) (node (node (lf 12282175639) (lf 1116971880478474256) (lf 12282175639) (lf 12282175639)) (node (lf 15369576645) (lf 8855337970971087274030) (lf 15369576645) (lf 15369576645)) (node (lf 136904835915977) (lf 122610311200804) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244369) (lf 1098993765584617508) (lf 3244369) (lf 3244369))) (node (node (lf 2214797329) (lf 7379400274593406222360) (lf 2214797329) (lf 2214797329)) (node (lf 8634058123378647646346) (lf 927853686309896256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936103172250681444) (lf 1004423676470984774) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3473791))) (node (node (node (lf 1105927) (lf 878300895061114926) (lf 1105927) (lf 1105927)) (node (lf 100617462112403) (lf 9150666008041444212760) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430052505) (lf 14965792804) (lf 14430052505) (lf 14430052505)) (node (lf 2056431) (lf 990866690986557448) (lf 2056431) (lf 2056431))) (node (node (lf 13892968591) (lf 138552156905596) (lf 13892968591) (lf 13892968591)) (node (lf 16845856923) (lf 1116992771199516712) (lf 16845856923) (lf 16845856923)) (node (lf 1925351) (lf 122605478903828) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 1098959680723779604) (lf 3227941) (lf 3227941))) (node (node (lf 10268876937) (lf 8855247882485865283600) (lf 10268876937) (lf 10268876937)) (node (lf 127007486189767) (lf 7600959377255090946100) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 945860936248999974) (lf 7181262891) (lf 7181262891)) (node (lf 3244381) (lf 9003056034351061729318) (lf 3244381) (lf 3244381))) (node (node (lf 417827) (lf 83569326489624) (lf 417827) (lf 417827)) (node (lf 1071978770998051014) (lf 1116998268757999680) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9298276040563618513076) (lf 1044950575089516626) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1116999919636250640))) (node (node (node (lf 13356032135) (lf 112163273736244) (lf 13356032135) (lf 13356032135)) (node (lf 7852171301) (lf 7084369465202851627036) (lf 7852171301) (lf 7852171301)) (node (lf 138003542139083) (lf 105012487602184) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034753) (lf 9002920909869565952008) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570256915) (lf 138551552344160) (lf 5570256915) (lf 5570256915)) (node (lf 2072757) (lf 1135012667535654952) (lf 2072757) (lf 2072757)) (node (lf 7852564517) (lf 1004418175557320724) (lf 7852564517) (lf 7852564517)) (node (lf 3522863) (lf 9002902902068126203924) (lf 3522863) (lf 3522863))) (node (node (lf 8043618171440365453450) (lf 9298023783451228373008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 1080962874132398132) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960495) (lf 14966161450) (lf 7449960495) (lf 7449960495)) (node (lf 3260777) (lf 8560181070686570725444) (lf 3260777) (lf 3260777))) (node (node (lf 127005875364007) (lf 7084369463003828371480) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513262256589701136) (lf 9298086864632337252424) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 2039929) (lf 1098999263142862940) (lf 2039929) (lf 2039929)) (lf 981891931351760920)))) (node (node (node (node (lf 1138821) (lf 95668450738216) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 9298023787849274884120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832787605) (lf 1117012568046501978) (lf 14832787605) (lf 14832787605)) (node (lf 16980599019) (lf 666607514460258312) (lf 16980599019) (lf 16980599019))) (node (node (lf 1138699) (lf 1135007172595253302) (lf 1138699) (lf 1138699)) (node (lf 3691421737) (lf 112160655802396) (lf 3691421737) (lf 3691421737)) (node (lf 121510733389981) (lf 122605478772748) (lf 121510733389981) (lf 121510733389981)) (node (lf 3408135) (lf 127550328438796) (lf 3408135) (lf 3408135))) (node (node (lf 99516071190661) (lf 918820095554453520) (lf 99516071190661) (lf 99516071190661)) (node (lf 1614019) (lf 1080983764853276712) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 122607492284452) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 134148203560996) (lf 3342661) (lf 3342661))) (node (node (lf 1826971) (lf 9298086833846011674640) (lf 1826971) (lf 1826971)) (node (lf 12175328513094792527882) (lf 7379562422871689527354) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896979) (lf 1044942872669577284) (lf 7986896979) (lf 7986896979)) (lf 3506553))) (node (node (node (lf 2483101701) (lf 113262784528424) (lf 2483101701) (lf 2483101701)) (node (lf 1974417) (lf 9150512885654113337368) (lf 1974417) (lf 1974417)) (node (lf 65426781003847) (lf 981902372954128470) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599005) (lf 990866690986508296) (lf 16980599005) (lf 16980599005))) (node (node (lf 3154255887) (lf 927851487487967304) (lf 3154255887) (lf 3154255887)) (node (lf 8120705065) (lf 819754091852234792) (lf 8120705065) (lf 8120705065)) (node (lf 876645) (lf 120952655151116) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 127550597431308) (lf 3293461) (lf 3293461))) (node (node (lf 12282159239) (lf 783705506442493968) (lf 12282159239) (lf 12282159239)) (node (lf 15369543813) (lf 7084369478396991160372) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803273) (lf 7248535588) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162451) (lf 1099005860212703268) (lf 3162451) (lf 3162451))) (node (node (lf 6509830161) (lf 9150287705672744402968) (lf 6509830161) (lf 6509830161)) (node (lf 120960038027460) (lf 1117004870659801152) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712114419) (lf 122608834936902) (lf 16712114419) (lf 16712114419)) (lf 107212047712272))) (node (node (node (lf 2617434119) (lf 981880387217866798) (lf 2617434119) (lf 2617434119)) (node (lf 8929061901273753084066) (lf 900805692213231644) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2039961) (lf 122610311200831) (lf 2039961) (lf 2039961)) (node (lf 2023647) (lf 9002812823478508863496) (lf 2023647) (lf 2023647))) (node (node (lf 1140973581) (lf 1117005970372755534) (lf 1140973581) (lf 1140973581)) (node (lf 1581243) (lf 112162668757032) (lf 1581243) (lf 1581243)) (node (lf 1990891) (lf 81370236141588) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 9002758786880050085908) (lf 3162407) (lf 3162407))) (node (node (lf 3959660571) (lf 7379517363785671557136) (lf 3959660571) (lf 3959660571)) (node (lf 127007486173319) (lf 981896881033134132) (lf 127007486173319) (lf 127007486173319)) (node (lf 137454927306954) (lf 105014501408806) (lf 137454927306954) (lf 137454927306954)) (node (lf 3375457) (lf 1044942872669356074) (lf 3375457) (lf 3375457))) (node (node (lf 10773348921001831055364) (lf 7084333434206809341976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092016033906830) (lf 9298276011418640646208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 115455969452114) (lf 8121147447) (lf 8121147447)) (lf 107212584583192))) (node (node (node (lf 40134926016521) (lf 107214464090164) (lf 40134926016521) (lf 40134926016521)) (node (lf 16443154611) (lf 918839887569354780) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029675210) (lf 1004410478170505224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050873) (lf 8560280116893024223240) (lf 17249050873) (lf 17249050873))) (node (node (lf 14161191059) (lf 5756068777307456864272) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 109957605818408) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1044940126843371540) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 990873289130475540) (lf 3359035) (lf 3359035))) (node (node (lf 51129505521677) (lf 8043681215233716191248) (lf 51129505521677) (lf 51129505521677)) (node (lf 7047028745) (lf 7379562420672666271798) (lf 7047028745) (lf 7047028745)) (node (lf 16175194343) (lf 1004411580500721714) (lf 16175194343) (lf 16175194343)) (node (lf 3178861) (lf 1044942872938086468) (lf 3178861) (lf 3178861))) (node (node (lf 1035923583015338118) (lf 819738701508034584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026216531) (lf 8855419050058031251528) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515496) (lf 1099005865245966440) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1135014318682636312)))) (node (node (node (node (lf 1138823) (lf 100066497314856) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 8855337958876459368472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810629) (lf 138552156323936) (lf 1810629) (lf 1810629)) (node (lf 16846250203) (lf 7748299118475156291592) (lf 16846250203) (lf 16846250203))) (node (node (lf 5033517067) (lf 900825483422728227) (lf 5033517067) (lf 5033517067)) (node (lf 4362526745) (lf 7896134290838605381660) (lf 4362526745) (lf 4362526745)) (node (lf 1135028616763637916) (lf 105014500835340) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260681) (lf 882796790993436684) (lf 3260681) (lf 3260681))) (node (node (lf 12147925125) (lf 819734300642836496) (lf 12147925125) (lf 12147925125)) (node (lf 1613893) (lf 138546787385384) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 108858027065380) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 1044942872669356068) (lf 3162443) (lf 3162443))) (node (node (lf 1564815) (lf 1080943082923098128) (lf 1564815) (lf 1564815)) (node (lf 113813212455051) (lf 8855337977568157040698) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846332147) (lf 122608700719172) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 131948911853603) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 9150548914451132366872) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248573974) (lf 1117012562409160794) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606975708) (lf 747672307753074696) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5301723143) (lf 1080973874818842696) (lf 5301723143) (lf 5301723143)) (node (lf 11511308769138041061416) (lf 98962489376808) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 876579) (lf 12818677772) (lf 876579) (lf 876579)) (node (lf 3490077) (lf 81366679322644) (lf 3490077) (lf 3490077))) (node (node (lf 2214797333) (lf 6862999522521609830416) (lf 2214797333) (lf 2214797333)) (node (lf 56630687948871) (lf 9150422829054728552500) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117020816129425608) (lf 134155384815652) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342675) (lf 8560090982201348735014) (lf 3342675) (lf 3342675))) (node (node (lf 12953329821) (lf 819738698689347608) (lf 12953329821) (lf 12953329821)) (node (lf 14765629636) (lf 9150512907644345892928) (lf 14765629636) (lf 14765629636)) (node (lf 139104933028069) (lf 1004423676739420234) (lf 139104933028069) (lf 139104933028069)) (lf 878307490117713936))) (node (node (node (lf 9597689991) (lf 1116988376039227438) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 1080949679992406044) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 860268901815189512) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 8560172030501967134728) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956873) (lf 1135024766928781398) (lf 9731956873) (lf 9731956873)) (node (lf 1532061) (lf 900825483422728232) (lf 1532061) (lf 1532061)) (node (lf 7315726437) (lf 882810540257738772) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 7305712375291212873748) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 9150404794865009737744) (lf 10537361555) (lf 10537361555)) (node (lf 8486466154191170060422) (lf 1135019268364009524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 107764957872170) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3514795) (lf 120953527566378) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 7084360455804573614104) (lf 30239724216359) (lf 30239724216359)) (node (lf 7584096335) (lf 1080976074177642568) (lf 7584096335) (lf 7584096335)) (node (lf 16712130791) (lf 1099000918718709842) (lf 16712130791) (lf 16712130791)) (lf 819744752580083736))) (node (node (node (lf 79791760605869319544422404) (lf 1135014320561684532) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1499191) (lf 8855301932278463594524) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1004418174752014344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952513) (lf 9003056017858387312648) (lf 17248952513) (lf 17248952513))) (node (node (lf 7748434236364146507923) (lf 7084234350616960499728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 113263388508200) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 122605479493652) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 91262283989028) (lf 3522875) (lf 3522875))) (node (node (lf 14832345243) (lf 9298059812248247402512) (lf 14832345243) (lf 14832345243)) (node (lf 15638012103) (lf 9150449851752004452406) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 105015306715186) (lf 16040911055) (lf 16040911055)) (node (lf 3309933) (lf 1044943972449714246) (lf 3309933) (lf 3309933))) (node (node (lf 57727112241189) (lf 7084387477402337886232) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470404365078690807826) (lf 1117002666804510792) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249018101) (lf 134155384815724) (lf 17249018101) (lf 17249018101)) (lf 878297595318222876))))) (node (node (node (node (node (lf 155653) (lf 927848736091652124) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 918839887300919320) (lf 7046766629) (lf 7046766629)) (node (lf 14698569875) (lf 113263388655694) (lf 14698569875) (lf 14698569875)) (node (lf 8389615707) (lf 945830694041518088) (lf 8389615707) (lf 8389615707))) (node (node (lf 110511187435657) (lf 927841589735833654) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617327796375) (lf 8043681221830785957916) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 74774039224328) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227907) (lf 990873288056143884) (lf 3227907) (lf 3227907))) (node (node (lf 10182836931263069331474) (lf 684626314640162832) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1441222253865320480) (lf 138552156323880) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577798375) (lf 91265840758820) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 1044926379994693668) (lf 3522881) (lf 3522881))) (node (node (lf 1319063) (lf 1117004867438575632) (lf 1319063) (lf 1319063)) (node (lf 128106595131529) (lf 9150485880549023481910) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380161132323242088) (lf 909834883244310596) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178869) (lf 1044950569519480914) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1597579) (lf 109962102112296) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 112160387366936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2007189) (lf 8855401038958056620110) (lf 2007189) (lf 2007189)) (node (lf 68727732084845) (lf 747672307484622856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944059559941) (lf 927848738507571264) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362510377) (lf 9150566931048665137180) (lf 4362510377) (lf 4362510377)) (node (lf 778319) (lf 107764957872140) (lf 778319) (lf 778319)) (node (lf 3260685) (lf 990907372917112844) (lf 3260685) (lf 3260685))) (node (node (lf 5838675991) (lf 981863889644093456) (lf 5838675991) (lf 5838675991)) (node (lf 1459221259480481796) (lf 8855247898978539700270) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108807751456828358694338600) (lf 122609640030244) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490127) (lf 990907372917112868) (lf 3490127) (lf 3490127))) (node (node (lf 2214830097) (lf 6641530511643681980440) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 8855337980866691924032) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16309182643) (lf 945864779774967878) (lf 16309182643) (lf 16309182643)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 136352529055784) (lf 13221568645) (lf 13221568645)) (node (lf 92487031301390908245950482) (lf 1080947480969609240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761481) (lf 1135043453861691488) (lf 1761481) (lf 1761481)) (node (lf 2105567) (lf 9002758780282980319240) (lf 2105567) (lf 2105567))) (node (node (lf 11745222795) (lf 13691805792) (lf 11745222795) (lf 11745222795)) (node (lf 11585104751532957843482) (lf 112162400288808) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 134155384815628) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 990873288056274964) (lf 3522847) (lf 3522847))) (node (node (lf 10268893321) (lf 7896017190651223769104) (lf 10268893321) (lf 10268893321)) (node (lf 98531217785703672605851654) (lf 8855301945472603127860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 1004410480183771174) (lf 7315742763) (lf 7315742763)) (node (lf 3440987) (lf 8560280133385698639910) (lf 3440987) (lf 3440987))) (node (node (lf 303139) (lf 927825091356852248) (lf 303139) (lf 303139)) (node (lf 131405532717255) (lf 9150566950839874437184) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549861) (lf 990907379560972370) (lf 16980549861) (lf 16980549861)) (lf 107212048171024))) (node (node (node (lf 13355835527) (lf 878301994975412276) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 810733701276532764) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961242) (lf 74773166325768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 891787500258377736) (lf 8658067521) (lf 8658067521))) (node (node (lf 5570207763) (lf 131952334995552) (lf 5570207763) (lf 5570207763)) (node (lf 1581213) (lf 105559559241768) (lf 1581213) (lf 1581213)) (node (lf 7315693637) (lf 1004413777510744084) (lf 7315693637) (lf 7315693637)) (node (lf 3440943) (lf 9002893894868871446548) (lf 3440943) (lf 3440943))) (node (node (lf 12550627467) (lf 864770299735310352) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 981883681256456244) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 122610311200810) (lf 7584211023) (lf 7584211023)) (node (lf 3309923) (lf 9003056040948131495986) (lf 3309923) (lf 3309923))) (node (node (lf 88859811084653856798556166) (lf 8855247886883911794712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583899665) (lf 927851480844189768) (lf 7583899665) (lf 7583899665)) (node (lf 16577781943) (lf 120953527591004) (lf 16577781943) (lf 16577781943)) (lf 112161126023192)))) (node (node (node (node (lf 548883) (lf 1080971123422527516) (lf 548883) (lf 548883)) (node (lf 32438747488267) (lf 864774697781821464) (lf 32438747488267) (lf 32438747488267)) (node (lf 2007251) (lf 117661435166806) (lf 2007251) (lf 2007251)) (node (lf 8255266875) (lf 1098953083653816328) (lf 8255266875) (lf 8255266875))) (node (node (lf 900803497552822404) (lf 1080971125167358006) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1107989974220161174) (lf 9298059818845317169180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853197) (lf 1099000913752653832) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 2818867212) (lf 3318163) (lf 3318163))) (node (node (lf 99516071190675) (lf 702640709391581200) (lf 99516071190675) (lf 99516071190675)) (node (lf 581699) (lf 117654187327528) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 14965620772) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 120952453414948) (lf 3227973) (lf 3227973))) (node (node (lf 1269911) (lf 927820694518611984) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 927841585239539766) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 1004418178778546244) (lf 1990771) (lf 1990771)) (node (lf 3342709) (lf 1098999263142969436) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1089541) (lf 13690757160) (lf 1089541) (lf 1089541)) (node (lf 16174817455) (lf 7896134288639582126104) (lf 16174817455) (lf 16174817455)) (node (lf 16443285653) (lf 1135020364117311566) (lf 16443285653) (lf 16443285653)) (node (lf 14020102025499227619420) (lf 891787497707962376) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1206980094371930122) (lf 1116998271643877440) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8120606761) (lf 864786790262095912) (lf 8120606761) (lf 8120606761)) (node (lf 6510321697) (lf 115461539381260) (lf 6510321697) (lf 6510321697)) (node (lf 3178773) (lf 1044956066809085964) (lf 3178773) (lf 3178773))) (node (node (lf 14429659287) (lf 1134986279256391696) (lf 14429659287) (lf 14429659287)) (node (lf 13490495621) (lf 1116988373153349678) (lf 13490495621) (lf 13490495621)) (node (lf 136905372803301) (lf 127556167467044) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260753) (lf 1044956066809085988) (lf 3260753) (lf 3260753))) (node (node (lf 4362346521) (lf 918820096091324440) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 981896881838440512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724918087124272316468) (lf 1044943972181205062) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3506559))) (node (node (node (lf 2617319431) (lf 819750800632234030) (lf 2617319431) (lf 2617319431)) (node (lf 133602945179827) (lf 9298275989428408090648) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711868569) (lf 107764958093380) (lf 16711868569) (lf 16711868569)) (node (lf 2056415) (lf 1044909887320309768) (lf 2056415) (lf 2056415))) (node (node (lf 7600842263877932630150) (lf 113260637192270) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109979) (lf 1135007169977434152) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 860278798225293332) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 6567788569145960087572) (lf 3260709) (lf 3260709))) (node (node (lf 10805780617) (lf 9150395787665754980368) (lf 10805780617) (lf 10805780617)) (node (lf 113812943986823) (lf 900818887963639860) (lf 113812943986823) (lf 113812943986823)) (node (lf 109412288176133265261412394) (lf 1004418176765280294) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3277149) (lf 1098969576329019430) (lf 3277149) (lf 3277149))) (node (node (lf 1368227) (lf 1080947480969150488) (lf 1368227) (lf 1368227)) (node (lf 999912930287337614) (lf 1135012667535917120) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 1044950569250971730) (lf 2023543) (lf 2023543)) (lf 1135014318145765392))) (node (node (node (lf 1122313) (lf 927848737702264884) (lf 1122313) (lf 1122313)) (node (lf 7852171285) (lf 7379517370382741323804) (lf 7852171285) (lf 7852171285)) (node (lf 121510733373595) (lf 122604673646600) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969249) (lf 8117513223126915891208) (lf 8657969249) (lf 8657969249))) (node (node (lf 5570453523) (lf 1117024659922944112) (lf 5570453523) (lf 5570453523)) (node (lf 16980025501) (lf 112163608395816) (lf 16980025501) (lf 16980025501)) (node (lf 6778560549) (lf 990896931314827284) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 9002920916466635718676) (lf 3162419) (lf 3162419))) (node (node (lf 1286173) (lf 918844284810625040) (lf 1286173) (lf 1286173)) (node (lf 7047028805) (lf 1116991671688233012) (lf 7047028805) (lf 7047028805)) (node (lf 7449927727) (lf 134155384815658) (lf 7449927727) (lf 7449927727)) (node (lf 3309929) (lf 891820485607211076) (lf 3309929) (lf 3309929))) (node (node (lf 127005875298439) (lf 7379517368183718068248) (lf 127005875298439) (lf 127005875298439)) (node (lf 1513271053890732048) (lf 963880277863219272) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 66528440393833) (lf 1099000919389798492) (lf 66528440393833) (lf 66528440393833)) (lf 107212585041944)))) (node (node (node (node (lf 1204357) (lf 98966985670696) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 918844285347495960) (lf 1433647) (lf 1433647)) (node (lf 16443400389) (lf 1135026966556016730) (lf 16443400389) (lf 16443400389)) (node (lf 16980599003) (lf 6567707497755597504520) (lf 16980599003) (lf 16980599003))) (node (node (lf 2885787659) (lf 1135014320695902262) (lf 2885787659) (lf 2885787659)) (node (lf 3691421721) (lf 1080976071224852508) (lf 3691421721) (lf 3691421721)) (node (lf 16980353229) (lf 12818087948) (lf 16980353229) (lf 16980353229)) (node (lf 3457287) (lf 7248052236) (lf 3457287) (lf 3457287))) (node (node (lf 12147957909) (lf 702640713149677584) (lf 12147957909) (lf 12147957909)) (node (lf 1630403) (lf 1135026961187029032) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 107764957872164) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 891810587452260388) (lf 3162439) (lf 3162439))) (node (node (lf 1237135) (lf 963849491537641488) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 864793389479493690) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 1044957722250641476) (lf 7986896947) (lf 7986896947)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 119857706909736) (lf 4630585349) (lf 4630585349)) (node (lf 16174817425) (lf 9298086838244058185752) (lf 16174817425) (lf 16174817425)) (node (lf 47834326425623) (lf 1080981565830070358) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249050869) (lf 1044909887320260616) (lf 17249050869) (lf 17249050869))) (node (node (lf 5301739535) (lf 109964249792584) (lf 5301739535) (lf 5301739535)) (node (lf 8120705049) (lf 864790088797028392) (lf 8120705049) (lf 8120705049)) (node (lf 876647) (lf 122610311200780) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 1099005860212703244) (lf 3326229) (lf 3326229))) (node (node (lf 14429642887) (lf 8855220860888101011472) (lf 14429642887) (lf 14429642887)) (node (lf 8412634141899923931268) (lf 7379517383576880857140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 14966161444) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227987) (lf 134148204101668) (lf 3227987) (lf 3227987))) (node (node (lf 6510092321) (lf 9297861658262689251352) (lf 6510092321) (lf 6510092321)) (node (lf 13758972100) (lf 1135019269169315904) (lf 13758972100) (lf 13758972100)) (node (lf 136905641320629) (lf 1098987168514957382) (lf 136905641320629) (lf 136905641320629)) (lf 810737552788455440))) (node (node (node (lf 4764917767) (lf 95668451147822) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 112160655343644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711753881) (lf 12818677855) (lf 16711753881) (lf 16711753881)) (node (lf 2023615) (lf 7305793433487435923464) (lf 2023615) (lf 2023615))) (node (node (lf 18143082815497) (lf 1135020368882270286) (lf 18143082815497) (lf 18143082815497)) (node (lf 16980123835) (lf 102261024309288) (lf 16980123835) (lf 16980123835)) (node (lf 1990851) (lf 122605478952980) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 990873288056324116) (lf 3211559) (lf 3211559))) (node (node (lf 6107144219) (lf 918834389205827600) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489772093634) (lf 112162266415156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 122606687453222) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408225) (lf 1044943972181000234) (lf 3408225) (lf 3408225))) (node (node (lf 88255274414891845003001860) (lf 783709904489005080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6510207049) (lf 927853686846767176) (lf 6510207049) (lf 6510207049)) (node (lf 7986798679) (lf 122609640243282) (lf 7986798679) (lf 7986798679)) (lf 783715955561054232))) (node (node (node (lf 40134926082057) (lf 1080971125033140276) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702322573461) (lf 7600923335263932383260) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191345281055680184474) (lf 1004411577682149384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050865) (lf 990866692060708872) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013723795) (lf 684626310882066448) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 1080973869248479272) (lf 532543) (lf 532543)) (node (lf 134155989721284) (lf 1044957719029415956) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391803) (lf 1044916484659019796) (lf 3391803) (lf 3391803))) (node (node (lf 51129237020685) (lf 900799096754339856) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490512069) (lf 918839889314185270) (lf 13490512069) (lf 13490512069)) (node (lf 16175194319) (lf 1004418177570586674) (lf 16175194319) (lf 16175194319)) (node (lf 3195245) (lf 9003056050843736145988) (lf 3195245) (lf 3195245))) (node (node (lf 1035927981061849222) (lf 8855256894083166552088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 9150566955237920948296) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554793) (lf 1099005860212703327) (lf 136905775554793) (lf 136905775554793)) (lf 89620666974236)))) (node (node (node (node (lf 1204359) (lf 107214597963816) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 9150485864056349065240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2007261) (lf 1117024662674407536) (lf 2007261) (lf 2007261)) (node (lf 16846250171) (lf 8117233999950018412552) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624270987) (lf 900825489529700416) (lf 13624270987) (lf 13624270987)) (node (lf 8120705079) (lf 927827291588378652) (lf 8120705079) (lf 8120705079)) (node (lf 1826911) (lf 122606686879756) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1044926379994693644) (lf 3293449) (lf 3293449))) (node (node (lf 6641530511650192507012) (lf 864770297587630096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1459221259681833026) (lf 1117024657037197352) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 62129453998121) (lf 122608834625572) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244363) (lf 107759387836452) (lf 3244363) (lf 3244363))) (node (node (lf 1826959) (lf 1116971880478933008) (lf 1826959) (lf 1826959)) (node (lf 129207314784459) (lf 918844288031850560) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662547) (lf 1098986074036666436) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 131952334995496) (lf 2483200005) (lf 2483200005)) (node (lf 32439150206995) (lf 9298122867041077215256) (lf 32439150206995) (lf 32439150206995)) (node (lf 14430134471) (lf 1135026961187078234) (lf 14430134471) (lf 14430134471)) (node (lf 115457138689183988937637950) (lf 7231871349203642138632) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301985295) (lf 1117002671837872200) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 1080962874132037672) (lf 1531963) (lf 1531963)) (node (lf 942147) (lf 7248535564) (lf 942147) (lf 942147)) (node (lf 3359007) (lf 801722100888141844) (lf 3359007) (lf 3359007))) (node (node (lf 1677893641) (lf 7084360451406527102992) (lf 1677893641) (lf 1677893641)) (node (lf 47834057990151) (lf 7379562419573154644020) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465800) (lf 105014500868134) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424599) (lf 801732000385220646) (lf 3424599) (lf 3424599))) (node (node (lf 10805780625) (lf 837753097467265048) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 963875879816708160) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 1044946171204460618) (lf 16980582645) (lf 16980582645)) (lf 900827137522073616))) (node (node (node (lf 10134560903) (lf 1135002774548742190) (lf 10134560903) (lf 10134560903)) (node (lf 3557187621) (lf 1116978477548240924) (lf 3557187621) (lf 3557187621)) (node (lf 51133398278171) (lf 666607518017028104) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105473) (lf 882780301003620360) (lf 2105473) (lf 2105473))) (node (node (lf 10805715081) (lf 119857706958938) (lf 10805715081) (lf 10805715081)) (node (lf 2072763) (lf 112163071459368) (lf 2072763) (lf 2072763)) (node (lf 7852597349) (lf 882786897200971796) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 8560090972305744085012) (lf 3244331) (lf 3244331))) (node (node (lf 10537361547) (lf 7379562399781945344016) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 927840485727911988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 107758515421226) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3539297) (lf 134148204101674) (lf 3539297) (lf 3539297))) (node (node (lf 25841275035655) (lf 7379508360984463310872) (lf 25841275035655) (lf 25841275035655)) (node (lf 6510206993) (lf 1117004871196672072) (lf 6510206993) (lf 6510206993)) (node (lf 16712130743) (lf 1044956072647655516) (lf 16712130743) (lf 16712130743)) (lf 864774695634100248))) (node (node (node (lf 84122371432583) (lf 837769597188259894) (lf 84122371432583) (lf 84122371432583)) (node (lf 3691405351) (lf 9150449837458353291292) (lf 3691405351) (lf 3691405351)) (node (lf 1810525) (lf 990866690986729480) (lf 1810525) (lf 1810525)) (node (lf 1157563659344281792) (lf 1098953083654602760) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1220629) (lf 7379382255796850196496) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 119860458373160) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 1098983322371915796) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 801731996492808228) (lf 3350935) (lf 3350935))) (node (node (lf 14832378013) (lf 927853683088670736) (lf 14832378013) (lf 14832378013)) (node (lf 13490512009) (lf 9298023804341949300790) (lf 13490512009) (lf 13490512009)) (node (lf 16040714415) (lf 122607492759602) (lf 16040714415) (lf 16040714415)) (node (lf 3342701) (lf 9003056051943247773766) (lf 3342701) (lf 3342701))) (node (node (lf 2751782921) (lf 7379535382582227583000) (lf 2751782921) (lf 2751782921)) (node (lf 12470512451469747699730) (lf 1135017065582428232) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114409) (lf 666607512983797768) (lf 16712114409) (lf 16712114409)) (lf 878300893853155356))))) (node (node (node (node (node (lf 155655) (lf 963877533110681628) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 7600923333064909127704) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 1080977173957705806) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 990866690986311688) (lf 8389615675) (lf 8389615675))) (node (node (lf 684626317392527492) (lf 100066497658934) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 135801968418983) (lf 900805693824106524) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846489067610) (lf 122604674187272) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3252619) (lf 81371108376588) (lf 3252619) (lf 3252619))) (node (node (lf 10182836929063844724740) (lf 8855121781696298680336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1581217) (lf 113256140750888) (lf 1581217) (lf 1581217)) (node (lf 15638257863) (lf 122606686879780) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 91266713174052) (lf 3547567) (lf 3547567))) (node (node (lf 1319055) (lf 1135019265948090384) (lf 1319055) (lf 1319055)) (node (lf 15638012041) (lf 112162400632886) (lf 15638012041) (lf 15638012041)) (node (lf 16175194345) (lf 1004413780731969604) (lf 16175194345) (lf 16175194345)) (node (lf 3195253) (lf 9003056058540317540434) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1335443) (lf 109964249595944) (lf 1335443) (lf 1335443)) (node (lf 1581231) (lf 1080976070956417048) (lf 1581231) (lf 1581231)) (node (lf 16443482309) (lf 981897974907617358) (lf 16443482309) (lf 16443482309)) (node (lf 70926889558125) (lf 74769609555976) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9887580933094851559428) (lf 105564055797824) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362510361) (lf 1080949679992864796) (lf 4362510361) (lf 4362510361)) (node (lf 1827035) (lf 107758515421196) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 1044950569250865164) (lf 3293453) (lf 3293453))) (node (node (lf 5838659603) (lf 79171279978512) (lf 5838659603) (lf 5838659603)) (node (lf 13758963909) (lf 7379517380278345973806) (lf 13758963909) (lf 13758963909)) (node (lf 136905372803303) (lf 120959097602084) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178833) (lf 1044950569250865188) (lf 3178833) (lf 3178833))) (node (node (lf 4362346525) (lf 6715317487938654404632) (lf 4362346525) (lf 4362346525)) (node (lf 8043708269824413548682) (lf 9150485886046581620800) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007157) (lf 1004418178912763974) (lf 2007157) (lf 2007157)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 138549404860456) (lf 13221666949) (lf 13221666949)) (node (lf 92487031319405306755432466) (lf 1116976278525444120) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2040023) (lf 9298276037806919712880) (lf 2040023) (lf 2040023)) (node (lf 2105535) (lf 882780298319052808) (lf 2105535) (lf 2105535))) (node (node (lf 13892706443) (lf 131955086876784) (lf 13892706443) (lf 13892706443)) (node (lf 12550824091) (lf 100062001020968) (lf 12550824091) (lf 12550824091)) (node (lf 1876163) (lf 105013292859412) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 1044916484390027284) (lf 3178789) (lf 3178789))) (node (node (lf 88520954912905) (lf 8043591143241168617488) (lf 88520954912905) (lf 88520954912905)) (node (lf 98531217821732469624815622) (lf 9150449850652492824628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960523) (lf 1004411579695415334) (lf 7449960523) (lf 7449960523)) (node (lf 3490139) (lf 990883184735125542) (lf 3490139) (lf 3490139))) (node (node (lf 319523) (lf 963853888912687128) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 9298140903429819285568) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549813) (lf 990907373118521426) (lf 16980549813) (lf 16980549813)) (lf 1080953530431176720))) (node (node (node (lf 11208417415) (lf 878304193998700596) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 8855247889082935050268) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357895706) (lf 122604673597448) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 9002902895471056437256) (lf 8658034801) (lf 8658034801))) (node (node (lf 3422740499) (lf 131954482479200) (lf 3422740499) (lf 3422740499)) (node (lf 2072769) (lf 1080969471201902632) (lf 2072769) (lf 2072769)) (node (lf 7315693605) (lf 945860935041040404) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 8560181044298291658772) (lf 3457327) (lf 3457327))) (node (node (lf 14698111115) (lf 8855301925681393827856) (lf 14698111115) (lf 14698111115)) (node (lf 7047028807) (lf 8855419039062914973748) (lf 7047028807) (lf 7047028807)) (node (lf 7584210991) (lf 127558314950698) (lf 7584210991) (lf 7584210991)) (node (lf 3342691) (lf 1098976173398786098) (lf 3342691) (lf 3342691))) (node (node (lf 88859811120682653817520134) (lf 9150395792063801491480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7584096273) (lf 8855365006862502707272) (lf 7584096273) (lf 7584096273)) (node (lf 16577650871) (lf 122610311331932) (lf 16577650871) (lf 16577650871)) (lf 112163273506840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999920441557020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 8855301930079440338968) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728661) (lf 119860458422362) (lf 1728661) (lf 1728661)) (node (lf 8255135803) (lf 666607514057605128) (lf 8255135803) (lf 8255135803))) (node (node (lf 900803498022609030) (lf 1116992774085738550) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1107989974220062870) (lf 927853683893977116) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353243) (lf 105013292728332) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 107756703219724) (lf 3326211) (lf 3326211))) (node (node (lf 10537312403) (lf 6641530507245635469328) (lf 10537312403) (lf 10537312403)) (node (lf 614467) (lf 1117010363385823272) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 105015306240036) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 127550328487972) (lf 3260741) (lf 3260741))) (node (node (lf 1269903) (lf 8855364976076177129488) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063694914) (lf 981884780768084022) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679251) (lf 990899676537126980) (lf 7852679251) (lf 7852679251)) (node (lf 3252619) (lf 1099005860212736104) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 13691805736) (lf 872488965) (lf 872488965)) (node (lf 1581201) (lf 927825092565123096) (lf 1581201) (lf 1581201)) (node (lf 1098999269451923604) (lf 9150666037728258162766) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 14020102025499227553884) (lf 909801896485879816) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1206980094170578948) (lf 112163609141320) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8120606745) (lf 95663954444328) (lf 8120606745) (lf 8120606745)) (node (lf 12987084341976450695200) (lf 122609640030220) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227925) (lf 120953527566348) (lf 3227925) (lf 3227925))) (node (node (lf 12282159251) (lf 6641611572038928285712) (lf 12282159251) (lf 12282159251)) (node (lf 15369609413) (lf 9150666020136072118318) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388489) (lf 127558314950692) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293521) (lf 120953527566372) (lf 3293521) (lf 3293521))) (node (node (lf 6509830169) (lf 8043483061248158040088) (lf 6509830169) (lf 6509830169)) (node (lf 121509793849541) (lf 112163071721536) (lf 121509793849541) (lf 121509793849541)) (node (lf 13724936101522781798452) (lf 1044957722384859206) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3539327))) (node (node (node (lf 4764803079) (lf 837765199141748782) (lf 4764803079) (lf 4764803079)) (node (lf 102816619585683) (lf 819740897712603164) (lf 102816619585683) (lf 102816619585683)) (node (lf 2040009) (lf 122609103093823) (lf 2040009) (lf 2040009)) (node (lf 2056383) (lf 74774038790152) (lf 2056383) (lf 2056383))) (node (node (lf 1187857) (lf 113262784675918) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078618) (lf 864793387331960872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 1004393986301149204) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 8560036929110215540756) (lf 3309861) (lf 3309861))) (node (node (lf 720660063086346376) (lf 9297969740255699828752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127008023109831) (lf 8855337974269622157364) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 990896932522786854) (lf 16040943819) (lf 16040943819)) (node (lf 3293533) (lf 1098976173398310954) (lf 3293533) (lf 3293533))) (node (node (lf 1466531) (lf 1116976278524985368) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 9150666030031676768320) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147495) (lf 1044957723190165586) (lf 8121147495) (lf 8121147495)) (lf 878287699444989976))) (node (node (node (lf 22541129293831) (lf 963877534721294388) (lf 22541129293831) (lf 22541129293831)) (node (lf 64324987297813) (lf 9150404801462079504412) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 1004400582565707784) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969217) (lf 945830695786921992) (lf 8657969217) (lf 8657969217))) (node (node (lf 82814444134824463330082835) (lf 1117024662070427760) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2072733) (lf 927851479636181032) (lf 2072733) (lf 2072733)) (node (lf 16443580645) (lf 990873288258060308) (lf 16443580645) (lf 16443580645)) (node (lf 3227955) (lf 8560235087493820203028) (lf 3227955) (lf 3227955))) (node (node (lf 15944730714125) (lf 7600959357463881646096) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899512329) (lf 9150666023434607001652) (lf 4899512329) (lf 4899512329)) (node (lf 7449731119) (lf 882810542271004722) (lf 7449731119) (lf 7449731119)) (node (lf 3342697) (lf 9002902928456405270596) (lf 3342697) (lf 3342697))) (node (node (lf 819750800901554310) (lf 918834389742698520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513271053890682896) (lf 8855401035659521736776) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 70926621122665) (lf 127550597431391) (lf 70926621122665) (lf 70926621122665)) (lf 1116982327987077144)))) (node (node (node (node (lf 1335429) (lf 98960543219752) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 7600959361861928157208) (lf 25841409253391) (lf 25841409253391)) (node (lf 14161584277) (lf 131955086458976) (lf 14161584277) (lf 14161584277)) (node (lf 16846315739) (lf 7231790284410349322248) (lf 16846315739) (lf 16846315739))) (node (node (lf 5033271307) (lf 981891933633462330) (lf 5033271307) (lf 5033271307)) (node (lf 8120623157) (lf 1117004868243882012) (lf 8120623157) (lf 8120623157)) (node (lf 14832738461) (lf 6375637004) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 134148203511820) (lf 3211529) (lf 3211529))) (node (node (lf 10537312389) (lf 783705503087001616) (lf 10537312389) (lf 10537312389)) (node (lf 1663171) (lf 131948912312360) (lf 1663171) (lf 1663171)) (node (lf 57731273269289) (lf 107758515421220) (lf 57731273269289) (lf 57731273269289)) (node (lf 3227975) (lf 1098976173398310948) (lf 3227975) (lf 3227975))) (node (node (lf 1564823) (lf 8855401004873196158992) (lf 1564823) (lf 1564823)) (node (lf 120410416455883) (lf 8855301948771138011194) (lf 120410416455883) (lf 120410416455883)) (node (lf 7718199347) (lf 107764958199876) (lf 7718199347) (lf 7718199347)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 10939531304) (lf 1409392645) (lf 1409392645)) (node (lf 131954281660560) (lf 963853889584152600) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104422856248672326) (lf 1117010363385905238) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249050845) (lf 74774038741000) (lf 17249050845) (lf 17249050845))) (node (node (lf 5301723147) (lf 1080973869248479267) (lf 5301723147) (lf 5301723147)) (node (lf 8120508441) (lf 900818886352863272) (lf 8120508441) (lf 8120508441)) (node (lf 942183) (lf 127556167467020) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 134148204101644) (lf 3424537) (lf 3424537))) (node (node (lf 14429905047) (lf 9150368766067990708240) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 819754094670823476) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 134153237332004) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277139) (lf 882796790993469478) (lf 3277139) (lf 3277139))) (node (node (lf 10805813401) (lf 783709901133512728) (lf 10805813401) (lf 10805813401)) (node (lf 14765629642) (lf 927847082797678656) (lf 14765629642) (lf 14765629642)) (node (lf 16980549875) (lf 1099000917913403462) (lf 16980549875) (lf 16980549875)) (lf 819744752043212816))) (node (node (node (lf 4765048839) (lf 107214061436974) (lf 4765048839) (lf 4765048839)) (node (lf 8929061900174174208146) (lf 981870486713860124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136353804779672) (lf 74773166129160) (lf 136353804779672) (lf 136353804779672)) (node (lf 1958111) (lf 7748515291257270468616) (lf 1958111) (lf 1958111))) (node (node (lf 1140957193) (lf 117658683703382) (lf 1140957193) (lf 1140957193)) (node (lf 1532085) (lf 1080966172666970152) (lf 1532085) (lf 1532085)) (node (lf 8929278100447367282850) (lf 801722103908155412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 81371108556820) (lf 3326247) (lf 3326247))) (node (node (lf 3959644179) (lf 7600878292670588829712) (lf 3959644179) (lf 3959644179)) (node (lf 7896134315035445444742) (lf 1080976072835465268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 1098983323579875366) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440993) (lf 990907372917112874) (lf 3440993) (lf 3440993))) (node (node (lf 10773348927598900822020) (lf 8855220865286147522584) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583948873) (lf 981896882375311432) (lf 7583948873) (lf 7583948873)) (node (lf 7986798647) (lf 1098993770618060882) (lf 7986798647) (lf 7986798647)) (lf 810737553325326360))) (node (node (node (lf 79790579942186610048679940) (lf 1116991674574110772) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16443154581) (lf 8043645193033766928412) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029675162) (lf 1004413776705437704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 9003001974662858768392) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013756563) (lf 6641512492847125954576) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 1117002666804314152) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 105013293449236) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 9003056024455457079316) (lf 3473723) (lf 3473723))) (node (node (lf 10478164982626875818004) (lf 8855337954478412857360) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128106595147973) (lf 864791190456238134) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194287) (lf 1004423675128807474) (lf 16175194287) (lf 16175194287)) (node (lf 3244397) (lf 1098986069003436100) (lf 3244397) (lf 3244397))) (node (node (lf 2751782949) (lf 9150404799263056248856) (lf 2751782949) (lf 2751782949)) (node (lf 63227757748243) (lf 9298140907827865796680) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130793) (lf 1099005867393450088) (lf 16712130793) (lf 16712130793)) (lf 107212853018652)))) (node (node (node (node (lf 1335431) (lf 105557411561507) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 9298059816646293913624) (lf 11745419407) (lf 11745419407)) (node (lf 1810581) (lf 1135039061183922288) (lf 1810581) (lf 1810581)) (node (lf 16846119099) (lf 8559955857719852957704) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624369291) (lf 900825483422752832) (lf 13624369291) (lf 13624369291)) (node (lf 3691323417) (lf 8855364982673246896156) (lf 3691323417) (lf 3691323417)) (node (lf 794719) (lf 12818137100) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 91266713174028) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 900799095143464976) (lf 1237015) (lf 1237015)) (node (lf 1459205866317692932) (lf 1135039055815114792) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66527500509225) (lf 122609103093796) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260747) (lf 1098986069003108388) (lf 3260747) (lf 3260747))) (node (node (lf 8191210140627507527822) (lf 1134986279256850448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410282221707) (lf 7600959383852160712768) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662515) (lf 1098986069003329604) (lf 16443662515) (lf 16443662515)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 131948912074792) (lf 4630683653) (lf 4630683653)) (node (lf 63225878454323) (lf 981868288093667352) (lf 63225878454323) (lf 63225878454323)) (node (lf 16577650887) (lf 9298276025712291807322) (lf 16577650887) (lf 16577650887)) (node (lf 2105595) (lf 8117315064743311228936) (lf 2105595) (lf 2105595))) (node (node (lf 9731956875) (lf 1135017070347386952) (lf 9731956875) (lf 9731956875)) (node (lf 32439015923739) (lf 1116991671687872552) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 14966161420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 882786895388770324) (lf 3440927) (lf 3440927))) (node (node (lf 10330320810210796666888) (lf 7379508356586416799760) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 56630687883271) (lf 918839889179967540) (lf 56630687883271) (lf 56630687883271)) (node (lf 1117024664621449416) (lf 860285396503117862) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490135) (lf 9002812839971183280166) (lf 3490135) (lf 3490135))) (node (node (lf 12953329817) (lf 864774695634141208) (lf 12953329817) (lf 12953329817)) (node (lf 5302214727) (lf 9150548936441364922432) (lf 5302214727) (lf 5302214727)) (node (lf 16712114405) (lf 1044957722653294666) (lf 16712114405) (lf 16712114405)) (lf 112163273441296))) (node (node (node (lf 11208302727) (lf 1135014320159031342) (lf 11208302727) (lf 11208302727)) (node (lf 3557187605) (lf 1134992876326158364) (lf 3557187605) (lf 3557187605)) (node (lf 67626206978123) (lf 1004384089891045384) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067577) (lf 9002893888271801679880) (lf 8658067577) (lf 8658067577))) (node (node (lf 87970662170760) (lf 119859854442586) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581237) (lf 927847081589604392) (lf 1581237) (lf 1581237)) (node (lf 7047258181) (lf 1004410478975811604) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 9002812830075578630164) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 918839886764048400) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 8855364995867386429492) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868458) (lf 122608700391466) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162467) (lf 9002893911361545863218) (lf 3162467) (lf 3162467))) (node (node (lf 56628003282983) (lf 918833290231054360) (lf 56628003282983) (lf 56628003282983)) (node (lf 7583948817) (lf 1135019269706186824) (lf 7583948817) (lf 7583948817)) (node (lf 16577880279) (lf 1044956066809110620) (lf 16577880279) (lf 16577880279)) (lf 864780748853870616))) (node (node (node (lf 110510650499207) (lf 864791194952532022) (lf 110510650499207) (lf 110510650499207)) (node (lf 65424633258023) (lf 9298023790048298139676) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 990866691188293640) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 81366276538380) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 918817896531165200) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564855) (lf 13690994728) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 1098959680724262932) (lf 7986798631) (lf 7986798631)) (node (lf 3375425) (lf 882796790993436708) (lf 3375425) (lf 3375425))) (node (node (lf 990879889489084564) (lf 981896878617214992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128106595147913) (lf 918844287360761910) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855513644349823500462) (lf 1099000916571226162) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3285391) (lf 1098987168515063878) (lf 3285391) (lf 3285391))) (node (node (lf 7046766631) (lf 837753100017549336) (lf 7046766631) (lf 7046766631)) (node (lf 12470512453668770955282) (lf 9150666034429723279432) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249018089) (lf 74769206706184) (lf 17249018089) (lf 17249018089)) (lf 819744752848519196))))) (node (node (node (node (node (lf 155659) (lf 981891931620196380) (lf 155659) (lf 155659)) (node (lf 7046766601) (lf 7896071238244798824472) (lf 7046766601) (lf 7046766601)) (node (lf 1810643) (lf 1117005970976735310) (lf 1810643) (lf 1810643)) (node (lf 8255332411) (lf 1044909887320064008) (lf 8255332411) (lf 8255332411))) (node (node (lf 7379382255801213173892) (lf 107214598307894) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 855784546461073558) (lf 8855337961075482624028) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1567305453124927516) (lf 1098953083654234120) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3285391) (lf 1098959680723648524) (lf 3285391) (lf 3285391))) (node (node (lf 10182836931262867980292) (lf 9150269686876188377104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2105537) (lf 1080977167783411752) (lf 2105537) (lf 2105537)) (node (lf 15638257831) (lf 12818137124) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 1098969576328445988) (lf 3178821) (lf 3178821))) (node (node (lf 1564833) (lf 7896134284241535614992) (lf 1564833) (lf 1564833)) (node (lf 1044945627757707400) (lf 1080976072969682998) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17248952553) (lf 945863686705791044) (lf 17248952553) (lf 17248952553)) (node (lf 3277173) (lf 1098993765584830546) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1597587) (lf 13690535971) (lf 1597587) (lf 1597587)) (node (lf 1433745) (lf 1117004867975446552) (lf 1433745) (lf 1433745)) (node (lf 14832672917) (lf 1080977167783559246) (lf 14832672917) (lf 14832672917)) (node (lf 68727329366109) (lf 801715503818375176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9887580933094851559428) (lf 1080969474624847936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8120705077) (lf 1116978477548699676) (lf 8120705077) (lf 8120705077)) (node (lf 1827031) (lf 122608700391436) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 115455969345548) (lf 3326221) (lf 3326221))) (node (node (lf 5838659591) (lf 1080943082922639376) (lf 5838659591) (lf 5838659591)) (node (lf 125907840344261) (lf 9150449847353957941294) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 120952655151140) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211601) (lf 115455969345572) (lf 3211601) (lf 3211601))) (node (node (lf 6509830173) (lf 7084252369413516525592) (lf 6509830173) (lf 6509830173)) (node (lf 8634004080183119200394) (lf 9298059838636526469184) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867061) (lf 990900776048754758) (lf 68727597867061) (lf 68727597867061)) (lf 3408255))) (node (node (node (lf 107762072748165) (lf 810743601377476654) (lf 107762072748165) (lf 107762072748165)) (node (lf 102816619602099) (lf 1134990677303361560) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761433) (lf 122605479125012) (lf 1761433) (lf 1761433)) (node (lf 2056439) (lf 891787497708011528) (lf 2056439) (lf 2056439))) (node (node (lf 13892706439) (lf 136353133650040) (lf 13892706439) (lf 13892706439)) (node (lf 16845856947) (lf 1080963973643681832) (lf 16845856947) (lf 16845856947)) (node (lf 1876131) (lf 81370236092436) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 81371108507668) (lf 3195173) (lf 3195173))) (node (node (lf 10805780629) (lf 810727104206766096) (lf 10805780629) (lf 10805780629)) (node (lf 118211393167559) (lf 918844287226544180) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 1004413778718703654) (lf 8255266891) (lf 8255266891)) (node (lf 3539291) (lf 1044926380263669798) (lf 3539291) (lf 3539291))) (node (node (lf 352291) (lf 981868287690604568) (lf 352291) (lf 352291)) (node (lf 131405532717199) (lf 1080969471202164800) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443547829) (lf 1004423677276291154) (lf 16443547829) (lf 16443547829)) (lf 1116982327450206224))) (node (node (node (lf 13355901063) (lf 900827139937992756) (lf 13355901063) (lf 13355901063)) (node (lf 3557072917) (lf 9150395794262824747036) (lf 3557072917) (lf 3557072917)) (node (lf 121510733439179) (lf 1004393985495842824) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034785) (lf 8117477194329896861704) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570224147) (lf 136352529055840) (lf 5570224147) (lf 5570224147)) (node (lf 1482909) (lf 1116998268757737512) (lf 1482909) (lf 1482909)) (node (lf 7852564549) (lf 945837291984273428) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 891794097328144404) (lf 3506479) (lf 3506479))) (node (node (lf 14698373275) (lf 9150449830861283524624) (lf 14698373275) (lf 14698373275)) (node (lf 4899528713) (lf 9150566944242804670516) (lf 4899528713) (lf 4899528713)) (node (lf 7449960527) (lf 12818677802) (lf 7449960527) (lf 7449960527)) (node (lf 3211625) (lf 8117459212916736180292) (lf 3211625) (lf 3211625))) (node (node (lf 100617059360903) (lf 9297969744653746339864) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271053890732104) (lf 9150512912042392404040) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 9150697582724241866934) (lf 1098999268176199772) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 927848735823216664)))) (node (node (node (node (lf 1106053) (lf 1135014318951071772) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 9150449835259330035736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443482323) (lf 1080983771027472474) (lf 16443482323) (lf 16443482323)) (node (lf 16980599027) (lf 6124985639985762959368) (lf 16980599027) (lf 16980599027))) (node (node (lf 900803498022609028) (lf 1116999922186387510) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4362526773) (lf 981896879422521372) (lf 4362526773) (lf 4362526773)) (node (lf 14832853149) (lf 81370235961356) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 115454224138252) (lf 3350935) (lf 3350935))) (node (node (lf 10537345173) (lf 7084252365015470014480) (lf 10537345173) (lf 10537345173)) (node (lf 680003) (lf 119853210615848) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 97862910623780) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 7248101412) (lf 3293509) (lf 3293509))) (node (node (lf 1564827) (lf 9150512881256066826256) (lf 1564827) (lf 1564827)) (node (lf 12175256455500754599946) (lf 1116992771199860790) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679219) (lf 1004423676336767044) (lf 7852679219) (lf 7852679219)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 113260637044776) (lf 1409359877) (lf 1409359877)) (node (lf 1974465) (lf 8855364980474223640600) (lf 1974465) (lf 1974465)) (node (lf 1761367) (lf 9298239990318203011150) (lf 1761367) (lf 1761367)) (node (lf 16980599029) (lf 945830694041714696) (lf 16980599029) (lf 16980599029))) (node (node (lf 1206980094371930116) (lf 112163609403464) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4362412057) (lf 1116988373152940072) (lf 4362412057) (lf 4362412057)) (node (lf 843877) (lf 120959097602060) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 1098999263142838284) (lf 3277077) (lf 3277077))) (node (node (lf 14429642899) (lf 7379481334988652527632) (lf 14429642899) (lf 14429642899)) (node (lf 13758931077) (lf 6863008549512073887796) (lf 13758931077) (lf 13758931077)) (node (lf 136904835899593) (lf 12818677796) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342673) (lf 127550597431332) (lf 3342673) (lf 3342673))) (node (node (lf 4362346513) (lf 702645111196188696) (lf 4362346513) (lf 4362346513)) (node (lf 120960038027460) (lf 1080976073640771648) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104933028083) (lf 108858899685446) (lf 139104933028083) (lf 139104933028083)) (lf 89619861667856))) (node (node (node (lf 4764852231) (lf 864786796906020910) (lf 4764852231) (lf 4764852231)) (node (lf 6863008549520194945170) (lf 864776894657396764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1646745) (lf 122609640030271) (lf 1646745) (lf 1646745)) (node (lf 2023663) (lf 1098953083654062088) (lf 2023663) (lf 2023663))) (node (node (lf 9346855575561) (lf 1080977171206242382) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953542837) (lf 900822184887795752) (lf 12953542837) (lf 12953542837)) (node (lf 1892515) (lf 105013292908564) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 747678909252026388) (lf 3326245) (lf 3326245))) (node (node (lf 1269787) (lf 7084369458605781860368) (lf 1269787) (lf 1269787)) (node (lf 118211393151111) (lf 9150485879449511854132) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 1004423674323501094) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 891820483057057834) (lf 3318163) (lf 3318163))) (node (node (lf 10773132748219717271556) (lf 1134990677302902808) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1071978770998018190) (lf 9298239982621621616704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 115461539594322) (lf 8121147479) (lf 8121147479)) (lf 89620398538776))) (node (node (node (lf 22541666230281) (lf 981891933230809140) (lf 22541666230281) (lf 22541666230281)) (node (lf 12148170901) (lf 7379562406379015110684) (lf 12148170901) (lf 12148170901)) (node (lf 138003407790235) (lf 882780300131205128) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657838145) (lf 9002956938666584981512) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013707411) (lf 1135043458626453624) (lf 12013707411) (lf 12013707411)) (node (lf 1135012671697354908) (lf 981894675969933352) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15638241477) (lf 1004423673115541524) (lf 15638241477) (lf 15638241477)) (node (lf 3277113) (lf 945837292856688660) (lf 3277113) (lf 3277113))) (node (node (lf 18143888187405) (lf 7896107262643771342864) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 9298276004821570879540) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 1004410480989077554) (lf 16175194347) (lf 16175194347)) (node (lf 3391851) (lf 8560280149878373056580) (lf 3391851) (lf 3391851))) (node (node (lf 1035927981531652258) (lf 8043600154838469885976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 981894676372734024) (lf 1728595) (lf 1728595)) (node (lf 8121131113) (lf 127558314983528) (lf 8121131113) (lf 8121131113)) (lf 1116999920173121560)))) (node (node (node (node (lf 1597573) (lf 107214463729704) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 900803494800850968) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400341) (lf 136353133035616) (lf 16443400341) (lf 16443400341)) (node (lf 16846315707) (lf 7453151213295266594824) (lf 16846315707) (lf 16846315707))) (node (node (lf 2885902347) (lf 1135014320964337722) (lf 2885902347) (lf 2885902347)) (node (lf 4362526761) (lf 1135019266753396764) (lf 4362526761) (lf 4362526761)) (node (lf 16980353181) (lf 14965571596) (lf 16980353181) (lf 16980353181)) (node (lf 3227913) (lf 801731996492808204) (lf 3227913) (lf 3227913))) (node (node (lf 12147990677) (lf 810727101253877776) (lf 12147990677) (lf 12147990677)) (node (lf 1728707) (lf 136347495694376) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 122608700391460) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260743) (lf 891820483057057828) (lf 3260743) (lf 3260743))) (node (node (lf 1826967) (lf 981863890047156240) (lf 1826967) (lf 1826967)) (node (lf 129206509478091) (lf 9150449853951027707962) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577896691) (lf 107759388057668) (lf 16577896691) (lf 16577896691)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 13087014952) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 8855401009271242670104) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1080983764853325914) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549853) (lf 1098953083654012936) (lf 16980549853) (lf 16980549853))) (node (node (lf 3154239495) (lf 1080973869248479299) (lf 3154239495) (lf 3154239495)) (node (lf 11511056562061215858712) (lf 112162266054696) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 942187) (lf 127558314950668) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 747678904554389524) (lf 3391773) (lf 3391773))) (node (node (lf 1253401) (lf 6715425569931664982032) (lf 1253401) (lf 1253401)) (node (lf 47834058006599) (lf 9150404814656219037748) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 134148203995172) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293523) (lf 1044926379994726438) (lf 3293523) (lf 3293523))) (node (node (lf 10805813393) (lf 810731499300388888) (lf 10805813393) (lf 10805813393)) (node (lf 120960038027460) (lf 8855365002464456196160) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662517) (lf 1004418179181199434) (lf 16443662517) (lf 16443662517)) (lf 864780748316999696))) (node (node (node (lf 79187223900077411688054791) (lf 1080959579020197934) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8929061901273685835922) (lf 85768349745180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 666607515869544456) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 8117450172732132589576) (lf 1958079) (lf 1958079))) (node (node (lf 2214731789) (lf 117660831187030) (lf 2214731789) (lf 2214731789)) (node (lf 12550840477) (lf 1116994970222805032) (lf 12550840477) (lf 12550840477)) (node (lf 1876069) (lf 1004400583371014164) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 1098959680723828756) (lf 3424553) (lf 3424553))) (node (node (lf 6107389979) (lf 819734303461523472) (lf 6107389979) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 1117004869854494772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 1099000915765919782) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490145) (lf 1098993765584617514) (lf 3490145) (lf 3490145))) (node (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 5302198289) (lf 112163608592456) (lf 5302198289) (lf 5302198289)) (node (lf 16712130803) (lf 1098993765584724050) (lf 16712130803) (lf 16712130803)) (lf 878300893584719896))) (node (node (node (lf 79791760605864921497911300) (lf 1116999922052169780) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134152566751380) (lf 864776896805077020) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029609626) (lf 945830694914506760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018049) (lf 1044909887589253128) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161436819) (lf 6862873421732043227152) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 1135017065582231592) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 81371108990996) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 1098959680724369428) (lf 3506491) (lf 3506491))) (node (node (lf 10478164982626875817996) (lf 9150485859658302554128) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 110514274869385) (lf 8855301946572114755638) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 1044957721042681906) (lf 16040943823) (lf 16040943823)) (node (lf 3260781) (lf 8560280150977884684358) (lf 3260781) (lf 3260781))) (node (node (lf 22542605918217) (lf 9297978751853001097240) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470512453668972421186) (lf 1080973869248675912) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956283625) (lf 134148204101727) (lf 141303956283625) (lf 141303956283625)) (lf 783715955829489692)))) (node (node (node (node (lf 1597575) (lf 105564055535656) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 927853683625541656) (lf 16040452263) (lf 16040452263)) (node (lf 2007237) (lf 1135043459230433400) (lf 2007237) (lf 2007237)) (node (lf 9298289549712696230074) (lf 666607518889443336) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 111061010333835) (lf 112163273834560) (lf 111061010333835) (lf 111061010333835)) (node (lf 8120623145) (lf 9298086840443081441308) (lf 8120623145) (lf 8120623145)) (node (lf 778331) (lf 105015306240012) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 1098976173398310924) (lf 3178765) (lf 3178765))) (node (node (lf 1677910023) (lf 112159850037264) (lf 1677910023) (lf 1677910023)) (node (lf 11953940559313576148996) (lf 1135043453861691432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820872) (lf 115461539381284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293515) (lf 1044943972181000228) (lf 3293515) (lf 3293515))) (node (node (lf 1318945) (lf 9150666003643397701648) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 8043681241621995257920) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 1099000917779185732) (lf 16577880243) (lf 16577880243)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 131954482479144) (lf 4630814725) (lf 4630814725)) (node (lf 32439284424723) (lf 9150566928849641881624) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430036119) (lf 1117024657037197408) (lf 14430036119) (lf 14430036119)) (node (lf 2105591) (lf 8560036922513145774088) (lf 2105591) (lf 2105591))) (node (node (lf 9731956871) (lf 113263389466702) (lf 9731956871) (lf 9731956871)) (node (lf 67623924949035) (lf 864791188308672552) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 134153237331980) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 891794094777729044) (lf 3473695) (lf 3473695))) (node (node (lf 84122774184073) (lf 918833289694183440) (lf 84122774184073) (lf 84122774184073)) (node (lf 98531217821735768226848834) (lf 7600923348458071916596) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 1004400584578973734) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 8560172046994641551398) (lf 3359067) (lf 3359067))) (node (node (lf 12953329809) (lf 900803493189976088) (lf 12953329809) (lf 12953329809)) (node (lf 61028197556295) (lf 981890278326222912) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641205941) (lf 111057922941002) (lf 136905641205941) (lf 136905641205941)) (lf 927831143100301328))) (node (node (node (lf 13355786375) (lf 819754099167117364) (lf 13355786375) (lf 13355786375)) (node (lf 7852171315) (lf 918833290499489820) (lf 7852171315) (lf 7852171315)) (node (lf 51133398212635) (lf 74771018842120) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067569) (lf 8117459179931387346952) (lf 8658067569) (lf 8658067569))) (node (node (lf 1204243) (lf 1117012567442522202) (lf 1204243) (lf 1204243)) (node (lf 12953493661) (lf 963875879145439272) (lf 12953493661) (lf 12953493661)) (node (lf 7047258149) (lf 891794096455729172) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 7305793440084505690132) (lf 3359023) (lf 3359023))) (node (node (lf 12550627475) (lf 7600923328666862616592) (lf 12550627475) (lf 12550627475)) (node (lf 4899528773) (lf 9150512901047276126260) (lf 4899528773) (lf 4899528773)) (node (lf 1639378441399517284) (lf 122608834625578) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195235) (lf 9002902918560800620594) (lf 3195235) (lf 3195235))) (node (node (lf 30239724199943) (lf 8043591147639215128600) (lf 30239724199943) (lf 30239724199943)) (node (lf 7584096329) (lf 7896134315027861192776) (lf 7584096329) (lf 7584096329)) (node (lf 16577880247) (lf 1044957723861254236) (lf 16577880247) (lf 16577880247)) (lf 864774695835664408))) (node (node (node (lf 84122371432581) (lf 900819991971561526) (lf 84122371432581) (lf 84122371432581)) (node (lf 65424633258007) (lf 918844285615931420) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555816989) (lf 1004423672310235144) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 882786895388639244) (lf 3187075) (lf 3187075))) (node (node (lf 83417800140907063963435012) (lf 7600743184681767469072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564847) (lf 131955086458920) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1099000914557960212) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 891803990382395428) (lf 3408193) (lf 3408193))) (node (node (lf 86441664369572614215221262) (lf 112159850496016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012101) (lf 7600959378354602573878) (lf 15638012101) (lf 15638012101)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385)) (node (lf 3375473) (lf 8560280157574954451026) (lf 3375473) (lf 3375473))) (node (node (lf 57727112241161) (lf 9150422813661565763608) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698602707) (lf 9298239987019668127816) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284712) (lf 747672307484426248) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 900827138327379996))))))
set_option maxRecDepth 524288 in
private def p24987 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d263c687488e531e34394471b8f1a1c6a350c78d0d411c9e3ca87268d7f1e4c35f467d8f2619f2398c7930e6118ee3d4863a8ec31eb431d475f8f4e18ea3aec7ab0c751b0e3d1863a8a971dbc2a544bd8ec212f2360c75f09791afe3ae84bc8d7b1d8c25e417f8d8205fa35dc6bf02fd1aa6361817e8d271af40bf46918d7605fa076c6a901d9015e34880568d1b1a4c02b400d8d1a0032344c68900191a0e341800c8cfb19f400642c185ea0b02161c2f50585118e24f8462886b128421a4437894210da21cc4a108710f0625183c0871f0c341c74393861a0e4a1c6c30d07190ff618783fc895b1274256505183664142047c4a5011d40ce0e590329fef0c547fb4ffb8b463fea7dac3091f6941962728fc29fcf0bd47f34feb894a3faa111c2ff04450f4625483d086670c441994471894a11c21d5c31507550e9618a83a487470c541d143cb89520f2a1e4c4a907910f3e25483ce85130bf4144428d85fa0a32166c2fb059907ce0e581f283df072c0f7424f839a093a129c1cd04a5101618b840483db072c0f6435986260d62220c4a708810a1e17e828685170bf41454257839a095a128c1cd04a109560e6825486b70c4c1ad435786260d5a1a9c31306a50d561898354874f0c541d343a9862a0ea223cc4a508f111d6252847488e712942394477894a11da7cac3151f29415e18990569fc307347f0471985fa1c6235ac78f0d69418e0719036a0c3132c2e446d78f1e1b5a39ec7590e79417e2d5832120bb1c3c3c4505b81c240da82cc6b10f11088632c82210339415e034851106b50c861848320a0ab133400f81f0a0a70bf42ed81290515414624e866f095927ae82889eb137e0a6456049eb855e27aa828ca0116e20a7456c504f834a05440ba504d82ca02f40ce4fe983663fa2825c1bb029941262838538a08f15c42b784d4a08b0bf40948286a087410c82289bd053626e2822c2b305422afa821c2b5053e0ac44f450418a0e14d281fc05d0082021281ec63f0c8e18e281bc309007a0414807832096f32de481b4fe9893a19bc2568fe9060540ee0c0818b02992de65bc82af05322b225bccae7053a2de281cc189032e053281bc9f5139a0a5c507503580360212819c05d03e540c6287850b0cb1090e0e48242a05f06d40a64fe38ce63f8a4f5c9eb052e280234dc74f0d3540b641887e7055e228a815c0410292022a3b2c28d025204c4045468f8396141c0f744fd8162086a13ec4fd0b2609f425e81e50d1e1d92814c65d0b4e18aa813c4dd0a4540960e380930421408e1b784dd064140862a181c70126402c108901f9f4a1a7a59bcf97203e408459882b3166d408614c82a11689407e7cb89e513ae0a6c4ec501d981e307423e8c14a033197c3154fa1861a15247d09018a03700e41915019838e0264108432389c60c8a33fc4e30a860c240e38093007219fa387c74f0e1d405e071803b04da3ec480ac78502091ac63a786b0a027161c2c28658a0230ad42d54fdf861205cc7da8fdf201f1c44359c6fb0d65403626484cb0c3d3e762888f9c863f0c24271831ea017024c7e5500989ca150c0e380931f86083c7d286c4a00f183c3388658a00b0c4c25484a706b51bae3c986eaa00706ec800c0c101b93ffe10081fb1df93ff67fe84e909ca3dd27fecf1b09c23c727fdc0f708091a5634a87089ff300cc18f4ff782ba056c1d24ff587ca0f644bd46df8f4a1b7a7f9c187033203727f8c7530d6f1e6c35b460f8c22183c26a41f1839607c27cec1cb1f393fbe0a984649fdb15940ec821a879b12a406483cc9fd7185420084749fd31c043abc7590ead3f9e306815705813f9617d861b1fc715bc32c4fe18b4603dc1294fc7897a3f1c2af4fdf84ca03840834fdd855e0a745b94fdb89be074a7ecc1d11faf01dc7eac6c70d2b1e5434a4fd38ce618e27e8c6d90d913f3e10281d09f9b189c2af4fcb805a1dd606a80a88d0b1c2c2c086850eea156a7e4c7130e0d0c6e184831a9f8f1dc43c9875c9f8b189c2d64fc3838600dc0ea4fc18a82156a7dfc30906453ef62a1855a9f770c7c7dcc55f1f6f1c2c36cc78d0ee91a1e34387870b5919fe10886d90cfe1c1c19147198bca04d414541458e321e4c383413f828a04fc0ce4fb589ce00f41914fb381c6041a7d8c4e904da07527d7c1a702fe12b435d87a50ea13eb6187858d01c60ff27d5c1070f0b1b2c357c77d0d5d17de38c87930d3d17ce2f985f70cb115861c2808c811f184c23a408d811e003c046455d8bea17f432c44b18ac212c42ae468b8a82157a340c4db0d2a1a6c340868b0f0a1dac2d584b50a453ea62598520879b15ec1e646d589520f32347c68f0da93e9e3c987188e2719fc3894fa58f261b6239ac6870e691d9e34087669f471c6c3c687329f430e4437686dc8e3f1c643c987708da71e5436946ed8d161c7a368c7930da11b6e37681338f1a1b6a097c12f026600a27cfc131025a00a27cec06903e53e6e252839507990c0e17983029f333e64153828f05462b227cccf9916f20a445734f99852a0aac55f4f979f2e3e64156829513d13e667cb8b790526283a7cbc2a7051e0a944fa4f9582b605741d44f9389b617bc2d441d1838607427c8cbd707ca25aa7c7c3df07aa300a18ec309063937ee7c78dfb005a00c473e4dfb9f1e383401b8dfa9f1f00bc01a803b1bf9) (q (ReplayFast.packedGroup 6 0x107c2ff510186c213dc81350db807e436a87fc50506b143f687a81d2a1ef1d8c2d550f58b562cbe3b186ca8417340487a82fd21ee0bfc59082fb165e340487e8c991aa234ec01b9065041a082c36686c90d4a1b6417d82f90abe02b4310816b05dd43f687e8d5509d2340287ecd0109d6107c6a0478b8b561e2c87cc6cf03a943de87b82f921f6114487c50fba1f60a5c14e89d8a1f726dc14c8ab2a1f343dc17c839b05360a7c55950f5a1ea096c69e50f7a1ea34f412d8d00a1eb0bec17e8251217216746658d5504da3402879c2fd05fe2f9602e81ec97c70bd430286c292db2f944b68be307ba25ca4b6c3e507b225b25f2c97517ca0f6c5fb50f1807e0c6c4f281d0a1df43bc1f083d3130d43be4c983d71841167e2d0859ea1db181431650eb8076073a874c031040213a41348fd580f23f540e950e7809600cc03c869506393f160b3861d08e9056e3308fc482b3056c0ac90e580fe01ec01450e382a2181416050e1864a10b286fc48302ed437609185cf086d436e2758320a1b311f460850d79f3e00a4124828a985b102c2204be7985a0f7c1ec8be6953b0f7c1e98a9ca1ab0f6454350d3826a11024d9c47d1365434651484831355427e0638573213d433e24a832f0771055e301866f02ae11943a3873f0df21e5c7f3825f0c5542ee525847d147d2d1624a8b45217600a2616cbfd07a630b24c7c98f187e267c1ed8c2c931f263c1f283dd1851263e4cd83d9131d43362bd80c9079d432e1f28bf8a1931bcc37f506b836641aa848c60d2121431e863899b18520f5c5fc50c7a18e263c1e98976a18f0f841ed8be6a18b260c60b83e51835430e14789588a7b0e541d7453b8a7612fc29e50c18e6a0ff285fc04b03c91ad635a8174a17b0a1c2ef8254a1770564086817ca17303bc1274fc5895a3f1431550b787fe191c23a50b5862e0c5423950b3872a42ba858c161033942be31e8641215b11dc855c18d0da91ad635c86f68d271ad434950a988ca1bec37b50a7831a11da852c0a90d4e1c42851c7670e1142860208fbb005141ce0d290850e021d5c839509f86960f3a84ec7410ea5426e18181770d721c0284cc4930771425e4f28320a12b05640ad8028a12706741418222a113157c83cc6a70ef517762ee86588b3f167c32c4ff98a462dbe3b386c696d7054430282c296cf198c5afc3030c5a2d5e3b786fe969f057483c4b45822a05f2533c7670ee5279636787109297064c0a648779f3e0a3243ac61d08f11756302815105ea120c33081a7093a1d443a986f10d6e1dbc16182c102ea05dc316862b0f4a024c2a1858f01c2156c3b88fa50dd61afc10782430baa15ac36147ad82520a2a1cdc7ad05da299c3d689e516ae19cc5b5887710ea3fe44a583e107b62d3c5af85730b1214b4293860f168a11ec23f8b6f07362d9a5a2cb6b21123fa45a24b6f88f62ce62da86388f5b2dac5ab8ff912960f845a787ad08f6408a3d6d089168a2dac7fc894b07b62d7c5ab81b320d61c0437d87ad16de0b6459c8605092a0ed41c4839516ce42460ab84649ff308c44f247ad96d642245a281b316de2794533848320d61c0437d82311ff2252c5a783db16ae2d7c3d6908f864a0eca3d6c389072a1eb45b3508d82520a32845c05d03e1422611789e4a10f141c0f850858cc60c0a841c15d08ed42062888358a0ff063406e507d82a612045b6c60308c927965b689e516ae2dac1ef8b4f20f7124c8115079872a11da801c083200541de2729071a0ca3f442af49e5a0e22dac83b89e4957b06d4087817c93cb2d145b68abd07be0f941ec8b4f12962d7c0db900101060abc4f2507785c641c283ac395079941c65338b6d20e22d1483787010eae2dbc5b5907389064142838c22d12960f945b5506f834a41b63368302a0d719bc181439ba08e0c941d785890736149c26a50698b8618e2833c67d0d560412826c4ed0a71408e19283b8a02f3eec0444ff987be0f845b6823112953fbe116808c9fc715b410d4fdf8a0e40ca7edc7350e193f36083800701593f163b787529f77016402d819c9f6305fc3ae4faf8ae60f3a7d0c4e720bd2de62b985888f5b180c3a747ab8cc21ea624184ac8f4f03dc2d182548f4b18ac270862c84430bfc11047a3893a3eba3cdc3091f751d9617e876484fb071413e479989c23f123cac4e11f991e4e252904c8f1f00cc81146118c223f8a3c6c0991f4113f617b84fc8f0f410c5bc47818386405a191c30906451df61848ff88eb300f47ef474f893e3fba3a2c03b1f611c160e18fda839f070c0e7421985ee0862108c1c70421083e0e3820e867f0c2c19f434586160d120f2c1c503c9078e0e281e284370bdc10d4391861a0e420e9c1c303a507560e181d4848b072412243fb861e0fea1a0c30b06810d0e185834287ef0c3c1fb43f9861e0fe2232c49f08c91aa638286a88e071c1438146f98e0a1be2374c7050dd105fe3ac817e8d731d6435c47238eb21c8a37dc7590e89003637d800c8d9f1bec36746a78df61a9a34ec6fb0d391a263a786888e9b1d3c3a6472d8e9e1cb2352c74f0d491cde3a787368d1b1e0434646e58f021b92076c78f01d91cee3c7873a8a971e6c2a5476f8f361e623a0c79b0e811bce3cd86f28d871e9436146918f4a1a4239fc7a50e7d1bc63d286f08ec71df43c3474b8efa1d2a377c77d0ddd) (ReplayFast.packedGroup 6 0x2dc0f0833d1fce1bcc02b40e9848a08dc01580450086321c29f858d061e070c27484bd03aa038c07486c50d96316c62b8e1f1c223e9435f8763201240942d685ab0ad6181432e85cd0ba71d7c37982c0848b010c0228245097a03ac0718e12897b13a4007802b008a010c1958c870b1a075436587630b5616b432e86c90db2070c29f830f0d8a1afc39884c907fa0fec24f842f0c060d6425e87950ba6106472445d38ba6070c04990090cfa0bdc2b58127016e078419e868d0c7512f67268e6301260cf433e4245801e00ac02280430656321c29f858d18c6383462f8e351c4a389c07184e1038e024c12282bd0266083c25e86d90d771e542c8c4191c6112f6071858d061e1ccc35684bd0d060fec7d98127016e078419e816f0d7504ce264853f061e1b7409987370d1212f41fd842f067a1642122c2450db64432734ce6904c609947064e699c2609b47134c8784d209ac706459186b238aa230c043008a388471b8e7b08c21b14133906488c3010c0228e2101c638dc73d84611cd20cbc00980111f4a1cc42c8825904c2394464383a908ae0ff42c59192990f13448c94591808600ac0228e2101c638dc73d8591231d11860218e7b012a010c0228e211c6e0cac198802b08c202b42c8c173083239d2230c54109ca02540e18c8719120c3c34f86a70d4a3e9c3bd86cd22f60e4c2ad855f23021164230857f0cbe158c80c8e790a6e1e5c27a86c30b221af26a0c0950a8235028c9c2550576464a8cac50506ad464e8868e4ea3231abc35146bb8d1a1aea8c7cfab20c946360718e2d1c6202540b9845907fa1ce439986a70e361d24053838f23170f6c24351898f2a05cc3bc86b104d63eca8c3c64908e146163278588a3070fec0028344a303137c13381d496df13648a48b6f03a145fe04a80a8a2fb16042ad517b812a15041c8517989ee0da40268342a2ef13e485f51758d66041280ad01520c945ce2f290d2a2e300dc0188e00a2df13ac01f81d4a2db324c6519043193e32341308d48a137069484d516b81d616541fe5169a2361d726a4c4eb007e35228b3c7630eed347e2068d1ea2cb0e140a4808ca2c71abc3868fbea087410c649515fa2be1e228b0c13b06de40da821c237208613ac274912d04e2366a8afc70f1f69457626584c30a71455e7df8fb70ab5447e01f911ea087456c6468ca322ae410a6eac0df1ba9410e105803f03ea099c0e986cd0d961d8c358911905fa0be465a8cab01c6041409b915d197e163482185aaa2bb04dc17e82f90bf61e1a03ac04b027601d28adc2fb05fa09bc85c511fa23e074a8acc5ef0b55455e651803f041607e48aac1d1223f447c366468b8db21a2a8a9c5430f29454622c8392a29f05cc887514d9fa2156a8a4c4f70b024522345c393015a1204345514b85fe0be411a514986ca14828a3c3bd07213f2e04986cd0d4a3f2a879c4f70a4135363bc86a52255082e1058d4d21e6195c322914585fe0be47f985890469450e07181049bab038c17d82fd2232095c2ce8dd4a28311542c685e90b5544fe0498d588d2b00cc190869500ed44f610380330e221c2434e876700f20a84813513b81d619f289cc6450ca617042ff50fba1f62ac289bc04d00f144d601d813b04023f5259bc5e9166d44ce26885c8a2031d9c8805131807e425c0e9512f809a04ec03c512d85f60bf46cd91111ad944ae04980a8a2531b34387831ea24f1cf43ae512596de1482891c5430d7d35366a6820aa24315241c84ff989be3fe4382511b894602ec0bf510981c209848844df189d237c26aac6890d993546326818f0812106423a4d4d85fa0bfc3474c998076099c09d91088417082c64c4d499f7e43e43884d418d8a1b343648fa70d4a1b641c880a907ba156a69ec6cd0d4a02b2680d09703a9332e27b833e884b017c1ac420ba2363524365876304160964680803b0d9a1ac40828425199644846aa4ccb9a7a082c12c8ccb056616aa212cd011aa2353427584e91a8210946aa4d499a0200ec10582591a9207526a8cd01038644846aa874522423554665820b04b21b2c3b18d50a243340401d820b04b2107c6a084eb22421b340ea51219a0213ac01d911f8e1e3efa88ec36b064134f66808d3d1a9313ac2748d41083e355269ecd01193200ec105825903aa1b3488e8d551a7a1ac410582591a0200ec88d810505fa0be42e085c517a20a845bd4d3da23a355488f820b04e234f42ca840b1a91447e88e8d551a02082c12c8c9900760754366870f0d621b14398911b020e106c64c911b1a0200ec6a684811f7e0ff46a084131a914476680820b04b2326401d81d50d961d8c665911d1a9a35463cc8d50a23b34041058259193200ec0ea86cd0e1e3ed420c8d409997163c6658d3ca237038c0708d491a7a446617d82fd222f03dc2d18256a0e30e0c69dc0430665332e17d82fd0b16163412b80f71a91326664c8ccb0416354488b8d0104ea3554274826f1a7a096483290710d92189c36c855b1a76419436686a50d8a3e9401b9009204a024c88782bd0aca02a40d184fd02ea1ae43735071a22e3404105825920e1445e2a18d3aa22b073c3b0c6cd0d4a02a2374c6e90ec140468088104a227041482c85aaa2231674128510f812602b2886c5432049442e35086c8a21304143c28704a20f00ec082878503a5441632286532207))) (q (ReplayFast.packedGroup 6 0x297e2118132948332dc4d18d930072453a4d1c41f02651e7602a84ff06851c6e2c689a31f6504ce0998d931bea32dc2108cf30812373420c8ddf006a35946f78543231108f6341871b22f504ce0998039196d04ce6fa84e71f7e1c343b181330b1a1e7411e8b5f0b5508f611e8df509ce3efc3ce87110d4e290407e8d65221e32da520c23d09ce3efc38886cf056a074c696479d9bea04cc2c684e71f7e1c343b18cf314821e742d64a4194820ab411e4a4199e637d4099858d09ce3efc38687630b521e765208a5e826737d42738fbf0e1a1d8c38386eb047a129c2528dcd062e3fec6bb879d0b1e139c13280e10265297e20e8dde847b08f469645c58a821ccc39a871b0e1a0e4c0008322847b17146c98bdf1bbe2a046e6823d1b7a11646f78541007e0c8c3838fa714be0e4a540cbdf1bbe37bc2e28d93094e129418b8ffb1aee1034679803d01c20c8c38886b3020205cc65b4a5f812a32da515c4f50d7d171620f8df5081237342c6823d1b7a106421085c51bbe33cc38e845901c643022e2c4091b9a107c6fa823d1b7a37bc2e2864b0c86129420c844f1bbe18e422c862714562fd41e98c3a9457150422c838c8d47129c25486a2932b2d4c52f847f16a11a8e02f837706a9122606a83bd131108f62448dcd0d4608f43cec40d19e51a8e25384a509520e941d1802109a2101211ecdef196e00d46b28093094e129418a84891b9a3fec6bb80e1047a364c1d68ddf02e602b435186af020108f665b8035094e129418a84891b9a3fec6bb80e109520c2411e83ab004210142cd8df52036099419ed1750e2108f627183091aca150c65b80350126129c2528315091237347fd8d7701c2071c3ce84c909a2101400d901b0cfe401438387111b5a19f4359833d020a08f435f4489996e34b46b2848919e637bc4ca84211b252656187901b0cfe1c4415d86cf20ca0964134825b1bea35dc07786ad8b3a0952244cdef006a038c07d83ef145626546c9841f02021ab43a484191bea19543258643031206442548ddf02fa18e43138489152e43842c481e0932b00d4071830f132a406a515c1731bbe28ac20d8df4945705cc6ef816b006a038c5f381731bbe2a045158a9c950305cc6ef83ad1b262d7c5404be78b8a195432184a50952188424c83ad1b2616247da844f08a21c4450486b31b5a04141af85a717ce2fe22e2c5c517bf1074679841b1bea101c6e680e30832364c01e8fb50e221acc0828b5f84da34b25abc3d9144902e605a80b90cf92a7620c8d929503129c252803d09ce3ed4388870d0d661d8c08285ad01be038c2c584051b9929063138dee946f129c252868c9413129c25284a906a60d5426489ef80320eaa4f3c03f22a9277e0fb90e6934741642d645c58b8a192c32186390c8619442e285ff1bea377c25289a313de42ec4f3847d0b4e277a4f3c9e70556273a4f7ca4713c2169c52249a39bbe12940c081890322045c0be45c59bbe129451b89a313de17140c0c181141228f42418a40941311fc2408a4693df28dc4d18ddf032e194425282eb04e20b7c1458a8113de282414d85c1147d2a062528a81141627c414d85c114892a0623e8a1113ee0a6c2e090ba9347377c0c48191094a27844ef847f1346108c0be4a379a5a099c2118cf29457129425483a3074a32dc29f84c9003237bc8028dad0616138c7dc901a93670a3412849ad86f617324cad00f02011e763ce86550c8616224b7c4a9094e43bc4b78beb07b62f7a34bc6a10d2d1e763ce8987930e129c2548c23186626b41ed8994935b12a42538c231866066c0c483d301ba020c5f649879366066c253818909520f641f283df17be26b44c349b38336129c0c484a9184230cc1ea83dd17d6264c4d6c08301b91e7625386550c861e742c48a368f3b129c51a84a907b228aa39bcb570c551b6e25384a501be038c0708cad1942168c20246bb995a3284346c3171ff51a2613681d28c5b32a482b8c9a8b9b017c1aa44bd8cc6180c5af446189c6455a122c0692101078654e90d5150106064d689b3135d02de0c0907e8057010c022801300220fbc195832f08c2163405b81e11c1a038c12282591cd210647188173097a09542d0802b1c5a0e9c1d4845708ea0ff40c08f950e661d24800891114fe0f84243402b8086011470684190b1a00ac1c4918c897b38c41f78fc51c4a0ea471684590a920ff47d180e8848b010c0228e0d005609143588fb302e61642122c0431c6a16343c487990b21078605b8461048a078425e826d09d21634197804300560044832918f0d8a05cc39883fd08ae0ea420c8d411ccd12f6015824508c213a40f0826d03861634021830f0e8a1e0436286cd0d961cc4358876307fa0fec7d985ad0b56127c091816f02da05cc32e86030b9e18b43ce879f0e761bec21c8465012a1a24027817f083231ea0f0c24508c213a405b858d065e010c022802b002209a40ea86c50e620ff422b83a91c2e11640f0424588c209a42c684e90056011402180e303aa1b2c3b185ad0832386c3138e1e83c3106470d40b7816e1182099c243054216aa074c09522a1015e35f8093038e3e948128057041d02de29f858d0656010c022802b001e0c3c122823701d2383471a8e2501c613840e380930266409410780b700ae1afa05bc0430ee21aea02bc30f0e6219f41fe83fb024e) (q (ReplayFast.packedGroup 6 0x33489543bf861e3e9435f90250b2a163415d8d7b04e637e21dec35d141236c41b084211b310e4e38886a722550e2e1a18543006e04cc26f838b22f90d16342911c8687002466980371ad204cc20e8d630686137c32a86430b1216041a284b107171dec367833a868b12942408483186d0d0e01b84df094a12a41a186cd0d921a9436c80ad01220eac29f917c868700dc26f833b840607420f1d12503a1066e1b7877c82e3137c7e7413d89ba4472074cdb120ae354a027c36f22790026004841d009d02e627c84f700a7341482b8d1a809f00240998ce3009e106466e84dd00720d8419087071f4e0ef48bd8cf8809f002409984a9094e338482b8ccd0dda317420c8cdd009e106c67f404f89b6012c0ff802d06de0c84388869d01aa01da004c133094e12a4345800919de338c67f84db009e337401c8fbf0e121d9c067805319c2415c3768ccd18ba0dbc0ff85ef204d014e67f8cef19ba136c01c8fbf0e0e3e9c04a8189032205f402983bd071d014e06784db00723efc38687630e0e1c4c1868c47094e126c252845908ba33a418b8ffb19ae07242c780b90bd617b435f854507161d7439e80e9086a10dc1b08053068503a625384a9184211fc54c40cf894e12a427c84f7199a415c67040b98b1e16a43138cf8809f013c09940b5952a11fc60b404f881233a422c819b0312129405a80b919c21a8c62e80dd06e2013a05cc4a509520d941de8be0816b066c0c484a509520dcc1c08ce118ba0374244400988420022027c0d512e10026540868b02661034004830909ba00e402780b51b6e37042c68fbf0e0e02e435f81c31a3902e625384a909f213dc6a390571b4102d601c813309ba0c2420684a7093612a404a80e9189e3764067836f0f1e02d438387110e121c4c3688fa70d3a1a9c3b38393072205c422e813d0172369482b8d4b09f2012c8bb81e321ce148c29085d10aca04842f6845e817313dc02683bf01720d1209ec2051a4503a601c80e9028a3efa067c13309ba103463c86ed1f7e36943838fa7228d013e206804f1b6e15046e940b98a4601e42f585ed224e437205ac03909ba3efc38886a7019d013e25b84b315021a2c00480390266137425384a91f7e1c1c39885471b82013c63a836f016a0ff400280b91a8e415c09e40cf819e02a20b8c03902e2034c053413d8336062406a83b101ba0e1c4b540b986de1c1c36881ff227a45da05ac36f189a00e426e8fbf0e121d9c38386d10e2612cc253849b0952182422d80b522f2368482b8d47009607fc8bb81e321ce148c34a85210ba2159409085ed019e034c7d840b588b618241b78c4d007213747df87090e4e1c1c38884b90612126c05a813d07da0fcc19d80b901260f021f6c4a70762302a19dc4a709520fcc19d800d1b42012c82b8d468783159c626849b07622f5c2268c170bd617b43ae875f02fe152c06b858107d904f639884b701ce0fec09183b117ae113c51140b58ace116c304803909ba3efc38687630e221a9c38387310e2612dc23e85a90bd617b43ae8723016a0f0425584330a9102d605a813c809f1a2c2a38dc1189a2a040048039026613747df870d0ec61c1c3988713097212dc259830909361af4304845b0dda36841b0804f0ace15241f98431086602e41d8869308fa16a42f6875d095712ac0bf469397ae11342f78c168a9312dc259918286770fcc19d867c827b00e423f8548809f1bb46d0814900d6313424d84a9067e0d0c219804f0762300c50f84ab0d2604f2376c4a7095226b235ec03909ba3efc386874b0ec61c4435387070e62129425483fd000e037c35e83b1180115261ed80a68a8f1a2c2a08df9096e1a2c5408009007204cc26e8fbf0e0e1cc422c83fd01be3e9c04a838f0a921c243b3870d0e961d8c38886a70966151c37685ef18d613741b782050a451bb604a86bd808205242f786ec8a8f12dc3458a81001200e409984dd1f7e1c1c398845907fa037c7d38095071e1c343a587630e221a9c2a3804102921af4376c5ab04b2046c0b5918b014d1af60a484a70bd211541bd83bd1a35151e3458a81001204cc22c8549094a151c635836f076e2f522a3c68b1502002401c813309ba3efc383873108b23e9c04a838f0e121d9c259835d0a8e147c22684a507b230e22a3c1330bda17ac25b8c490a8d002620681331b0a367c6c584db0b1a308c5ef8459061a03a438e86ed0e6a1af400483fc9847129c25484f909ee2f9e6a190571b01151e2a2849b0a8e1d7439e845907ee0ff40928439066a0e1a5efc5411b31117e22f845d1f612d7e02e808a953b129c2548d5720ae36d2077c0ef04a92a0634581331bd62a042108d8f09b63efc3848767153a17a42268d8f0762297c254836b0a3e2f4c1ec8bd6953b1a2c0998deb150210846c784db1f7e1c243b385ef0266363c54e8a5f09b6148c5af820718fd2d7e6dc84a70952052422a837b076236a41de8c06953b129c1ae836f08aa052463f4a81807210846c74a5f894e12a427c84f71483353c82b8da88d17108c6778ce30d1633e24d1c4df1f851a2e04a813309b215044d18ce90826337401c8fbf0e0e1c443858fa70d4e1a2a4d1c541061a03a47d387072036107c66e42738b3a03bc13982548267268c6c98d2d09d632dc01c813314823efa099c41b0265290652f8ddf19e61c443538a411ac9) (ReplayFast.packedGroup 6 0x3686851831a9b272d744a483db16d1361622a8407088135de4a7829512752b1e572829b158d35ce23d83b89ad3249c4908d6587b224926afc2b51419354e03281f29a8f3c8475f82651e25350603481f0976f2edc1e98bc69a7f169c5fe4d2d9cd238da68ecbb707b62f1a21fc067087e0d62682c2c504a933ce008801901151e8e2e881211f6102be1b4836f1ed502ae0a887a2800302bc00080aa99c70df402f9194996f03842f54ca9806e40523cdc4e30f35328626d915896df00dc5b743ed89c20fb264dc03d1f7d01d60fd8074993313648be4c878076442263dc267226931d60d390de95030f8454046a3834e1a8a633c03703a1317e26c914898bb0bdc88d4c57892641a2627c2f71fd91af62f286bc989b00fc8b84c49834a42125a7c491169d311e184901a8e8b070c3a24c3b81823eba61bc36506d63c5a0cdc4dd0335309e57c83db15f9083e0498543041d30961cc80c50795308e02f837b2055300627685fb070a41225fac5010a0619625f0c4ef20e1262624783ff132d25c64c48bef12e20f6c5f0496d931625b24cbc15d08e926264c483e107ae30924c4c99707a626224ccc26704d638da1aac06706a926360c5818302f9262e4c6898b07ae0f8c613498b931a262c1ea899897cf15341d5498d87c20f7c1e9898c97bf14241ab4a9980c606724bdc97b12fe0f5c601497b87c20f4c4bd4a8395060f841ef8980950725fc1f18c1495030f945ec4a5f976a0f5c5d04a2997160f5c5c049a3836e02fc0ce478f934628a43c783651cb128a651489a386da268a514c78f1ca528261af836b1ef526b64d6826304c23ba24d6ced904da3d7a4d1c37106ce3da23c7c36b06be3982399c1f504151c8e2cf82548d7b102c86946a388fe12b234ac7490e651a4e2bb84d48d17190432486388d0b06ec3c990e50d031294858462d836e4002304c1a702e917b601d826d0e3517ae2c782428b5312945f78a8309062fd22b3c26d04ca34422a5c47d1451152639883fa8a8f038c0708d72896b129c252859b0809040620f8101096a36622a2c59d0b91144e01d8fab03a512d628984330202107c68b84df00a612d48a4876d0d9e116e01d845a896b0404101841f1a2d040628984330a8e12d4029836109ba02e401e80e306421c4438486b30d9e1d9c22d85230a8a040415681068a8f080c25a805306c213742898c97001200d407183210e221acc2a281010552041a2a2c41b0a2b325c0b98d28896b102c6568513001200d4029836109ba0c8438886cf096a080c69144b5806a348c22dc26703a5033e017912e80a7033c029443781aa029a029c4a70952014a067c513086e033a22cc4a709522f9a21bc459086e116c22fc2051931116607180e1096a117c2d1845882e300c40b844b98f0a117221bc4370dda346c26f8513001236c46af854322fa1dec3678267134512d625384a501be038c202845e895f14742d544ab89be447a1decb1507a62c1a067c009086d02e628984f909ee02e420b84ab077902e606782670171116625384a908b112ae06782690171122659781d288bb00ec08244599ae2415c69f40cf89f213dc22e8a37019e116c22c802f08be038c244445f894e12a46a590571b49116622c85130865116627c84f70c8619442898a9d0bfe17bc1cd845f082e044c22c445f89f213dc54e85ef0c86194428985ff019e116c10384a701f600bc09d903908aa12241ae80050d0201e2067c4f909ee12bc25a8643094e1944289845f019e12ac25c8515153a17fc2f7845506ba0e0482f8c228a2b117422f80cf083e308c51b84f70dda369425580e309f213dc20d8a5f0a2a041c0b984368a2b12bc8b144b988ba28dc27b86ed1b4a117c06784ab01c613e42578137020a1abc35886cb0e1a1e2425c8a9d083e308c190851503a602e225cc4af096a4562255c03b0171117e0a4845888bb13e427b84f5032e1944145845d019e117c6a284ab005e40cc63944ab89f213dc22e80cf08be35140cb8651051613d4819845d019e13dc27c845f1ae2038422d8489827613dc27c84af096a45840828c230d62107c3c491591539117e27c84af09ea129c254905706a61bb469f8c6706ba0dcc070813b206e308a22ec1970ca20a2c27c84f7095e13d405c820308b204dc0a4845b0062074c366869b08ba35141b88079009207ca22ec4a709520d4c802835d009201e222dc4a7095231cc82b8c6688b3108c28980b909f213dc25784b50c86129c3288a9d0bfe17bc22a842106ba308c01f905e886f129c254862c8173129c25480b8886b129c25485cc8867108c20b443180963f5220bc00919210e2e0e384d922450d0e0a4808480130d0c0048cc886870d0c00481331a161074694838b0842345a1c5c543012613641848039071634e42068d23203619fc38387110e160aec39886a70db209cc056855f1a2212048b54415a146409a1f6c6270b510efe2118d9e877b108c54e438b8612454c7db901a86870024699433b8b1a16aa074c41d0771002600483150266129c25284df006e0d0c1c58cf9077a03a419d8dd31ff610546bd8d99082e0c846fc871104c61b3c4d140e9894e12a427c84f701d10cee25284a90386137c19d83bf0a7e0e8c1de80370406074436686c70d4a1c3c3b3912b064214840668d990afe0c944b6433b806e137c362833a8783)))) (q (q (ReplayFast.packedGroup 6 0x3348a85193991236cc026834082ab464c0aa5195894612748cb51939a6e465464491930946127486d87090e4e0fa406a8cc0a32b46540208d370946127486d87070e121c4c39383e9019a052404284a30942012402f83411b65465e86d917b07d146561af8c231b65464e1b681558842367204bcfa5012e08440aa867c8b2b165412150bf8996094203bc02d00ed013e27c804b0e0e013c36890bea00b0f941ee8b5a97a740145eb83db17a53d3e17e85db0cb10d5e03483569d7f14ac29284d49c673d3c7a883691c891c6e0b9871a9c2f38cc70b8ebe86af14441ab4e339c6638a41b08e2aa31f13242608538a31b167c128478b89d21e2a54fc337153d45ee394870a8b2f16642cb86589ed718547b54fe38a6216222ecc0bb1fc5175e2ec85d709a917de8bf85f722f510e60918438a31719c431c51898a1a1962299cbf50a65460e0e58222a3030f8c1ee8b48a2fb06bc18146e99fa23ef210dc4a305ee15b4374821a8f0b04a40a640ff8076074c3c280fea2f3022402c805f079d018e1ac80630da9454602f8088a1a716ec2ff460f8a5614943074101820204ca084c4eb0207038c88340038212000c0814d55838607dc0258d55039d27c6157829713e12f3e3358661179d424e53b8bcb09022efa7ebcb190902295a2f6c4e90bd901d601780749db313ac8694ddf8cca3f5a6a0c5df1db12f7e2f28dde971314446a04b8385fe424a5b9d15117062dcc5d84b83852e0ac45c44b73853e2dca560cac117060a7c1588b708a17142c5ef4b8397060a5c5d2517797ee2fc423f8a86a22b44548bc9177176145e615882b514050e4e1c98320982307f41018f00816b02d46085177855e289a8b8c0130036022a7c7d1711f1e0f4c6025175802a007404551719f1e30528b5c05d218144c6324864f0882062c23a410789d644c2053c173020e001c053514785622912897d147052e0ac45c7511da25e447410281f71e85458e28581eea2c32dd414e8a0a96ef2ddc14e8a0c95832b6457a829b1581456656c8af5056626fa8abc119008d2be657c8afea2ab3fa45784ac393822b6c14c8ac2a2a32c0456d829b1585453e8a8914f1c6945468a781f51c81453e10081fb1e092be657e83d915f1407e805901f041d44268848f471e5e07dc73b5109a21238d40fc8e40a2130814884514995da2bc41ec8af2a28f2f2414f8b74a27b2b8c562829b162d44d61ea83df1609448650a8a18a0d341a45ec409981324482897ce3d1c6207e473851279d2207dc74d512583f63c1a891cdff03f2381a0ffce9103fe3a2288ecf2b03fe3c0288dc09302e6029a81bc0e309ce40da88ac9c116020acc56d51099e0a07fc79750ef8096013477f49e5a2de279486d50df89be3e3286ad0d51c7e38cc0fe8e229c7f080c0fa8e3ea1ab081c0fd82011e05434e27184dd1e5d430e26f84e509d63dc2860c50b03e142ee285821f03e142c63b190a38b1a16b2563cac716354226456908591820f7c4624c1b97360abc509451d8a3a146c60d50819dc20db470e4fa1807a3e8283fc093222940e62a18093211202a27e1c4e31ff92ede81c8bb69cc30acc5114e11975e2eb41ef8b9a978b054484d4a6d9cc211524d2c9a514d92ede5e28fc2934b0acc4d2460982a611fc3044b9d976e2e845ce8ba2976f2edc1ef8e10a0e313ac878506987b22f4a5cec3d91739417e1ca83caa0b3060c0c980dca0732f140d581a5135d40ce30181530902118a536ca6d053226c232ac65504ad3f567ea8c1aa04f123431c502582ba2af280dc94107a624f280cc3db1739405637990e283cb01540f247a98cba1ea27d8c4a10b9e3ec2807c36b09ba43c273cc0fd1cf129d623e8a749aef35dc8078967055a23e2807c2a5054e241a6bbc39b12760acc47a4937926e35dc4b34937a01e0a9c14d8936a01f430c1cd500592f625aa726c2d51c993fee1f28bae93230f4c4c84b3994be258a45fc6490c822ce2457c8c3115e22fa7f8c36121e526964d3829b134939e611c86b49bdf00dc73c4a159bde285450b4def87be0f5451646558cae19540798dee9fdb11fc5d54fd981820f2a7ebc6670cd22f1a7eac3d9180d3f3e0188fd8983b30742418a92978b06cc0d381ad134d29f653e847f17893f0e50581a114ed3ee61538b829f6f2ebc5d683d9175122be1e988ae9f57170c3454fa3859a0bba7bbcf7706c63dba613cc27123d032e00780110195248649283d3124136c607a82c5049d2d4623e8b5098eb120c6d88c74942b0f6450a4d2d8a0214da4d6cd2d06ce26b22bec4cb09a215f27bdc2a5073531760a88c5c9ef30a2c144813103e13dae200839508e13da60e581cd05113c8628085348d6b438c0a886b49e2700c47eb81708d2715e43494ed984960a2a75fcf1f06c63c6273cc4e503a139a60d3890e9ccf038c2894e6188121102504ca091ee60d947b64e53848e1c626d8cff1095934b66d88d2c9c9b095c13b4e2d86be3c626a3c2d305c2095221cc5cf087126b64d68d469c2f0dbc1b48f169c2700fc7df4e1187aa2ed26fac5c709e537be07a819c9bbf04d41464dcd807e074a6e0c01b010d2d761eb8b5c9b7b39dc7b883631ef1341607a8d048e831d0437f4db9892a2af26dbc0371b6e44aa000c037000236de88581d09b6339a471082611ca136b61368d4897bf3504034857b17bd) (q (ReplayFast.packedGroup 6 0x2460488155028a10842048ced1b8a16341fb87310f060c7a0a2c15509b600ac2c08627090a1d2c3a687770f12155c25b8f92812303dc0aa802b01e2160426d84a1093a363434a86271b120e3421d8d83028a0dc46378091181505160aa8323005503de0aa802b01e21604251849d028a03dc1f38d7e81ef0514015858102aa128c24e840901ee0d0a0a2c14502aa00ac07883651afe369c34a867e828b055401580f1028a0d9415d414582aa00ac0788145057710646bf41458056055407883f90e2e1cd42038419068103c626d836b057500ae0aa802b09b6365c1b5831b0e0e1c4c398814507ee36bc6e8843b027e101c078414586ca0fe2048c37b093e128424e843b0b9a0e54618402b8056055424f849d197605140488dbf075a378c210840919ee37440b9848707ed05160aa871d0e6a0fa207bc7130e620fe41fb8da2805700ac07b806d094212740a283330886302a0a2c49d06562f5a07bc02b02aa136c24f84a11b2e32ec01c81451a6e0c846df8dd10e0e03dc3898de307f2119c6d7843b181103de26d847b01ee0c6a0a2c03901220514190402b80da0d741b583710056365a18fc26b194100ae1998d3b18aa00ac382406d82aa12fc03684ef063e0d741988ded06ca0dc46d78c830086017c1c7842486630cc427784091b961a5420c8ddc871b15041c6871f0aad0cc62c0837106ca0d7425f84af06621c141f5867f8812368a1f5c05f084a106433f84850e960faa382c40918ed19fe21d8dc4895f135c33f84190b1a0fdc39c87310d9e1e0c34a84af084233b2257c03b095d19fe20c84091a4e1a5469044b38cea16221f3c3f90e2a1ca41f3441180be0ddc04543e987ee10246e843438e4a0f9a19fc04306ee4542194c4a3093a16041f3872f0e4e1cb436787730ed641942ad84b10966169c28f431f80da0cb424e832917ad01b6036831f02aa329419f834309e50e3e223808a86873454644834301aa31bc644849f093a122c1c28bee868700dc251849d07d21cbc3538d18867f01b40aa8c890946127419f83e90e5e1a9c68a80371a310d061fb8d88867f01b40aa84f3191212745eb80d5070a31ba18fc06d02aa36341a08d911b2e32941dc83431b2e322431384d7094612742af84b3067e0c7c1f4433f8946128424e80d518de2f5c1be8d7f067e12143a4871486871de43a68484868301b40aa8c891b1a365c191c4a3093a16041f3831f8e561d2c24242bb8e0a0aea07bc7070e121c4c39383f9057637446d7843b027e03c607883af072a03da15dc4a3093a16041f3413f893e128424e8c3081ef128c250849d184103c6250849d18150246251849f233101b60aa8c89012203dc38880f10d9e01b46418c63007e0c8c63b84110e8a316a036c7090e4e128c24e83e901aa325426b813f00da43c209fc4d721d201bc87840f789ae1df46418c63007e0c7a078c70d0e9603c4641848518f903c6386874b09ae03c42428cfd01aa32c2078cd31232a035465d409182aa322404884d70946128407b804900be0c6c383870d0e261cc43a5834107ee12146d18da7082203c207bc4d701ee1c1c18d40f78e620fdc6ad80f100820d0a078c0911ab6128c24e80f11a42331c7da87090e4e0f9c64a857f0dd63e9425f8d09041e443410982bb046a422c16e8d030f4e343c13580e104f617aa078c0910986436c38886cf027e03c407b413f8e8a339a07bd0db0e221b3c3a28c8e81e341943a2825904c6335407b8255057619fc66840919ab6135c698803f1a6e436c38387111f4e1b3c3898dd11b3a02443a28cf68123314c26384c50946127c24d804101e200a4048838f1b7e027404d813f0109367625184a10092017c1a08dae9ab7033426b8cfc9a6f0c847ed83f699fb128c24e83e90e0b45ec18d44af84da12bc3824ccb883a336a1fbc58d093e12841fb4c899912365c68a84d719961b3436486a50db2329401b8cfd1a3344ac6ad4cfd87c6337e7de8d5a9997365c68a874519b610746c68695081a362234ac49f09421634242869507ed121624f849d090933061f18fbc99130d741b6835f1982127c24e8c8918c600fc1918c77081a316c7da870d0e96101c2428c7c8647127c25083229913127c2508ccb1a3200fc66f8da306471634644832299bf3524136840d19bd12163138484999712fc212843b1996348401f84bf084a10ec02f83230e221b3c3a2902b19cd332e26b849f094216341fb87350e1a3efc623803f1929330626b84bf093e12846d78d311906109401f843b1ba216347df8c899fb60fda1c6c4a3093e15041c6415582aa33046ce43f98946128466541559912055486d8d3682ab055464484a30942127438387090e261c9c1f38dd71be60de41c2919282ab055467e803d19120fe426b83210e221b3c69b826722dd375e2c08df69b67080c22d43f982aa33f464483f91bae128c250849d1bd21c1c38487130e4e0f9c2bf8df70b0237cc8cd8db308762faa8cdc4a309420cfc27a8536a33302541c74de982aa33f4644803d063e37da1fcc03d063a3f6c1fc4c8982aa33f41ae8cc11b3a00f41b6836b06be32246f98db30a0a109421d8dd707f21cd43868fbf09d634da660cde919810fae251849d0e560fac06680889bd3055467e849f093a10642048de91bae05cc1fc84878d2a121a1fcc49f0942038c1fc519787d6) (ReplayFast.packedGroup 6 0x7146ac8ca31b2a44fc83290090d8a076c0ef81d9102a19f20edcd131946365483286c51ab2402489f820b038a0bf4430867d03b62ac20eec2ff05fa082c689843b038a002c11f8241164235646518d95041a139483286c50d7e0774558443b9a260bec17e82f91ada44b488b9043217209446c3803719b2162c3c0826d026e2cdc3c5441381be0bec17e9117049e09bc6c380e319b10ff60e2804b0276419a1fac4e5229a37ba1f9c4f90a410fa62fd904c87cf06ac0d789028787150c2af434786364174650405580aa34a211dd079221d04960e380930cf903b68c88104815b129c25483750121025e1c2896c80ab025c63f83e707860e14659803700aa363c05680cd1966379462387110d4e44ac6b140ad9b1e12a41f483b917a5015604b8c7f07ce0f0c5f083b5012e31fc659803707ce0f0c1c180430952338c6d4830b038612941c48d631bca024c272854307fa419402a857f1f7a1dc43bc8fa50d4a084405480ad019a05444b7808912e20124306867d08ca0d1c11d812507e603b43a140559ac637942a184e51966024c04b8c7f006e0f9c1e184ef070612a46718da90616070c25384a50a6e25b426484cb09ea141c06683ab1a9e02a40108cf300aa1a7c20289870cfa1afc1fa8dc687fb024c25486cd0d921a9436c80a91f7a03342bf896c87cf32cc6f28def0d921b646b1854309ca12a42ad8db707ba0e3e1f28b04812f32cc1f38deb09d2025c6b180d51b6d025e6b18093071e13a41fe803703863144253849b095207dc6a790571b520c2c06a843b0152379434f854320723f2c810901f012e1afc312862320ca08ec2b584fb0ba50f9e1f383fd894e12a4025804d14810f9e6598d6301260ff46c784131b8e0c3c21d834707cd10ee01b81c30d061a843ba43fd806e13ac1fe877d0e221a9c3ba43fd86ba129c254836f06c604cc0488da887d312a41b5835f06da04cc6d48ce318fd0f9e2158cee878f13a424490a2868f038c07083468787080c099438f8b1e16341a3cd75146e371a198c58d07f90ca65c480c906ad059624181a702b505162de85b109a90246282835280570244251849d09423084221802a827f05941f3402b8056128424e84a3012230841ab8447088a28b461482a117be2e2a015c49d0122128c2508c21088e127404884a3094230840158a2d027e30a435e82a1171504fe24e8091094612842228c2081230514048802b027e106c859413f805602442fc81450662190431e863f0942127460588c11186102c223813f01e20ca41cf834d0b8e13520a2c49d093e0d1c2508c31088e051451e4347812200ac24f849d0bf230e2198c331012200ac2fc849f093a1284618802b088e30e451e85b7078d0cc6015859b0122190431e813f072a128424e8c0b005616c42db849d08f10ca65118b53055a305a09fc3c906621b52078c329079d024621d802b071e04fc1a680f1093a127c04888db09360f0c1a388dd088e111451e8c39181a0e5c26a85c7078f0ab45b143478b62111c2cb8c39147a0be41598bbe827f127c24e8091071e00ac35e8b8d027e16dc2d88b63052a30e209fc38f0122127c24e813f01e2236c46e802b0d260f3c0c98c0d072e13542f08c2c827f00ac24f849d09e213b409f844317dd03c624e849f012200ac606841f075d02461c7809107fe03c2048c38f072a02440c683c7216e0d1a048c395073e0e3c015849d07d202442cc88c1062a00ac24e84d50b8e16f423ccb53182e111c1568a2281230e3c24d83ff08ea062c0c780910cb210f41e74467868613541cf8476871f0e3c250849d093e30c40158c0b072a102c078438f8942127424f838f186110ee20d802a88031e84381830287f3141421243f789da16221a3c0c10332064c24d865907ee0c4c1a6834700561274460834309da16245418bd687ef110423683c887d71dc47de43e98af20d341e7413f827e0dac1b28d7e87cf0584014438d8ae634b2198c18d078a11e2194c19308810aee0c6847882ab0f241e58649214d03c623884730c9242aa036c16710e900ae24f849d066200ac2238445057628f2015c331094612740158447088a28b41948c28805701b40788331093a00ac36a83c9031a0c4c21d838d08e6122c460402b80da03c419884430056055424f849b0c82192432b8573088a0ffc29984711b76372c20c83f71b2217146f643318942127419884a1093a03c42518c21093e30c40368beb07ce1b541e480c1018e264c1ac83e30a0a302c619848b215e16221f3c4a1093a23542518c21093e30c446b86490d261004238838f8916302a1c6c3c90daa10ec1a6818d08f20d0e30a861909a90d062b986d481e30d04078849d088e11145118c17056a2bf21a0c49d094203c46054331889e113451a8c350942127415a8b0a81e3128424e84a301e20e54610833101e20e54251849d088a30a2198c0f1093a0e542518447145a0ca615a8b04827f36ac1af8d9081e3127c24e80f1027e111c51e849d093e0aee61c8145856a2c3a07bc0c1079d03c6222813e8123193c1e18440805705140aa802b01e232940a28155005603c426d809106523452048c145012203dc0aa802b01e20aec68a4323844e2e2215dc0f1199603c41b88c6f05760d742c084a3093a1d14366872d232d0aee078858109b6010466d87450d921b6466f41458832))) (q (q (ReplayFast.packedGroup 6 0x1fec24181a707a612b443587510d8615942b6431786220c5c087842d092a21a224fc0b3093e1f5a036c315062e1814301886500da21ba2e8c313062e173c2e887788adb1af4439449f893a1c7440b449d892e1fbc15587d6892f0aa415a839a88e31314266853885bf1cdc62441218d7a22c2059c0b305be048422788bc82430b7c09082f386260c541e983e105e6234a16fc1210166125c16f844f104a11c41f087b088e3209439683d310610b7e059811308e20b7c22788ba85bf0b7c39283df11da0d740da801f002e0c4c14b888f0f0a022461d83d311a111c61588470892f04840598497093a113c3ff449d87be202c1e986bd1005125e24e81218166113c45988e7098a133429c812111ca0f8c3e1872d07aa2332090c8b306220c4c3c78837003e005c04482b104661c92059c121118604840598727101111c616f872485e73f643e540b3824223a409087eb11ce230c05987c30ff2215439688cd017615b417940b381660bcc40a88e50d7a23342b687f910a90bce32e81a10e2a0bcc1898315062e125c46e848b216a11c40a7818b0c8e18042208fb111ad125e32e81a10e2a0bcc1898317093e180c0a9817f0f461d7444385cf0e0902ce05980b1101d04860908497093b120c33081a7095a1d6c38182dd18921c9224bc6a1004e007c0118311002e0c5c24b87cd022e10b424a8214892f1a841888317092e203408b842d092a231a24bc6a1056a1fd41888317022e10b424a882c82431fa424b8315062e04840a9815111c201b444b41218fe206b447786670fd211ec25687510fe2048447781ad093a1cbc42e87f985661a52397c2f70d2202c405d888a82430c4c18b812302421cba3f4c311062a1fa2350c311062a1a8420d87e987622322350c5a506220c54173841b0d421a543fc87e9076220023f4c315062e120c44982b30c02180c23887e88ff30c5418b880d0906224c300860308e2237a350c2e70836169418a83170ff211c435088050e4a41443a9876f112a1f9446f48958fca0acc3f448058b4a22523fcc5a50c021fe485a86a111251fe632486010c8e198424e8313062a0c5c0a7818b031a11041e888a309061f3440687f9100a200c0d682f70246173c44f48a38c021694449489f8ada45a244ac315062e224c30086050c0611c41678894912705940ad81ad0f99222e3e5872d11a521d6189831507b23f644584861845a1c92179c2f305ee1a5442a48158ac61594407c8cd0d062152403c4930429125e4038495092e2322403c8010926203a0bac1a502a605d23f2c6030cc618aa3f1c2d10e491ee617982f70d2a21223c5d0c921c51df60c886588ef3218c8b9886c8eef13ac6e647758bb60a223b9c6d103c91d36858877687d73e941f540ff81c603fa3a5c4eb13cd1d2601884e5229a07423a1c66118e91cd627581d083cb13fc0f2472f912645cc46c472d86260c547ec472b86220c54394c493075d1c9e1888315092a0ec2392c311062a0ecc44f46bd86260c5430a46a18d421af4407471d85520ab44214695844e1a520ffc1ff040a449a38bc29d11151c5618983170242048c4438705a2e6235a34ac2250d291af6474847f11c11a86350848109062372350c80908fa201a34ac2290d06228c45483dd0f711a0e2bd8313062a03241e8467f86260c542b983d08c2b15cc1e4436986d23d9a2fcc2470149177687181510c0a42a22e9c2b5056228422e2c5d5149d16f6009801102f205a22dcc28d0b6f14342f284248b630f6457645af8ce2434a2cdc46d085916661528293157d165e1568ab28b2b13048994593960e0f6c58a458ba1863b6478d84d91e3115ae2d785b909a9157e58d82ad1575030e17f80c3013a06722acc0390641155e6238039214914ce48d829b123114861ed8a2e89f70a7c59844f18252354a25dc36f082a066a257c1bd0f09128e00c80110111126e2a784690751122639c83fa890f1ac4001448588323d8223cc26d195111962ed908c869f15cc1a783ce88771c447df4413894e1772178c59f04ad0b162c680e3222505860b0840308e50afe10e81f085730b1412b427d9446090e5ab8a1e8483198c0a98481213508fe26484d104aa3de210bc2a9055a2c0210ac7e50fc600a2108c2111ef6289a108c2a705662772075c0eb0b290836327916b0519077e27184dd09ce3e320eec2b11abd076e52482af179904e626484c10a69039626784c70a6902962ed828a80af0924143405189de14141ba853880170be417e82f10416312c68981db04b20b9c1748d591946365489f80511b36015c2a190650d8a3e9410886c90db21b2c37786cd0d4a1bac8048215042e139401b81f50015015e0288d9b1a26328c0ed82591b2a419436284e51ab2150c01b913f0416071417d82fd1ada445c2098d87061e16346aa80568017150c15e82bf0b1e09ec121800b000a039413e81dd014a06940d082b6814b02940d78a6880a335646ca8543194644fc68981db04b241943628fa504221b2436c86cb0dde1bac1059009042a085c272803705d2071462582f105fa0be413882751ada336415e82bf01c207d413d82430976164c33e805103ba05bc09c80fe83bb05fc380875d03ba2dec836855883bb198c32e82b883b7076c21d8d131ab2328c6ca910d1f4a1b1412d906483b710ec6898ca3006e096c0ee820b1a26) (ReplayFast.packedGroup 6 0xdc272906520ee1b1436686c91f4a1a9436c910d221e156c30281510aca197c62786e104fe405227bc4f71932299c28f45f7806a17da0ecc72b0efa1d0c01181d90462185c16e87350fb21f743d482b10fd91cd639b887d0562223411c87348c2f1cac157822f0c2d1cae011874305ba0b9c17481d9098e133c3d285350f52221443e88910ffa120c39547a58046084c3a182dd046a1df40e590d5010611343d287ed055e22aa3d2c2b505621f723bec4c7099e1df43d285368efb008c0ec87b10e6e21fc3dc87a30efa22223dcc1cb21a91ec60e5917521a91e9629c87a904621e923d4c1cd03961dd23d2c02303b221fc3da83e111091e8e00e80150462022211cc57304711de604782ee8e87008c0ec874310be1de43da82a310fa1e86117888907ca22123bec3df11091de63a1802303b208b443e82a310bd1d0e0e681cb208a1dd43a7822d0e851d3e0e581cd0eea411400e84c7099e005404290d50a6a08bc3a1c4970fba0a8c3ea4737839a072c8224735910a1ed41ed88828e5f111c2f342cd8046084c0e681cb099e0b32396c1fd1e190b361438f790316191c166472b9fd22212393c49520451c9610581fd1a551c760c7877c8e2f069c3a1404f83f6013a38ac613204d1c164bd8bd28d7b080471f447182be11c2350c03f0e690d3e063834e857303d415c469589be36ca1f3c1b307cd015e09680568cdf19bc5e7468389163daa053c035014d19fe01b907e8cbb0c044d2462b840a3c4a30ec3df10fd186e06086d48c2f07340e5829d056a21f43ba88aa8c1341143ee427f8dce1b940bf827f0c7515ee2728fc685870b0c41a456d88fe1d3a1f5c0311aa90b0e3d783e5107500963e790451031008e0118229004908e633a8fe283ff19cc2c4402583fe008c01282c30472232c1ee87c08587008c01287c5119e0f6c471423987ca0f643df41ff844e008a0b3c3b508320eca08dc1ff224637f2012c0c90af6460a011c0230236216a011c02302ce1fdc2bf8025109e08e416a884d10a6120c30281510cc606946248bc516ce1bf437f86f10ede0b0c3d283eb041d046e1748238804708e40118025109e07340e5827702261f4c1598299023621620b3c16705ce211a0abc47d02ae0b7e1c483b4804708e401182e70fed046e3ba884a8047046c42d85a5004a213c01188510c1215b2011c025109e215c08d885b0b4a19b4011884d0c0a186c16f46098f421c0c624456d89021f9211cc84702cf009442782a31021046e012884f05d2211c2dd82a710b1009608d856d02ce00943e981a10472212c168884d0c3639e211cc1cd03961dd401287d310b20b741568846804b07340e58025208a212a012c167004a0b44426823905ca08bc171885b10ae1fdc302865f21c61bc43cb861b0c550096012856d85c61fda012c02502370b9442d402582d6009400a856d0c121f4c30b82dd0235186e24188528c2f16940e681cb0eea09dc4258293108d1826228856c8ba307342e4c11304ed15b642c85a702cf0b74423402382ce008a269c3952159133683787fc898b069c3d4449f802e183c809449d8342438c24186f70eae03f2238c24d05990c567ea8c1686272fec542848117dd0c4612285b7211908ce0218088842b005c30b861b1d7d068e0fb8748804f069c0d281a312c5008e0e6861d0599007e228808a802f008c228821506ba007c2628311099a005c189808b004e14dc3c74027804e1fac10a86bd07a61f9a10ac0270ada1f842288022804f0c5401184d3004e13341198255093a176c10a86951ef1085610a8233846611c424f8860846717442b6847104661c9415785c9106d17462b684710c1208cc392865d055e20da119c4c5099a0c0411985370ba11976189856d08e204dc39282af107e209461d83d320591826304849f0e49182623882330e2e20fa2e8c0230bb6133434a87250cee17fc1388f788b930f7c43a447180461134238456d889a008a24fc299055e206a24ec49d102e0a4c40d449d85520a74431447188e2415400f8017026e021c26284cd093a1c94117853721aa1314266822f0a6e007c00b8137010e0c44189878f104912762389055026e008c1808299055e08d43d88825103604840c9867f07ae40b2238c1370d061a5418082af205a1ec41eb8824862f0dbc7a9431585aa1f8c10ac2af054a205a090c5db051903f633084ac80db395c72f83611ce1008e011806d0e56231a059c0fd0c11008e011806d0e56230a011c0b300da008c1f0872b0f79008e0598023089e1eec1ed83e5024102ce036802306260c542278fd90e5622ba011c06d0166009c00f80230622005c18a872904290bce33386a2816701b405982b305c21c92059c0b300da1cac43440b3855a02cc013801f00460c4400b8315075e0852059c2ad00da009c00f8023002e201a036c06d016621e447782f3055a1fc2179c06d089e23a417988bc80db02cc0368471089e127426984c50b92127c2d3856d062e0f6c1f283e10243048445c431786220c4c18b87ba8adb0c4418983151fb20ecc457449f80da11c4227849d11760c4c18a83e107a61f247ec88d0893b239c155883688e301b4059849d10860ab43e8431788e22822036c4d3098a02cc2e4839b093e113c438886700da212434183d310d501b6223886d0942113c433887100da174432e87b9062e)) (q (ReplayFast.packedGroup 6 0x17b40b98cbc84c70b0c31382631a650b0e13187af083e34e2131c7af083e1e843d78421083e02d4196832504c604dc22882c319fe099c071910703ea41246ab42c38c4e1e043d487ae84c702d43d7832508f60644210818902fa107c19781970ca233cc8b88b5f051a1f5472687af0842107c25282c304a6098a3eac0b508f6129425484d10fa70eac1da42c38586120c23e8a608fa309a46a4433d9f6a1c1c37580e106791f3609d8c8a867b163c65b84e71f6a0cf438682a121ed117622e80df0a8e09c412947cb9a46450c66447c98f62129c09b813b08aa0e1463947c784f603aa3e2c23101191f0e2758267223d1f063e082a9054628023e0c9bf054a2b623dfc5070a6d1ef625384a9153e2a823ddc4c921151ee611882328f6f1edc63945a988fa2952189c4a5062616a423f847d15151ede1af836718e11ed625284a704c61a342b38ce88f63129c254837901211ebe6b980b48387070c3d4c42119f1070e18581c309ca10842048cff199a33a431384ff0b1a334c2a18fc68f470cdc615474f8b1a163c3a78d228f4313942748df88f3743e43bd4795894e12946bd868d1ba51b6e05a832504da00ec36d81d3220e1b2c09b87630812129c8a08cac8eb311ec69c8d17192e002407d8759085a1d3e51b8d108a97137464d452f98da066c6b7433d9f6a00f419e4223844608d2027c1330202013c0cd45158a2a332205ac7af0e9e0bb429780b50f6a12943cd84510a951d3e05a847b0c96190c3d88794816b1ed425287a10f2a0b943d480b50f5e0a9c3a747a18f6a1ebc25282e305da1e8429782a70f451ed63d78b530f6e1ed44bf47b7845a1eda3dac7af16a61ed411787b7975a0a8c57e47b589521ece60183dd18291ec62dd86388f5f0ba417387948f533fb4538479b894a0aa43cd421184222ec450182ad16791e964c2847d12f9014e02580528f47436460f47a1975611f45d9479b960611f457d454b8a9628823cac4a50efb1df460c8c0d09022a423bec77d152e11f4547477d88fe120c609452f894a14bc5ac474f894a26522b3cdd904da348a131c56719fe33241318cd68acf159c6be82611a711d0e025804d00a51cde26d84df1a711cce2c6858f1b161c9651b8d6e8b3711a42cd45bf8e661c922d9c5bf0b6609fa395c32517f50b16135813b058914be5a88b528587298c2408b62804b005401288130a5e0b9c17482dd0fe6211440f8c490e021bec4148737211e0e241ca907d106500961618015045e1cac14782a5039a072c01242c3802a0b0a39bc8350f5e0f84411452f8e6e1d0c1ed852e8e87005441a4737802a1eba39ac01510511cae00a881e8a5f0054417406780ce2a62294c52f0a5209fa258c4b102f91ba630b817c8dc306dc0be4693818e00a2342c3dd1ac91876273915f0b5515ae32786410bfd14262849188802f005c2b54145802e0512233c01708cd0d0e00b8342827f005c09f4617802e4252307c0170c1d175e00b85d68c13005c43b45ad802e3afa2adc0170d25156600b868489ef005c8724159802e056226ac01721ad133600b8b448963005c8504429802e411a1e0c017200d0af600b8f9e825f005c0974029802e00a213fc01709a9076631384b082a309ac3b186af2021035e2d684b70f29008e8a9916707d900560ec81cd0396035c0118f0504fe0054118822d01ca3c0c2c0888911d641140ee401581ae0764011827f02a2005415a82b1057a0b743a7885e857b07340e5860910f9005600e81cb002a22343e38737010a1fb40378e2282a3035c13f825905561d3c446402381ae0544011827f85220a7c14b839b05ba22aa0a8c0d703b207340e580cd046203941018e9b1e723cdc7a3803704b613940ea910b2255008e0ec80230426073400e81cb002a05443a7904504b20b740428235229e15fc27282011c7237fc374906482a3035c446815105ba0aac42f415181ae2234158887c81af07640118213039a00740e580150eea035c15e827f0402080c21481511d2e37fc1e08e9a8853008c10981cd003a072c00a8f3b1c823d1c1e0c25b0112217c29882dd04690af60ec8023046208b4444887d05460abc42f87d905ce133437e86df0bb2220c44290030c3909fe0ec80230426072c3da87a110fa08d415787d90e6a1e8c43f80711c4505460ec81cd03960544134826704b63cf47658881085210ac1dc415189ca00dc42f906505d20b9c16e82d50d9a1b2444887fd10fa21ec35286d918921bf43788b6b0782008c10982350afe3ef206bc0d705220a7414b8151046208b445387dd114a0f7c1ec889b200622820a8c7b305ba1eda06bc5e9052203340ec801d0396005406b8e891d3a08041018dff1d3602241c1835d1d3200fc894916e81af00ac1488023016203340ec82f7039a00740e5801501aa035c27b80390ab6138c0a88ef91df6388c2a1808906ba15643cd87070e163e9436c910d1f7a181415e85650cbe09fc627415189c600e40ec8023003a072c00a906502a21b3471c870f01120d74190455b803a072c00a8f051c8213ac8b780890d9a0d74387855889ef0a440ec801d039600542ad84f71e0a39047a0820301120e0c7a3455b803a072c00a8ef91c723cd4101808907063cda27bc02b03b2008c00e81cb002a150c0a88e231dfa02241bb838306ba3bfc781858109b213da0a8c54305ee) (ReplayFast.packedGroup 6 0x132c26185368063024c6ae4005800a02d4638805304ca008c64584e90062098a056c01f020d014e00282650012015401f82c28063002402a841b0012015420c800900aa1074002835d032e190c25381890ca2053422a85ff0f621eda002c265003e002402a81970c86129c0c4865100620804011800506ba107420c8407029a11542f485ff0f62014c27490fd0e6616341b18da4800b008c1328201003e002402a841d0832041c66e8d9f02760994100801f020e002402a84e921d2070c0028743009a441c0998459015a109c670426598ca002402a830b009e04ec20c85e9003e345c13281330f6217ec68d8d3906c61d3c7d0430b80120154185841d19910c2e632801f001201540cb84a7031203ec09d814d0046115469c8419080e0d7468b90371a450b0e20c8c7084cb007c00480551a2e13741b790631a46103c51b8d3902d63442131c01f1a01078e2618534838700c40fb843082d7139c0b5419b87b62b720c8c5d50989033e184830b1b0102d6004841900a901e62c081e2809f013c66440539916367c1b18db4803f002402a8023083a007a027c009083a0152011c0090836015200fc01f1a7209ac664401f84ce09a467f40098046108c0118079003e002409b8133094e1cdc210840d08aa0d74029804f1a2e348c69c858d068d013e0298009026e008c03c84a708aa0d742068421003e04cc39b80b90406447c6cf8d8b0bde1634027852280a7002409b802300f2129c22a835d0842007c099873701720aa415685230ed61c3c18d8d1704d2367a027c01f02661cdc3b587690e1e1d8c18d8ca11b3d008e0048137009e008c51b83ef003e194432185ff02661ed413b8737092e0e6c2f78d390812447c6cf404f8012007c20b813b026602e408081fd083e013c14982a100a61bb405a8d171b0200ec1b28ff8816b007c09984dd0a96447c38491011a35014e00f813318e212ac632404f883e007c099810103fa002420b813b009e345c63884df08b61bb436287731b01013e027801f026604040fe8009082e04ec26e854b223e1c1c63286d10dda079468d404f883e007c099810103fa105c00480b904ce0ab468b854b06d61052004c01f001210cc3288197003e002408081d7051a04cc02781f909be116c13391070d9a037c35884b50a8e167422e4009803e04cc02784df08f6014c101800901f6099c643842d223e1c92004c04f003e105c00480b504d2330a05ac01f0266013c10180530ca2190c2ff84df094a447c6cf85ef0736044c08b89b1147e11fc5224053803e108420b8133009e137c10182670d2a1b34358800302e61b6c661404f809e007c0998d17083e34e43a78c97001205cc18f826b090e1e22027c04f007a014a027c01f026613740278fbf0e1a1d8c0678c65086a346c1b081910202108c05a4191803e04cc3218651094a17fc69c85ef0e9e2fcc5fc847d1f2505ae132905a819f0d7400f831900a603ec05a81010eb102d60278c65003e04cc26e8fbf0e121d9c38886b30e0e1b4405c81fd0a4617bc3768d391a36102c0f282950f95014e00f8009192d013e05a80cf064a014c68b8033009d014e00f80b5019e0c941ae8053082e00c4027816b009643a41df416b88b2040402690e91b3d013e00f8133040e033c1ae80b9009e066c25d90e70e2217bc0b540cf803e014c20b8079094e11540898421084604cc05c8207019e06442f782690976345a0c8c01f00a6105c21084230266367c69c836f033600cc4ef871102d72a7434e9136819f007c0998207073617bc6cf8d3906de041a03cc01f0c86194421185fe80a7007c321865101f606440e1805302d6102c2ff4053816a0c941ae80fb0322070c51b802f00d6007c09980530d321a7435787110a5e038412e810480a7081c0178079019e014a0b5c0fb02d5070e0c4819700d6053400f8023009e107c6c541918312065c03580fb029a007c23d81910ca21294131816b0b5e070a131c01f026603ec0c4819700d605341f7802301c602d4192845f009e345a0b5c189032e01ac0a684a708a9008e00f80b508f6190c25386510bfe438422a401f803e1ebc210826300460b0c642402382d61ebc20f8421003e098c189858d016a0c942538189032e053422a85e907da1e2435280230276334c8058c90804705ac2c680b50f5e0c942538189032e108400f814d08aa17a40118c6a86271f3467f42c3827633e2131c7af083e190c325847b0c7206240cb8421003e05340c884a5038705f40c0416b8312065c3d78421003e0534204841f016a0c943d8847b0c96190c25384a91b4a33a463c813b02d618e45198a3b066e28720b5c7af0812107c6ec86271ba5007e3d78409003e348c28a801f816a1ebc192832f065a007c2048421083e1ec40b58db519c236946a2826b0076098c0fa83c682d702d43d78325065e0cb400f81c30626098c0b582c2862700ec3d78409083e159c6ec8d4b1ba613a40fa862703a61b2436c83c31ac1070e05a87af064a0cbc196801f083e070a00fc05d003e41220b5c7af083e190c325847b0c7202d4192816b1ad6099c2a19077198505ae07184a90b1a09b42f6879902d61e0c189873106620fec23f87a28a2b1ebc20f86430c9611ec31c82630f5e108405a83250f6211ec0c481911a3605f428a87bd06250b0e13187af0842107c6fc8cf91a66))))) (q (q (q (ReplayFast.packedGroup 6 0x15d62ba916a80cf3e6403347238b76462a38eca5b149a0a6c527470d8c8a195c2c447098c7e4612376c41f070d151613885448db7270c58482b315b9147e6d0851e88d70eac23583b886c70d8c19942c5805e0b1235fc2b5055e29ea35dc2b5055e2e92357caeb08cb2e6c60d829708ca2df2080c2fd04fe175c0808f788d3b451c50544fb936e26f415389cc80cf019c1cd82b109f51a665658ae905362c7a2f3c5030bcd1a365cd82a717b51a2608085ac8cb3175c1454195830e06540a64651820209da325c4e709d63f0c79944cd817a13322a8c6470aa1190e2418a748aa315442eb4639986e38b478f435b800a0d6a31ac3990da9188603281ec8bdb18c42f6461d8c8e0b1c145419b8336246a30cc2991595178604b81f28827104c2f0827e8a47148c5e4461187b62ea22f9cb81052a2fe20d6c1ad11f117b631a80228bd705ec0e045d78bc6177c13f45b18a9e008a2d7c5a10c3d16ae5b882951749167e5ef845486c710641da40af9b7a02bc72d83611cc50c5e7198363062e391a1b1c36106c6392a2c7c4450489159e71a83711e5d157659c83d312bd152e323863d0bfd01562eb80548a930f845a045478286052c00f452f86861162291c29516e912e625c90ea8a1314243664515827e11d2284c0350d621a947e644ff84f20792262c5490d5512ee69e81ce896b13a401d8688896305cc272800089573f440ec44a98c4e0f1a24fc58d21e911e680d894682c710640b143bf8202094a164d08d08ca140c29c4163859208c416480db02c60efc05c84ef070614dc264801917c235443e9446f87aa0f4c620443587aa2a6a1dfc18f09de0e0c22e84350c8e140c11083be88bb16146964435831e0e0c21a863d0b0e088429d4435831e058c00c8be1004610d41da84598a9e0eaa21ac18f004611bc1da42c9870612a48ae816300ba010c27785390a061d9400d82c904ae02340a58421083e09dc21a819705f211e420b849f08b910d620f8421070612a48ae816300ba010c27785390a061d9400d82c904ae09dc8c784350b0a161c00c8be10e3a12ac22c86130fa512ae310861f045e057417742c9870602340a5804309de12a429c84350b0e0bec09e82c9032d12a61c184a788a2023224fc3e107a6255414b895e88f311e4243849f052e129648e83db15d9127e4a883db16fd121e80c895a88f32bc44b98b81052e297a22ec45d12ae0a444a3445d87ae28a41488b5a88b3116422e8c2b07ae267222ec3e1132111664bc8be907b61caa21ac38307a2023210ac2fb042a008a076c03501da45fa219c0e308f110c609f839d013d109e011863905f60bba0b1c3830086022c0b183d188a214ea0b1c3830f71057e0b1815f00510e362778383071a010c1e8441792420f5c1f08b04882b02741d4440f830a252a1f6c2fd0252007a1e8c0f722f10f061e083d1123a2bc407b85b087a30f7c1ea892501ee2c121e0caf3162a249c1e980f7160d0aee1cf861905760f421dfc4ef070614e21d2c4eb1c250e2e12f87c680cb0194030801e868f06347fb8f950aee0f3a19ec3d912050cde01a81731f650cc606d801e825f04bc08a898c863b03247d741658c0a059218dc3a7074a153c23a431381ea13da033cf9915620e6c14d8ab2800b0014033430b800a1422178c00509610b0e002849e84cb00148c640c3800a030a110c0050ab9070e00282f0833b00143914197800a405a0b5c0051e9d054600289a2827b00145fa4133800a404a080c0050b3d03860028b82817300147dd40ad800a0882054c0050c21025e002903080ab00141e0404f800a17ca018c0051fc9008e0028658803f00140ce4009805e035488d4005800a070c02740058046007c018803d032e0c7438886cf000a37e466190651a710016004800500aa1e52002c4a7094a001400486bb00ab00c42738197007a0c8438386eb003e163c0b580e10bd60a847d04005800a002601884e7032e00f4190870d015a038c2c68150800b00140048055080e3582002c03109ce065c01e83210e161b6438886a70952001405c80931f7a15fc05480cd012d02e60568031007a04cc09e870b0db202e40fc803109ba342c1318d32817300c401e8133027a1c2c36c84dd020202e46fc8d6b04c716047de40b9806200f4099813d0e1a1d8c2f7831f0b1a00c401e8133027a1c243b384dd0172065c00f851f0c3a16042c78794838700c400f8d48815b065c018803d015a070c09984dd0641070e0cb81c2815b065c0e180ad0e121d9c13282630266317c69942658dda0012131c0ad1a35070e002838509522bc457683d907b62bcc118891c832f00c401e8005003e129c25284a906ba0d7c1b585cd0266008c6da84e71f6a0cf4388870d1ae21acc3b1868d1b4a038c2c681050b5617a43e440ad8062001400f84a709521ddc366870f015a0d741af85cd00463ed46da40ad815a00c20c4c05d210d02d6603898307b6305a018c0b50061033e11887048063001437680cf0046367c3998d5d1b32150c0188385026602e41c58771193100c66cc80231b3e13846ae84a9006203344b6857f1f7a065c3b84031994e00c46cc801f0312345a0cbcd5d1b32150c0118d9f09c2071c65380050dda360406787331f4a1afc10784f509fe084c8458d428313419401b8760820f2d2c5a483d907b62d34118893c80a7) (q (ReplayFast.packedGroup 6 0x8fc2a6819322ae027a0e2c22f012208bc0cd8585046200942fa821505d21a24266822f04b2002c184820b038a1e8439b82e7176e03f423d83b90b2503f62bf8fe904fe03f242ec35f1cc91a260cd8585045e1a242c9485b836203f2344c231004a19d42fa85fb07720ecc20e854d0d1209da40bc54310a5197632e8a69134e0a8453d480b8a8611823eec09b0751066e0cd822f0b3e1e1a243c4871741129620b84a4833708bc27d819b21aa08bc38482e905ce0b5488a83b908f61e1c34e82891fd208dc3ee4651874200a22e2c193013d149e5d68e61182d00be18780e3005d100e2018996833708bc0cd87272229066e117819b222909fe2e28acc833708bc29685270b0e1614118802509f61e1c34e82fd07720ba416a83b308f6107420d827f04ee08dc0cd87f30ca20abc35f82b5172e12745e8465187b62142149c293102e202a13fc3b9072e107420d865104fd21662a18ef903f638923c4cfff0f11215e2408c388b53120c2d4485584522e222dac5b50b8609fa429c4e5229a07523f9c853055e1fca429c8f90562241a428c7d714091fe63fc826904be389a3fcce5104b638da149c293101516664278ad9156a0a9c57a44ab95fa0f8448f429d89ca12ac0e84091853a166487d406380c6024230ccb1715c60a9c55c4169803605a2266c4cd0ff218621abc0970f6d0d4e1ab8352894b129457845338a6624a20cdcfe90335213e3d88ba505562cea426c5d50719212e351909d20f921261e780c7210d0d562eb828c86a72f7c1a983550a1a0a322e9cae90ba62f42423c8f312520acc48d4169803205a403248258bae0a2240acf790d1d134e2698e3103ea38f2269c20103f63c0214ac48b09a50a4e14989cd052a26e2149c2ad052516662cc8824853b205414e89d9052e275a14ec2af053a2cc2422c1f51c1d210e09681209083421c00d823e8b6316c424b8a1b0556276a2d8c5b115e920fe2828536906f03d412a4817892e0aac40b44698ab60f2222cc3b9076611a422c48339ede3524795483187be2832237c46f185e0f7c615482f8f960752416c349072e09fa0bdc17b02f2007a414c1f520e1148619e83e50a4115463278550903f12fc830480b8736202c1cd8ab1054226da07ac0f301e91f3e42087cf0566207a412c9b9051e26f2370c15d0dc1202e15a880a8dc3123c37045b1956a0ab44df45998552166228ec5b10a39206e2a683a288771a9c21d47fb96a60f7c5aa451d93ba0abc59e45178ff6147457f8517160120662a683a8902f0a444fa4293892e0a4c564481585520a8c14889e8902719c42ff47e38c9e190488145b185520a8c501454d8a9a16c23d9c7e30f6520465758aff07be2bf21e9d121142a28bc1e98a42901f45ac07b47e39fea26041ed8c04886b3e3c21a47d39b2640144a083d9128d05160a2856a8f830d7c77247258822058a2cbc7d30f821f8c59d44fb8e4a13ec2cb82b31ef5165e2cb8ae6877b0f7c1de480d82d6178219ec905067a23fa405c29f13ad202647e8a2507ca288a403cb55127e0f945a947cb807e1f2a3fcc2af052e27da30cc619099907762f1908a83b7076c4e587f915c9076e0ee81da900b13242608536900733cc5af86089003306c575403d807200f23e5c037007639fa3d9c7b312fd1a167e4879c886b41a45eb41e38996078a0f0c1e1150a10d455245938f962b0a1c7cd690b2635a4342838e8fff156c1e747fd95fe247c1f28afc8ff72bac5ed851917b10e4e01c83928ff30acc58d46bb8d7645623d5d00d012d13660099034842b19d410a426389b2098a1fec4e5078509462d08250871b069c3d542bb8aee0aea0b1c38d02c50fe61be83f8812f075c04b402f805e0ff22afc4970abd13567b484d48fef0f6c50f47f592ba18445d647f3856a259a3f8c013032d11ae23583b28fdf0ecc1d587ed89160ee215cc2b904ed1f2e7ee87ca8fd71f9c3f4ca0b16820aa457147e78fce0a9415189c88fcf27841578ab88fc70abc4ed47d585163da415e469d8d3a1f5232cc65903960a1a3f0c7e10fc60a9c3d88b008fc72b6c1558bb08fc32adc3d88b3c8fbb26f45668a4f093a2ba23ecc2b3149d1f5e15882af14611a7634e82af056a2f223eacae3162e0acc4e447d38f822ad23e6c287051a07342eb46099ed218222d5c5ab051e3ee207ac0f5003d1f2e501829713d91f2633a85fe8f8f120c5ee44cd899a284230cc619139d1ef6544829514d5104e209802284a30b1c12847b780ca07c23dacb89070d1ec615182b107351ebe0db80dc8f5335347de47a38222042c01445718ae205123d0c20b03f607d4630479986ce3c5a3cac3ed09ef027427b415f85f6057a3c4ce3b03ea38a23c1c4550bca29b23bbc41b07711dce2b785710b6615aa214cfab08511da60eb81ef012f082c04b4429917e10a23b2c58916f22f9a3b0c63d0c92162235dc6bb14020ac450d452f83e20064297475995ee2bc42418a5082bf022c0af8546813f062c04f82bc8e9f108c8b644dd89f2137220ac13f0829086e05d821a899b2ba414e8b7a82a306dc7f99059016e03740a884cc8e8702dc370473793922b8c14c8ac486b702dc7f9900106b5147e12387ac89bb137428f403d807a39f2392c4970e4a0a8c1558a0e8e4b1c941cd441180861042399c1fd04063bf2395c1f51e911c9615a82b113b1) (ReplayFast.packedGroup 6 0x34b42768053219a083420e82b9097708b403d809089331c0c836444182e612ea209cab907c2245a1f6c0130036022207cc18d01f1011e195804687cf13bc199431395260f7c548424197462a1c5f8824117fd077614381dd0f5906ee185835882f3080c1008e5882bf192c7fe415995663fa455c414d813a0e9a074cb431fd22da2041c413088101ee074807b029a020c0ac8179098d020e07481bb00f60364118808308a214ec0a182e3029a0fb40af801e859b08c4408407b81d201ec0dd82cd01b20fb2166c22d01d20364074807b0462020c228853b029a151c0afc00b046216fc3a58d2f1a56160456340e987ce057c0a680e882bf4164825407f83ea3cfa03dc22d00fe062c03d845104b202dc041818f031a053411882e902be1cd42ac415f8a761df424c8517106501fe03d80b7029a0ee41d9841b013a174418985c880f7114405b808300fe01ec0c6814d02be42643f0415f85de057c1668066898f0ee439a43e7889e06ec1e5c231200210d20a6c3cb0376053403d807f0106043c20c86e9002a1e6441a414d821e053420c898c8797220406c808307ce34ec25f823110fa111c1e584250cae16fc44143cb9102020c69d84c7098212fc118807f00f6111c2a38425079610d21f3c41f08421eec13b82d5045a174412c88810832111c228832d0462020c43e807f037603641138363104615f41f385bf09ee151a2bec2490f290f9e041807f00f606ec09b82310afa0e6401480df01ea17341f388728b9b33ac6578de1195234922bec231019a17341e0857d0ca9208e0a18d510ab11eee20f88810832111c19687bb039a020c03f807b01b208b40af882300fe073403d808302be08c443e81bb06c60bbc34588830b7e218c07a8794910708c406683c090470c4485f83588f7722041968451028608b41138067208a1eec32c479990460f7c41d43e78f320f7c1f38a58910306ec82c814c8ef33f143bc414d8842053243ec4ef10f921fe79581f51e8521f641f81628f332bbc23f8a5087cf11fc58841ad87ce06b20d4c3e70f3206a44b140f9832603e4349482b8902120c587479987ce06b450546438c8629f21eec7991a3a0f941ee41ad836206b21dfc82b077d21ee241898483d707ac26a47a58f4a25fa43cc9f122c103f607e8e71040638c21a4c3490ffd21de04d87fe891f0e1c5c480308807123c2014875804a08c4462483b804a08c441d479583761e52297c1cb0a5d21ce897913c8fe71fcc5538aa908fa2a8a438c0d50cfd0d2e1a58850897700dc25d486f822a043401447f38fe6120c23f8c3c90db035471b45df8996177c7bc44138c7e104a3dac7b521a921ae4da8aaf05662aaa434c1b11cd1219e1588865853e253a431c0f5049d21861a485790791217e7fd895c8b57211c2d5441580ba08ca1e5c18d082a0f2a3d5c3cd17121eaa42cc85923022d7242dc6930ab61b5242cc94107aa25223f8cdb10fe2093a3e0c3df1759179e1b587c089b7004c6e041df8bce077c78e84db1e31215e69281731989214634983ce908f211c4a483e116d1211e1f183df128d20ae17d824e8c6b00a434986348f3325943cc8962904f298c48683e514c91fce42b8c428faf2c7c58b848314b51eae1e583c9018e43023ccc3d907ca257a3c4cbff17f60f645f4475987c20f7c493471d923a2bc41f28af287bb0f745da433d867a28b41ee8a4287d7038c18783ea8d3315943ae4693818a1a4a344ca831f222f6230fc0f503850fae04983ea8bff035463042cb803e0b2c41b45e783be13a426f8f728baf1eac0f845ab969a2d2c1f2893c8827191c3278653082513de07a84f68ae3043c81742079bfa081c7484523856226c2255c7d717720ad442840fd8402081c795403181fa114401841918b0a085207ec03101fa064411782e708c3019c13fc7092119064607e819104fe08bc1ae86730f1e2de4174835300cd09fe0c8822f04fe0ba42cc41918a46064423082310955064607e8031045e43540c84461845e148c07e803104621c241dc83b3211a11ec1c4913d0a661c7434c885b08c21d443ad83950e7e1c0c83e8c4915c1148e07e90d488c344f4299871d0d32216c3ad870307b6312456e4191889e064214dc1b5207605f2147c28f07362d0414d8b34851f148c14782a7171d067e2eb908c83232b643ac9154825b04b464040fd832203f411787e0832b12ac575419184b203f4018857f022637ec17482e705aa11842bf882715a22c0c4158b0115fa064452940fd877211ec13f822f046210746fd80fd0b320654118857f0f621184155896707c22f220cac5710c3103f61dc841d1bf600c40ca84950fda426422383b3071211ec13f915d231e08bc118857f04b20b5430f81330bce1e140cf84610b563fa4410881d01fa2ba22d5cae315a62c3c58b89250cd245f43a090908ae30f847f4891a88c3453c3c48d4910b211822a4c5ab07362ccc14d8b3a899b13343cc8e28899b0d7c1b68e2a84ff113c018419b8bde136c162412d902e31a204fc7f3108d00c613f812d013e066c33a8231004a00c20b5c549127504b6117809080631dd409085db025a17fc3568031058e15c40b543098ee612ca13fc19b013e08fe33a8231004a1dcc2c441c58cea08c401282150339027e0cd852b0a4a19d411880250b0a17d410a8229038a0bf40908101025a))) (q (q (ReplayFast.packedGroup 6 0x3a43c384fb096202ac51c866d013a0fc451f409d8de2128417a87870c1a3f9c11b809d0b8a0e242b6869c813b1e1c074801f051602742e587ab0d86158c25540ab80f6179438c813509aa08dc00f8793029e185c51f80bb1361023e03d808100fa036406d844d0aa212c427d823103b61e1c074808f137a02ac4e285e50e3204d426a8237003e1e4c0a78617138e268405dc60d20de432416040ab844e01ec226808f139a173c250823103b619944de80d90512075c25884fb0f0e092c435908b097e0d244e184f90bb20bac36f89a10dfa41ba047c07b010201f406c844d0512154417a81d7096213ec11881db0f0e154c5738665044e092c435908b097e0d2456e80bb0bb21b8c39d844315be173c09190dd04360fbc302860d15d22b84175813f011e293c34e847b0155154e0d582b3046201ec22681db0cda036414481d7096213ec3c38227049621ac84584bf06922c242ec86df0dfa0c0a2a8c07b0aa6154456b8acd056626ea2a9c07b0862154603d82d509f510c621882af056a2e5a218c9ff056227e21f8c43108b90ce61738a7a851301ec22691150512020403d844d0f0e13ec02b807d096200a411881db211e0e6434e83d909550a2603d844d09f60b542428339163e2b5c1138ae7046201ec0ed865f139a06ac18186fd0f0e2f7c58684a109f621ac2b28be30b960a2411b84bb05ce296a19cc08100f611343c384fb00ae01f42588029090a2f7c11881db01b219942a889bd15be2ba425085cf044e0b544358acd05ee1594302875d0e7a437421c85b7066a208440e878704f215542a99115184a2b7410d833903ca1b4c21886c107e22b822dbc6050cca2f8c3bf87970b0617bc3144551846201ec22681db0cca1e1c2428bdf0566271425085cf09f301ec4e784fb0462076c11382d510d626ec2b28be30dfa41bc17389a0896300543e7448580f6113417484fa8497092c2ef427d84fa2be222ec07b222910461f08b9a867f02d43fa82b1184d01e62e285510519018e02e804307020222024c20515d5000678a80491e7a00047b180631ca20dc40258e9f01aa18aa031c0011ec601e4031836b1eba010c1b28f5f010e3c540248f3d02923b7426f85dd1eca1b2436c82631e9901e678a833f00f1021e02f8377010d01e60248f3d00023d8c27c8f1503f2137c03c8f64867f00dc74f406380023d8c0318f5f00923cf478a81f91d3e2dbc7b24063867e018c7ae433f9e2a00047b180491e7a07e4807406380f600047b1806306e21044728408b8b6e0a22031c07b08223c5406680491e7a00047b18e51009618aa000c0491e7a018c7288f1503ee00047ae836d20e10006210800080c717f4000c08b00020cfc728868b1eba0dd4277850500a211742228062867f0004045805b0cde0cfc1d9400181163b740248f3d1e2a0004728805b067e1952000c0011dba012479e8f1503ee1a2c7ae83ad1d3e3d947b080d50961000676e80491e7a3c543378e5103ee1a2c7ae8e9f01aa3d94272800102e61212345c0491e7a012c78a8edd09d60db463d466f9dba012479e8f1517c219567ae816389d60e9438886cf0bb9022e7af808b1eba19547af8edd1e2a058c728836704ee099c1bf8ab48cab012479e8f1503ee058c728408b86be022a2eec1f508b5022e78a804910523cf2024c08b1ca2012474f408b811619547b18229044e3d9478a8fdf0cde0d741c18f5d21b61774383466f8a76414c04640498caa01247b145dd9f4a177474f46559eca022c7a682131d3e083c7d2877104c5022e0458f630caa16047b2465581163d8c78a820309be2e2474f8f5f18ce1b1c3b3836521e5192e2ed881281173a7c0c48e5100933c547b284e50116421c5c480491ebe080406a83671f9d022e7b28213203e3d32044c08900f6022a03bc0d520161a5c03b45fd80b645922eec213041e3d322e8c1730005173619f81628663036419845c9811a00c218bc317102e385a2e0c4ef0f7d0d4e1a991728787443c83c83c28b27304443f457d8712423a02dc23100b60df41fc84450a7509f603d823104fa0abc7db45598b82123227bc22d0f0d03a617c82fd0f0d016e118838500b603a429d807b044e062411685f50ab20b9c16a86af0b260a2411b857d102213dc15790d11fd115f611887c1175d156603d805b045a123228bca2307be2892246c51d15b627041528ab681d308c41c2853b0bfa17d42fd807b19e6016c06c80e9079e3f6432b868b091a2062074c231070a10d402dc231070a201403d8cf300b61c943f740b384ee3e8a02dc38500b500f63e5803c80b701ec39280d9079e08c469680530a763f6432b90cd0312417c06d805b0eea145c41b80e905b202cc1dc847b00f63fa43f340e98c92190462b40b380f602cc11687e881670ee423d905f045a01ec1188bb70cde12b43a986b70afa03a455989bd0166293a074c2310ab203a41ef8b3a8ab301ec11882a91062280228bc775046e0ee423d838900f608c41748247045a0b9c28b8bb70ab219bc25687510de217247f3857c8b932e541ef8b908afb08c45e083df173d15665c98a77177e17745e545179fd2131c27bc2af135e291c25d89fc898f2c645698a5709771e2c624405b80b6010406c83cf046234b4276805300f645c472684ba80b701ec04580d9079e195c06d80b900f61c941dc805b0462) (ReplayFast.packedGroup 6 0x2c2048421083e03ac03a85bf030e063c17e82f902fa3e5c32e819910ae04fc07480371bb6379c0968dc2833301d46498cb5191a32ac65f86950b1a2cbc18f413f80ea16fc42b817301d200dc678804d19ca04b60e985ef093d03ae03a9105001503a603a84df1be101d621b8075013b1064005407583a203ac012800b09de027410582fb0cae06640c782fd00ea0ccc34487050022004c2bf83cf0daa14141a483a90a7e134412b80e903ee04b46bc8cb91ace33d41308870825b068c10540e980ea027400584ef066600440cc86570e0a1b54012818f079e14141a483a90a7e074409f86890afe03ac6fd8c8101d2214a03ad14b05f60ed42bf818703a2063c0be813f01d637ec012809d0016193432b819905f21e8425283cf072e1414028837d05de09642d9812d039e02cc36691190d621a6c03a88171b9e378465c833719e901d61058c9d199e035403a41d18842002a0b1c13b0ba103ae0758d2e812b0c3404a823c81d703ac09fc24b001503ae0058c9318c2341c80586a70ef610640058d2522a6107c69a40e984ce316204ec00b0cae191404e837506ee451204ec6570016191404e837f228902760cc8657079e002c1c1870d001600a41f9400b813a01ec00586570c8a16248a5409d80160bf417c80e922720242005c00b027e13ac01f8163013a0bfc3d081d10d9a1c3c36286eb01d6311c8ad820b0e9e32fc64f838b081a32aa17fc2ff05f2016c11a40eb8016058c09f809d09d600fc21d81d10d8a1bac8ad820b1af209ec12d80eb081a373a21dc20b03ee452c02d8c80813b02740b1413f827e17f40b1413f82c6002c64985ff0072341c09f912b09ce10ea09fc03904160bec6308d071a6a012c049912b04e61a7c686813f1a3d058e005820b007a10dc8a5857f08ce11bc4058163199d11be005820b02c633d2233c00b1a0e202c697443780b63fca209c50710290fd65c4880e87e725b419287b2870f1a9421b40858052021210dd08106e2086a1a5c05f06ee022218ccb89210e0e1a15ec04305790b2e0188234827f0c3c09f401d803a0d2a15fc64d0595021e0218086835b018415f403d863200f20d4c1ad03510fc601487ae87df016c04643d780b615820d9c1b3176e01ec43443d590821a3a1a5c00f06950ef61ae88588597168416540d982a2036417a8f9b0c922d3a1d1c3950c350df600b918a86c30e342ea8b9086bf0ea443b83a2868b2f7423e8bd4867311bc3c442f5805208c41168b9d05ea01ec1e982af22910bd60148231045a2e74014823100f60f4c15782f506720f54582433984622c5217ac23107790a260da86e8843738741b58e1483af285c47d83e5143104ae5d083e5174501fe03f8f18813302642bc88610c36129a04cc5790daa064c1e483510a22186c43084c9097e133c1aa823307661a241178b7280ef1d6438e404d9d920264710804d1dc60a2403b40999dee013477184e301323bd4764803f03ae0d1203bc20120e1013610d837f043613bc09582f5009a086c04c8e2109de04ac0fd8338809b086c04c8e211d0e0d9c02680771dad0d267f5846686731efc76842f5907e3ba210dce871dee3bd476482031dea160476483f503af150c76b4171840a05c4363876706e2075a0fcc4e30f5104ae76b8ef70a8607e40958e210afe1d2476441f9825638841008ec882573b2404c8ef502560174768805f1dd215fc1b281f909be0fcc3b686cf18ce3a1a095c21b1dd204ac1c0821b1dd21ee4095421b9d0e0bd476480991dea0ce41ae821a867308c419c82331dc50ce617a874b1d910bd604c8ef51d9207e442a8ed082573b2477180991dea137c2bf836105ea04ac7f842f59d9202641018ef4857b0174044428986da0dac71080991de9094e02180888437137c63386c70ece3bdc0ebc4df0b023ea41fa412b8ed61c3c86d40999d92092c77184eb1dee3a1c04c8ed10312084c76b820f0dba3e94352870f0ee201f466090da8133016c15e837d011a0fe409583ed051202641e28cfb03ae0bd422585470b72457415c81f504a6086c20942f5849620a477142bd85120eec1258ee309d600fc77490cd06be062419086851da1026614487ab1da23bac1dd824b1dc63b5c04c87210d9e07d435042899dee092c7718ce31dd20d7c01f84eb06421c1c7d288291da206241098ed7041e3a1a125c05b0b99086e12d80008413260c47e82b312b907261ac83ce834311e41eb83e116b506460c2817c827f072489d40ab8fb2296a04ec20b03ae17f4047c421006102062fa819080fb00dc895406b8c86424a014c22d00f6113427d828903ae1544047802900d60ad403e84ab044e2c9c2ec86e708862ef4091833903423172035c08f046201ec22681db0052283c28c802b0cca1f7c3ed80d90512154417a81d7096213ec3c3806b044e092c4e8908b0aca12fc27a83490956110c2ec8a070dc61b7c37285cf0dae1dfc31d82090b06181430586070af500a603d844d011e0ac4157802913620b9c27d407d81b201f414490bb06460f3a014c08f056201ec22682af010201f406c80db01d21e1c11881db09f612c41448551015628e4250866d05ea41bc37e809d00520af426a86810b96178c51f908b0c1a1b0c2b18a3101770dec866409d846201ec22681db010201f406c80db0512154483787010df61bf404782b1055e)) (q (ReplayFast.packedGroup 6 0xa3c005835306b5002e4c6804300be0a2430b800b010d05c620f8409084210641b3836d02e207640758e6a83b3107c204842108320d9c1b681710b0207640758e6e83b307643bd80eb0d9e1d1470c436d9e4a3a947768f7f036a3e121b3c37309de14141f38539001e111487f429d853a2baa1adce8f1c5e3c9406a858117b208c44b543539c5e0dc4792429d86e21604735829d1cdd0d2e20f856708321024210831b06e23e247c18f8d03423bca18dce6d1c3e39ec0d08e7284a314cc433825085e3140c099429788123e1a128c92912ce0a5c4ac423b84763ef2047c21f22d50196047840e807309446d88064806700e4019803f1bf9084607a89991c190746108836d10b904b6118852d09de1722080c2e7020208bc27d41018b0a161c11880250a4a14ac178821505ce08a418d81010b0a08c401282150b0e0744421812c863708bc1148f7901210c4e43c873685e3176c11782e701210a3e189828f089e26aa147c28f05e10c4e53f8a9107c20c4c118891085e32a541788313089a29fa178c2f114fe08c448883e115210bc61788a8d04722a52178c23112220f6c54842cb8c1e0712147c2b514a5035e31380d683df07f4783410183de0f5408042738462009431a42238d9612dc34342119eda0d9c72e41f9883e10647c541a1807606820e6ce931d0a3ad46fd8ea7034312d436686b10d8a1cc413683c71f5a12047d9418f87c20d120c3c7a5132e0616488887b12fd041e2a4893707c20a3a07ac267031d03ce0d08106815b106c6008385083e17ec1f48503045e0ee40c340798b3a18dc31781cd079201e403d80ad0b8603cc2f282f10ab6102c1a940f38e461152056c63300f208c431780ad09da04f41a540ad80f200a4319863700f609c4317838b0dda0dcc0fc83b908860d6c182821080f3167413882db04aa0b94176807901ea070403c859d04e20b6c12a801b05ca0f24682823d083e18cc31780ad012e0a140f8821f05e102b684680310c9e088a03cc59d04e20b6c12a801304e60f24682818500f21e14227819680f318cc0c2859d04e20b6c12a80f30792341431780790c9e02b4146407985ca18dc20f859d04e20b6c12a801307f200843d383c91a0a073417882850b8601e418d83c5219a136416543f9883e18dc1dc43c984e20b6c888438b8c6e18bc39141eb8bb607aa1bec41f006101d6142850f03e6006c0e1402b805601d20bfc02b02fd0dde015869086eb00ac354435780561d7a178c6330c5e008a056c0ad05e10d1e29387f5016a0acc3fb88fc8207099c09d8102861304f429c41b582e61d1413685088133191c15f828a802b0c2400a83570b0a0b8c173851d0fc214c4232897b0a62128c1f68025036a112c04c41b5836a112c1fc41b5836a0d1c0fb849b03890c261ba822f06120b9c22887e086130dd400a8025061208bc1ba4309a22a0c242464375802a0d5e171823482a3254c5c283e5170d0056116801500f60b9c246401582a20054014807b06ae167c00a802900f6433c5af435782a201ec00a80290bb6433c4014151802a00a403d834913d60f7c43c4015845a01ec173851d002a05421a5c5fb0a690d2603d823116ee01ec11882af052e27ca199c7611fa508861bc837f01d20e14018406580ca0882198c5390c5e04f218fcf2302e63b0204cc099084a1852186c3c5047901fe399807e86170c2c0fa82031e8d0bfe17f81f504063a6a185cf2f03fa3c1217fce9103fa3a22005c00b066106ee00581ba85fb002c3db42fb80161fc217cc00b0c3d0bc600583568587002c41b4169801605a214fc00b103103d600580f482f7002c0bd427d80161532132c00b10350986005880c849b002c2f6423d8016151a110c00b0bc1082e005862080ab002c02a406580160192002c00b000907e6005830a83ef002c17841eb80160b0a0e8c00b04c9071600582208387002c0e1419d801606720cbc00b032d04f6005813c8267002c09940b9801602e2027c00b009d008e0058022803f002c00f404180822d7c014903e82870234228808d0286246c0128967231e07440e2886483a7002c33986130279074629d8967011a17f412581a30ae6111c4b183f90cce074421681d312c207ac249849512d20f244878389109507ae04685fd0496074421681d3088e0fe429d81a3231e128c1d4861483a7122c4ae41d1811a111c29d81a30ae607448ae896707da246c202829f129e4234323829512b907460d185070a760234223842501d107162768c0106a902a60058231004a3f4c05485b48347068c2ae84868347121c1f08b388333096c1338eda831f09a402640778e3a01dc49283e31629061e88a908d16e505de118827c827f143c0f540cf819e10d2096c00b0b0a0712076c013049a1f52075c043069503a62b990cd1091029e01c81f880df12043018153034a1c0437f86b90df61dbc0ba817716da118c81480e301d9000e0b9826d0d661a9c36780a7000601bc25a409d87460e548c3407585ee1a62005c09d0016107c210812d04ee04fc0748d51081204dc075807505d20b9c0c3818f0fe617bc6958cf10f0237220c7c0e9026e002c20f8421027e04b413b81870812349467587811b85061e03a85bf1a6a01346ea84b8825b002c210841f025904fe005841f04b21084096c64d0cae19140c3818f0ca60be40be842681d3) (ReplayFast.packedGroup 6 0x129a04ec02512da0e5404e832d075d02761ca81610d06216c19783b0800b0ba4001847b000a0e541d1809d02aa19242bc83ff08ee109405b4005846211ec17a83390906078408b87428007000c00280c102e208c41168e1105d20a945a340c1800608c41618003000a01ec11883df144a0a9417487fa800b0014001823101820f7c60e40c1800a1f1c53f4005800608c484480cf0182063c23d815d03220e8400280f70c92100c08a4005819e11ec0c78003018206440db815d000a0e841188185210a05f20c2c47b019e063c00180c1032222b40c241918daa19248414185836e057400280cf074205f643786e0822b06dc0fb862c8007063c067847b0d12000c3098573215a3f4c1cf80250b6a074c14e4003831e11ec0c283e117ba120c001828e821b21bc0be4003819e0094344800302ba15cc005810d022a0afc0c84115819e00943448003001604340ae8573032212fc0128003001604340ae824506a200c408a8161061a136a08ac15d1fd60454008898d03ee2af42dc81b901ba2df414c8b9a822b194442d410d8ae6043408a869310a20d0415f8351074221ba0c2c18f030a1a24067847b045e25741048117021e24fc15280dc8413002c0128003063a082415f431d82ba0c72104c20902ba1414205876108e9082600580250006057418e82bf0a0a14343e48abd04110c762b9819183220f3a15fc425048a00c2001c15d0ae60d3c1ff898908e6191c31e83a101e221bc1a6834307ee000c2cd418f863a0afc0c782310f490c761958231063e0f7c18e8c0e86570c7c1f0831d12f90c7e5ea831d88fe0bb414742c3845a384215fc34507be40720c1c18303260b0a15dc72b1e610a7e58b82bb053e1f5c15f8fe915cd0afe116892907ca08bc58d429f853e2c6c1ef8af520f62c0214fc29f16010aee15d892907c22bd43938b00857708c458d83df07b22bd458480290c590a7e1188929162e0f8483d8af4848715f483e40dd94460aec06e90d1057e3fa450140dd94460a7c121829f101206dc06080dc817302e404240dd94460a7c51283df01ba00a450942bf845a0a7c40442bb85760b9488a42bb889a284c28b829f845e0a7c2269114853f08c447e8a2307c2284a14ec42903fd0a26181906d010d07a625f84c903d22092019c05b094d00b60198c4d1c5200b4746426d81ee0bd201ac7cb1d1a00d475e4265a10e43042c4423b8bb61822102c6890c2a1c120ecc66308021f920e6cb8922c60f3a0dfc2f512d9066e1cb846882370afc09940898a0a046a042c0850111061e8658bfc82ef06cc0138a7682e301ec509413d8a420cf208dc379087d0356806813c818b19c438a40878cd2198c622400b806e033c01b800b083210240018573219a0f3c0c680c7010e0aec7f584750c7a2de40c684750c8e064c118802500062f8484385ad00ca29b2043c003001615cc1e78615006e1f7426484c10a9e021c0e28538810f00dc00580030c2a15cc1e787dd098234ec21080c503261d943848675081e29b201bc00b08321024001837f0656113422780871f5e185418e909f0326031406a87dd0eca13243848679006d035684f8231004a1d8428a4087889a002c024c231045e0cfa005c00b0d1210641c0837f089a113c3fe90c501fa0aac15a880705ce0ba48688a228017000c00580f70091002e001800b1fb20126116817680171064204800b070202dc32484750c82193c82c844d0006099414f90cd200215e40df80190c9e01ec01bc1f1051a1e1a005c4090832000c0678fd901ee193c3208649006e15dc20f856b001500de5f083e7016e004423a829e8017193c03d800308aa29b4898905919e60ea2004c4fb0c960242003c023058e0672001c41906ce1084204800b083e021c0018f871f06001c0758e6c800f3c9c1028f2709d23a9c01b8eef02e609b425a85130d9a001c1c3400386e6000c0ec8367048a0dcc005910906962baa001c3670842021c204800b083e10bc075800900063ac470482050399000e20f800b010e0dcc210842f01d60d9c00480031c3e39ec13680e30b1a131419b400380063e3406a874306a5000e00180491de5000e2c680e300061222004ce931d8e38d479980e30b1a0fec39c86a700123c3a06aceb5009a05cc14740878812002c1b9841f1d5a3cb47c58f810b1a10841b38ef11f12038c043842f07f61ce43678694810f038c1878f2d006e09140ec8f45223a39cc02584b50d8a04947ac400b86e6107c204842108320d9c00580cf05121a245bc8675010e0a741228455026e37ec34480cf16f219e433a83330ec205c406a81870c4e0c7c02684e501c608ec7598e0b02360dc4346910681ab066c88e835b01aa247a1adce311cea10cc70d429d8d120ccc3b0842f02e20a7418f819b1e5638c41a9c37101aa25aa18fc1870c4e21b474a429d8d1237ec0b883330ec20a740c38627009a038c11d8eb308be382a11dc04d09ca15fc0b980d50476393a14ec6890afe066c07a906510a6205c36284b70e620fec0718ed2833738147558e8303363aba043c373010e111c0ec428986e60d9c075823110220c8c86a41d99a7612fc212417184620ccc4c28bdd07c23062024c3710091002e1b38419084210241b9841f06da002c7478e81007603ac14e82051c05002e20f83730812108420c836706da160443a8171063e)))) (q (q (ReplayFast.packedGroup 6 0x13bc29c4151868614520a2c4e503a904c60ed869d07be1aea05ac1451439006605a838e802300640088084825b263c3e982ad027902d609e82b5131d02b620d80ad083e0ee2056c0b50bf602b429d41018f46103a056c0b507d2141c05640b58bf604041188221016a309c15a844f01b904062fd84ed208204e4072844f01ba06144128101218a0a840a841018bf613b4790837901ee0c5415a8af8813308bc88a40558a0e14e400bc2e505d2005c0e584c3098214a422784fa802f005c17282e90b3211442cb404f8bb61a3a00bc35d002e170400b80bf06ba005c29d867105da013c1228f9d17120ca4034850b04c20b9411382e9026a14ec22581c10131013e02a801b06ba005c174853b0bea014c16d804f04aa104c11390cd002e0ef202ac01705d2421c866804f044e0ef2027c1d104d2133200bc2e906ba015428380170b0a08bc3398229009e1a3c843813100360b6c0ce828b207a124c3f0404f80aa08a43478231004a07aa00bc231004a005c826856f009d03c6843804100321162032c50709e2040202ac231004a1614165823106ba0194277803107da04b42c28159004a015433980f10e2a111c20240f180ca13bc01885fd06ba16140ac842d05d21614126806509de04b41ae85850462009402a84bf006208c41ae83ed01e20b6c12a40f1a08a1cba032c35d0b0a056433983090a7214140b2863107720ed4210824b0c26191c8c78231004a0154174840900ca0eac0798021000e26b2032c5390a0a08c401287ff01e2019422a416586ba14e428286730612184c8c785850462009402a835f0409056633984ed009e0cc2056c0ad06f9013e11880250c1e013a00bc0172099015626584d1098601548ae4037864a00da0a2ca01097627ea086c1690bad017e02f81ba80c307b403081cc821319e45bc40ff830e25da062c9a70a46268205fc3d7070a0f4205ec0ff017e2c7458a80bd018a0a7c0848abb0b4e05941688ad4821303fc58a80bf163a02f441e883904b221341678ad481ff02f405f8b1d15ca41cc58a40d9864a07ba05eca59162a02f449383e115e61c9c3fe40cb8df6090a05fc0bf018b02f42268076817f02fc062844f1395031609b81db05c2157a05fcb15017a249c1f08af2817b032c05e8a59162a02fc8398b1c817f2c5405e8a59060201ec7f4847f162203140ed40bd95fe0bb458e883b092a02f41f880d8817b06dc0c680bd017e043206ccb1510763fa423e881101b22c42065c22d15c901660658059021208d4866898a8197016408480cb0ae612cc07f814504a103fe3c7835d00b202340a580cb219a15cc1e7818d0e12423417e84bf0f5a18e42c58149006a03fc133810903aa1b2436c86cb0dde07fc259857f030a28246d68195077211ec0c887ad046e09e409b8159056e0b9c28f8fe9098d065650486390f1e162c1ae8059011a052401a80ff04ce075436486d90afe36b40ca819184063dc47de8f5081971e3c1ae8059011a052c0c88197047a08a4065419180b225ec3c7835d00b2128c084846b0ade12cc20b8191218d05161f08872821308bc31c878f06ba0164046814901fe099c16e884681ff179c76f83651dc101663c7835d046206fc03d878f06ba45d407b85770af2051402c807b09ed016603d835d08aa1e3c5ef808f04d901065c480e8807f00fc1f083e3148500fe48283df120500067998041007e000412940418082052407a8d491ee9010602083d704063e32020c03f011a016c7c6900f1ee90006020804d00ba3d2c02f8f7d00b23ad412e8137047a07d407a800103f2092c0b9820701fe0a5a000c0f503ea01340af8f7508b604243628f870da2079413c827b0002168c15c8fe084bb017412e83d70615097675a8041009a00fc12e8f7503f205cc07a84091f0e399c1f7820684bb01043e1804c808301747a581f508421d2c7ba403f9e6600fc07a835d070227947ba403f829200fc7c683831eea0d7402088291e9500fe1c08f75007e057c1ae909707023dd410186a0840f139486f415d840e080c1008e06822b0454134815c84132f940b0817c83fb0ab414f41a58afe0c941c781ef034a2c3c1f28922834b069417281a503fa15fc1c782dd0e4e295c19281ef163220ac55c908f0c060e2483e873f0f2e40a410441fd8e4e0c941f2890b213224ac0fe908e8413113414f41fd871241f439f87510719069619281fd213206920fec57d07ca1c9c2bf8325071e2b8c52b81ef161e07dc84c8b1883ef31243a0907c83df122c29e41a58e4e423c1c4891b121606942bf838f072a248c48d890b125641f424c874682eb11ec118822d02ea3fa4572417587be0f64249866b00f608b45db80cd08f6122c0ba81f703de3fa452741f79fd22ba20f7c07b045a2edc245847b03d22b8425687510e7e090a0f4c47b1fd105d657b8a5115de2b640a9909b097a41ac38086b90df605d42fb907c83c30b9c5a0845115c60aac5e441dd883609da0e9d0bd211906e6313871a83230ac40d140758ae609ca01ec63f00e900d601e8034831f133c0f440338a6200ca043c66d010d03162dd80c4830b01e42a240ed804203b200ec01b003905f609481dc82e3091c1434161877e0a14003415d84be09ac75d41558576080c0f74117822e080c0fe8eb6822f3b140fa8ecc822b013412e800081830b340ca40b78462) (q (ReplayFast.packedGroup 6 0x5c0e04195802e24e20c8c0171299063600b893a8317005c4a14185802e251a0bac01711e905c600b891482d3005c48d415b802e23da0abc0171259051600b8930827f005c4844139802e266a098c01712b5049e00b89788243005c48e411f802e23ea088c017125d043e00b89648217005c4a44101802e249207fc017126903de00b890281d7005c48340e7802e243a072c01711e1036e00b8912819b005c4cf40c5802e24ca05cc01711f102d600b89628117005c4b3407b802e257203ac0171289017e00b8900804b005c012405b8f360ff2021c04303f6080475b4043908a3832014c185162616a45874017802e00a482c822d00ea0d74118805f00b6048402185c10fc601ec11880b901ee0f4a00bc02920b208b403a835d00be016c090804300b2141c00b405b86ba0314045401780b60ecc1c4822d005201d41ae805f20b208c40568537016a02f4045913507be0484066839515c6295c587801703ee2c6205ac05b005208c4116807506ba00b429b84d7015a0ee402f85e9018a010c2668407040200a40e884cd04d202d472d81450d961d8c19d8e54818b01ec18983df069102d601481d10fa2133202dc22d00b601d606280b500e90336014862c818b01d422680c500ea117403d869d019a0b9c1928029044e0ee43da8174819b01ec014869d0462076c335878720b202b417382d5176e02ac0668327077211ec0ba8431083a3fa425682770ea208dc37890e30ba50336072813920820d52062c48500e902d603d844d09f501d6014905900f61aec0b48597014a17e411b82e705d202d406282af00e903165d08a6f174e12745c840b9846203341e080f7055e2e72051c4ab0db5028686a80ad014202e471b40a184024492046c0290119013e0278412813b02b4384409585460a9c14f400d825200542b84005813a2a1c5fb81a7012a001417282dd17fe02845a64005800a3fbc04a4005800a02748bb800d01460ee406280bc81a33a0c09d8e04818b03f42e084d281470254116868881432fdc0028bf108fa180c2288d3f02b502761718095812a028404e8bd881432e8c5ff8bd917ee00145f8800d05ce0b645a68157173102760028bf117fe2e8c0068a8705be07da04acbf71746001417691771fd1003604e8bff001a01ec0148a19012a2e8c0628495036e0f2a04ac22d001b1a245fb8975036202745ff847b000a2fc424a8a87001a2e8c12081f7014212f40ec854109c20f6c7e0871f0721003604e8bff092a2a1c0028bf102a62fdc1128717013a2ffc4ba8495150e034405180a117ee0f6c0d88b29071a0bdc0028bf1092a2a1c0a98bf7013a2ffc330847b116a22dc3a887530dbe1cfc1bb876f20fa40cc073800d024e047c5f684471431003604a800d21da1c843c683910ad2086204ec49308f62fdc3448fe9032d0016002809d17ed00164ba822d17462fdc7f48005169a01ec1528a18813b0334540848b013903160d5866306061c043ab8a87071a2fda053c44d0b1d022e11880bd00f627ac1ef831280bf01ec06d405b86ba0642021c0290646416409040298086089c07f805b019a0bd41fa80eb0bd215ac1368c2303be017c014830b05fe01fc0aa8117072636b477c80c51e1900a603d80291fde017c2cb82e7008620041dc817515e1017e014804300f603fc02d80eb0ad609b47f78c230a96017c338822705ea0fd406680a707be0c4c3f5808b05aa0b9c11b8101098e2b8a080c30b05fe146c03f8155022e36b42ab80931e19029e02180ff00b603ac2b5826d1846089c17a83f50462033405e830b05fe01fc0aa8117014e0dac6d68f0c81d701ec0148fef01b708c4098404380f600a406d80ff00b603ac021818b04da193c2b58a6c816b02d44d440ff81fe01ec0148fef0ab2117207fc41f0eed03162c084dc802b005422782e704620fb407f82d9049e0054087812904620fb407f80c505ce1ab43d381d3082a10b207fc0b7002a0b9c1178067045205f2062c2e7016e08bc24a87e0802b1f14173822f002a08e427d40158f8a1c9c3e28231184e08bc1c2822905ce005425984fa802b023c00a40a9892602a2055c0c50d7e02aa063c7470df2438a009c6bb00f6015c009812b12b501d60eb8ace80af166412c86bb0afe08c45608013113a2e840d1817105d20b9c0ca8ba6804321545ef401b80f600942b98c25079e031c080401395821aec03d80250b3203fc0c690c70ae62f6c009800f00360d3c063917910a20d041228397033e0cb4018401380f6431c2b98075002600841f6810b00ae092409f840f0e32072203ac07b218e15cc5fc80750222111c0f283cf081e08cc0f483b883cb09141ac850d2119063635d807b01fe2b042cc82b1094a0304223818d06220914018908d00a21c220c6c171159e15cc03d8025219a30941e7818d018e1e8c207817d05d236e411b81d795ee12ec52841718252147c72981710e12073612280e881ff03fc15880768397043c14d406d80da3ddc1b7836880bf0dec011843d00bd06fe0c082b30fe500fe01f81d68377006c2228358833b25344a3847d1289065e1168ba280c34334030419591320d8453740b983ea390a021c04301710646060807b045a037411882af1c21000e0018fe8830f132c28389b28107463c0288082830b115c7eb85a908fe29720b4c07b13d50596277904882b3) (ReplayFast.packedGroup 6 0x5400683b90062141c0d6806502f50036006800b002e0bac2c3800f02b2006c16b80d48037002c02284ef002e003c0018491204a0ed41ce846d08aa04bc0124017845e08a400d800f0016463c01084550252005c27781650f99005e00580ad001a005c13b801b00060ba4007918f048e1fb42d78133050a00c41dc847b02ce0e2411b8057005200b45df80e717262f2c063907c805b131c1588c43187207dc553402987c23fa408d40218016003c0018bdf0bca059407881328017002c117801b801e06a402b400b805a002c173800c801700841178055001e006c117805700060164005818c8043006c010840722e5006e00d808d01120af413f401b801e01240278029045e015c00d813517be215403684470f05006e007800d045e000c02a8455003607a202ac00f00ae0914384908d02ed013e024804f03d10126006800f01fa0124027800f045e0632027c00321662de2024c7f305620ad403580c3030101160078048805b0ba4006c229005a013c0228283050a00340078003171236143c183b8808b00b4006800f0e321152016c00d001e0a4a006c22f04520034045802d009e003c001804500aa02b4211841f0836165440f840b16f240ec1db81f10ef227ba02ac08b005a01141778229009e0034007800300ce05942c2806900aa03c481d80b280cf00340078b79031901560b082c708e21da2022c00d008a013c00780670c5e01541994067809e000c04b80a9013a3f4a022c49300050036114800c805b000c24a802c801b013c5c486730c8218fc045800f0b0e0244022806701da00341774091801e1662022c059031a0f3c0fc8045081d022e027800f04620af404582291712062402c8598811715d433c822b0411013e027822f001e1c24045908d00cd022e117800f09f5013e0278031001e13bc1178107059213ea027c08b0496013c117800f0006015c30c83b907c211ec7f481688117003c046822f08c102261dc80028103106c2c9404f845e003c0cd87b1109e0aac5e483e10115012617881588067106c07e400f845e003a016c0150395003e00784b3005a003c0e8402d805a07a40d182a301e5003e2c2802d048217d40e281c1001e00cc018852b084214940db85f5015a19d400180490b5e09f40b3404984ee0122007c1c50a5614940168675009e08a4132852f001e0d8a027c5250a5607140db85f50382090404085af0452013a040c5f50cea000c13e83b280930454079402d8cea000c5bc80330a5614942b98241038a02040db802d076600c41cb80e900c216bc04480a4805b102433a800316f202b429585250ae6090403481c5010206dc2288167065e11141cb8399039a16bc11d80f9079e06ec0e182770121002e1d68614800708bc0058003222a1234298823e8017113c001c003029a1eac06740038092007405b814310aa000c07480488007012400e800b016e00c442a8049003a02dc00580c10afe08bc03d800317ae02bc151802d062d0306024801d0181053605b814280930124067409b8a1e422a024c1bf036606fc38480490cea09f41d3814d013606ba0dfc531009106ce06782290016123a0d7c23d002102de05b81af045e01ea0d7c003182e0ac457e41a990e60f840f5418d848606340f4419b8f6205020c6c2b10345028e04f869d07b6028a0bbc69d07c2027a0b5ca0b03c229da0a3c267088103be12c80ef0ff1050e005803080f701ec5d6841100f62eb4308801d044d05065a0816b167606341ed83e5167e00745a140e781ce29dc1f083db07ca29bc539801d14f104ae09481d282271304089403d8c9e00f2000c0011cf5040e100810282370e140a1411389a2066a06dc4e520ca088c83b4027804e06cc06d8176800f0c1c0034109860e042205ac3df0169042610f8160819304ac09840619f3a0182061c113095d029e065879e81330bdc0588374803b113c1108037003901061dc9114803b04240d485730b12196c3b081ff047200740208295219e02ac34e80a70c8612b43a8873f0131029e0df8fe8813315fc04c80c3014e174a061cbc3056a2b82053d07d07120eca04cc4fb04b228443ef87db109a0b544fc4041821208e488a401d8ae600740428573003a00c41148318802f10840348221045e14c4020841d0772005a034c0690bfa1084018841d014e0ee407480ce80d31084020841d07720262020c5fd084205040a380310a0e06bc3d580e90082088406482bf00d23e7406185e50e3208cc08d41af8842107422783b9019d036e0d780da807700ec02d4017802e0d1a0cec0170339020e00b84a6804b0094041403f802e00fa0a8c02502a104b600b812c8033005c00c41a5802e0692121c017218d066e012819a82ef005c0bb4241804a0b2a079c01701e5041e00b81068287005c0a141a3802e068a11ac01707e502060128080846700943d14231802e0fb20d4c017035103e601280f8845b005c1ee4227802e217a10cc017104d085600b85aa840f005c17d4205802e1a220fcc02510a107be00b8806827b005c09e4077802e01da0b5c01702d507b6012882c83d7005c12841e9802e129204fc017013d079600b87b283bf005c3e941d9802e13620ebc0170ff9074601287728393005c2f541c1804a0852097c025025d009e00b8026836f00941a141ab802e35da0d3c01712d9067e00b8234832f))) (q (q (ReplayFast.packedGroup 6 0x113c0078043003a0a44592404d85ba01a2025c06905ba001e094800b095e05f410680110462012c04d800680970b440954043955a017c0b8403b855e0602017ca0f1362292c25d89fe802f4334062400186fe1084056806b04b2030c1258409002e0134000802f1d2a382c01d8ea8805f030c056806b04b210842048017009a092c0218e371e0e3c440178f288087030c056806b04b210842048017009a000412580a11bf6073c36686a5008639bc8058f56808700ec72780930832051c73a403b89ca040a000c0011d6a3ccc7ad8f8707d63d2a00bc0c3084202b4024806b05aa10241258dfb04b201cc27481d50d8a1b3436586d10d621d8c20c8017229e0c6c01d80431dde3b3c76a830f0676012c2f4812500a2457406f8ee709fe095a021c13b02c61e047c0403b9d0a3a9c0d08eac802f1064061842100d61024039824b1bf6096400b803b00863a8c0688780808713a40ea86c90db21b2c3b180d6807737ec0218e8109523a0a00bc41901861084056804900d61024039824b1bf6096411b803b0086036c3138e1b002e3b4a01dc41901861084056804900d6102403982dd049637ec12c8237036a00ec7aa8e4902761e0201dc4e903aa1b3435286c51f4a00ec40b9009221a443c03e86230c4a0bdc2b284bb21c605b40b780b10dee1bd4379817f0dca0d5c08e84fd07c6172c146828116e1005e27481d50d921b6436686a50d8a3e9402d867f221a443c8a9801680e7108403582590186092c0398e351d263c147638f0f1e4e00be049802e80e710841258dfb00d6096403d8dfd1c1a01cc2c8407b89c2092c2108dfb00d6096403d8e7d1d163a3c162813b038e150c187858d01c617a4082815914561aaa03dc4e1049610846fd806b04b2030c03d8eb91d82106476186270e9a454a03dc4e100e601ec20c8f2280f701ec0e3809301c60c3c162813b0bd2041402886ab21de19f203dc4191e1501ce270862702e606e41e18f0880d713bc0358421015a01242658501001a0b1c0e2806c801b140c0c181868017107421083b9001a10841dc800f01ba002c2268216803b0074039800305620d7403b4073803a0d7403b82ab00e30b74007402d80e201cc00d4003805a1134001405d8552003a027c2d5001d00b60168003089e028a016c02d07ca000c227809e805b000c02e8bc9005a21cc15584490252003c6a080691776173c02e813702d601ec0458519018243341e6804f03da0c9c2f885a506f213ca027c0c1079a0e2403d9075177e1e4437d907d20f62f2a016cbc900ba0ad450540038006013c03f83e3005901fe1f0804f826202d4027406fa0123d4202ec05d15c50196173800e80bf0f9405e405d817a0f940b440599bea171c2108048803b032400e83e10049012613b8115001d0116007849703f900ce00583950111006e06e801b0057113401f401b806606ac019801b05d204fa00dc0eb0172006c015805f01ca01bc6244033806600ac02f801b01ca11fc07b403385ca04fc00d80330056017c072803f089a03ac02282cf001d011630180a7205100ce0ad82dd001e006c07282e5027e00ac02f860d007e032c3cf9029089a03aa015c0af005600fa018c2e9001d00ae06c80dc80370374393803e801f00ac018805d0cce0294059800f009206c406c87270886006c032803302a61a8c3aa875b0e760164227804480b30124091843901320cd48668058806300ac01840758022020a030c011011900ae015805d87361134059402b8166110c02e800f0166029406c8075030a00ac23f8727016d00ae059800f064a00ac394838900ba029406c8075030a01843a8873f212206541698fe90281018617982ed016d00ae02e800f0166029406c80750322180c0ce818b0b9e061433287271fd202dc0a080cb005608940ab405d8166017422780d480bb0f9415a8ab8806b064c0d6828c8033083c16e80d280230064047805d070202a41d9844f03b20dec008811301760e5403083cf00d2422c0c984bf099619646a38307012e18742eb40118152113c008838100320174042808f0772107422687ed0fde033426482dd05aa07c40d681f3039216f407081dc80331134227801906ba039c1c083850b1602a41dc841d006a01fc190870b0db21c4436787070e26045c185837b077603c420d815481e31d1407682631e061e7478f40ed8e5a3be2074c2671d99039e05e81a50153113c05480bb00d2024416e80dd0552003a06ac9e102ea0f9402240d3842601a2067cbfb024e0f9400240c987c60f7c09c400380060322002c003000900fe001803e819b000c09640198006006205fc003017d02f600180bc818f000c14440878006021a062c0030469030e00185c08183000c11640b780060862059c003042902be001813c80ef000c03b40538006014a054c00303c9029600181de8147000c0ed409d8006078a048c00303ad022e0018dde8113000c0d3406d800614ea035c0030a6d01a6001819e80cf000c33d40658006299202cc0031645015e00189d480ab000c524404f8006043a024c0030215011600189e28067000c5b0403180062da2016c003178d00a60018b2c804b000c06640218006031200ec003187d006e0018b64802f034c35a4015815a00ca007c00303dd0036227800b840a000e1178003089e000c00e844d0145000e001800b002e) (ReplayFast.packedGroup 5 0x2600880090066001401b802e8037084c00d400784b2084c003400d84b20032005c259001500d610982fc805f084c3da402b84b2081a013c2590b61008e1098be48043084c105401584b23412009c0131d6d003e0098f068013004400a82e9001e114c2dd8008801f00541748019001d00562268015003302540014015889a003c17380690006006413a8271089e00cc86a840b0f0e063c0f38059002a011c20d815100750066001808705ce0b54034802706061bf4378844f0066435410f821d003209bc3c3818f03ce016408c841d081a03f40a887f3056a060200cc03321aa065c0338049046e0be401e80e10046053c30082c10861004e01980190406096400940198066008400c8001015a31340af81d50d8a3e94007804d04263524010820100890066007804d0426006401940138026003a00cc02100560572009c00b0026045405681988027006420f8013001e002c07a402b8042080c1008e4b201239da00bc2af056200ba009c01905ba01a40158017006e004a00bc03506e6005a01ac035089609148668088806b0b740018033055e00fa015c0190002008435e8032803f0274226805280330064137800a8033006405682710b3a341400780790b4a008401580a100860c14183803905060a1400f80350052207a021c2a3000500ae015804320e100ae00c80ad005600ca021c019015a09c4007802104ce086a00cc01900860d7407a89e4803303d4007803302be20bc3628fa50031010e07a8042808b380472d820f1c89010e03b800f02be20bc36286cd1f4a1c3c1d28019840200847008e5b00323912015c1790043004403b802100560184012c451002500860158069000600841ae8203054602fc4f28213004900ae101806102920044118807104b201840fa825b04ce03d405683071d9a3b6c0478109041100967b8806f1d410086010807100c6000410181f504d203a42158154804300040018011057a01a410982a305fe0c2c804805a80270074009401b80d2006c0158021004900ae01982dd00ba00aa00dc043003617a401982b10042000a021c2b5006702f4048803302020f8c0d28af0806702f41f280bd07be06940904005844a0012014c2e300ea0b441728677044a0c1486a810d005211340444029a1aa1eac226803280430b74007804500420aac02a83e51489008605e801b07ca2722002c043009600140288b2b004201441f28028800b01a416e800f000a0aa44e94005889a00841f283e10009008602880ff028a00841ef844d022101460258051056a274a028c05107ca0ad400d4051856a015a025c04b009a014202dc0ed040607d479b405188a2)) (q (ReplayFast.packedGroup 3 0x6c154811f07ca285a005c0ef042100260388003800e00cc00182af000200fa003c451003a0004006806d0012052c00c82e505c6001400380230002033c00582d10f7a17cc03b802b09060204024400d8012002c000806d207600240008019000a06f4003802121aa01da004c071004a00060088009015a000400580168003005c004803300920004002801f04220b44182801503f6003401a801304d6003a00bc071000300bc0048001002e03ec2268065009e00c42278bb70006031c38086b90066000c0558431209e11ec0204017802e00be2268018802f002405680030062013c032844d009208dc22780170065) (ReplayFast.packedGroup 1 0x40038009000600740134003800600140008009000e00cc046802905a202b4029800b005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24987 : (runProg 6 (evenMask 217) (s24987,get4 s24987 0) p24987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h38 h40 h84 h86 h88 h94 h106 h108 h112
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24987 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4156 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z984 28),Z5002,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u106 Z2115 106),(R Z5791 u38 38),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3124,(R Z6721 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z180,(R Z4434 u38 38),Z180,Z180⟩,⟨Z1361,Z5149,Z1361,Z1361⟩,⟨Z2358,(R Z6022 u118 118),Z2358,Z2358⟩,⟨Z3320,(R Z6895 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R Z481 u42 42),Z4746,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1606,(R (R Z5283 u38 38) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2621 113),(R Z6170 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3618,(R Z7184 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z742 79),(R Z4873 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 Z1859 108),(R Z5613 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u40 Z2871 40),Z6536,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3830,(R Z7838 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4211 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1174,(R Z5024 u38 38),Z1174,Z1174⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5824 u112 112),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3177,Z6747,Z3177,Z3177⟩⟩,⟨⟨Z249,Z4522,Z249,Z249⟩,⟨(R u28 Z1404 28),Z5182,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6052 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,(R Z6998 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z518 15),(R Z4776 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1736 u42 42),Z5418,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2670,(R Z6211 u82 82),Z2670,Z2670⟩,⟨Z3670,(R Z7264 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z759 15),(R Z4904 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R Z5713 u112 112),Z1912,Z1912⟩,⟨(R u113 Z2956 113),Z6572,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4246 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z5050,Z1254,Z1254⟩,⟨Z2241,(R Z5870 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R Z6777 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4606 u38 38) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1470 u30 30),(R Z5237 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R Z6099 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7047 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u108 Z595 108),Z4818,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1787,(R Z5538 u112 112),Z1787,Z1787⟩,⟨(R u49 Z2706 49),Z6254,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3735,(R Z7360 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R Z810 u112 112),(R (R Z4928 u38 38) u84 84),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2003,Z5744,Z2003,Z2003⟩,⟨(R u106 Z3007 106),Z6628,(R u106 Z3007 106),(R u106 Z3007 106)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4371,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1296,Z5110,Z1296,Z1296⟩,⟨Z2312,(R Z5962 u82 82),Z2312,Z2312⟩,⟨(R u63 Z3267 63),Z6853,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4708,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1539 94),(R Z5263 u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2546 49),Z6136,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3538,Z7134,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z657 79),Z4854,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,Z5574,Z1821,Z1821⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6328 u85 85),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3769,Z7629,Z3769,Z3769⟩⟩,⟨⟨Z936,(R Z4975 u112 112),Z936,Z936⟩,⟨(R u40 Z2048 40),Z5763,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3061 127),(R Z6694 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4176 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z993 u24 24),Z5007,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5802 u38 38),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3138 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z190 u84 84),Z4458,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1389 u92 92),Z5155,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6027,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3325,(R (R Z6901 u70 70) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z485 u42 42),Z4750,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z6175 u82 82) u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3633,(R (R Z7196 u82 82) u85 85),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z746 79),Z4878,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z5623 u38 38),Z1871,Z1871⟩,⟨(R (R Z2906 u104 104) u118 118),Z6547,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3848,(R Z7849 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4218 u38 38) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5028 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2181 106),(R Z5833 u112 112),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3199 u30 30),(R Z6754 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4544,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u28 Z1408 28),Z5192,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6068 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3405,(R Z7026 u70 70),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z544 79),(R Z4782 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u106 Z1752 106),Z5470,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2681,(R Z6220 u82 82),Z2681,Z2681⟩,⟨Z3691,(R Z7282 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z763 15),Z4911,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1922,(R Z5717 u38 38),Z1922,Z1922⟩,⟨(R Z2986 u42 42),Z6588,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3884⟩⟩,⟨⟨⟨Z88,Z4316,Z88,Z88⟩,⟨Z1264,Z5054,Z1264,Z1264⟩,⟨(R u108 Z2277 108),(R Z5886 u82 82),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3254 127),(R Z6789 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4620 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1483 94),(R Z5245 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2530 113),(R Z6104 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R Z7052 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u108 Z606 108),Z4823,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1797,Z5543,Z1797,Z1797⟩,⟨(R u49 Z2719 49),Z6270,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3745,Z7396,Z3745,Z3745⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4933 u84 84) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2024 u104 104),(R Z5748 u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3013,Z6662,Z3013,Z3013⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4388 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1303 28),Z5116,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2329,(R Z5970 u85 85),Z2329,Z2329⟩,⟨(R u63 Z3271 63),Z6862,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4720 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5267 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2550 49),Z6148,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3543,Z7144,Z3543,Z3543⟩⟩,⟨⟨Z669,Z4858,Z669,Z669⟩,⟨Z1828,(R Z5581 u112 112),Z1828,Z1828⟩,⟨(R u63 Z2821 63),(R (R Z6344 u85 85) u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3797,Z7738,Z3797,Z3797⟩⟩,⟨⟨Z961,Z4980,Z961,Z961⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5767,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z3071,Z6699,Z3071,Z3071⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4194 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),Z5011,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2169 106),(R Z5809 u38 38),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3152 127),(R Z6733 u85 85),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z194,Z4466,Z194,Z194⟩,⟨(R u28 Z1396 28),(R (R Z5161 u38 38) u112 112),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2383,(R Z6032 u70 70),Z2383,Z2383⟩,⟨Z3342,(R (R Z6914 u70 70) u82 82),Z3342,Z3342⟩⟩,⟨⟨Z499,(R Z4759 u38 38),Z499,Z499⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5304 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6184 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3641,(R (R Z7201 u82 82) u85 85),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z750 79),Z4882,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),Z5653,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2926 49),Z6559,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4224 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5034,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2203,(R Z5853 u112 112),Z2203,Z2203⟩,⟨(R u94 Z3213 94),(R Z6760 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z308 15),Z4560,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1412 28),(R Z5222 u84 84),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u49 Z2510 49),(R Z6087 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R (R Z7034 u70 70) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z555 79),(R Z4809 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1758 106),Z5510,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2690,(R (R Z6227 u82 82) u118 118),Z2690,Z2690⟩,⟨Z3697,(R Z7291 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z767 15),Z4919,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5723 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u106 Z2994 106),(R Z6596 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4350,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1283,(R Z5063 u84 84),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5938,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3258 127),Z6817,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4644,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5249 u38 38) u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2534 113),(R Z6111 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z7067,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z621 15),Z4828,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1810,(R Z5554 u38 38),Z1810,Z1810⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6286 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3758,(R Z7450 u85 85),Z3758,Z3758⟩⟩,⟨⟨(R Z887 u22 22),Z4955,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2029,Z5752,Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R Z6667 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4056 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4408 u112 112),Z160,Z160⟩,⟨(R u94 Z1321 94),(R Z5139 u38 38),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2342,Z5992,Z2342,Z2342⟩,⟨(R u127 Z3291 127),Z6878,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4733,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,(R (R Z5273 u84 84) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z6158,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,(R Z7168 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z686,Z4863,Z686,Z686⟩,⟨(R u40 Z1837 40),Z5598,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2837 127),Z6416,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3810,(R Z7766 u118 118),Z3810,Z3810⟩⟩,⟨⟨(R Z966 u84 84),(R Z4987 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2095,Z5780,Z2095,Z2095⟩,⟨(R Z3092 u44 44),Z6706,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4202 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),Z5018,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5813 u38 38) u112 112),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3164 127),Z6742,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4513,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1400 28),Z5166,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2398 u112 112),(R Z6038 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3355,(R Z6922 u70 70),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z505 106),(R Z4771 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1712,(R (R Z5309 u84 84) u112 112),Z1712,Z1712⟩,⟨Z2665,(R Z6199 u82 82),Z2665,Z2665⟩,⟨Z3661,(R Z7254 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z754 79),(R Z4898 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1901,Z5669,Z1901,Z1901⟩,⟨(R u113 Z2943 113),(R Z6564 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4241 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,Z5045,Z1236,Z1236⟩,⟨(R Z2214 u44 44),(R Z5864 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3224 u118 118),(R Z6764 u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z4580,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u28 Z1416 28),(R (R Z5231 u84 84) u112 112),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u49 Z2520 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3456,(R (R Z7038 u82 82) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u28 Z577 28),Z4814,(R u28 Z577 28),(R u28 Z577 28)⟩,⟨Z1782,Z5530,Z1782,Z1782⟩,⟨(R Z2697 u84 84),(R Z6232 u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3706,Z7329,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z787 79),(R Z4924 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5730,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z3002,Z6616,Z3002,Z3002⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4362,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1288,(R Z5070 u84 84),Z1288,Z1288⟩,⟨Z2300,Z5958,Z2300,Z2300⟩,⟨(R u127 Z3263 127),Z6845,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4692,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5258 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2542 49),Z6130,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,Z7098,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),Z4836,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1815,(R Z5558 u38 38),Z1815,Z1815⟩,⟨(R Z2775 u22 22),(R Z6310 u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3763,(R (R Z7484 u85 85) u118 118),Z3763,Z3763⟩⟩,⟨⟨Z922,Z4968,Z922,Z922⟩,⟨(R u40 Z2038 40),(R Z5758 u38 38),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3049 127),Z6672,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4070⟩⟩,⟨⟨⟨Z165,Z4420,Z165,Z165⟩,⟨Z1341,Z5145,Z1341,Z1341⟩,⟨Z2347,Z6008,Z2347,Z2347⟩,⟨(R u127 Z3299 127),Z6882,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z455,Z4740,Z455,Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5277 u38 38) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6164 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,(R (R Z7173 u82 82) u85 85),Z3596,Z3596⟩⟩,⟨⟨(R u94 Z707 94),Z4867,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u108 Z1852 108),Z5606,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z2849 127),(R Z6442 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3816,(R Z7794 u118 118),Z3816,Z3816⟩⟩,⟨⟨Z974,Z4991,Z974,Z974⟩,⟨(R Z2105 u42 42),(R Z5784 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3109 108),(R Z6712 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4160,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z985 28),(R Z5003 u38 38),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u106 Z2116 106),(R (R Z5792 u38 38) u112 112),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3127 63),(R Z6725 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z185,Z4438,Z185,Z185⟩,⟨Z1381,Z5152,Z1381,Z1381⟩,⟨Z2364,(R Z6023 u118 118),Z2364,Z2364⟩,⟨Z3321,(R Z6897 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R Z482 u42 42),(R Z4747 u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5284 u38 38) u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2622 113),(R Z6171 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3619,(R Z7185 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z743 79),(R Z4874 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1860,Z5615,Z1860,Z1860⟩,⟨(R Z2881 u24 24),Z6539,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3842,(R Z7840 u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4214 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1181 u85 85),(R (R Z5025 u38 38) u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5825,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3182,(R Z6748 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z258,Z4524,Z258,Z258⟩,⟨(R u28 Z1405 28),Z5185,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6062 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3376,(R Z7023 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z519 15),(R Z4779 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5428,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2671,(R Z6212 u82 82),Z2671,Z2671⟩,⟨Z3686,(R Z7279 u82 82),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z760 15),Z4907,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,Z5714,Z1918,Z1918⟩,⟨(R u113 Z2958 113),Z6579,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4248 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1259,(R Z5051 u112 112),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5871 u112 112),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3251 127),Z6778,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4608 u38 38) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1471 u30 30),(R (R Z5238 u38 38) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),(R Z6100 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z7049 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u108 Z600 108),Z4820,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1788,Z5539,Z1788,Z1788⟩,⟨(R u49 Z2707 49),Z6256,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3737,Z7392,Z3737,Z3737⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4929 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2015,Z5745,Z2015,Z2015⟩,⟨(R u106 Z3008 106),Z6658,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4372,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1297,(R Z5111 u112 112),Z1297,Z1297⟩,⟨Z2318,(R Z5963 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3268 63),(R Z6854 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4710 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5264 u84 84) u112 112),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2547 49),Z6140,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3539,Z7136,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z658 79),(R Z4855 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,(R Z5577 u112 112),Z1822,Z1822⟩,⟨(R u63 Z2814 63),(R Z6336 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3773,Z7631,Z3773,Z3773⟩⟩,⟨⟨Z940,Z4976,Z940,Z940⟩,⟨(R u40 Z2049 40),(R Z5764 u112 112),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3062 127),(R Z6695 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4086 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4180,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1037,(R Z5008 u112 112),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5803 u38 38) u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3139 63),(R Z6730 u70 70),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z191 u84 84),Z4460,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1390 u92 92),Z5156,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2379 106),Z6028,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3326,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z488,(R Z4751 u84 84),Z488,Z488⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5299 u84 84) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6176 u82 82) u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3635,(R (R Z7198 u82 82) u85 85),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z747 79),(R Z4879 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,(R Z5628 u112 112),Z1885,Z1885⟩,⟨Z2912,Z6548,Z2912,Z2912⟩,⟨Z3849,(R Z7851 u118 118),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4219 u38 38) u84 84),Z35,Z35⟩,⟨(R u88 Z1217 88),Z5030,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2182 106),(R Z5834 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3200 u30 30),(R Z6755 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4546,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u28 Z1409 28),(R Z5211 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u40 Z2469 40),(R Z6078 u70 70),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3412,(R Z7031 u70 70),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z545 79),(R Z4783 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u106 Z1753 106),(R Z5504 u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2684,(R Z6222 u82 82),Z2684,Z2684⟩,⟨Z3692,(R Z7287 u82 82),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z764 15),(R Z4912 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,(R Z5720 u38 38),Z1923,Z1923⟩,⟨(R Z2989 u42 42),Z6591,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4318,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1265,Z5056,Z1265,Z1265⟩,⟨(R u108 Z2278 108),Z5915,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3255 127),(R Z6790 u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z349,(R Z4634 u112 112),Z349,Z349⟩,⟨Z1492,(R Z5246 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6106,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,Z7055,Z3493,Z3493⟩⟩,⟨⟨(R u108 Z609 108),Z4824,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1798,(R Z5547 u112 112),Z1798,Z1798⟩,⟨Z2724,Z6272,Z2724,Z2724⟩,⟨Z3746,(R Z7397 u118 118),Z3746,Z3746⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4934 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),(R Z5749 u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,Z6663,Z3018,Z3018⟩,Z4048⟩⟩,⟨⟨⟨Z141,Z4392,Z141,Z141⟩,⟨(R u28 Z1304 28),Z5117,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2330,(R Z5972 u85 85),Z2330,Z2330⟩,⟨(R u63 Z3272 63),Z6870,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4722,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1545 94),(R (R Z5268 u38 38) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2551 49),Z6154,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3553,Z7151,Z3553,Z3553⟩⟩,⟨⟨Z671,(R Z4859 u38 38),Z671,Z671⟩,⟨(R u40 Z1830 40),(R Z5582 u112 112),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 Z2824 63),(R Z6348 u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3799,(R Z7739 u118 118),Z3799,Z3799⟩⟩,⟨⟨Z963,Z4981,Z963,Z963⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z5775 u112 112),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z3073,Z6700,Z3073,Z3073⟩,(R Z4108 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4198 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5012 u38 38),Z1129,Z1129⟩,⟨(R u106 Z2170 106),(R Z5810 u38 38),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3153 127),Z6735,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4468,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1397 28),(R Z5162 u38 38),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u106 Z2391 106),(R (R Z6034 u70 70) u82 82),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3345,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3345,Z3345⟩⟩,⟨⟨(R u106 Z501 106),(R Z4764 u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5306 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z6194 u82 82),Z2647,Z2647⟩,⟨Z3642,(R Z7218 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z751 79),(R Z4890 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),(R Z5659 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),Z6560,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4234 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1228 88),Z5035,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2204,(R Z5857 u112 112),Z2204,Z2204⟩,⟨(R u94 Z3216 94),(R Z6761 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4576 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1413 28),(R Z5224 u84 84),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2514 49),(R Z6088 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,(R Z7035 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z556 79),Z4810,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1761,Z5511,Z1761,Z1761⟩,⟨Z2694,(R (R Z6228 u82 82) u118 118),Z2694,Z2694⟩,⟨Z3701,(R (R Z7292 u82 82) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z768 15),Z4920,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5724 u38 38),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2995,Z6599,Z2995,Z2995⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4354 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1285,(R (R Z5064 u38 38) u84 84),Z1285,Z1285⟩,⟨(R u108 Z2288 108),(R Z5947 u118 118),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3259 127),Z6839,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z364,Z4648,Z364,Z364⟩,⟨(R u94 Z1530 94),(R (R Z5254 u84 84) u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2537 113),(R Z6112 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7078 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z622 15),(R Z4829 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1812,(R (R Z5555 u38 38) u112 112),Z1812,Z1812⟩,⟨Z2755,(R Z6288 u118 118),Z2755,Z2755⟩,⟨Z3759,(R Z7458 u85 85),Z3759,Z3759⟩⟩,⟨⟨Z888,(R Z4962 u112 112),Z888,Z888⟩,⟨(R u40 Z2035 40),(R Z5753 u38 38),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u63 Z3035 63),(R Z6668 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4062⟩⟩,⟨⟨⟨Z161,Z4412,Z161,Z161⟩,⟨Z1324,Z5140,Z1324,Z1324⟩,⟨Z2343,Z5996,Z2343,Z2343⟩,⟨(R u127 Z3292 127),(R Z6879 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4734 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5274 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6160,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3591,(R Z7170 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z689,(R Z4864 u112 112),Z689,Z689⟩,⟨(R u108 Z1846 108),(R Z5599 u38 38),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2840 127),Z6428,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3811,Z7767,Z3811,Z3811⟩⟩,⟨⟨(R Z967 u84 84),Z4988,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2096,Z5781,Z2096,Z2096⟩,⟨Z3099,Z6707,Z3099,Z3099⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4204 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),Z5019,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5814 u38 38),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3165 127),Z6744,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4514,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1401 28),(R Z5168 u112 112),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2401,(R Z6040 u70 70),Z2401,Z2401⟩,⟨Z3357,(R Z6929 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z506,(R Z4773 u84 84),Z506,Z506⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5310 u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2666,(R Z6200 u82 82),Z2666,Z2666⟩,⟨Z3665,(R (R Z7255 u82 82) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z755 79),(R Z4899 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1905,(R Z5708 u38 38),Z1905,Z1905⟩,⟨(R u113 Z2946 113),Z6566,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4242 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1241,Z5046,Z1241,Z1241⟩,⟨(R u108 Z2217 108),(R Z5865 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3247 63),Z6769,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4584,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R Z5232 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2521 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3460,(R Z7040 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u28 Z579 28),Z4815,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1783,Z5532,Z1783,Z1783⟩,⟨(R Z2698 u84 84),(R Z6234 u85 85),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3719,(R Z7330 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z789 79),(R Z4925 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,(R Z5739 u112 112),Z1977,Z1977⟩,⟨(R u106 Z3003 106),Z6619,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4366,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1290 28),(R Z5071 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2302,Z5959,Z2302,Z2302⟩,⟨Z3264,(R Z6846 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u88 Z396 88),(R Z4694 u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5259 u38 38) u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2543 49),Z6131,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,Z7104,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z646 79),Z4849,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,(R Z5562 u112 112),Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6311 u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3764,(R (R Z7488 u85 85) u118 118),Z3764,Z3764⟩⟩,⟨⟨Z923,Z4969,Z923,Z923⟩,⟨(R u40 Z2039 40),(R Z5759 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3051 127),Z6690,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4077⟩⟩,⟨⟨⟨Z172,Z4422,Z172,Z172⟩,⟨(R u28 Z1343 28),Z5146,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2348,Z6013,Z2348,Z2348⟩,⟨(R Z3316 u112 112),(R Z6883 u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z459,Z4741,Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5280 u38 38) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),Z6166,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3613,(R Z7175 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u94 Z713 94),(R Z4868 u38 38),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u108 Z1853 108),Z5607,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2852 127),(R Z6444 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3817,Z7795,Z3817,Z3817⟩⟩,⟨⟨(R u28 Z978 28),Z4992,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2107 u42 42),(R Z5785 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3111 108),(R Z6713 u70 70),(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4168,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,Z5004,Z986,Z986⟩,⟨Z2135,(R Z5793 u38 38),Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R Z6727 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4454 u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1382,(R Z5153 u112 112),Z1382,Z1382⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6024 u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3322,(R (R Z6899 u70 70) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R Z483 u42 42),Z4748,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5288 u84 84) u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2623 113),(R Z6172 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3620,(R (R Z7186 u82 82) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z744 79),(R Z4875 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 Z1864 108),(R (R Z5621 u38 38) u112 112),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u88 Z2892 88),Z6540,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3843,Z7841,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4216 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5026 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2179 106),(R Z5828 u112 112),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3188,(R (R Z6749 u82 82) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R Z268 u22 22),(R Z4538 u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u28 Z1406 28),(R Z5187 u112 112),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6063 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,(R Z7024 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4780 u84 84) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u106 Z1749 106),Z5433,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2678,(R Z6218 u82 82),Z2678,Z2678⟩,⟨Z3689,(R Z7280 u82 82),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z761 15),Z4908,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1919,Z5715,Z1919,Z1919⟩,⟨Z2965,Z6580,Z2965,Z2965⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4250 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1260,(R Z5052 u112 112),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5872,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3252 127),(R Z6783 u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4610 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1479 94),(R (R Z5243 u84 84) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2528 113),(R Z6102 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R Z7050 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z602,Z4821,Z602,Z602⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R u49 Z2712 49),Z6260,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3739,(R Z7393 u118 118),Z3739,Z3739⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4931 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,Z5746,Z2016,Z2016⟩,⟨(R u106 Z3010 106),Z6659,(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4376,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1298,Z5112,Z1298,Z1298⟩,⟨Z2319,(R Z5964 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3269 63),Z6855,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4712 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5265 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2548 49),Z6146,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3540,Z7142,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z659 79),Z4856,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1824 40),Z5578,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2815 63),(R Z6340 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3774,(R Z7632 u118 118),Z3774,Z3774⟩⟩,⟨⟨Z941,Z4977,Z941,Z941⟩,⟨(R u40 Z2050 40),Z5765,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3063 127),(R Z6696 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4088 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4184,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,Z5009,Z1038,Z1038⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5807 u38 38) u112 112),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6731 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z192 u84 84),Z4462,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1392 u92 92),(R Z5157 u38 38),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 Z2380 106),(R Z6030 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3327,(R (R Z6907 u70 70) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z492 106),Z4754,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5301 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6182 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3637,(R (R Z7199 u82 82) u85 85),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z748 79),Z4880,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),(R Z5643 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2920 49),Z6555,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3854,(R Z7852 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4220 u38 38) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5032 u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2187 106),Z5835,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3201 u30 30),(R Z6756 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4554 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u28 Z1410 28),(R (R Z5218 u84 84) u112 112),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2477 u44 44),(R Z6080 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3415,(R (R Z7032 u70 70) u118 118),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z550 79),Z4799,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1755 106),Z5506,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2685,(R Z6224 u82 82),Z2685,Z2685⟩,⟨Z3694,(R (R Z7288 u82 82) u118 118),Z3694,Z3694⟩⟩,⟨⟨(R u15 Z765 15),Z4916,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1955,(R (R Z5721 u38 38) u112 112),Z1955,Z1955⟩,⟨(R Z2990 u42 42),Z6592,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4322,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1273,(R Z5060 u84 84),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5922,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3256 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z353,(R Z4636 u112 112),Z353,Z353⟩,⟨(R Z1499 u85 85),(R Z5247 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2532 113),Z6108,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,Z7065,Z3495,Z3495⟩⟩,⟨⟨(R Z612 u92 92),Z4825,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1808,Z5548,Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z6278,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3747,(R Z7422 u85 85),Z3747,Z3747⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4935 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),Z5750,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3023 63),Z6664,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4052⟩⟩,⟨⟨⟨Z147,Z4400,Z147,Z147⟩,⟨Z1308,Z5125,Z1308,Z1308⟩,⟨Z2338,Z5980,Z2338,Z2338⟩,⟨(R u63 Z3273 63),(R Z6872 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z429,Z4724,Z429,Z429⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5269 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2569 113),Z6155,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3557,Z7160,Z3557,Z3557⟩⟩,⟨⟨Z676,Z4860,Z676,Z676⟩,⟨(R u40 Z1831 40),Z5584,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2826 63),Z6410,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3800,Z7740,Z3800,Z3800⟩⟩,⟨⟨(R Z964 u84 84),(R Z4982 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R Z2056 u38 38) 40),Z5776,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨Z3082,(R Z6703 u118 118),Z3082,Z3082⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4199 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,Z5013,Z1141,Z1141⟩,⟨(R u106 Z2171 106),(R (R Z5811 u38 38) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3162 127),Z6738,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4496,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1398 28),(R Z5163 u38 38),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u106 Z2392 106),(R (R Z6035 u70 70) u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3352,(R (R Z6916 u70 70) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z503 106),(R Z4769 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5307 u84 84) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2657,(R Z6195 u82 82),Z2657,Z2657⟩,⟨Z3645,(R Z7226 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z752 79),Z4891,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1899,Z5660,Z1899,Z1899⟩,⟨(R u49 Z2932 49),(R Z6562 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4238 u84 84) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5043 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2210 u44 44),(R Z5858 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u94 Z3219 94),(R (R Z6762 u82 82) u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z315 15),Z4577,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u28 Z1414 28),(R Z5225 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2515 49),(R Z6090 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R (R Z7036 u70 70) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z557 79),Z4811,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,(R Z5517 u112 112),Z1765,Z1765⟩,⟨(R Z2695 u84 84),(R Z6230 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3703,(R Z7297 u85 85),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z785 79),(R Z4922 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5728 u112 112),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u106 Z2997 106),Z6600,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4356 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1286,(R Z5068 u84 84),Z1286,Z1286⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z5955 u70 70),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u127 Z3260 127),Z6842,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4678 u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5255 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2540 113),Z6119,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R (R Z7080 u85 85) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z630 15),Z4830,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1813,(R Z5556 u38 38),Z1813,Z1813⟩,⟨Z2764,Z6290,Z2764,Z2764⟩,⟨Z3760,(R Z7475 u85 85),Z3760,Z3760⟩⟩,⟨⟨(R Z889 u22 22),Z4963,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2036 40),(R Z5756 u38 38),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3036 63),Z6670,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4066⟩⟩,⟨⟨⟨Z162,Z4414,Z162,Z162⟩,⟨(R u94 Z1333 94),Z5143,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2344,Z6000,Z2344,Z2344⟩,⟨(R u127 Z3295 127),Z6880,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4737,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5275 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z6162 u118 118),Z2594,Z2594⟩,⟨Z3594,Z7171,Z3594,Z3594⟩⟩,⟨⟨(R Z694 u30 30),Z4865,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1847,(R Z5604 u112 112),Z1847,Z1847⟩,⟨(R u127 Z2841 127),Z6436,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3813,(R Z7768 u118 118),Z3813,Z3813⟩⟩,⟨⟨(R u28 Z972 28),Z4989,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2099,Z5782,Z2099,Z2099⟩,⟨(R u108 Z3105 108),Z6708,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4209 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1161 88),Z5020,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5815 u38 38),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3166 127),Z6745,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4515,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 Z1402 28),Z5169,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6042 u70 70) u85 85),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,(R (R Z6930 u70 70) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z512,(R Z4774 u84 84),Z512,Z512⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5311 u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2667,(R Z6204 u82 82),Z2667,Z2667⟩,⟨Z3666,(R Z7256 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z757 79),(R Z4900 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1906,Z5709,Z1906,Z1906⟩,⟨(R u113 Z2947 113),Z6567,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4243 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1242,(R Z5047 u112 112),Z1242,Z1242⟩,⟨(R u108 Z2223 108),Z5868,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3248 127),Z6775,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4588,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1464,(R Z5233 u84 84),Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,(R Z7043 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R Z587 u44 44),Z4816,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1785,(R Z5533 u38 38),Z1785,Z1785⟩,⟨(R Z2699 u84 84),Z6242,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3722,Z7331,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z790 79),(R Z4926 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 Z1978 40),Z5741,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3005 106),Z6620,(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R Z4016 u38 38)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4368,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1291 28),(R Z5072 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2303,Z5960,Z2303,Z2303⟩,⟨(R u63 Z3265 63),Z6847,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4696 u112 112),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5260 u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2544 49),Z6132,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,Z7106,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z648 79),(R Z4850 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,Z5563,Z1818,Z1818⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6312 u85 85),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3765,Z7596,Z3765,Z3765⟩⟩,⟨⟨Z924,(R Z4970 u38 38),Z924,Z924⟩,⟨(R u40 Z2040 40),(R Z5760 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3056 127),Z6691,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4078⟩⟩,⟨⟨⟨Z174,Z4426,Z174,Z174⟩,⟨Z1356,Z5147,Z1356,Z1356⟩,⟨Z2351,Z6015,Z2351,Z2351⟩,⟨Z3317,(R (R Z6884 u70 70) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z471,(R Z4742 u38 38),Z471,Z471⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5281 u38 38) u84 84) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),Z6167,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3614,(R Z7178 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R Z719 u70 70),(R Z4871 u38 38),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1854,(R Z5608 u38 38),Z1854,Z1854⟩,⟨Z2855,Z6448,Z2855,Z2855⟩,⟨Z3823,(R Z7796 u118 118),Z3823,Z3823⟩⟩,⟨⟨(R u28 Z979 28),(R Z4998 u112 112),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2108 u42 42),Z5786,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3114 108),(R (R Z6714 u70 70) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4172,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z990 28),Z5006,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5794 u38 38),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3137 63),(R Z6728 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z189,(R Z4456 u112 112),Z189,Z189⟩,⟨(R Z1388 u92 92),Z5154,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6025,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3324,(R Z6900 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R Z484 u42 42),Z4749,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5289 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2624 113),(R (R Z6174 u82 82) u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3632,(R Z7187 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z745 79),Z4877,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1867 u104 104),(R Z5622 u38 38),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u88 Z2903 88),Z6546,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3847,(R Z7842 u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4217 u38 38) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5027 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2180 106),(R Z5832 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3194,(R Z6751 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z269 u38 38),Z4542,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u28 Z1407 28),(R Z5188 u112 112),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6064 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,(R (R Z7025 u70 70) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z530 15),(R Z4781 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1750,Z5462,Z1750,Z1750⟩,⟨Z2679,(R Z6219 u82 82),Z2679,Z2679⟩,⟨Z3690,(R (R Z7281 u82 82) u118 118),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z762 15),Z4910,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1920,Z5716,Z1920,Z1920⟩,⟨Z2978,Z6587,Z2978,Z2978⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4314,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1262,(R Z5053 u112 112),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5882,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3253 127),(R Z6784 u85 85),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4616 u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1480 94),(R Z5244 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2529 113),(R Z6103 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R (R Z7051 u82 82) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u108 Z604 108),(R Z4822 u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1796,(R Z5542 u38 38),Z1796,Z1796⟩,⟨(R u49 Z2717 49),Z6264,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3741,(R Z7395 u118 118),Z3741,Z3741⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4932 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2019,(R Z5747 u112 112),Z2019,Z2019⟩,⟨(R u106 Z3011 106),Z6660,(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4384,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1302 28),Z5113,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2326,Z5968,Z2326,Z2326⟩,⟨(R u63 Z3270 63),Z6859,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4716 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5266 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2549 49),Z6147,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,(R Z7143 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z660 79),Z4857,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1825 40),Z5579,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2820 63),(R (R Z6342 u85 85) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3794,Z7737,Z3794,Z3794⟩⟩,⟨⟨Z960,Z4978,Z960,Z960⟩,⟨(R u40 (R Z2051 u38 38) 40),Z5766,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z3068,Z6698,Z3068,Z3068⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4188,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),Z5010,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2168 106),(R Z5808 u38 38),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3151 127),Z6732,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z193 u84 84),Z4464,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u28 Z1395 28),(R Z5160 u38 38),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u106 Z2381 106),(R Z6031 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3328,(R (R Z6911 u70 70) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z498 106),Z4757,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5303 u84 84) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6183 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3639,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z749 79),Z4881,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),(R Z5648 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2921 49),Z6556,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4222 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5033,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2189,Z5836,Z2189,Z2189⟩,⟨(R u94 Z3210 94),(R Z6758 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4556 u38 38),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u28 Z1411 28),(R Z5220 u84 84),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u49 Z2509 49),(R Z6086 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R Z7033 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z551 79),Z4803,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z1756 106),Z5509,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2687,(R (R Z6226 u82 82) u118 118),Z2687,Z2687⟩,⟨Z3696,(R (R Z7290 u82 82) u118 118),Z3696,Z3696⟩⟩,⟨⟨(R u15 Z766 15),(R Z4917 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5722 u38 38),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2992,(R Z6595 u118 118),Z2992,Z2992⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4326,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1282,(R Z5062 u84 84),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5930,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3257 127),(R Z6792 u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z354,Z4638,Z354,Z354⟩,⟨(R u94 Z1527 94),(R Z5248 u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2533 113),(R Z6110 u85 85),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R Z7066 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z618,Z4827,Z618,Z618⟩,⟨Z1809,Z5549,Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z6280,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,(R Z7444 u85 85),Z3756,Z3756⟩⟩,⟨⟨(R Z885 u22 22),(R Z4936 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2028 u104 104),Z5751,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3024 63),(R Z6666 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨Z158,Z4404,Z158,Z158⟩,⟨(R u94 Z1320 94),Z5138,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2341,Z5991,Z2341,Z2341⟩,⟨(R u63 Z3274 63),Z6873,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1549 94),(R Z5272 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2570 113),Z6156,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3585,(R Z7161 u118 118),Z3585,Z3585⟩⟩,⟨⟨Z682,Z4862,Z682,Z682⟩,⟨Z1834,Z5586,Z1834,Z1834⟩,⟨(R u127 Z2834 127),Z6412,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3803,Z7763,Z3803,Z3803⟩⟩,⟨⟨(R Z965 u84 84),Z4986,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,(R Z5779 u112 112),Z2083,Z2083⟩,⟨(R u28 Z3086 28),(R Z6704 u118 118),(R u28 Z3086 28),(R u28 Z3086 28)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4200 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,(R Z5017 u112 112),Z1142,Z1142⟩,⟨(R u106 Z2172 106),(R (R Z5812 u38 38) u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3163 127),Z6740,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4512,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u28 Z1399 28),(R Z5164 u38 38),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u106 Z2393 106),(R (R Z6036 u70 70) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3353,(R Z6919 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u106 Z504 106),(R Z4770 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5308 u84 84) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R Z6196 u82 82),Z2664,Z2664⟩,⟨Z3647,(R Z7248 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z753 79),(R Z4894 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1900,Z5661,Z1900,Z1900⟩,⟨(R u113 Z2940 113),(R Z6563 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4240 u84 84) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,Z5044,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5863 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u94 Z3222 94),(R Z6763 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z317 15),Z4579,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u28 Z1415 28),(R (R Z5226 u38 38) u84 84),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u49 Z2518 49),(R Z6092 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,(R Z7037 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z565,Z4813,Z565,Z565⟩,⟨Z1770,Z5519,Z1770,Z1770⟩,⟨(R Z2696 u84 84),(R Z6231 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3704,(R Z7304 u85 85),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z786 79),(R Z4923 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5729,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u106 Z3001 106),Z6608,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z4006⟩⟩,⟨⟨⟨Z113,Z4358,Z113,Z113⟩,⟨Z1287,(R (R Z5069 u84 84) u112 112),Z1287,Z1287⟩,⟨Z2295,Z5957,Z2295,Z2295⟩,⟨(R u127 Z3261 127),Z6844,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4680 u112 112),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u94 Z1532 94),(R Z5256 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2541,Z6120,Z2541,Z2541⟩,⟨Z3510,(R Z7081 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z634 15),(R Z4834 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1814,(R Z5557 u38 38),Z1814,Z1814⟩,⟨(R Z2774 u38 38),Z6292,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3762,(R Z7478 u85 85),Z3762,Z3762⟩⟩,⟨⟨Z917,Z4966,Z917,Z917⟩,⟨(R u40 Z2037 40),(R (R Z5757 u38 38) u112 112),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3045 127),Z6671,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4068⟩⟩,⟨⟨⟨Z164,Z4416,Z164,Z164⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5144 u112 112),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2345,Z6007,Z2345,Z2345⟩,⟨(R u127 Z3297 127),(R Z6881 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4739,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5276 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6163 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,(R Z7172 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R Z695 u30 30),Z4866,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1848,Z5605,Z1848,Z1848⟩,⟨(R u127 Z2846 127),Z6440,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3814,Z7791,Z3814,Z3814⟩⟩,⟨⟨Z973,Z4990,Z973,Z973⟩,⟨(R Z2104 u42 42),(R Z5783 u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3108,(R Z6711 u118 118),Z3108,Z3108⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4210 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1162 88),(R Z5021 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5816 u38 38),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3175,(R Z6746 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4520 u38 38),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u28 Z1403 28),Z5171,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6050 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,(R Z6970 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4775 u38 38) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1735 u38 38),(R Z5312 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2668,(R Z6210 u82 82),Z2668,Z2668⟩,⟨Z3668,(R Z7262 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z758,Z4901,Z758,Z758⟩,⟨Z1911,Z5712,Z1911,Z1911⟩,⟨(R u113 Z2953 113),Z6568,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4244 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1247,Z5049,Z1247,Z1247⟩,⟨(R u108 Z2224 108),(R Z5869 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3249 127),Z6776,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4592 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1465,(R Z5236 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R Z6098 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,(R Z7044 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z593,(R Z4817 u38 38),Z593,Z593⟩,⟨Z1786,Z5534,Z1786,Z1786⟩,⟨Z2700,Z6244,Z2700,Z2700⟩,⟨Z3733,Z7359,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z792 79),(R Z4927 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1989,(R Z5743 u112 112),Z1989,Z1989⟩,⟨Z3006,(R Z6623 u118 118),Z3006,Z3006⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4370,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1292 28),(R Z5106 u38 38),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2304,(R Z5961 u82 82),Z2304,Z2304⟩,⟨(R u63 Z3266 63),Z6852,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z406,Z4704,Z406,Z406⟩,⟨(R u94 Z1538 94),(R Z5262 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2545 49),Z6135,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,Z7128,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z656 79),Z4851,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1819 40),Z5564,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6316 u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3767,Z7604,Z3767,Z3767⟩⟩,⟨⟨Z934,Z4974,Z934,Z934⟩,⟨(R u40 Z2047 40),Z5762,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3057 127),Z6692,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4079⟩⟩,⟨⟨⟨Z178,Z4430,Z178,Z178⟩,⟨Z1357,(R Z5148 u38 38),Z1357,Z1357⟩,⟨Z2352,Z6016,Z2352,Z2352⟩,⟨Z3318,(R Z6891 u70 70),Z3318,Z3318⟩⟩,⟨⟨Z480,Z4743,Z480,Z480⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5282 u38 38) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6168,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3615,(R Z7179 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4872 u38 38) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 Z1858 108),Z5609,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2859,Z6535,Z2859,Z2859⟩,⟨Z3826,Z7837,Z3826,Z3826⟩⟩,⟨⟨Z980,Z5000,Z980,Z980⟩,⟨(R u106 Z2110 106),Z5787,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3119 u92 92),(R Z6715 u70 70),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4152⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24987 ok24987)
