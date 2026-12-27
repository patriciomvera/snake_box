import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s33618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 8560172059089269456956) (lf 57349)) (node (lf 86441664369572614215221262) (lf 4295344144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1044945627757707400) (lf 900819988549009462) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657395039200706664) (lf 801715503818375176) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9740205143286557491204) (lf 10939293742) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994736881380318601250) (lf 9297861658262689251352) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241804309) (lf 1135043453861691456) (lf 6241804309) (lf 6241804309)) (node (lf 16980599003) (lf 97865930522636) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 1116982328255512604) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 85767007617052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 12818907144) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304157634784) (lf 8117477200926966628372) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1269787) (lf 123158389325888) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 1116992771199516718) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 12617244732) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 108862791794726) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3440993) (lf 8707755023276515573828) (lf 1597575)) (node (lf 4362346525) (lf 102258876825616) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173196812426) (lf 981886979388473402) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2072819) (lf 7231925392399170682888) (lf 2072819) (lf 2072819))) (node (node (lf 10403029131) (lf 13086851088) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 819738700165857304) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951382) (lf 9298167929425630068808) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025498287898684) (lf 8560181039900245147660) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10182728842672787832836) (lf 123156241842222) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639129) (lf 837755297698627612) (lf 12416639129) (lf 12416639129)) (node (lf 1585337444088922144) (lf 846758100181942292) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3260681) (lf 11945787428) (lf 3260681) (lf 3260681))) (node (node (lf 12550627467) (lf 136352529055820) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 7516717102) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 13289119814) (lf 16712016101) (lf 16712016101)) (node (lf 3359035) (lf 7453367404769078444074) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 8117513257211776352326) (lf 4630683653)) (node (lf 417827) (lf 109958679560208) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 8265123232001670463546) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 8707745983091911983112) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797112474236461066) (lf 89620398735384) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12550856883) (lf 981868287690801176) (lf 12550856883) (lf 12550856883)) (node (lf 8191345281055680184474) (lf 123152819290188) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 882786895388770324) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 900805694897848348) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 107764957872164) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 1044942872669356068) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663780156267462668) (lf 1117015863829921888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 43435608825863) (lf 1117005965339246638) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846250187) (lf 1062964968028889170) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 111062620389426) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 8560280157574954451026) (lf 9597689991)) (node (lf 15503646887) (lf 1008926169741606928) (lf 15503646887) (lf 15503646887)) (node (lf 6107619411) (lf 7516815424) (lf 6107619411) (lf 6107619411)) (node (lf 16712130793) (lf 6567707499954620760076) (lf 16712130793) (lf 16712130793))) (node (node (lf 9346855575561) (lf 819744752848519196) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796951) (lf 927825093638864920) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389402717) (lf 1564767) (lf 8389402717) (lf 8389402717)) (node (lf 1958079) (lf 97866467393556) (lf 1958079) (lf 1958079))) (node (node (lf 31337759285257) (lf 107214866874426) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205656064114716) (lf 8265123215508996046876) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315693637) (lf 891817741525762098) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 7453250308979743342630) (lf 3195173) (lf 3195173))) (node (node (lf 8117288054694580748428) (lf 981868287690473488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7896134315035445444742) (lf 837769591349788726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 7305541231908302716936) (lf 16980484325) (lf 16980484325)) (node (lf 3260747) (lf 8560172056890246201400) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 111063291478076) (lf 155655)) (node (lf 1564833) (lf 119852807602192) (lf 1564833) (lf 1564833)) (node (lf 43435877294091) (lf 1008906378532192310) (lf 43435877294091) (lf 43435877294091)) (node (lf 7718199347) (lf 945830694041714696) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268778629) (lf 10939662403) (lf 10268778629) (lf 10268778629)) (node (lf 15772115115) (lf 900803493190025240) (lf 15772115115) (lf 15772115115)) (node (lf 1531274456344330260) (lf 109958679593032) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 16846250203) (lf 8117396131735627300876) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 102265520603182) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1116978477548290076) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1044909887320743944) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 120956211920916) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 136352529055808) (lf 6107144219) (lf 6107144219)) (node (lf 70922862567481) (lf 102259682132014) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577781959) (lf 909834889686761540) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 111061815083046) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3539297) (lf 8707773037675025088580) (lf 1335443)) (node (lf 6509830169) (lf 102262098051088) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 1135009369000771642) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072805) (lf 8707664918298619166728) (lf 2072805) (lf 2072805))) (node (node (lf 13624270987) (lf 123156241842192) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 9297978751853001097240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 104576584825608357357961242) (lf 963883575726948428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050861) (lf 8707773006888699510796) (lf 17249050861) (lf 17249050861))) (node (node (lf 86321931657349) (lf 136347495284771) (lf 86321931657349) (lf 86321931657349)) (node (lf 2039993) (lf 900805692213428252) (lf 2039993) (lf 2039993)) (node (lf 843877) (lf 909832138022010900) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 12348489764) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 1135020366734786638) (lf 1286173) (lf 1286173)) (node (lf 5167980613) (lf 963880277192015918) (lf 5167980613) (lf 5167980613)) (node (lf 1925227) (lf 1044943978019749958) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 127554758180906) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 127556637229126) (lf 13221568645)) (node (lf 160531180961796) (lf 117653516156944) (lf 160531180961796) (lf 160531180961796)) (node (lf 13893197967) (lf 9298276008120105762874) (lf 13893197967) (lf 13893197967)) (node (lf 16577781943) (lf 111059801817096) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246853) (lf 83567984271384) (lf 10537246853) (lf 10537246853)) (node (lf 16308986035) (lf 1134990677303099416) (lf 16308986035) (lf 16308986035)) (node (lf 1810525) (lf 138546787516492) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 6936723450620822208532) (lf 909407) (lf 909407))) (node (node (lf 14429659287) (lf 107214598438966) (lf 14429659287) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 963856087936237596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 127556167467044) (lf 1990887) (lf 1990887)) (node (lf 3277083) (lf 13556596772) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230805) (lf 136352529055856) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768226848834) (lf 1008926169741606958) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 15570108511) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 129754318340146) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 129757136912476) (lf 11208351879)) (node (lf 1368201) (lf 138546787516432) (lf 1368201) (lf 1368201)) (node (lf 6107586579) (lf 113257214492736) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315186360) (lf 8559955859918876213260) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1224996691971784716) (lf 900809546141335580) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424767508503) (lf 981868289167409176) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057693) (lf 860264503768612872) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 7453331363877431509012) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428896601853558792) (lf 109964249595968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091067) (lf 9298167905236374257692) (lf 16980091067) (lf 16980091067)) (node (lf 1908965) (lf 1044940128856637490) (lf 1908965) (lf 1908965)) (node (lf 3326245) (lf 6936804525309719674918) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615890572) (lf 1134990677302771728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646665) (lf 9297996782744185028662) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 8117197971152999383048) (lf 7584210991) (lf 7584210991)) (node (lf 3440973) (lf 8707773031077955321912) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 120958896275516) (lf 1106053)) (node (lf 1826971) (lf 138546786975760) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 963870383332311094) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990835) (lf 1062924286098178056) (lf 1990835) (lf 1990835))) (node (node (lf 900803497552822404) (lf 10939121680) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400973) (lf 981868287690653720) (lf 1400973) (lf 1400973)) (node (lf 12618104422856248672278) (lf 8265105225299742343240) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732019261) (lf 8560136003903971360780) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161436819) (lf 13086752814) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 7379517370382741323804) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 891817738975625228) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 8707908119275567382548) (lf 3318163) (lf 3318163))) (node (node (lf 6107389979) (lf 109964249628744) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 1116994970222805038) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 990899682979577924) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 120957419880486) (lf 3195187) (lf 3195187)))) (node (node (node (lf 872488965) (lf 3309923) (lf 127556503011396) (lf 872488965)) (node (lf 10805813401) (lf 5100797968) (lf 10805813401) (lf 10805813401)) (node (lf 59929625468997) (lf 9298059835337991585850) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147479) (lf 7748479262460251439112) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 136350381572112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 8264979098121896673304) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 1135020364117164108) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980484285) (lf 129751768203276) (lf 16980484285) (lf 16980484285))) (node (node (lf 702645114753925252) (lf 138549404860462) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33539064487979) (lf 981870486714056732) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 9932890132) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 12616957988) (lf 3408145) (lf 3408145))) (node (node (lf 33537050976269) (lf 117660831318102) (lf 33537050976269) (lf 33537050976269)) (node (lf 125357748953282) (lf 1135017065582231598) (lf 125357748953282) (lf 125357748953282)) (node (lf 8255266859) (lf 1044946177043005514) (lf 8255266859) (lf 8255266859)) (node (lf 3350935) (lf 101167015591986) (lf 3350935) (lf 3350935)))) (node (node (node (lf 882786900221427845) (lf 3252619) (lf 115462277578826) (lf 882786900221427845)) (node (lf 1315106069256880132) (lf 136347495530512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 1008916274136809536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440295481) (lf 8117513223126915891208) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140973575) (lf 1008895936929988632) (lf 1140973575) (lf 1140973575)) (node (lf 1548467) (lf 9298059816646293913624) (lf 1548467) (lf 1548467)) (node (lf 53332555816989) (lf 9298122896727891165262) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 91269397528596) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 107214866481210) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 1116978477548535836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 882810541734133802) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 990907372917112868) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638229) (lf 83565970915344) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821735768159698950) (lf 123152819290158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722662989) (lf 1062970471157170268) (lf 62129722662989) (lf 62129722662989)) (node (lf 3227975) (lf 103366441533496) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 1515657) (lf 6862891440528599253016) (lf 1515657) (lf 1515657)) (node (lf 133605361377491) (lf 1135024762163740736) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 909804095509135372) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675923) (lf 927831143905607708) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 9298167903037351002136) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718491165) (lf 860280996443275272) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034785) (lf 7453367392674450538516) (lf 8658034785) (lf 8658034785))) (node (node (lf 88520954912905) (lf 13086851136) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548445) (lf 837769590141796398) (lf 1548445) (lf 1548445)) (node (lf 1876165) (lf 12819300408) (lf 1876165) (lf 1876165)) (node (lf 3260711) (lf 8117414160427787976742) (lf 3260711) (lf 3260711))) (node (node (lf 778273) (lf 85766202163216) (lf 778273) (lf 778273)) (node (lf 57729259970569) (lf 963870381587300406) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407344877774) (lf 6936642379230459625480) (lf 131407344877774) (lf 131407344877774)) (node (lf 3457359) (lf 129754720993336) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 8707854098070271393852) (lf 1597573)) (node (lf 8191210140627507527822) (lf 100060658843664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509461643) (lf 900822184887844922) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315699) (lf 93467615510536) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 10939269136) (lf 5033271307) (lf 5033271307)) (node (lf 1941693) (lf 1134990677302951960) (lf 1941693) (lf 1941693)) (node (lf 135804116164759) (lf 981894677446475848) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025499227553852) (lf 8117450174931155845132) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1946329107) (lf 5100822574) (lf 1946329107) (lf 1946329107)) (node (lf 1405189058732695576) (lf 9150404801462079504412) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1585337444088922204) (lf 1044940126306500620) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3383707) (lf 909820588183601188) (lf 3383707) (lf 3383707))) (node (node (lf 12550643867) (lf 117660831105100) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 113254932676654) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 909835989198389318) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 6936777505910978658346) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 8707908145663846449220) (lf 1409392645)) (node (lf 1335331) (lf 7516717072) (lf 1335331) (lf 1335331)) (node (lf 12249124504285601153092) (lf 102262098198586) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986667575) (lf 8707709954294892953608) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559941) (lf 819744752580083736) (lf 15944059559941) (lf 15944059559941)) (node (lf 11289920815357227327522) (lf 900803493190172696) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003407855819) (lf 1117010363385823308) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 765693303332306964) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 900827140072210486) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 1134992876326354972) (lf 32439015923739) (lf 32439015923739)) (node (lf 942115) (lf 1062954525352886292) (lf 942115) (lf 942115)) (node (lf 3522833) (lf 909834881834975268) (lf 3522833) (lf 3522833))) (node (node (lf 85835946946058649289785356) (lf 119859854573658) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125357547602052) (lf 123151745384494) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726091) (lf 14093639762) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 8707709977384637136946) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3473785) (lf 8707854105766852788298) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 1135020364117164048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1835214) (lf 113254932774976) (lf 1835214) (lf 1835214)) (node (lf 1693423836756623416) (lf 8560280116893024223240) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5301985295) (lf 1116982327987077144) (lf 5301985295) (lf 5301985295)) (node (lf 1548437) (lf 1008889885857775640) (lf 1548437) (lf 1548437)) (node (lf 68725718605901) (lf 1117015860944175200) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056383) (lf 7231889370199221420052) (lf 2056383) (lf 2056383))) (node (node (lf 13745439023113) (lf 963877535123947578) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 9150512887853136592924) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1044940128319766570) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 1044956066809085988) (lf 3473695) (lf 3473695))) (node (node (lf 121506572181645) (lf 900803493189845008) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 138546787516462) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314408012) (lf 630578717038575624) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424585) (lf 7453367412465659838520) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 7600761203478323494936) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 1117015860944044096) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255266875) (lf 6936723446222775697420) (lf 8255266875) (lf 8255266875))) (node (node (lf 3422740499) (lf 1008913529384468508) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 819740897712652316) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 891817738707189768) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657838145) (lf 108861583835156) (lf 8657838145) (lf 8657838145))) (node (node (lf 828750302635278484) (lf 117660831105088) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564735) (lf 963870381587218478) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 891817742196850748) (lf 7047274535) (lf 7047274535)) (node (lf 3195179) (lf 8117450189224807006246) (lf 3195179) (lf 3195179))) (node (node (lf 778267) (lf 1116978477548142608) (lf 778267) (lf 778267)) (node (lf 13490512009) (lf 1116992771199598646) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242088) (lf 8117233999950018412552) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227987) (lf 7453367414664683094076) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 8707746011679214305340) (lf 90117)) (node (lf 1319067) (lf 109955994992656) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 846751500763168776) (lf 1990771) (lf 1990771))) (node (node (lf 10268778631) (lf 10939293760) (lf 10268778631) (lf 10268778631)) (node (lf 10994736874783047434250) (lf 819738698689396760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5570600981) (lf 963880277192048712) (lf 5570600981) (lf 5570600981)) (node (lf 16980598971) (lf 7231952416195958210572) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 1134996726765027356) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 927827290380156956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 9127583752) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162371) (lf 8707773011286746021908) (lf 3162371) (lf 3162371))) (node (node (lf 1946378259) (lf 10939662400) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 1135007169977434158) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 1044940129527726140) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 8117459196424061763622) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3473761) (lf 111063828348996) (lf 1204363)) (node (lf 6509830173) (lf 900822184887795728) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 1008908577555349562) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980582629) (lf 97865662087176) (lf 16980582629) (lf 16980582629))) (node (node (lf 11476770955) (lf 113260637044752) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 7600878297068635340824) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553853078) (lf 1117002666804641864) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599021) (lf 8707754992490189996044) (lf 16980599021) (lf 16980599021))) (node (node (lf 86321931657363) (lf 123151745310766) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622839) (lf 8264979100320919928860) (lf 16711622839) (lf 16711622839)) (node (lf 17248821469) (lf 882810540257738772) (lf 17248821469) (lf 17248821469)) (node (lf 3293449) (lf 846777889042399268) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 138549404860492) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 136347495432238) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 13288333382) (lf 15638241481) (lf 15638241481)) (node (lf 3391803) (lf 107763548586026) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 8560235114981610897478) (lf 4630814725)) (node (lf 1368227) (lf 1117002666804314128) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 9150566947541339553850) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 108860778528776) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797112474035109892) (lf 83567380529176) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 1008889885857677336) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 1117015860944044108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 945837291111481364) (lf 1007711) (lf 1007711))) (node (node (lf 10268893331) (lf 1008906383028650038) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 9150485866255372320796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 115461539381284) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 1062957271447273508) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736230924) (lf 1117015865977405536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687899719) (lf 1135020364117164078) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846250155) (lf 14765514844) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 115460666966066) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 8707854110164899299410) (lf 10134560903)) (node (lf 15503515783) (lf 1135026961187029008) (lf 15503515783) (lf 15503515783)) (node (lf 7718232147) (lf 136347495530560) (lf 7718232147) (lf 7718232147)) (node (lf 16712130745) (lf 7231790286609372577804) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143082815497) (lf 837759151358033948) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424767508531) (lf 9150512885654113337368) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321693) (lf 120959097626716) (lf 6510321693) (lf 6510321693)) (node (lf 9445859000902036996286) (lf 8707664924895688933396) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84626873552489231146975240) (lf 1116994973108994106) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1423205656265465884) (lf 9150566931048665137180) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7315693605) (lf 945860937054306354) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 6936777503711955402790) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615939732) (lf 1008889885857349648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486430125394151096454) (lf 7600896327959819272246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554371817700) (lf 7453115184498247565320) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293515) (lf 8707746009480191049784) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548871) (lf 3424599) (lf 8117477222917199183932) (lf 548871)) (node (lf 1269911) (lf 123151745138704) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 1116992771199696950) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2023667) (lf 9127100424) (lf 2023667) (lf 2023667))) (node (node (lf 110511187370117) (lf 138549404860483) (lf 110511187370117) (lf 110511187370117)) (node (lf 15771984011) (lf 83567984361496) (lf 15771984011) (lf 15771984011)) (node (lf 186923151409172) (lf 1117002666804346952) (lf 186923151409172) (lf 186923151409172)) (node (lf 16846250171) (lf 8560117989505461846028) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 4295344163) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 1134992876326207516) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 1062954524547579912) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 127553281785876) (lf 3227907) (lf 3227907))) (node (node (lf 3959644179) (lf 138549404860480) (lf 3959644179) (lf 3959644179)) (node (lf 11806208975238779568160) (lf 927843783054671918) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 945863686705791044) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 8117477210822571278374) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3162467) (lf 115461874925636) (lf 1597587)) (node (lf 4362346513) (lf 1116994970222805008) (lf 4362346513) (lf 4362346513)) (node (lf 59929625469003) (lf 900822185156345914) (lf 59929625469003) (lf 59929625469003)) (node (lf 138555110080740) (lf 101164197019656) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 11476885643) (lf 123158389325840) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 837753097870065688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 981897974504865868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050845) (lf 115458116829196) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537345173) (lf 136350381572142) (lf 10537345173) (lf 10537345173)) (node (lf 16711622809) (lf 85767007764508) (lf 16711622809) (lf 16711622809)) (node (lf 876645) (lf 909808494965243924) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 990893079265738788) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025421) (lf 981902377450422358) (lf 33537051025421) (lf 33537051025421)) (node (lf 6778593349) (lf 981894675969933358) (lf 6778593349) (lf 6778593349)) (node (lf 8255283307) (lf 13557555274) (lf 8255283307) (lf 8255283307)) (node (lf 3178813) (lf 129753781469226) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 129755660517446) (lf 10000375941)) (node (lf 160535408844834) (lf 119852807847952) (lf 160535408844834) (lf 160535408844834)) (node (lf 16040714439) (lf 109956263641152) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 8560199052099731406856) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771370446980) (lf 89620398833688) (lf 85771370446980) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 900803493458673688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321755) (lf 1135043453861691468) (lf 6510321755) (lf 6510321755)) (node (lf 115457138689183988937637950) (lf 7231871355800711905300) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 1116999922186387510) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 981870486714155036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 129749620613156) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 990902974870536228) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 138549404860528) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 119854284357678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930667) (lf 15839256684) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 7231970454783723536440) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 129757942218856) (lf 13355835527)) (node (lf 1908903) (lf 1135043453861691408) (lf 1908903) (lf 1908903)) (node (lf 7718199315) (lf 1117005965339246656) (lf 7718199315) (lf 7718199315)) (node (lf 2056315) (lf 8707529812508821061644) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784712) (lf 85767007526940) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 30239992635415) (lf 9150566928849641881624) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369933) (lf 860268901815189512) (lf 8389369933) (lf 8389369933)) (node (lf 8658067553) (lf 103364025614356) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330428900450345598984) (lf 5100797987) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685107357) (lf 1116978477548830748) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 1062954527366152242) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 101166210285606) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 85764994203664) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 900819985864589366) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 8559919828922833928200) (lf 7449731119) (lf 7449731119)) (node (lf 3490125) (lf 115461069619256) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 127555966140476) (lf 1138821)) (node (lf 1237135) (lf 837769590141796368) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 9150593966940080570422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 91268592222216) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 13086605328) (lf 1138699) (lf 1138699)) (node (lf 1941675) (lf 1008889885857529880) (lf 1941675) (lf 1941675)) (node (lf 12618104422856248573974) (lf 963880278936961096) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889492541) (lf 7305793435686459179020) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7748434236364146507923) (lf 109964249595950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405158271937331224) (lf 819740899189112860) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827031) (lf 909804095509356556) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 846767993437601828) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957988797898440714) (lf 109962102440008) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705568800) (lf 1135009369000722478) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642343) (lf 1044942878508122180) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227955) (lf 127554489745446) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 129755526299716) (lf 1409359877)) (node (lf 15100813469) (lf 117653516058640) (lf 15100813469) (lf 15100813469)) (node (lf 51132458639373) (lf 927843783054819386) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147447) (lf 103363220307976) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 138549404860432) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 837753101091291160) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 981902372551442508) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980353213) (lf 8560280119092047478796) (lf 16980353213) (lf 16980353213))) (node (node (lf 1237015) (lf 837769597188259894) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 1008892084880932892) (lf 33539064422427) (lf 33539064422427)) (node (lf 843843) (lf 990896931314827284) (lf 843843) (lf 843843)) (node (lf 3440913) (lf 990895278289027108) (lf 3440913) (lf 3440913))) (node (node (lf 51129237020685) (lf 1135024764781297750) (lf 51129237020685) (lf 51129237020685)) (node (lf 109964384813188) (lf 113254932774958) (lf 109964384813188) (lf 109964384813188)) (node (lf 7181262891) (lf 1062960575552520266) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 7231970451485188653106) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3375481) (lf 120959835799626) (lf 1105927)) (node (lf 1368103) (lf 138546787221520) (lf 1368103) (lf 1368103)) (node (lf 15101190345) (lf 109958679560256) (lf 15101190345) (lf 15101190345)) (node (lf 70926621024313) (lf 120955406614536) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3154255887) (lf 1008913529116033048) (lf 3154255887) (lf 3154255887)) (node (lf 1466517) (lf 927825091357147160) (lf 1466517) (lf 1466517)) (node (lf 6241869901) (lf 1117010363386036310) (lf 6241869901) (lf 6241869901)) (node (lf 2105535) (lf 8560036929110215540756) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 900822190994817082) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 1134992876326453276) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 891817740988891178) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 14764703780) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682645) (lf 819738698689216528) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 1117015860944044078) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930637) (lf 1062970465587028060) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 8117414170323392626744) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908921) (lf 702645109048705048) (lf 1908921) (lf 1908921)) (node (lf 120410953375891) (lf 1008926169741606976) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 9395535884) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 963859940924637212) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1116976278525575192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105181121531399715726917660) (lf 860285394489851912) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658034753) (lf 107762072190996) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715094446217) (lf 113260637044800) (lf 101715094446217) (lf 101715094446217)) (node (lf 2072765) (lf 100059853537326) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 14966784056) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 8707709970787567370278) (lf 3309863) (lf 3309863))) (node (node (lf 221207) (lf 85767007469584) (lf 221207) (lf 221207)) (node (lf 1477220814650114056) (lf 981884780365217846) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129856946281) (lf 7231790284410349322248) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490127) (lf 8560280143281303289912) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8707908141265799938108) (lf 1138823)) (node (lf 1318945) (lf 100063074762768) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212802) (lf 102259682181178) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16309182643) (lf 8560054936911655288840) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885902347) (lf 4496818192) (lf 2885902347) (lf 2885902347)) (node (lf 1941645) (lf 6863008534118911098904) (lf 1941645) (lf 1941645)) (node (lf 135804116066455) (lf 9298140907827865796680) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227422780) (lf 8560172032700990390284) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1946361877) (lf 13086851118) (lf 1946361877) (lf 1946361877)) (node (lf 1515703) (lf 9297978754052024352796) (lf 1515703) (lf 1515703)) (node (lf 1585320401457348640) (lf 105013292859412) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178761) (lf 11408850980) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 123156241842252) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 117653516058670) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 909835982755938374) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178809) (lf 6936804527508742930474) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 7748542346939895201862) (lf 2483134469)) (node (lf 303139) (lf 136347495432208) (lf 303139) (lf 303139)) (node (lf 12249124504285601153036) (lf 1116994970222952506) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712130803) (lf 7453367386077380771848) (lf 16712130803) (lf 16712130803))) (node (node (lf 42332338626565) (lf 878301993096364056) (lf 42332338626565) (lf 42332338626565)) (node (lf 11289920813158002606098) (lf 83567984508952) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410684874907) (lf 1135024762163740748) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 801722100888141844) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 100066497495094) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 900805692481929244) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 1062930883168428052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 945863679390810148) (lf 3277077) (lf 3277077))) (node (node (lf 85837127537679366701088780) (lf 1135026963804553306) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 7516815406) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 990907379560972370) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 107764085456946) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 120960372670546) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 981902372551442448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15034073288) (lf 117653516156992) (lf 15034073288) (lf 15034073288)) (node (lf 1693419988264484920) (lf 8707908112678497615880) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 13892706443) (lf 1116999920173121560) (lf 13892706443) (lf 13892706443)) (node (lf 103366442500244) (lf 83570400526360) (lf 103366442500244) (lf 103366442500244)) (node (lf 51133398229021) (lf 1135043453861691504) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 93468420816916) (lf 2023663) (lf 2023663))) (node (node (lf 31337759301641) (lf 1008908582051905594) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311901) (lf 8043744272225569259548) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 1062942977796333610) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 1062970465587003428) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730837) (lf 83567984181264) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 1135043453861691438) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590604) (lf 6567671468958578475016) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3457353) (lf 7748515317645549535288) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747488267) (lf 8264843990133075312664) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970752647314) (lf 1135030259721961536) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 91268860657676) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422773267) (lf 89620667564060) (lf 3422773267) (lf 3422773267)) (node (lf 100617327796375) (lf 837755296490569756) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 891787499385962504) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 8117459186528457113620) (lf 17249050873) (lf 17249050873))) (node (node (lf 828746454143238280) (lf 119857706909760) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532543) (lf 981884780365135918) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 891816086688284732) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 8560172046994641551398) (lf 3244331) (lf 3244331))) (node (node (lf 188431) (lf 1134992876326060048) (lf 188431) (lf 188431)) (node (lf 15638012101) (lf 1135007169977516086) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171752) (lf 8559955857719852957704) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3277139) (lf 7748515319844572790844) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 108864268189756) (lf 155653)) (node (lf 1319063) (lf 5100650512) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 9298059833138968330294) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986896947) (lf 882780298319003656) (lf 7986896947) (lf 7986896947))) (node (node (lf 110511187370119) (lf 10939367491) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736881380117200906) (lf 837753097467314200) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241689621) (lf 981894675969966152) (lf 6241689621) (lf 6241689621)) (node (lf 16846315739) (lf 7453313345080875483148) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 1134992876326379548) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1008892084880785436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499295900) (lf 990896930509520904) (lf 138553499295900) (lf 138553499295900)) (node (lf 3187075) (lf 115458653700116) (lf 3187075) (lf 3187075))) (node (node (lf 1946378251) (lf 13087146048) (lf 1946378251) (lf 1946378251)) (node (lf 1564855) (lf 102258876825646) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 1062952873400983612) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 8707755006783841157158) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3490145) (lf 8117477227315245695044) (lf 1335435)) (node (lf 2214797329) (lf 102259682131984) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688581) (lf 102262098100282) (lf 51132458688581) (lf 51132458688581)) (node (lf 2072825) (lf 8117369107938839773192) (lf 2072825) (lf 2072825))) (node (node (lf 13624254603) (lf 117658683621392) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 8264961083723387158552) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798001593970114710) (lf 1135017065582559304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 111060070252556) (lf 16980599005) (lf 16980599005))) (node (node (lf 10268876947) (lf 123158389325870) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297241) (lf 837755300114546716) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304993) (lf 891817739512496148) (lf 15101304993) (lf 15101304993)) (node (lf 3326217) (lf 882806686598234148) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 113260637323342) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 138546787123246) (lf 1728707) (lf 1728707)) (node (lf 16712016073) (lf 990900782491205702) (lf 16712016073) (lf 16712016073)) (node (lf 3473723) (lf 111062083518506) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 8707809067571555745862) (lf 9463472261)) (node (lf 1400995) (lf 1135017065582231568) (lf 1400995) (lf 1400995)) (node (lf 13893198023) (lf 9298167921729048674362) (lf 13893198023) (lf 13893198023)) (node (lf 16577880247) (lf 8117459179931387346952) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797112474236461060) (lf 107212584779800) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16308953267) (lf 83570400428056) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029609626) (lf 1135030259721961548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 9932406804) (lf 974959) (lf 974959))) (node (node (lf 10268893319) (lf 1008913531129298998) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 9298059818845317169180) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 1564708) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 13288128548) (lf 3473689) (lf 3473689))) (node (node (lf 86322065875085) (lf 1135030262339436640) (lf 86322065875085) (lf 86322065875085)) (node (lf 47833655336967) (lf 1117010363385823278) (lf 47833655336967) (lf 47833655336967)) (node (lf 15772246187) (lf 14764728412) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 120958225186866) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 8707908153360427843666) (lf 11208302727)) (node (lf 1035927981061849222) (lf 1117015860944044048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839151123) (lf 138546787221568) (lf 5839151123) (lf 5839151123)) (node (lf 17249018089) (lf 7453151215494289850380) (lf 17249018089) (lf 17249018089))) (node (node (lf 10035172900632860393480) (lf 89620667170844) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 9298086838244058185752) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057741) (lf 127556167467103) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105473) (lf 101165002326036) (lf 2105473) (lf 2105473))) (node (node (lf 10330320810210796666888) (lf 1135009371618508858) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1548475) (lf 9298140883638609985564) (lf 1548475) (lf 1548475)) (node (lf 6778560549) (lf 12819251250) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 7453286337776762372134) (lf 3260709) (lf 3260709))) (node (node (lf 8117414157133615939724) (lf 83570400100368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466154191170060422) (lf 8043618185729653817398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 7748263089678137262088) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 108863999754296) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3473751) (lf 8707773033276978577468) (lf 155659)) (node (lf 1269903) (lf 7516569616) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 1135007169977614390) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056435) (lf 990866690986508296) (lf 2056435) (lf 2056435))) (node (node (lf 13490004101) (lf 89620398407696) (lf 13490004101) (lf 13490004101)) (node (lf 1053944578863022218) (lf 927825091356901400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 186923151294484) (lf 1135017065582264392) (lf 186923151294484) (lf 186923151294484)) (node (lf 16846119099) (lf 8707691942095406694412) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 10939269166) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 6863008536317934354460) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 1062924286098661384) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 129752305074196) (lf 3285391) (lf 3285391))) (node (node (lf 6107127827) (lf 138551552344128) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705601592) (lf 1008908577555300398) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 13154902084) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 115459861659686) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 8560235113882099269700) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 1135009369000722448) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688525) (lf 900822187572265018) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023543) (lf 8117396129536604045320) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 10939662352) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 7379535382582227583000) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825607806998102042) (lf 1008919572671742028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249050813) (lf 120955675049996) (lf 17249050813) (lf 17249050813))) (node (node (lf 10268876933) (lf 136347495456814) (lf 10268876933) (lf 10268876933)) (node (lf 16711622809) (lf 927827290380304412) (lf 16711622809) (lf 16711622809)) (node (lf 942181) (lf 945860935041040404) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 1044936275599491108) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 981902379597906006) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899512325) (lf 109958679560238) (lf 4899512325) (lf 4899512325)) (node (lf 7315742795) (lf 13556768842) (lf 7315742795) (lf 7315742795)) (node (lf 3244349) (lf 6936804531906789441586) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221601413) (lf 3506545) (lf 8707854103567829532742) (lf 13221601413)) (node (lf 1315106069256880132) (lf 123151745384464) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893165199) (lf 963880277192015936) (lf 13893165199) (lf 13893165199)) (node (lf 9150697582724241866934) (lf 8707773004689676255240) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 83567984533528) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 900803495874592792) (lf 1515699) (lf 1515699)) (node (lf 53332555817037) (lf 8043744299713359953998) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105595) (lf 7305658332095684329492) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 1135007172595253302) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 1008892084881031196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 12819152934) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1062960569982205988) (lf 3391773) (lf 3391773))) (node (node (lf 121508719730843) (lf 1135043456478969976) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217785703672605851654) (lf 1117012562409111598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722712141) (lf 15838576735) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162439) (lf 7305757431078695960632) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 8707908158857985982556) (lf 11208417415)) (node (lf 12416508041) (lf 702645107840745496) (lf 12416508041) (lf 12416508041)) (node (lf 63227757748243) (lf 1135020364117164096) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615731) (lf 828739301008506892) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224996691971768328) (lf 89620667269148) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 65424633258023) (lf 1008889886931681304) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241755165) (lf 105012487553032) (lf 6241755165) (lf 6241755165)) (node (lf 8658067521) (lf 8560136008302017871892) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330428900450345582600) (lf 10939367488) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980091067) (lf 1134992876326748188) (lf 16980091067) (lf 16980091067)) (node (lf 1941733) (lf 882810542673657912) (lf 1941733) (lf 1941733)) (node (lf 3211559) (lf 7305757421183091310630) (lf 3211559) (lf 3211559))) (node (node (lf 270359) (lf 819740897712504848) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 100060658925622) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 8707493781512778776584) (lf 16040943823) (lf 16040943823)) (node (lf 3359055) (lf 120958627840056) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 129754989428796) (lf 1204357)) (node (lf 1564823) (lf 100059853537296) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 1116992771199991862) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 6936741458422261956616) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812045835) (lf 100066497314832) (lf 1812045835) (lf 1812045835)) (node (lf 15906201741) (lf 83570400280600) (lf 15906201741) (lf 15906201741)) (node (lf 135804116164807) (lf 9298122893429356281928) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 7453367388276404027404) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 5100650531) (lf 1220629) (lf 1220629)) (node (lf 1405189058732695606) (lf 7600878299267658596380) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827023) (lf 12818939916) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 11140382756) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 109964249923656) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 109955995140142) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1062957277017636932) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277107) (lf 129753513033766) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 8560280149878373056580) (lf 2483101701)) (node (lf 15100813465) (lf 119852807749648) (lf 15100813465) (lf 15100813465)) (node (lf 59928551661581) (lf 963872580610654266) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896983) (lf 8117414143935113560072) (lf 7986896983) (lf 7986896983))) (node (node (lf 15944059559947) (lf 138546787147792) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878437907) (lf 9150422813661565763608) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 1008923970718318668) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 8707854071681992327180) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1677910035) (lf 100066497396790) (lf 1677910035) (lf 1677910035)) (node (lf 67624059232299) (lf 85769423683612) (lf 67624059232299) (lf 67624059232299)) (node (lf 942187) (lf 990873288258060308) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 1044938474622779428) (lf 3457297) (lf 3457297))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026930679425286276) (lf 117653516156974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 1062960569982378058) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 8117414167024857743410) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 127556905664586) (lf 1006706695)) (node (lf 30239724199943) (lf 963883575726948368) (lf 30239724199943) (lf 30239724199943)) (node (lf 15034073288) (lf 1117002666804314176) (lf 15034073288) (lf 15034073288)) (node (lf 1693423836756623464) (lf 127552476479496) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5301739535) (lf 89620399128600) (lf 5301739535) (lf 5301739535)) (node (lf 1548473) (lf 963853888912982040) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 9150593986731289870426) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 8707610881700160389140) (lf 2056439) (lf 2056439))) (node (node (lf 7896026202252887867526) (lf 102265520750650) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222026781) (lf 7896134290838605381660) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 12819185706) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 15570108452) (lf 3359007) (lf 3359007))) (node (node (lf 121506840682637) (lf 837753097467133968) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486189767) (lf 1135030259721961518) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314408036) (lf 1062977068226936936) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 8560136028093227171896) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 1908873) (lf 7379400274593406222360) (lf 1908873) (lf 1908873)) (node (lf 1089990970954113218) (lf 1135026961187029056) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332443) (lf 990868890009763852) (lf 8255332443) (lf 8255332443))) (node (node (lf 3422724115) (lf 981874339434151964) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1134990677303492632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 846751503112175624) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969249) (lf 8560172037099036901396) (lf 8657969249) (lf 8657969249))) (node (node (lf 6789122479188201341064) (lf 113262784528448) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091037) (lf 900819985864507438) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 1044940129259290680) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 7305793449980110340134) (lf 3326247) (lf 3326247))) (node (node (lf 221199) (lf 1008892084880637968) (lf 221199) (lf 221199)) (node (lf 13490512069) (lf 1008906378532094006) (lf 13490512069) (lf 13490512069)) (node (lf 70926084186217) (lf 7453151213295266594824) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539279) (lf 8707854095871248138296) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 108864805060676) (lf 1204359)) (node (lf 2214830105) (lf 1116992771199516688) (lf 2214830105) (lf 2214830105)) (node (lf 981897982089117834) (lf 927843783054721082) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980582643) (lf 8707628889501600137224) (lf 16980582643) (lf 16980582643))) (node (node (lf 5033517067) (lf 13086752784) (lf 5033517067) (lf 5033517067)) (node (lf 15906349197) (lf 819738699360550936) (lf 15906349197) (lf 15906349197)) (node (lf 1108007568553951430) (lf 1008916275210747976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672121417788) (lf 8707745985290935238668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677893637) (lf 119857706909742) (lf 1677893637) (lf 1677893637)) (node (lf 12416639129) (lf 837755296893321244) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695200) (lf 860280997248581652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 828760191729549348) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 10939662412) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 119852807749678) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 945864786217418822) (lf 16712016103) (lf 16712016103)) (node (lf 3277113) (lf 101166478721066) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 111063962566726) (lf 4630618117)) (node (lf 319523) (lf 138546787123216) (lf 319523) (lf 319523)) (node (lf 12249124504285601103884) (lf 1135009369000869946) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712130791) (lf 107761266884616) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143965709) (lf 837759151089598488) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289920815357025861650) (lf 927825091357048856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855771) (lf 1008926169741606988) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 828743699055018004) (lf 1056863) (lf 1056863))) (node (node (lf 3691175955) (lf 107214598144054) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 8043681221830785957916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 105015306240036) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 13153894436) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 123156241973344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 136347495530542) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943819) (lf 1044950575089516626) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 108863597101106) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 3539321) (lf 127557442535506) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 117655261069328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1835208) (lf 119852807848000) (lf 1835208) (lf 1835208)) (node (lf 13872528070710259417144) (lf 666609713080860684) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706439) (lf 1134996726496591896) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 1116976278525280280) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 105013293342740) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 6936777493816350752788) (lf 2023615) (lf 2023615))) (node (node (lf 18143619751945) (lf 1008913531397734458) (lf 18143619751945) (lf 18143619751945)) (node (lf 1423172670715281436) (lf 8265105201110486532124) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7047258181) (lf 828760194346844210) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 1062977062656868388) (lf 3522847) (lf 3522847))) (node (node (lf 121508719730829) (lf 927825091356721168) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393151111) (lf 837769590544482358) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314358860) (lf 6936606350433440595976) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3162443) (lf 107764488110136) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 702645112269930520) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 136347495825472) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 93467883945996) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570256915) (lf 85769423708188) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418983) (lf 85766202310684) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499295962) (lf 909832137216704520) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050849) (lf 8707754996888236507156) (lf 17249050849) (lf 17249050849))) (node (node (lf 828750302635278472) (lf 119859854393408) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516155) (lf 1008906378532012078) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 909830485197799484) (lf 6912794663) (lf 6912794663)) (node (lf 3260715) (lf 7453376409769309945894) (lf 3260715) (lf 3260715))) (node (node (lf 778263) (lf 100059182383120) (lf 778263) (lf 778263)) (node (lf 13490495625) (lf 900819986133090358) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200723052) (lf 747672307484622856) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293523) (lf 107764756545596) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 7748542341442337062972) (lf 90119)) (node (lf 1319055) (lf 117653515911184) (lf 1319055) (lf 1319055)) (node (lf 58829174317131) (lf 963870381587398710) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255332403) (lf 909801896485879816) (lf 8255332403) (lf 8255332403))) (node (node (lf 13490004103) (lf 113260637044803) (lf 13490004103) (lf 13490004103)) (node (lf 12550758539) (lf 83567179055128) (lf 12550758539) (lf 12550758539)) (node (lf 186923151409220) (lf 1008916274136842312) (lf 186923151409220) (lf 186923151409220)) (node (lf 16846315707) (lf 101164465455116) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 100066497314862) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 85769423536156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1044940126038065160) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 8560235087493820203028) (lf 3195139) (lf 3195139))) (node (node (lf 3959660571) (lf 136350381572160) (lf 3959660571) (lf 3959660571)) (node (lf 35738222010401) (lf 900822184887795758) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040911015) (lf 891820491177246788) (lf 16040911015) (lf 16040911015)) (node (lf 3440943) (lf 7748542329347709157414) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3514795) (lf 8560199085085080240196) (lf 1597579)) (node (lf 4362346521) (lf 981886979388424208) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710789) (lf 1116994970222854202) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040037) (lf 8560090965708674318344) (lf 2040037) (lf 2040037))) (node (node (lf 11476787339) (lf 119857706909712) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 819738702581776408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1794139) (lf 9298276015816687157320) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 8117477196528920117260) (lf 16980598973) (lf 16980598973))) (node (node (lf 10537312403) (lf 10939662382) (lf 10537312403) (lf 10537312403)) (node (lf 1515673) (lf 9150422815860589019164) (lf 1515673) (lf 1515673)) (node (lf 1153045214564941984) (lf 891794096455729172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178765) (lf 945857082320945188) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 1117005970372755534) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 109956263641134) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 990900776048754758) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506491) (lf 120957688315946) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 120959567364166) (lf 10000343173)) (node (lf 1466531) (lf 113254932774928) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 1135009369001164858) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 8707754990291166740488) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246859) (lf 900827138058944536) (lf 10537246859) (lf 10537246859)) (node (lf 12550824083) (lf 1116976278525181976) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956382669815962) (lf 136347495825484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 990873288056274964) (lf 974943) (lf 974943))) (node (node (lf 12282175639) (lf 100066497790006) (lf 12282175639) (lf 12282175639)) (node (lf 138001260044443) (lf 927827290380402716) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 778276) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 990900775847247908) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 136350381572208) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687948871) (lf 1135024762163740718) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234301610) (lf 15570821224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 127555295051826) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 127558113624156) (lf 13355786375)) (node (lf 1515687) (lf 136347495825424) (lf 1515687) (lf 1515687)) (node (lf 7718264915) (lf 963883575726948416) (lf 7718264915) (lf 7718264915)) (node (lf 17249018041) (lf 81373255860236) (lf 17249018041) (lf 17249018041))) (node (node (lf 1224988445433233416) (lf 107212853215260) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 8265123213309972791320) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555702301) (lf 129755190755423) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067577) (lf 8560117993903508357140) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598996) (lf 109962102112320) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685107357) (lf 9150593952646429409308) (lf 12685107357) (lf 12685107357)) (node (lf 15906709733) (lf 11946156082) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 8707664934791293583398) (lf 3309861) (lf 3309861))) (node (node (lf 8117414155484147122316) (lf 1116976278524854288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 9150422830154240180278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 76974940848136) (lf 7584211023) (lf 7584211023)) (node (lf 3391821) (lf 111063023042616) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 115461338054716) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 136347495284752) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 9150512902146787754038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990867) (lf 1044909887320260616) (lf 1990867) (lf 1990867))) (node (node (lf 13490135177) (lf 89620666875920) (lf 13490135177) (lf 13490135177)) (node (lf 1548459) (lf 963853888912736280) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 7896134315027861192776) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 103363488743436) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 4496818222) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 819740898383806492) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 882810539720867852) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 8560280123490093989908) (lf 3293443) (lf 3293443))) (node (node (lf 3959644171) (lf 109962102145096) (lf 3959644171) (lf 3959644171)) (node (lf 96718788228421268288241696) (lf 102262098051118) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 13154115652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 8560235097389424853030) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3228003) (lf 120959433146436) (lf 1089541)) (node (lf 6510092321) (lf 109955995140112) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710733) (lf 9150485882748046737466) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147507) (lf 7305757404690416893960) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624500363) (lf 13087146000) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 837753098675372056) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1117005965339246668) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484317) (lf 127552744914956) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537312389) (lf 136352529055790) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 963856087936139292) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 12819005460) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 882808885621522468) (lf 3375377) (lf 3375377))) (node (node (lf 33537319477269) (lf 117658683834454) (lf 33537319477269) (lf 33537319477269)) (node (lf 97926681079912863791333380) (lf 1117002666804314158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 7231952437086679138354) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 8707908146763358076998) (lf 13221666949)) (node (lf 1315106069256880132) (lf 7516815376) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 981894675969933376) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 115457848393736) (lf 2039929) (lf 2039929))) (node (node (lf 1140973579) (lf 107212584878104) (lf 1140973579) (lf 1140973579)) (node (lf 12685041813) (lf 9150485864056349065240) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057755) (lf 8265105228598277226574) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 7453232284685629177876) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 102265520652346) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 85769423781916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1062940778773078054) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 14093533220) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 702645106632753168) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 1135026961187029038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930661) (lf 1044956072647655516) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211591) (lf 7748479288848530505784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 15637733513) (lf 6715317487938654404632) (lf 15637733513) (lf 15637733513)) (node (lf 102158438020456222074355730) (lf 981902372551442496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615723) (lf 882782497342259212) (lf 8389615723) (lf 8389615723))) (node (node (lf 1204243) (lf 85767007789084) (lf 1204243) (lf 1204243)) (node (lf 65424633258007) (lf 9150593950447406153752) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369885) (lf 74773166325768) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 7305793440084505690132) (lf 8658034801) (lf 8658034801))) (node (node (lf 84122774184073) (lf 5100822592) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100906021021) (lf 9298275991627431346204) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 12348547128) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 103365233573926) (lf 3227943) (lf 3227943))) (node (node (lf 270351) (lf 837755296490422288) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 927841584031465526) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 666607514057605128) (lf 16040911055) (lf 16040911055)) (node (lf 3408207) (lf 127555697705016) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 8560280145480326545468) (lf 1335429)) (node (lf 1564815) (lf 900819985864507408) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 9298276005921082507318) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 7231889363602151653384) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 102265520603152) (lf 2885787659) (lf 2885787659)) (node (lf 1548429) (lf 1116976278525034520) (lf 1548429) (lf 1548429)) (node (lf 118211661586583) (lf 8265123239698251857992) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553884) (lf 107761535320076) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1677893651) (lf 10939367470) (lf 1677893651) (lf 1677893651)) (node (lf 1405189058262908952) (lf 819740901605031964) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843297) (lf 9396019212) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 846770192460890148) (lf 3482023) (lf 3482023))) (node (node (lf 10537361547) (lf 1117002671837872200) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 5100797998) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 1062957271447494724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326259) (lf 8707908129171172032550) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 8707854102468317904964) (lf 4630585349)) (node (lf 123156108116120) (lf 123151745286160) (lf 123156108116120) (lf 123156108116120)) (node (lf 59929625468941) (lf 1008908577555447866) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896951) (lf 8560136001704948105224) (lf 7986896951) (lf 7986896951))) (node (node (lf 42332338626571) (lf 89620398587928) (lf 42332338626571) (lf 42332338626571)) (node (lf 11289668611578869858322) (lf 9297996766251510611992) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733373595) (lf 117655261069388) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 8707908114877520871436) (lf 1056891) (lf 1056891))) (node (node (lf 1677910023) (lf 107214598045750) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232283) (lf 1116978477548437532) (lf 67624059232283) (lf 67624059232283)) (node (lf 942147) (lf 1044940126843371540) (lf 942147) (lf 942147)) (node (lf 3490065) (lf 1062952873400696868) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569869) (lf 119857707090010) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026930679425286276) (lf 119852807847982) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 14094426194) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 8560136024794692288562) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 129755928952906) (lf 1543577607)) (node (lf 56628540203047) (lf 981897974504865808) (lf 56628540203047) (lf 56628540203047)) (node (lf 1687752) (lf 1135017065582231616) (lf 1687752) (lf 1687752)) (node (lf 13872528070710259417144) (lf 129751499767816) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154239495) (lf 107212585173016) (lf 3154239495) (lf 3154239495)) (node (lf 1515669) (lf 981868287690899480) (lf 1515669) (lf 1515669)) (node (lf 6241869853) (lf 9298167939321234718810) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 6936741465019331723284) (lf 2056431) (lf 2056431))) (node (node (lf 1253401) (lf 927843788759089210) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 8043708243428550230044) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 11409285162) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 15838576676) (lf 3440927) (lf 3440927))) (node (node (lf 103914386137229) (lf 83567178874896) (lf 103914386137229) (lf 103914386137229)) (node (lf 113812943986823) (lf 136347495825454) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429734148749317144652) (lf 5460866824533992112136) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3408201) (lf 7305793459875714990136) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (node (lf 127555698213000) (lf 702645109854011416) (lf 127555698213000) (lf 127555698213000)) (node (lf 981902380672499858) (lf 123152819290176) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332411) (lf 1062926485121433612) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570207763) (lf 1008895937198424092) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 9298275989428408090648) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 882810539452432392) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 8707745989688981749780) (lf 8657969217) (lf 8657969217))) (node (node (lf 720660063086346376) (lf 117658683621440) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091037) (lf 100060658843694) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 882810542942093372) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 107763280150566) (lf 3162411) (lf 3162411))) (node (node (lf 516123) (lf 85769423388688) (lf 516123) (lf 516123)) (node (lf 15638012103) (lf 100063074844726) (lf 15638012103) (lf 15638012103)) (node (lf 13577380161132323242088) (lf 81372987424776) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162451) (lf 8707908139066776682552) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 8117459212916736180292) (lf 1335431)) (node (lf 2214830097) (lf 1135007169977434128) (lf 2214830097) (lf 2214830097)) (node (lf 1053955576127045770) (lf 963872580610555962) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2040051) (lf 6936777487219280986120) (lf 2040051) (lf 2040051))) (node (node (lf 9597722763) (lf 10939367440) (lf 9597722763) (lf 9597722763)) (node (lf 129754989936780) (lf 7379517368183718068248) (lf 129754989936780) (lf 129754989936780)) (node (lf 999917328870719638) (lf 9150593976835685220424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050138345532) (lf 108861046964236) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1946329093) (lf 123151745138723) (lf 1946329093) (lf 1946329093)) (node (lf 16711622839) (lf 7379535384781250838556) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 860285395295158292) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227913) (lf 846774590507466788) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 136350381572172) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 123151745286190) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 945864779774967878) (lf 15638257865) (lf 15638257865)) (node (lf 3326265) (lf 8707709972986590625834) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 115462009143366) (lf 2483200005)) (node (lf 352291) (lf 109956263641104) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 7896134307331279798330) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 8117450172732132589576) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797105876965343236) (lf 83567178965016) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 92487031319406406267060242) (lf 963853888912883736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956933029675210) (lf 1135026961187029068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 846758097832935444) (lf 1007735) (lf 1007735))) (node (node (lf 5838659603) (lf 927841589735833654) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 8265042150715703230492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 103360468844580) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 990899676335603748) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280076) (lf 123158389456992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 138546787221550) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943787) (lf 1062964973599031378) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 8707755013380910923826) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 129756465823826) (lf 4765048839)) (node (lf 12282290311) (lf 1135024762163740688) (lf 12282290311) (lf 12282290311)) (node (lf 1728595) (lf 123151745384512) (lf 1728595) (lf 1728595)) (node (lf 1693423836756508728) (lf 6124985642184786214924) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 113259295359110) (lf 89620667023388) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772796967) (lf 1134990677303197720) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321741) (lf 107764958093380) (lf 6510321741) (lf 6510321741)) (node (lf 1958111) (lf 7231925398996240449556) (lf 1958111) (lf 1958111))) (node (node (lf 31338296188949) (lf 102265521045562) (lf 31338296188949) (lf 31338296188949)) (node (lf 1423205656265465914) (lf 9298122869240100470812) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047258149) (lf 882810542271004722) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 6936741474914936373286) (lf 3178789) (lf 3178789))) (node (node (lf 6936696433977169445004) (lf 963853888912556048) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489772093634) (lf 7379535399074901999670) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484331) (lf 7231754255613330292744) (lf 16980484331) (lf 16980484331)) (node (lf 3244363) (lf 8117450199120411656248) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205138888510980100) (lf 10939293712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 9150287705672744402968) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241804357) (lf 138546787516480) (lf 6241804357) (lf 6241804357)) (node (lf 16980599019) (lf 6936777489418304241676) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 107212853608476) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 900805692213280796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160135155868) (lf 945860934235734024) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249018081) (lf 111060607123476) (lf 17249018081) (lf 17249018081))) (node (node (lf 828750302635262088) (lf 123156241842240) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516151) (lf 100063074762798) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 12819333180) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 7748524314949199642662) (lf 3309867) (lf 3309867))) (node (node (lf 778255) (lf 102258474074128) (lf 778255) (lf 778255)) (node (lf 15638012041) (lf 8265042165009354391606) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723048) (lf 765686706262540296) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342675) (lf 8117450201319434911804) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p33618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c23f8ec69ea312142418f50a293318c5a883551875451e1d28478a17315dc02d859b106f020441b872390361c8a3c1d0b90f05451606982ac8e2b15ec30282ed0a76097438a8832869f0e0c1a7514387061a0c1a751418332079289fc4fb08b944f6373869aa27715742cd5139847e025c1424eb58802112c1f34ea79d4e40c41f7901c9d4f0fc41f690489d3b3a1c0b08e669d2b3a5474e8e99084e3ad274ece951d4e109474e4ea788563a567548ea708623a52366c6d50d9a19a289bc6e90d3544d60a484a0a14f0e6c2d990a7105d44ce2168429206d44c6101820b02ed44be1c1860d0c220d2a417c23f013a0a123e4c81b0f911dee101820b02f91cf640d873c8e6b41a4213842f205e41cc7564637845a1bd428385e90702034c197881d104621cc42587550f0621c439a8849225a0ab407480eb0bfa17fc13c857900b2025c01885af0ab60a143bf877b10362144387882f0ede003c29d825d027a18dc10086cb030219ac1a7512d8bd20e0406982aaa2571ba433885d309b21a742fe912990ca219c42251278dda0e3a28fc5070dea147a892c3af0ba6166283ac0c720ea01a401651238ac616bc11f809704a20a0c890d0b30ebd1e3e04e828282ff217c3c7417b82f608140bf447d822211f2179c37f05e51f0e38e87c2a1f30dec87c511f806e0eba88ec0a50839446e0cd8197083944663d9911790e61e0a88ac5070a3e06ec889c81f0e9b219c3a65111829205f2887d0b90fd9443633f867d0aad442e2de85f0a213029420f51078b82107c20d80250d0a155a882c1f501d1440e34084f90d6944060c484aaa1ff17a42ff50fd814a108287dc7bb104b209c41250f9845e0e4a0f4c67b03220cf20f3c1e7040607a23eec53b0fba176a127c55f049d43de2be805f079d43d683d90f380fe21863b0871d90c21c72871c0450195093612690e2907b10a441e50e9887e115a86fc5590ec5435e3e687c0907b0a6c74348358a8614f41fc83e28fbb20ec42f882a849708ec1254251847600ec12847c58b5a175a388c5af0bad1c2611881788e0b0ebc2ed87c50ab3214441e424d8ab215b42b88ff11e523f741cb80430fba093486b87610ece1c1438487110a5e20d43e483af0b9a166286bcf290ae23f7402190e88eef437c3bb424d8fba3ca42b88fdd008608ec2b68ff10ab2150c29e83e907d60fc47f28e2b00ce0f8c2228fe70b5a1c1412647dd9e5215c47ee8043072e15b47f885590fba43cc1d783e921ad43ce79485711fba010c2ac90f18f921c44877c76720f51f7621384351fce029474347058ece1c443e48f290ae23f7402183970ab21c1477287dd075e10c421a8fed1d0e43b60ec90eb8096032a3eec5711fba15a47f785450a8614f46b88d7307d20fac1f88fe51c56019c1f18047089a00b4080817101211c163b387110f921d7c38287dd1e5215c47ee8043072e15a47f785590a86150429e8d711ae643ac7f38427075e120c1f483eb07e23fac7f28e2b00ce0f8c1f28497087e1134207840b0132129c743847b008a043c04880cb04620862875c5711fba150c29f8421090612147f684af1fd543a62ac907aa1bb192c0a98302a1af435c86e8fe6a1af43a46b88d73007a010401b8e871dca38ac05090d6a1d30e5c2ac853d0126009c00d856d0ad23fc47f78f290b5a0fac7f283e3087e103c873c7dd0e0a43963af907aa1bb43747f283eb21c715a47f750dd8a7a009c00d90dca1c31f7486fc85f0f81437622283e2a1b709d471550d98fba217c3af50d78036004c04f809121ab05c40b78218a1a7192c0a984a0a1a3088c100851d0eaa21cc40e473b8eca210439d50cf8fba217c39350cd8cc2199437150cb8cba43263a3882710b5431634084c28bbb0e8c86245d98bba14ac2ec50c78b5a10ac2ed50c58b8a02bc20f50c38d160d2a080c10302020862860c30d0b350ece1cf83b2a0eb07140e780c70432040412180cb005a071483a50bfa11605f283ac1cf20e91dd60a3831d02e91c5638a8774a17b1dcc3e9c81b0fa542ee36585ff10e242e64398842a16f217c3ee47cd8e0a1f3285ac29b1ead42c6858802f21393c662d785ad1e3142ce42f8776a16300d401b8f3c9f43052410c479f8e2a1e7a3fdc5af0b5a3e82386c70d0ff542be2bb83cca15b1c2441a47958e1a1e523e7c7090f9d42a61cf90a88ff31f7c42887f8a1570e7c1db476d8eda21843c843b9873e0ee2854c3f50765429e20790a58fc61dfa851c5db0fba217c41d50a18dd217fa84fc8610ed90ed62b5839f07f60ed284ec39f0ae20ee23f1c7110fc5426e3b688610ef1426637786588ed7217c3b547938f26425e428877aa12b03b4849c8232123212c39a508f829a0544016508d829e052c016508b828a050c01650898d02066c261471981a603aa1c8c37b07211c5e2f486f50a12034c116851f103a208c38c871710221cd442484ab01d210bc2fe50879fba11fc7f55085840a082c0f250838462051c0be4fe9832e066c2104fd9a1063fa421a8fd8a10710bc2148fe2a103090c010854b04c941fe103820d03c941f61f583f11c8541ee11d824ca0f31b4c3668287069d41de034907580da0862839c04d077137666ec9073006200d472e50739bb237bc01d8dd69bb300cc01c803f1bb141c68388eb1086641a2838c43508623ab2837c22f071d) (ReplayFast.packedGroup 6 0x44140df51d38ade0ec28e8c6ed0721473e0cd84c4a39b179c22051cb8b1a0f928e4c18909ba471e33884aaa38b1ec443651c38ac647068c991bfa1be176a8dec1a50d1a1312300c11b037917ee30086bb0bf546ee11091b98dee0e428dbc7370f7546d637c8390a36720943c551b181aa11028d7d09101d546b642485fea35706fc889851ca3531a0426251a78bce0ef422151a58f7a213a8d1d19d0a411d1e3a387baa343062433884610951467e28e919d904a21328cdd0af01d545c63f6872ea2c717ac156474fa1221d3a8a2c671095144ce109817ca24f1a74420881ea24b465488fd09301d544563e48758a20f1c4c40e510180c2018c10c50f58e1e1d6284ad095232943461008830a17303a42fe90af8e72213a853c0d501d518de1c18636a0eb156c892506f809641d243ec3a322c521ee28390d08e0b0e5c3824717899a1c5a38ac23d0e2921e61f790b890ef088c88a4875806a43d2439c50922e1219e217913290cb0274853485f8702451242bc37b224d21461cb911e8f1f16cc3c7484b8a124402413c399215d093e11d824e90370e8c88342b784820ada124c23b04910e4e1bd839285570e041554281847e0a02142c23f05090a0e11f828288270e6c209481784561c621e4c39907910f3e1cc83ce85eb0dfc17a425d847a097212dc23d04b5096611e8258855b0e0415642a787020a9a207c39b081d0aa61c082a884ff08fc13f42bf84820afa15ec24105790ae612082b88f7f0dec837438f86f60e3a1c6c37b07190e2e1bd838a875f0e5c1d743cb87320f2a1e6c39907990f461cc83d088df0e7423744ab8a1212aa220c50d08811d563df87548f7b1efc3de47a98f7e1ea23c6c7bf0f191ce63df87388403209c1004751904e1d423f5c8270fd51fce41387f28f63209c40b4737904e1cda3a3c8270e8d003e3d8800e8ed31ec43b4472d8f621cb2392c7b10e491e5e3d887968e1f206c387472b90361caa3fec81b0ff9212642588488fe3212c3f847db90961f6a3c4c84b0f11200e42b88029017215c40547d990ae1f62420c86710c9204e43388129003219c40047e790ce1f9a3d1c8670f4520ae439882a8e2721cc389481190e62042403c873100d1fb643987ec8f4321cc3d041939082064a40cc84110311ebe42087ae8f3b21043ce47df90a21f7a3d6c8510f591ca642887288ebb217c3ae470390be1c0a3fbc85f0fed1b2e43c86ca90e321f4365483390ea1b2a418c87b0d9520b643b86ca905721c4365453b905a14ea3aec82b0a751d6e419853a8eb320c429d42018eb608023abc75904011d563ae82008e931d5c10047138eaa08020c9c7490325003e389800e8e1f1c3c007470b8e16003a383c707001d1c0e381800ea33319cc34d5197809e0ee219ec37d06790cfe1be833e895b142425644a98a1212a2248c50b0921124e285849288871434221440d87361032208c39b0821102e1cd840a8a3b141c28e45198a0e146228dc5070a3546262889188a30308bc8c04f3b87063cea1dbc39f076d431628890c4a0e70e7c83951358a2644d28afc24522bd3d461c18f50a2af0e948ab5195845a147a87cc6f921f120be2d9882ea2370e8c88d511d8746447223ec61b08f943f61d190fca327158c128483580ce20d20f4c37d03d144261d19108a1ef0e6487b50c38706430a844c4f92111114628a8450897f144425f43b1873e0ec2211c3a3084510761d1841c88370e8c20d4301870a0c02182c38506090c1e1c2830688eb0e9423a435187060d421a5c38306950d261c1834884cb090c1324477874a11da1f2c3a107c9129628984a48947144c25144a18a26128217fc38505fd0c0e1c283028597091c165428d848a0a321f3c3a107cd0f8e1d083e287bf0e841ef43e187420f8220fc3a3083d10861d1842088f70e9423d449d8a26127224fc513093d149e2878526898f144426344c38a22130a260c5110981131628884c49fd30e8c7f45185874246128c1c3252305454e1d29152a1a7144c86950dd870a43728c8c04d0769463e027909ca31b20843a1c8570e85203e413880e8f33215c3cc518b846a05f28c4c1a32189461e032807108014616038858d07cd19f612386830cfa0b2a8c1c3850c82051c18151818a0e1be428e5079834241e28bfc6f909c6046c6f4911322f145f61aa917c88f30e9423c517d89c645ca8bdc14922c945e6110835522ef061c0de51758de2138c6f48223105206f43a9c7bf0ea545ce1179160a2e3064433d846109513cee341834a9d873b0c79d8ec109023cfa290c5070a410ede02483b6a2df40c4785848520cd45b61c2814705fd45ae11184e31c6f141c378851d0caa37ee410885590ae21526f4c5070446138c28e4ddd9c6e37ac0d88dfa9baf37746f481b5036e375a6f4cdf9036237a26eecdf11bba06cc71a516982fe1f0223cc61b08f1459e0cb80c703bd4596289864707b2128a23cc11108f12d9e8b28b6709be2d428b2c4e309da330a8b1c401088a0f9a8b0c5070df2147487d8390a2bf0e8c2e28556a2bb143c11a86fd0a4d0d361c1834ca2b7080c10581748f031ec43c05159a29a08c410581e2a2af041c23d51559e9e11fc79e51538a22144c23a51518b16161c37142bb84820aea8a7c4831c7945361188174a2970e9408384789ea31a0c1a64ec79ca612047274ec39ea2)) (q (ReplayFast.packedGroup 6 0x10c40658d3703b2373a90cc5470ae6442421f83cc99e3025c05f4ceda43233b46788d0b84d233da678ccf104d2342a678d35d19fa4d4c9ab85af19e14d5e9ae8cfd26be180c3048cfe99fb09a467e4cff80864cfc1c2826919f233fc1f5907b0ece1f241d78431086a34149ab8ce8a6bf010c1cb935f04824cd699a875aa6bf4cfc1c285730aee09940328cf8a6bb109c021933f20f61d9c3e483af07d64d661348cf899e309a46784ceda43209a46765219a4324d629add0f1075d4d6699f8da0a43348646a25357895e029423d8421003a4d562a38264904f00dc1f787670f92214421a8427104d48666c6935507de48644285355806a43c290cc0351b9610d4213907b104f15dc1f7805b0ebe1d9c3b087cd0e4642b4413808100fe166411280d50be648629a9c38326a31714057828c99d715c46755271a4e2166a9a7d2250b314d362d9840ea6972b749a3d34718154d262a3841ea68f0c2c1878c62a68b099400883b899d733ac6a652278abe489c127486190c202026b1c50d01b2080268fc9d3061a275a675d33f07060e141dc83b10022004c00a802f009e012402682650a8e15242b9859f051a345436e82150946451c1c18385059636841cc8d631a6e33ac68d8d1d1a3e34b42af805b0476025c07f921c9ac735541cc80971ac634029a1c7fd0ecd358e1f48d4500b60e0c1c282cb04764d0c3e68703079e03dc07a848f228e358a9a1c75f25c54d063878766a67f0e1499ec58d00e2099299dc5b921f9431e2b1907b21be431a99cc091266f006c06553358ed241ea999c5d7107e4cc63b4824aa65f494c0de532d81324cae3b3872b01854ca622285dca64f15dc1e45325895e43f2991c06707c94c8604e85b308214c7e04c80c2a63b005401180caa6370ff41db5319864e2aaa98bc57120e54c561c2931396e60c3c543531180ce0242987c3fb07614c36307862aa61715ac1d8530987060e14983c1110c360b2a982c5b90bc54c0e0018005050a1e4c15e530198fa0c3c5fb52ff8bd20aa43c68870a5fb025c06152fb86624be62d79138a5ef0fbc2bb92f580b60f3a979c6d30dba19a2978c3eb0aee44ea977c58307c94bb63079156a5d717a42fe52e986fa19cc41552e78dee478611591e08c331ef443846158c321852972c6730d394b8e01f8248a5c302f410f81bea5bf08d40a485270d9e128a96ec6310ca94b6e2c8927d080148b606c922ca5b310d477952d7829205da96ac08125a7218483d52d1834a1a3426151e98dd647a2967c6ff259946de8db8392a287061c339833c86db0db48a152cd8466149a965c22d0a414b2609d863109214b1e2cb916ea58b13c48eec35923b94b0e846802d05860c0a960c2c706994afe2f385fca57b06d40db8e66a577054c25252b98c621962812ce9510ce409421a9058a56f043c0858218a56b415c7588429206541c6838902ea5670ff493152b183320d9c0ef52af8ce2135489b52ad8706066410c52ab83320d3a925c07b24954aa62709172a507050494152a7867e0e44952c7a30f6948fe1b7923ea36b08bc8da51d98cf64762951c1991ea14a86115912d0dee445c3d98392a53f087c37480bd249d49064159240a20b087c39b875122094a7684980e8a48f491c07451078a0e04ec8838520a537016412e529980f605aa90ac22324294a5e338869ca52b1b54322864b2296130a949c04701214a460a582fea51f138411491e8a51b054c251528b8292128a8f4d1e90a394a2606a80d31781449e3759126a50f0e941d184c0a50b06640f152838c720bca940c7550fe949fe0a0863921a149f603a80eaa4f745c4075474f81d61d3c0de5279a3b606fa93bc25310bd47760c3867323ba06fa93ac0590af243d2939d1db0d3549c6856853aa4df062c19e526d850a0164935c70f0efd49a636c86b4a4cf1a2c144834ea4570e0c9155265808e4404016526380920eca930c7430f6e0e4a92fc58907c949760a38178a4b7066c27b81e4a43348642205259909217ea92bc813103d49561c881bf24a71d443dd525181aa03a2927c5d32435483e0c3920ea49b06540cb802ca41f0d64907524b827205aa924c60f2295491e8488756a48b204c3f7524390821a5a920c8430bf948fe0cc9142a47b0eec2214717832219ec38b523b8d9e1b5435a5239851a0a7a91bc6fd0d061ad291ac6ed06ae4782919c7ed088148c632186e2a45f1014916c5eb088148ae343834d0c2b185437152298bd60aaa913c59b244b42b43b04fe99fd21142911c7bb104a1482910c68b069d487e34084f50d69487638190e4a437034c2f490b8a3a30d6c8e85219a2e203a290bc0d301d1485627492138dd614728f8c35b23e1484610f84e322c1483e339833e9f43144c7d0520d8dda482e1c8869d241321043da41238252048c016520780f603aa8d1d1a30bf9477e2f491dea40b01341d951df8dee477a901c7430e6548060fa91e0a3ff1da43e551fda22e1cba8fdc67b080a12aa8fcc2350a4d47de1c7874702d547d68468304a3e7036422151f1844213a48b051ef8d1a131a8f6c11b02cd47ae31c8141092547a640f88410d35479e0a38302a363179c8d851e581aa110c1f785fea3c7034c8f0c391236e03a28efd1bb234a17f28eec69d23b71d4c43751d9832212aa8ebc207042605da8eac1470609449e893851ca20b) (ReplayFast.packedGroup 6 0xa1434986910c0a0bac15182a1013620c46df8201043a064a0d7c0f500a60de419885af05020a1415e835f06c20adc2ea82a30542026c30286070dee06bc17590d084af0b6c6b280430aca41ec3b185590eca1ebc3af817f21661da467182570522347212bc33104ae0a0413f8535001a0af212bc331072e0a6c69c85af04ae0a1400682b684af014c12b82ed05d60a84151833119ba08f41bc85af050a1d6c04d860706ba17541af83610dee0884868435d866233941ae86ed00a6095c17682eb05420a8c198882f1a52337411e838306f216bc34a8691050a1d6c6998831013618243d882011a5a12b411584af144d33961c1835b0536306c69c85d31849064e19887af06ba089c37683930f761ecc100882b01f6026c338819299c7010c2b2907b0ec242b43b287af0ece1cf43af817f21660c24029838306f203d4241848526620cc415b882f057a0bac17685350a62180c14082850542026c671832919ce18ac2b48db30d2636fc08d835d044e0e4c3db87bb0e862154100816b0cb233941f8859a9b7f0e0c090835b263136ce1b0811b064e2ada673c3090d1e0d8408d81af19c23752671cce70652338c3154ce78a7e15b46e88db3264a36fa671c3090d1e0d8408d81af1baa338c3578ce6a6630a446aa53158f7a2172988c04526211e5e15e87970eb548d6379865923ff217486fc7bd07253756029838306f20bac10087bb064e2aac55a8dbd8de60e4a6ddc53f0a9a18aa5f4c383070a2f745f4835b161936c61c183851b532c4c5f6835517c1369635982da9b3b034c11592349b270fdc2d34d8d8ed6096a69ec2d31b1a34f46974d918a9215042d34d8b808a4ce26c3c5670b4d360e02c816100f935e61488d509aeb0c341888a829ad3174c85c4d61844a1bbc90d4d598b22354e1298d4d80ea09da6a4c015003a024269ed309090636da69bc769049d349686f85d69a3347fc1274d11806a41ea683c331260534162bb859899f3183c8a340539a9a09ac0294ced97d60c3c62a4ceb8a9a0a3209fc1d90195019604b80991aa24d4c6c4405399d6014c032855f0aba3502032cd930aca3522029cceb1a9a33b46a280531b2601941338d4c80cb35d4021933f1b5241ec3af87670eca42cc0bf87230f921ebc1348d0700b60fb40408d4300fe0ebc69b82d305b235a46c182930536356468c8331017a44e41ae853506160ae2029cd4d19d63514676933f070a04fc327856d0c4a187c67c8d8700a6178c1f7854719ee01941324cf9a67e0e148408243008641ec67e87670f9233e403a83f110a234142b985570b720a6c6884cf9a67e0e1467c806504ca342e2a385e29a0b010c83d8cfd0ec233e4856883987e244ea1e7c7f1101904fe6a68ceb267e36f409f40539a9a4cfc6758d870aee08ec2e4838504961d7c3b3876121661c8c856859b0b321bbc2f185470b7216ec1328d891aa2014c032878f19ee17a401a92f100fd04fe6a2813f04db4cc441c413f9a9a33ac99f813f1b0e15dc2cd85991a9a33ac67683cf022a09b21e7c4090d5e36441e78d2299d303fc38144098ada37521e7c1150ada12046c593090c1e18ac358826705b509b66758d4d1a8a33b413680351a1509b66758d4d267e361c2bb85c920f61d7c3b387cd0e464c54685413f9a9a33ac6a28ced267e010c83d87670eca1f243d783af027e34f46a9826d1a4a0b4c16c90f11ac235e46d2833109da13ac1b0426d8ada120c2428d9d1b4a183c6d8413f9a9a33ac6a2804319da41ec3b387c9075e1d7c3e6839704760e142bb8cfd0b3233a408a8483090a36ec184826d027e014c02d82651a0a14f42a386af0bc504fe37783cd079e179c31892b910b6203c3f9849103f604fc22084090e1d36ee3778d4d19d633b42e4821504120e146dd826500a601941e683cf02ea179c31885fd108e210c405911709224b240fd8141055a2a0a6ddc53d0a8e178c1b982db0d5e4c246dd4ce99a9a33ac6768d4519fa15dc021907b0ece1f241d787230ebe1f342e4931504d243c46828433053633a298ac6ef00b635ac03f83cd079e055c11285e725e24d641889314a6b304ec95c9357a192059a978d2eb0f06217a90cc5b9221143c62b686af1bab18ac2a685e29b9f15b46d8c6af0c553666257847499fb010c67e907a9ad7016c0404d43807e058496a4d3d852a4d4c688cd110852366267ec761215a4bc2679c5cd0eb933b61c1838519da36c46e78cf319fa007468dc611059533f6679933f07060e1413285490596041467e8d871a82348c166824b007e35b43b3872304d233dc67fc05b02c2020267ec383070a09942a482cb020a4c2499f8cff19fa36742418d2499ff36fc2418d3899fb0e0c1c282650a920b2c08280230ae6151c9848cfd1a86120c68d4cfd872e08ec021824f0ebe1d9c3b088270f9a1f24856935d075e166467e85cd083e33fc3ae843f08c60f22679d33f1abe358469e8d6b0086093c413826919e5373e99f8dbd9b7a361c1f78d0a9b7b4cfc1f583f126b136c66c98d6926120b4c6de84831a6d33b699f8ced1b2636a46a48dd5008609a468383ed1b62346421a90f09b634cfc6d483ed0086373c6d8842721e343c44284dcfa67e36a41f6805b00860e146e7907b00221d7c13287cd2431373e052933f1b520fb402d804304ce41ec6ba87670e461f24040885102c2))) (q (q (ReplayFast.packedGroup 6 0x4662a1fc22313e1444e889851aa83f10dc74b52458946507c24e51fba3f64914917543d898e082c252543b8d3650e68ed81bc8f7f0c443df4fd98dce3f62a1bc4eb286b0ea421e543382760592a18c31b285550be27c91cea6af4d5c32c542d9006122aa15c2c121b950a60a98306a84f05042485113a2264eb2392c72500fd509637584e10a39508e2308490a8430c441858c14a83f053423d541d84160c1a383c71d0e0d506e26284bf033e451aa0cc3a909da10f2a0bc6f50a41146637a8518a82b082c262507d8f320bd2753cea720f9504e2bb92269fb313ac3504e859fb23a3474184271d0950462be83d0a81f06940ce847aa81b00d49d183ef00b643ca864c16b21921962a05c153060936366c6875ea09f396c81c83ed209d4d6e021935aa813424c072535f8afa4d7aa03c22106b6215aa02d06b1d5e10d481850ef90261ed286cd2b708f533c601d90ef19e107b601d90ef0181070e72b903307da412a0e0d0d9082105b60e081eb038505a60b681ed02d1500e0c39174a80307cc0de53cf8f324f3a000c001075d4ffe5658c4b0622322a8fbcc5318020c2c5664f4d844e47da73bcf431cee10a47a653fd834a0d42062c0c51e9a3d0c2128f5aa19718cc865924aa7d301649f4507d9caa41f471e53fb90aa19629fcc6e70cb14fde319813921a14fd62138f3ca7e71bc41148520a137109c428425ba136096a3e9c7730fa643da703c4271c0d4fc62178440a7c3004c9f053ef9c163cf41f68f44a7db00cc70247bf844e1efa33ac675082140861f783f120411efe37c92230f7d21ee0c3887a8edf1ca43b753eb8c661972062c0c51e7e10ac79c40c5884e10c47a540c1818a000c06053e9806e01fc3e1c7c310a137ee6fd8520a7cf06641a653e590aa211a9f1d3e31e7210bc73753e3886a109c73853e1803602429efc44722114f7603383e2a6c3214c32c506f848641ba03ec03500f91e5e1ce8796a667158c9994a278c12289a8a9d15326c1441e11491068e0b158438252578996495a9cdc0972735209e2b08826a5e317a49784cfd8aba33f2947c6eb251d492e112924aa3c708ac8f153c58afe4f129dbc22d276d095e2b082569ac70e046b1522f81b248ba8fdc19123f5485e1159216a2c308b48b051a189ae46829edc56527b54b4e0a792d2a6c7051c9b1514386b2450a8e8c22123a1496e119925aa11308d4888478f847e1e3a3dfc6f90f7d14462889088a7b7010c1d753d9a7b24f6c4b2835512054f6e1ab835b11c54f664a7898b06b223929c8c55d27214f5e04b85af05054f562578420a7a71574140528d8c964a329e8c57f0b021b8a9e7c63305e54f36011801503aa032a9e5c54b0a86169a9e4c06f07c14f1e105820503c14f162da85670aad4f0e2c283e2a78301ac10c52d384be0c1203ed2d300f94efe1138166a01708841158227139d3fe67fc8431084e402a7fccfff08563fe29decbd301a629929ddc5c5015e13e421051e58bce03543dd87b90e6e1fcc42491e501d54ee62f68556a76f034c94e9194a76b03542f38442a767184431553b1815a12dc21053af899a465292bc87324ae146a9d6c223037d2bbe186830b15dd4eae37892b8a75309a420053a7900e214a67fc03319fd4e96890882ea74700d4127534fa69e41ea9d0c08f02f91c9639287d4a73f00d402c92d4a73b01348555095845a42523cbc0ff0c121e5a9cdc1b701854e660188878a72f016443a53958ed2464a9c9c2d9053d0ae60bf82b88e9f087c3a7539187e221429c7c5790b31460611786f9072643ec8c047cb8f960eba940d28108811456287851508b14e362af8250a7170cc441753898caa2154416538780be15f41e647cb8f961cb406153858ade465a9c1c0af0b8a108a9c0c303060a0b149bfc2610aad48a606c9228a6fb088c9ba851ca6f71bdc2f3822b26f346b41c953778dea46549bad19d0bfd1c2e05f87290e154dce37b838ca35b46b43dc5371a4121a6a8a9c60f22a54dbe083847688fb0e9423e536d8b72106a92ac6fd09f64b32900c4f1017a087c374835b240249529b5c49307de19729b4c68d034a0d3a9b3c35b06b22aaa905c6ed0ce2482a8e5c07123954d961b48f50a6c70c841825361a56e451a9afc05f04b543be39590eea6bb1a0425f533f8b72107a99cc5c5084103f604c842f017d02561ce80fd012a1c0a998c4fd0336141298cc4fd0a0a4c0e0cd84c6a57715e402c825a9b6702642d68db2a14715dc1f7805b079937562bc929a9ba315dc1f7859a9b7f338c83d4db3885e103a6bcc435075d34e605680af069d34ce32592ba9a5b14fc29e844507c634a600d841e9a3b02642d6842f2146103a3d6d07b06c21eb43b14ce7850e06841a44a2781fe0af4303907a8a5b339c296824b0ebe42cc0bf8a2699cf0ae498187950eca09223bec03f066203d4142877d21661e543af82bd19cb14b483d4ce3a13e1d8266ec60f095e455a513c2b9056e14d400682848d274c5432c460782fe1d7a0c9c193052e3452256d1d10e261eca1afc22124a90d762b28281808641ea0c9c1931afd09fe6b188308327064c68a4257884e16b42ed41939a8a34f412b8192835f0b7c18b41939a4600fc6af8cdf05b60a6c6ca856320f61d7c3b387650ec642cc0bf873d0ab235e43d7830901ea014c1bc83310b5e06bc15e82b70502) (ReplayFast.packedGroup 6 0x1fcc3c55509847601649a0d34104914df637a937c895710142f386e90ba6136433885f7109a1ec43f984ab2a0f07d422052c1815e4d44960802caa0b2cb460e835918d952ae1ab8b6c9827304ca554b3f994231441ad8b3ea9f717dca78d3e50ca9360e0198d82a9970a1ca7d45878b7e161a7aec5651eb9528e0ec94f0a8730894a65542f8dde528a162c645058947ce2f591f2a5b3191496c42c98d0e0b22a05c681285d4f7e325940aa54716f49ef436f86de4a8a83ac39720e94a062869280a5ff0e0497f4eb5a8723ad2a71d4e3282d4f0e22593c2aa0740bc756842920a526e66308c3906aa2d3a4d8c9b108c226e2a80c5bd083553fe7fe935b1e6153f61e9928ca9f706841a7496186aa30da47fc96106aa23fa8cfc6f5233e17f2a7cc34f1e760b4c8ad54f5a9ea51aa86fd4d50dee089c86f884e8be30b0479d45878b0e17c2a00c11b280153dea7a91b89bc337841f58deaa9eb4694a6a534d813a4d3299fc331144d46268c4933e9ebb15842ae8f5ca9e7157c2b18565207153c602594a6a9df0b5c0bb54ed80b201f2a4dc35529352a8e1868aa2a9d30164a7454eb8ac6156c7aa54e98ac621d2885cec502c23ca2227c44f2215539e77981611fb9186e02d80591f09044630d8110a62b00fc6f94e398ac641ea68cce3920363cdc80180371a324e42622cc45262953961888ad8a9c71bd49ba51138446444a8d6c6f7235a46eaa70cca3061a3002a4dc18706bd4d5e1878bee96330c3c9ab4a6f94de2c62a46c227062251aaa41c27305b54c56a4d9482a1b31bcc98a839297cf4adc23b4a6f862229ba577c5970bfd2a9636d85852896523246dc22f044e2342370caef17ce0c4455246df8dc21b7c86c48bb9176236aa35c6f707254d6e2b2935aa33b0c341888aa0917722ec188946a8a3314648ce85faa9bf089c0b25223a44643e2750c3ed1d41537637a91a2a9b708bc37c852121f646d2a6cc579244d535e8d291b8a98f005c0148247298d4e0618d945b27014dfe18d945b02a6502c162937ea9ab1bdc2fe543987420e7c2004c45a936089c1108a7a9827304c1ab835b1645304e622835516d11a76339818728721a7258ccb19061629fa21dc43b0fce207a5f3caef1825252e55a830b17cd236e4a588da989331241ab835b164d31265b783551891305e57b830b182d52fe36d94bea9a727bc51e51e98416084c058908aa35716f4223841aa05307cc19e5025845a46aa74ac4e123d1219e74a902510ce10dc2199028a35702f427391aaa62b4c5432d54d180be0972300c4ef0c0127be4f789f106b22882a67c5d325c9533627b91cea8df51bc63249ef86ae0d6c4f754cb844e08744f854c98b6a178a1a7c365069d531e09882daa98b08bc29054c38bc2155aa04d4090a390446088847aa98304ac8a65479858251e41a6541180be504268fc0450121287650e8d1f06220c3c50a4a1d9476279c1858a1ca97f112c94554bd972e174c5d254bb802e009406543d787ae01caa5cc69506c14cde0089336a96f0dc409381dea87b1b5c36d943c94df29cc1868a6ea227061c8894a9b95560c3454d48bba8d60c3445d54b59d8a00ec73349899fca3fbc1f58fdc92972624185894aa9670d941608ce6a9630a1c05854af808600fc77954ad8de60e3aa55cb3318460d6463d54a986ae2c82a53c10702615296747900908523ff258fc357163d3bde2148ef6a24f174c89354a38de21bcc63b542180b621d2553caa7061a2b12980d421260143ce01a90f30491528603f949f80b601647c0549d98a6328c1888acc982318c43198c10a93708bc111822914e5526696992c2a92f40bc729949587da411aa30c50b28c1524e8098ffd07e238caa48c5bf0519523e2b4857ea91b16141ef53f5a7ea3d22a45c5d32589522663f8b3506b23092a43d04720ce0fbc72946b9a8921ae2a42c5791f01520e561821d1665520637986f719453ad675a85850801310e0c481871885456637086d70dbe1b448ac40a18b7a107a04fc0a1013e0862a3fc0110026037aa3ec60f097d45668a88264832f08c4095832722b2078c0448083032a065c016824705b551ee160936528f3082c181547787e2379aa3ac023026151b6187946ca8cb0914123897b27fa253a7a6c3111e99518e18894628e7f519439f547388c25162a38c133060d51be26e8c5ca8db1b9c10e811b26ad4f9e184830085930d9c16493e6a7f718cc9fd546b918a0c3c49b546980ea059296cc31d25b1519e110835b10ae4c549fc546583121c4a9b5c5490a9a17c27a6c13b0c62089c379835b10ae3d343db880b10aa4daaa00c21d28020e3aa31c11b044e0d6c277885728031edc3dd87430ea250029abc1390c664d5a9e7d3cf0e911e9e3d3833ca87713bca1d54618c624ba23cbc2410f2d517e0cc836728bb0b041a6545b8486091c1805401a802059aa2cd2c9091620044045457a5d219cc1ac945590c61a6a419c813106515fe2bf85a6a77317bc9dc518d85920d3228dc4e30236146c8c68164a8a73bcc77c83ed1bed51467f88fdd086a3a1aa27c597288551360258130a897128424e815107c551261d283a10939511e12383a50c36155aa22c5a50cd1015602a807e858b0b141815443861a4faa96cc2c523cd1ae684784a28cbf3c3496c8e668cb7197c35c865aa883066c0f0519986ae)) (q (ReplayFast.packedGroup 6 0x34bca9b84270ac2345404c81b101861cac3b3907b1a8935de02580a5027d35b6230840520a1144e28992308c2b18541654d698dd235a26afc5410bc5354624d83e69a834c0457940ed808e5592073c0e703de03b232ec6ef0f6e1ee442a88492a7619723aac37f02721d52691c20b0699343e376818909ba0d7a67bc0d524f64ed2678c6872319337e37494ce97d3443c9174b1b833613e4881829b03c9287e3208668920b17a437a93752a8123f64b8896d0059233e46788cb005905a60b488b5844e498244dc0ff2ab9181e07f86072ab9215e2af824a8eb716e421045a18b3a16842ab47118daa0d32302c245053d14de7ee8feb09063b92298c5510a8a178a296c54f0a86178a15dc5470a7e169a15bc641060506b616182fe82bf49340ef40f9811e05ea05fc03b04921d9c395875f216608f49eb833906760a8407c82b105da0bac12a870f017e24140af80c2817f16bc2b1803b04921d8c2ac87670e5606b405f80bd043e1c4410086e9106102fe05f843728ae1bb444d41ad8ac606b207cc5af0ac600ec12487670e560adc07c91c1017a287a07cc00b086e02f450a822110ae1bb49b8400b807609243af90b327ae0a842d785630ec615640bf876b0ed208f46788711043e1ba407c825d00160174adb875a81f314c42bd82bb106203e410042b781862c6c2e98b16835b470405e88b482bf174c47e4065856e35dc1478d51053236542d782971a1e01946a091930ebe42cc14287630ab21d943ce817f00a6448c15082a30ac600ec1b9823d19be0de41c282d105b20b546af8d231ada0ce419d80f505be0aec29b86050e06017429681ad02be1cea296c2010f7620c42968bfb23721752296c6ed0dce0c5215bcd4100a60e0c15b8d5126a20a4c1488d891b2a343c2d6842f0ac6464c032803b23821d9c347872b2b6a030c69181a906b20b5c1698be92b6235b215bc2b7066214b215bc2b70a5b34f46af42b79a82014c15b8cf71ada0b7c125852b0a5933de15b8d41227200d467b51398492350215bcd4100a61d7c0bf82b7227235b215bc2df0572001415b51398ebe56ec859913905ae064aaddc75f02fe14d415e80f505ae348aadcd0b30ebe464a67bc27119ed56de30290d0ab6b00e40d880c29a4b158c6929192ab670d6460d55b185be357aad7cf0d2066120c82f55ad844e08ac4f155ab8b5e176aad4c56f260914a602680ca84b756a4295852904b60a0aad4d07b1b1a1d7c29790b3050548962af93a3244a37426c6cd8d20f543eeaa090fb28d5569e0cd823309ee078aad2c4d510e5568e03d8164ab43034c923559f8c7e127239fc8131011059e39f8166ab3b160c1ef559b89ea43120cfc1a3033d55ae022956aab3308c40bb5597ab161a62acad5792aea131293cd2790d35564e86e94ad8222434a904c69b241252b2ac8d5790aae10542625467861a519aac7c50b169156360d2868d0699562e43787bd072156266e084831b2d561e1ad92728aab15142aa862aab0b15b42f1527389de49cc30055838ae20ec2ac0c5690c5555d61d1856d2ae9067e0cf802caaff0cac0bd464388e2190ca2550cb861e432a1c7d253071d55f62e9920c894b084c252557b841a131a8f7c1a523dd55e634286890aad55de00b8029026151d60099474881b1434284840caaeb16e42ab5573807a559c87083aeaae31434284809d0b66104aab7c1111acd55b600e8130881b1f443e687df0f82103400183aeaacf14342849566aad7029401655698f9a0f2a205c50d0a1216b420553278a1a142c993556781321032ab2c1070059558e3e692f6aac3016c1e5555fa166026c142818b0e05557630482baaab712cc23d84770c864a2aa90c7d50ed24e8a9bec5e709c64df29e7c0d92a410ae616f82490a5a1d7c29a82b881e703cc07880f5279d188e30e8623277143fe11085e90dee034c87f884d235a1cdc10081ab242d4ce60579338aaaf01c4aab5077a0ee0992aacce971d3e0fac75755578b1a0f8a309c6170c261b8aaaac21d043e276aaa9c60d0c161b8aaa8c22b2a85553e3418350a2c719c426a86969ae703648b14d719ae635c410c47a38df21e8aaa6c2350dfa4374869852709ea044231dc63d0c76155aaa5c6f7102e42bc87f5299872607ec3db87432531492e115830b24c2492aaa4c5e910bd530e2ef94c2a36f08ac8db4325828e08d48c1832505a605e2aa3c32523a9551607e90cf1b6546de8db80eaaa8718c491a5299844a4a623a3c74728d5550637a92caaa7f105c228553d8dde4b2c410882310aa212432a953b8d8a17faa9cc31121f154de0598192aa6b125c03783e4aa6718fc25152ab86ce4aaaa98c04d0ad642aaa97c5890dc554b69e885a6aa571bfc2935529845653daa93c5e915dd54961158390a7cb165c2f493e525b9479611586f723ca0e423c1c5e9055a1e0c57755238bd217f43c182ac95df1bbc57755218bd648b4a8582acaa3f2154399551da36e03a239dc03f20f61cec090551b84564362a8cc27504e605d2816d035090240b2a8bc60f08e954562a485a6aa27179ca7b551181aa4b9a9f2d3e50bfd0ece02783b2a053170420d42f38f6e1ecc3cc87a120520bcaa87c32123cd4a9e19382daa4471bcc3d1c22f24451e1637b85e90f0a0aac0f781f5254d1e163c291170f461ecc19f81eb23715436914922d2a17) (q (ReplayFast.packedGroup 6 0x1bac488889d01a608b428e8823212225d405980e892eb23144c086eb274e2274116851d103e210434d8353103a445c48889750b9226148eed12d04f20a7a4bac97513094166116929d0a3925d6462898112ea13244b44975918a2604a5888e7250e25f42678969922217a48ee889c918b23144b8868f130a14b42e994b111ce0e7c1d183a52b5e076495a48c592e21a3c4c2852d0ba64a0405994b111ce52ac4be84d912220e8c82c840512ea114c4c2889d12d21ba497588c528514136099904ca74f0e8c1d28673274d52c64b8898512224a7c44e53e3875225a29d0c4f51d514a061cf83a310ce25c28eec22d233d41361d083a5093d40de81b89c30dea272281bc6ef0de226fa754c3a3074a4d7210bc0bd042d344e31f9448918b0e7c1d0904d07da40da3f7d28712f912ae4b8889d12ea2614013801907460e9422b84ab0fde495447380cb118a25f434084f5097d231644e80bd0bce03541d083a3074a10140c493e31a264a0446281330276127c4bc47ef92e225d44c2898d0a5a1ba42e987ef12e22274013801907460e9447380cb09e202f48ee8ea912a210149d047ef930a174c374889d12ea0354a55897d0ce2101426c91cd24861fba255c39f0742087c11288e7118a023c20092550b222634255897d295713dc943510f81aa10a421a91cd221e4afaa44c3a1074a51560a4849ea88308d4a955429909a1cdc07353e3913a009c00c83a322ba13ec4b880cb11ce101405e8ea4a7af02f484a53a792a219c49d0d1ef12f9418683084831e1d4a1e0cd92869c7f40d471f83ef203d4e6e118812b03c54e1695281e8856f0c8c15b53758ce24684373881128a94c260ca812703c54bee318831125924e9c32c52e58ba6467a73bd3e31ced4b061189440a4f713bc5a64e9586ae3a52930c3050b12192c9915231834252c2917c35725c947062c4863f26450fce1d483f28b6b16d42db86e2a31b0dc40f351298df619a2592d48922522c941ad8c46a2530d54a5551239e7a3d3c2418ec4a1cb4d441b292c0a157183c23d4f5d814e02a42e34f438db61b443344f41a9e63d747a1855b1e8142a69d982daa14b01041d75029818e51d27e0cf3105b23b123c7d34d214a1e3a6e5c6af2b09371e0a48dc38c7e12826dbc4e7233d0f3e318813b0bce035422083cf092117e634b91290bf136ae32594289b4312bc088446d80b60e743e6870308da4bda6cac05b0aee0e74018855b047e025c2d7853b0eb21f3c387846525ed35fe2c6826721ba09926b8c445279112d62e084b50841359622295569aab4d44147834c9a8b184c23d4d2f8152112420e40bf886a02fc7dd4d2d8ad2169a68ac4b52051338625b81c909fd02fe05f918f1dc12c8e696844521560044009934907c52c3622283e2817f02fc670842f086e345458680391e423f0c11d839d01ee560c59183f527463ef402d940d0ebe02dc3814d159f821b647e24ce1961a15342a083b90762004c6704d01aa42428a670c42f16460fd47de8f211f82107ca90843f21452c8e1fd8fc6961b4acc711477d8c1e1b66257847a8d2708d40a38321274115ae32095468a67138c8c04379843e02f490d42b986aa46ea140c30b29e9085e0c38359037d064e2b5930e809315c41f483b0801701246b2800b00ca0e0c1c28611059602fe00a909c809335140248d7f0016019405f8d5503260a04697803f262e345404b82170a561df2140c00b00ca4e1498b829e8327064c6e182090da6149c0248d7f017e355419882af00a60e0c10783851a5e0b6c0f181b506122c745868b2305da08bc37c832907261a4c59341938016463c03240bf817e00ec1488d14817f0e0c9a88dab0526372c0248d7f0ac641ec3b3872b0ac6002c03293171a2a026421795b51b2a34ba024c2d9052e345469780f51a8a00fc1a9800b00ca33840298379070a0dcc1b8819300923404124875f21661dac14c8dcb051e355404b912325f254241518533017e0b7c94d41938532372c1478d551a8a0a5c68a91930ebe1dac859837106e60d4c005806519c2014c1bc8385012e448c97c82a30326371c2bc80bf05be53448548da08327002c1da80648017002c6e582991a8a0a046b280430aca002c6e58d7f03261b648728217a0f61d7c0bf90b3012e0cc41428a27105e14d46db8dab057a183c25780ef08f5064e6a282811aca35fc0058dcb00860e9c0298215042e08241078d1503260a546aa833105720b5c6b846d99b86351402185650db2083c219907b08fe12143b38db71a5e1cac976939b098a4d4c6aa50e5852635526c4c5670bc5002e0058d6505034c241698db7090634ba005cd45001642cc3af85610501002e6a2800b016636246aa8561074e010c0c9907b0eca1ebc87281a903ae07646bf8dc3066252e2872cd891aaa1584021907b0ec6156400580b3074e064c02590e504ae36ac89cc0a50195439616c8d7f06621a54513882f1b8636dc66e8daa801736246aa8d151a8a440c6bf8097007a10d42d7856119c2014c10a821706f2082410790e521664be49eb833906760a8c8c991c10ece1cac06182d51ae20b7c0055103ab724bea6c4cd89008635126c4c28f1afe0e0c9a88dab084e15846c482911a2a35146cac0990b5a464c8e0875f0ece42dc39584110186129c1ac92ed144e36da6c4c28f1afe0e0c9a88dab074e) (ReplayFast.packedGroup 6 0x40ac2408ef2919f153c1cf83a1205e411c1f588bb20cd15ae95a856b204610bc74b45d7aa06175c811842d1d2d224e7848ef308fe3c12427c4cf074a3fac0b98f048a9f224c2a78e73073e0e94427813f118f45547a9413f804e006409f484f91260e941cf91228a9f224c1d2839f22460e8c4498f490132213c214803d07423d141d28f4f0a9e0e541cf91551ea60b4c790824101fe231c1d787c102fe1c0c44d805f05ba420478a48c78ac215747ab8f550d5e3622449c84f073e0e8c1ae87670f924f6c44988c72a060e7c1d1856b0a5a4ad2463c027073e00641d280cb119e231c213829b2b5d233e1b88893008615941d183a503b24044829905b084e0b4c8348fc5052a289c1988fa6918f0e8c1d288c5a0a2120c77f48bb84ea133a2b5c4270ad522be2148eae914309a47bb484f873e3cf41d0901d099e12ac13a827104d240c47ee8f770aee157c125875f0ec21dac85690c10999175e21284331d4915ae21a8ea48a2316b421385d6899f0e7c1d083a5109e3a9c139826b0a22133c7f2901d207e3e0416f8fbd09060b4c77c44cf8a220b741cf83a1109e3a9c9f7826b04e6154c01583a3099e070c2b58e3d1c9238ac70988bb0aca0b7c71182cb065e0a4c83d93a51c3115ae16e855300560e7c1d1803507da408c7ee8f7705be3eec165832f0ad64484124456b852620bc7d144cf8a220dfc16e839f0742213c75384cf27de09ac13993cb0c9e16442a9802b07460e942b5803507da363c8158fdd1eee0b7c1728fbb059647bc71c875f0ece1d943b5873d0e461e749af866105a6512477989b102c2360c07b831921fe04822b5c39f0742213c753851104d609cc1d28e4f1c56384c16f8e23229e0b4c6fb45118ad622841cf83a1109e3a9c9f7826b0a2200d41f68f77099a338c124456b87420e7c4278ea7099e09ac9e5856b0742213c1cf88a11d4e4fbc1358e3d1c2622ec2b28dbf099922861cf83a1109e3a9c267826b2796390c457856b805600840138019127a15ac467807b114122be1cf83a1203a0e8c81e884f084e10a40e1829b1d3d213e26783a10746231442782dd118e22bc9ad889311ae411c81e8427209614b6357852c91af159401b907b0ebe1dac9ad805b099a21d4255899512261bdc2f4885f25e21e2c21a8737242d22be26788af1321234e160830105fe1b54691484f918a213c463ce0b0a224d6a427c4cf118a24e44638991074209aca4f8591006e22bc879824909562654489822b0ece1bdc2f485ff0e46213c04087bd061651aa463c4cf1272231c010854b04ca09da463c30906520c9c4cb84ab118e18cc1139234918b0e7c71e83a1203a133c4628fdd06520c9c1398f3d132e12ac4639031006a089c127875f0f9a550c97b48c589560e7c79e8309073e38f41d0901d099e00d412487670e4633fc6b58ef306160c4449c8997244a1904818826b05a60c0245dc0370086382a455c5612135227671e8e49084e395a449c3a3074a109423f90508f871f0c04044cf89560e841cf8401099e22ac44e83092316051c0ab83e90b4a09ac45d8893127922ee1d0830d13421444457949f006a218412448ab87420e7c20085a5005600840138019113a22ec16e8893119e0c444d0489387420e7c200889d0b2209ac44984cf08a60fa4288949f115e22ac87948af873e0e8c79e8f490852109c85a8e7291571bdc01a82490ebe1d9c3b5872301020c4449789a70bd217fc42688430fe6445c9da84cd1ae522761d0839f080209ac13988930dee0fa41d18e2b1ed63f747f38fe51e52527c01b857d26b6159421484271b1a4e5c115921a91270e841cf84010b2222bc255889311ae16944e483112a35224e1d0839f0802133c4578591095608ac2d2869313922524379830d23fe510a288c39f074638f472484270852395c14d8de6899f12ac1d0839f0802133c4df85910df25314410882910aa1ef48da90f90612169413589c9288654e44a488d722da420c16088fe899f0e841cf8401099e169481b44cf87420e7c2008591099e22ac28883e9074a12ac2d2827304d6270c49285e901a617fc423884d109e21543a887370f7a510c07480eb28d62514018949f06220204469871d02f645b48418761022a0b0447c824922aa45e44ae4511845612aa267c6f5099e531425544cf8dea0e841cf84010b22208c84888490bfe17ec2f285e90bce0e7c1d083a308b2114448d8893019a17442e9822d01d2347421a9022899b15f4a6844ab899a260425584cf131a009c00c925501951336267898d0a223aa44be84ab01662614488889d005600840138019276e133447e4511895602cc4c2889d1222132446293b7130112ae25584cf131a14444c0889d12e202f492a88e6895712ac2888981099e26349d0897d09a625c2255c511130223141cf8e99095625c422993e2918b133c4c693a112fa14244c28911113a034c1c084c909f6239c10f818901d2491c3978731209a445c408874d12f244b40df8873028209e41a989510be224da288c985113a244446284c9276e2274267898d074a25d44be851112d125d62538911130a22742649195103a445c89682790a2e133c4c6897109fe1c5c91f895092d325c405e88e6918b2614267898d1d524a044be85c9099625a23f7c22d01d1133e4ba88c5130252c447384c9099e1fba4bac8c51302))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c141877f0ef21c3c84f82589303091c11c8243048a42cc3b5870305063d7c7cc8259856209624bcc243048a3dcc79b825b1f3d24864488917121a24ac37b95250f7620941bb86a9163624749d7892092572434123824506a63cec484835511be18944958979116e25f609592a692f324341138311112243ec490d25512411efe493890d048e091410d82032a9e24244bc89210f7e0d5446f8625046224ac45b8891062243ea3dfc90d0c4a24ac3df88df09c6458444847bf921a08c43df88b692f3091c12282032a9e242410d890d124e08d411988b711be22440c3835505721eec3a8811b037202f448b497586e60a7a4b8c5d3122d0d460d2835092d3091c12283691e751a8637991b68d3f1a8435b869e92bb029487549598af2157c2cd49518c7a163a4a4c6ed26e20e324a2c0cb21d6011496b4941806e1c1249ec2230442087c51b4351848e091434683509273088410f8898926f131c26086810a0903b6002821301b603740be80ed02f124be37b93788e8f089c3a393be924b137c8c045b38c7216ca48dc30904ed244e2ff82531223164413b48f98bd22fa4a6a48e784f2233e059829e909f17a442748bb8ba6548a450c6ff2889213e12982ac895b0dec0c484ac907f190418241678a12059a3e1c0370f85059e08d81668cdf19bc336853a9067179c577482f88c21ff624881f32289196631986588fef0b4c0ef47e3844a2c623f0c673045e3a5213fc50d04fd1e7e7fc900d2006109480c479587d21172383c70701011e4e318883310e51e4637787718b2e432a3acc22728d51c3637983112801196618686588cf320ac33b86790fb916ce23094268aa70c3487c454f87de124a1e0c0d50781150e37793e48a6b08b488f452da6e24742295c36505820b6a267c7f30f621014a8391c689570d648bb427f8bd609fa237d243103d11ae1ad8d0e804f182401344678462077c231c20b02f1104e19680f8877b0ef48f944078dee17fa1e8d2db0bfd0f0e2e995ae878310148e643bf8dda1a5a1d6d32f2a490e9605e93b6874708840c481bc874319c4376869a873f02642d98284872b4a948a1421184221b8a09fc641060100ae16f802b1135017e3b584cc80571e4484f84cc804f03fc19882bd0f2620ba010c1990691006680283eb202500162a783e9099e008400c8091064e153c002839f074222ec4c44005800a133c00c854f07d200840484005800a0e842a788bb004e010c2b2805f0056133c134907b0eca1e7409f41af81ee1cea09fc1570aa6150c1d083a50c56193c09f83eb207e3e0424181af1df20b4c7de413fa0ba3e4c24181af1e160b4c7e3405f899e0e841d188f880571a3c002854f099e0e84015805f04ae20fc3b4835d04ea009a02fc4cf0742412c1f5827520d500ae35783ac804f3d141f58f54801f142c284846e800b0eb42678395073e0e841d183a5203a408c8158f3d004e00142308469001e3a5c015879500be2282015c4cf0aa60e7c2b1855f206640c41698dcf05ae3eec1378d130cc23f747bb830105be2502007c027027e0eb2002c027073e3cf411d83a520560e8c81183a1203a153c1ca802b2066158c2d68005001e000c46783bf0eb21ff43f1846f077a104a1dfc609109d003e1cf854f1e7a00ac8198563004e0e541d0901d0746408c1d2902b000a16b4007907b000e1d7c46788e7109d00162d68563001a0014235907b0a961d7c1df90b7082500ae01383ad073e3cf41d2902b0746408c1d0901d0056006425583c1027e3a5c01d83c30a5614bc29a907b0ebe1d9c3e687f70e5611bc00483d1080e030c0d48999291204c21e1c39f1e7a0eb4013813f1d2e00ec25583a520560e8c81183a1203a153c1ca800f01fe213a1e0c3ad004e12ac1cf8f3d04760e9481583a320460e8480e854f099e154c015839507860ef41e2846508c60f04209800f0fca1f8c01d879f0eb23a5c2af81d92062513416982d704de373c0ab8fbb1fba3ddc32781ae87830e7c1d19023072a14ac2d987950ee1009e1d6839f004e14b4819400f8476119c1e083bd001e1c0c3ff875f1221119e11d841308ce1f943f083c50ed21c34488cce508dd12ae1cf83a31222408a233c00f0fca104a013c39f1e7a52bc1d683a32046153c1f485530a86009c00c85c90ac616b483d87630ab2119c315868f0bb615ac89f80ca88cf0e7c1d19023074a40ac79e94af072a344c31288cf0a96182423184671f7626d44d682d123de3ff42558958919f0e7c1d0901d099e15f42bb88ce9223027404c8770919f40c41378f768f2b08ec01d8099243912ae1ab84aa8ee3244474b454b8476158c2d69334875b153c1cf88cf075a3cf41d2839f20560e8480e801907d20084267809109023bcc0b9908705a63eec2a5855f206209bc7bb88ff05be1dc43ca889a8a970e941cf902b07d2008400c84cf0122120477982d31f7605cc84383a5073e40ac1d0901d0042152c125875f0ed605fc47f889b1eee0b741324911852a3e8a473c23b074a0e7c81583a320460e5430480ff0eba1c0c2d685b30132239a47fc05f0afa097416f884f85a63eea1d6c0190a9e0fa401084cf0122233c1cf83a1074a455423f848507560eb481f8f05109e41ec1f5875f20ba1dac1378f8d00be15f412e82df05a63f0a47cd03d07d609d482a48e79f463a5c14a903291af) (ReplayFast.packedGroup 6 0x1b0415580d30506227a13fc247048a03ec79d825911c6256c4a78223112e034c4af85e9225a1e2c19e88250e6e46d48ca81b701d1058e16d916d026103ee12c8163061203ec4c589cb116617a437b822b05e903ee0b1827f01f608ac1138327111903ee13f86ed02c60c241238245072603ec33586c10ce60d2c4af833d112d03ee0b1832701f5062e2f4833c81f709fc376816306120e4c3d9825901f6062c15f85e906120bd619e8392857f0c6c4a3418b84b2091c12188ad112a17a46d589271302229444b9461116103ee13f86ed02c60c241c980fb0f6e1eec0c581f306524fec45841f387260cf40c7c25901a60e4c3dd838111aa04e41008d630a0e26944de91b708a601ec4c9418b84b20e0436485e9115a23540698139040103ee3db879904fe058c138830904b2091c12281f303020d2407d86c50bd2257c44483570316063c18d894705ea0a8c78b89851c2903ee123824503020d240fc81f50f66445c13f86ed02c609cc138825907020ab4155882b0af60e8c2aa86390c6218d415f80fb0eda0ce470f929b19c618123b6c9331302258a07dc2471c063c7c94d876d01f50afe1ab831b126503ee19c80fb057d181601a82488aab229419e89ae87471ecc88b81f504b20aac04d82ad048e09140c08349074621fc44b835703160ce478f89851c3d0e8e12382431b561ecc88b81f504b20ab41c086ed03f220ac2bd824503020d2419e894712be235431982ed06ae3c7c70f8fb7006a01ec913433d8f7221243dd873704b20914a6a8715242d09fe0b18259048e091444c89830bd20e8c13f81810692253c0c3819111ca25ec4c6829f24b6172445b427f82c60e8c4c186e904b217a444c80d3067a0e04123824304fe24d46d58981064225dc4c388c10a1618c409d90d084ff058c1d189830dd209642f4889901a60cf41c08327065223044c381390c664fdc13f850712e625fc229877112cd0e8e44c8225064e230219ec66b0ce219cca32416384b20e041238029048a005c16d833d02c6262c44c8983129e034c2f486e906a20d2c1a489270c0a25ec976866b030224d44728509127249fc4bb81311b8e15520b1c33d048e0b6c12c83a302c6254c2f486f7048e09149ec834903020d2c33582db06a24bb44938259070200a400b81310aaa24ac6e3886f132208841ad88b31366034c93f499184b20e0444788f301a608ac93f495391f60d6c4e548f58f66445c3dd838101a608ac42f82f1040121be28585091355058e08a824704861814095889712be22f42aa822b027e24cc185813928d61edc3a1816300ea01ec13b85a512a50e8e19e824705b609141d1860512ca1554954886f12b50e8e19e824705b6045447a89cb1166259448186f72a4a0d443dd89bb0ea2135c1d148f592f21eec3da8751108223d427782450d3e1c540b648f591c623ec1a892af11e925e6376952523a2223a46cc30b061a236219ec24705b6045412c8245067a262c4e588b30bd21bdc11589792a4a1eec3a889911206061c0dc80b3053e1724a7b499184b20cf445989cb13161bdc12382db12f254943d99117225a09ec2f480d3055a1edc3a1822b11160454121812b11ba155409f894d02720c2c7d68f2302c60ac44c24979931608ac12c80d3065e0e04123824327b204ac46e8555027e253409c830b254251ac19883330f763574100433d865e091c16d85450aa2091419e8899130625e49ec812b118208944c685e3053d22de45b897e931b1ba412c80b3249e25b24bcc33d13061ba4339824705b604544bc88e51272061ca1d4979848e0b6c122812b11821554947897f10df4b3c0ec8531053d0cf612382db022a1bb41ab898d067a21bc3de95250722223c113812b11190cf612382db022a26341ab86ed0ce60cbc122869b0d32172414f8979016609641ab86ed23c6223a13ec33d04fa0cfa4bcc0b30992155496786ed04b2478c4bc84e5113d26361ab86ed0ce6091411091d1030e1eec3da8751108206e438a8698930b00d4a84492b848e253416d812b125526061238243064604fa46dc8db12fe08a4460497984b2256c6ce88a892e300f497e49318c12341c513492b926a0d6c4704927848e090c122834b06921b54a0e49218b920a7a38ac5c9119d09f613e8714866f0cdc415491d829254ca488c8492122090c2f390a70bfe01d4488491786760bac17690d0921b208c03a91ae921303548db490791ee0d544ad48df9132225c1aa888e916f13848cf4891845651aa440d25910b11dfe3bf88f1120623942e987bf8456544a3bfc0bd043e1dfc2f380d52a2235a44c5477f935248044b9477986ae549239fc73f10e514b6270916084b3243412c89310a5a0d6c1ab88df0c0a2422296c92704b224c448686f70a5a237c3028371121225c4339869910de1ef49b9890d048e090c18482db025622dc2aa830b027e241a296c25912622434296891d0efe1de2296c90d124e096449886f706a2242433984ef0a591dfe43787bd23a11de626e83a08c0b091c122836b004109661b982588507139c8b9425984b2249c44888df048e091479d8909030e243449586f72a4a1eec3a8891709da4b8212cc9270f7e2434448892b0dee54943dd8737048e0dbc4848377110208e41218245122e248430280b325ce039c06780d1216225e42e885cd13021d7c83d8f131e2e)) (q (ReplayFast.packedGroup 6 0x90c179c0d3067a43e41848277121a550213dc2bf02c6091c12280fb1e7625fc4a788991182261c3b6827f04f624d213fd3f3061e4fec410427b92fe096406985070bd20e0412382431b5626044bb9541130e441c3188337103905a603e80fb24aa035c4c189bd0df203ec123824302c6235413d827705b601d43128115138e0c440b4427b8df20c2487c87b706520c6c4e393fb128d058e03e824712f9035e2c8807d01f6091c13982db0c4a04ac92a88db01ae058a0f9c5e9125d035e12c80d721b20c44468888d120a23520b1c25912fe2264482898281af09644e088b1120a271a03ec0fb00fa035c0f9888f11ca09cc13a8163298e2384844862511e62404186955083e7035c44781f304b223ec2f488e504560e8a0f9c247048a03ec79d80d711c6096444788e511f6058c47081f300ea09c4a63808f0c4a23a448085972a9507ce37b82590bd208ac121827706120c9c950833303e5035e12c80d7115a17a413d8247048a03ec79d8897030e237c44c89390dee0ae43dd87b30ea209fc08a81b901660a7c2e491de84ff091c12280fb1e76225c0c3887f05b609c4193827f0236223213fc7a104b20e041238243048a3b5c6908edd1d923afc7768df10676157c02c827d105509ee13d825901ae22b42f48591235a226213dc0d7048e091407d8f3b11bd063e26d91fa81af096413f80d7043e034c07d8247048a3cec1c08243031e36ac19a895f135e061c285827b0e261ecc179427b848e090c6d5827b135d0bcea92838b0de60c2409f89c684f704cc09d82ff064223520c7c25904fe035c10f80d3048e091407d8f3b0702090c15f818f0a12062419a895f128e271c33d86f3061a18cca9287bb05e6080409c82eb04f50e8e19e91b8831f0afc13f80d7043e01f40c5821f01f61bf412382451e76257c4a389c7136e061c379830d09ea149c11a818e866b087c0c542bf8c4a03ea152c6fd243d062e8dc818b04b10a0e4c0893481af035c1aa827f81f6260c31289870dde25b412c824506f252ec4904163848e00a4121801702c5035e123824501f63cec0148243002e035c49981638636058a06bc21f04b2091c12280fb1e76253c4af85e90c4a258c186833d28d501f606b807d11ca091c12280fb1e7625fc3b8898304b209fc14f80b311be138c9db427f84b217a42e482bf233d035e123824501f63cec03e890701ae096413f835512be17a446f833d0aa618944b1427f80fa091c12280fb1e76096447d85e9120e035c46f833d0aa6189448040d784fe035c4bf427f81ae260c06b807d048e091407d8f3b126a237c12382431b5625dc12280fb1e7618d437a82590702034c883831b037f45b446040d780fa09fc123824501f63cec12c83810486241c28387710df2035c47188e111f60cd42f49417103a20a441587bd0c5a4f9c87c40d7848e091407d8f3b00fa241c37c877104b20d544af85e901ae17248d140d7848e091407d8f3b00fa0d54483829f09c602cc12c895f276e237a03ec1bf0e2a01f44708935050624ea03ec715048e091407d8f3b00fa238c4a78247048a03ec79d828312a901f638a87710a0e09fc12c8381048e090c03e8f630672035c2f482a5130646d43dd820102720b8413dcf69064e235206bc247048601f47b1827f06760ce412c87150ee2141c1c080d704f60ab43b6878b0f12080417786ca84f71c543b8825901a609ec2e4896d111e36dc456427b848a52ec14f40d7848e090c03e8f63056209fc12c827b0e2a009412280170542034c06b83a301960a7a1d1c2431e2608e42e4829b074639e401d8283110a1c2a150d1b522320ab203ec27f04b209ec38a8771054221bc2aa857b236a1eec1238f1f04b209543b88507070208e41008139027a0b947d688890b920a6c73f827304e200ec7db8e1f0abe4e8c03e875f0c0a22143814889848e3c7c7dc8563048a0a7c05986f904e2387c8f0807c8aab091c12280fb1e76239431a855490df096415082a30a0e0e0419c876d122d1dc6117822311c91db637c86f513051c5647b871504b225fc45489bd01a64b9a38ac99b017a22a20dfc1bf115206fc4bf88f71336091c12280fb1e76256c13f8259048602f4a5d8e79054626f419e82b8837f06fc2bdc247048a03ec79d857b12aa061c476457b848e091407d8f3b0c6a1be40fa857b23c245cc05e8437074518d64a7818711c9181637c91e1017a0e8a2bdc57b030e223a2bdc247048a03ec79d88e30506253a0dfc259037e034c44c8259037e034c44781bf05060964069889e837f06fc8b988e50aab260c4b686f5204a22621d1c22f0aaa09620dfc1bf0b92096415f822f0746155617a88fa8747096427391df13390afe47284e712d906fe4c08507048e090c6d580fb04b20e04122829f016606fc264923b060e0c049b181330612236c38987b310a646d44bb93ab130d06fe15f81bf11ca458444741bf8a0e091c1218dab04b20e0411181bf0e261d3409987b505fe46d419089770276230215fc74b0f664eb415f42f58bd253da15fd1b511c909fe13f82bf12fe23dc12c88a9137a44b488c82b8857f09fc12c8245057e2264472898301a6087c37a912d0f16445c39b884301d21c5497542bf84b2091411782bf111e23ec06985e9225a1e2c88b8737108603a438a94d4857f09641aa8187236a1ecc88b87a1067e) (q (ReplayFast.packedGroup 6 0x20ba12cc639284d06fe313861f0aad00a616582d126d1007e02e801f00520dcc4594029803e01741b883730052240c4e582f1134500a602e83731315007e34781bf0aa2114c1a8801f00520ac44de402984b21bac11684e50a3a208c42483a50a89007e02e8029003e009400b899b06e223b48f888fc8aa30d4402e835304b215444ce837111f6260c05e86ed23c5154612c85e900ba0d4c014801f004a090c00b895b0aa223b447e898f043e46b48dc85910b2e1eec4cf87370652353440b455184b217a402e8353253e174ca9488e486a301741a98259113e22b42f486e90ba644ac2fe88a7108a0d44420889719be13c41b8888e8a8b01741a983710a8a23ea256c4e522e50e9637485d325d50bc637b805d06a6096405e91e285df1c9c97e42b38dea17fa158c2590bd201741a989c50ba654a44bf427b81a6238a10bc21f09e2085a11cc4e7074906fe13d8239095a06fc02e835312b61dfc476427b837e017413d837711e109ee12c823901a612b40df85e900ba0d4c2a888e50dee54a497395250f761fcc8d8842f11d908e60df895b111d06fe12c84ad0bd2251c0df88a3112e258c45986e9030e096406c850d00ba0d4c1238243127222641c887bb0f66358c88b92e902660ab431682f1060e22520dfc05d06e612b44a381a90472253c4c589730c6a14343748673043e096406985e9070209ec4608327122206fc3d287570d960bbc8a1427b8a1a096406985e907020ac449a827b0272261c3ab832912210ac6286825901a60e0412382431b560c6c4bb891102761d5a11cc05d035212b41a982590efe034c2f48239048646b437b952925ce54942c8855b016a02e43dd87b30e6e445c3d08817225a0ab403a80590b5e15e413b832906360c9c44588b9110e255c49f914305620acc87a48b984b2034c2f486f700ba0d4ca9287b3222e0ab43dd8737102e016489687f325ce02e405a9529043e08e428691e523624ed41cd88b9030e060c93592f891730964069805d06a654943d99117055a1eec1c0820111ba22f447a88b891bb04e409d87d29117087c12c80d3047225944d4888b0fba27344a688dd030e143433b827a928f0d9402e48f591ea4ba22a8c37700b915162749173130512b64ad89a512c6272c47d82590bd6143425689b706a2257c3398187130622b447d821f04b217ac286805d06a60e0412382430dda25e43dd87b31ac620ac099862d11ea0c1c4a344ad915a23ec10f825901a601741a983810a8a15440c4867113061bb44bc84ad0f6604cc415862d11ea1de44a3496386e601724adc37100b905de2f8817692ab01bc9e04953817a44124a1c1a50d1a0d94a2e493b834a1a349688479069924ce272851e925f03a435d92330e5d24ae99d84210b821ad2493c23122b6077a48bcfd31f9e11fc7e5490d8a2a4542483c0dd005924060fd816a863b0c7492e48f7851218a42ab48f38192031c2bd48e98d66183ca078f5091c708b48924861808621841ae48e184764d0246fc4e525c9236e112807b23362bba46cc37703cd1f4e3e984cc91ab1614a9748d1a17a4d7a45bc46125f51cfe39f85b2800b001487248b1800a530a2d0c0050b4122a60029594914b0014ab5488d800a5642444c0052af1067e002819e82bf00140af4885800a493231dc0050c75220e00291f48c470014311487f800a42fa437c00523d11de600293808ee300149bf476d800a52620cbc005032d1cd600293b88e2b00149e2470b800a4b0a091c00502451a7600292648c87001439a4605800a41ba300c005221917de002908c8be30014845457b800a423a016c0050059155e00285568aab165c96e44cf89b2133a2a9c5970bee1b1432a44cf8bce174c3748671099e21b434b41bf848e090c0df89348a53091c121831d22d9084610782108a371ba492744fb84560e4a203c6ed0ef10f5e376922e874717a4203438b80e235fa1b4c4292ae50cf62a48642867708bc87d43218df25312179c5891aa10bae11795ac857f029429441ad829606b2141c3690be109f61fa8b2284f70dfc9fb41e986b21a720cac22d2811062e10e851a82d3087430041638de6513a07dc6ed2331035e0ca94b680fb03741eb405d81ae017444c889f02c603ec454405d80ba01f44ce816301ae26f407dc4df22e501f611580d70315017603e80fb13060174116925512fd017612c85e9048a25b402e829f0b92058c4bf84df233d058e03e925501f501764b6825901a603ec059829b01d21cbc3d0827b0ba2058c02e85070a1225fc152897a82c705a406b807d01f6091c0f4897b09f20a947da84df12fd017612c85e9222e217c89687a11106034c0b480d707020ce419d871300ba0bac13e89351056058c37a897e84f709642f480d301d21cbc88b885f225a05a406b8381048e36147dc90b906721bbc389898705d60a0a0b4c245048e03ec79d81690166096444b80d301ae257c973894e82d3091c12280fb1e76225c06b8259053e17244af85e92a52253a0b1c25901a601f407d8381048e090c27d923b28e2491a06bc07d01f6495406b8259048605a42f4816311b60afc13d832111620bcc4e043218dee0afc0b1832111b251ac19bd3fb0f6d0c860b1807d01f6495412382451e760964190895b115223444a1831106364a841988fb086430c84446833586221e8a190c2590bd2) (ReplayFast.packedGroup 6 0x3f541f58fca9e970c04322862a9e7f332c631835b16a13ce65a78cc906b631826afc54d1abd22be82a88af206139c6a5a80391ce510b67388f391e7e10b47374f39884a10a473a4e719ce23ce42198f4aa04308140ef48a7843a229a45bc6f3116d0ac626a82b081db081c076500d8dce2c62140c2270501057e02e815e9fd7089caa14fcf8ac656aa32cc6f30cb100a630880288aab1bbc2aa47718c961dc24bdc5ed12f50bce3788de880df01bc179453f895e14fc21080230a8211ea7e3c08d010e3f1600f802c921b094c48643ad843e0eb20b3c21d02cd17e637485f89f73087493945398dda561a236c53908d90a062f48280847f08fcaaf40f386fe03ca7dbc4d726e9043e087955a8e17516c38547a58af21e925b4c4eb16d13ed611891670e113ec6983936908f93eb663d84eb18bd3e86181945b0bed37866f0824305fd3e7e37392089f33452c2634883a8b6220a58dcca715a20c4462b4aa986220c3455446e18dc22c6a3bfc77f15b13dce08682189edb04940bc4f69858e0d227b1d009202a109c7fe4f5fa4a605b279bce73085e3d2279ac54d0b8638543714f2b8af612825b1d0671ea6411ca068e5296b30d546184b27964e2d648fd8b629e3f13846324ded84522aea6f1cf1f1bc6109c6f64f1f886a10a47264f1781560a32781c4df1e053c4e729902f07e2419a488c8c112213c0e27084e316a511be375846f0a39190e32190529def18fc89445138a261b8a776c63b0d461b8a056c0ad08393b7625884fc9daf08841c94ec98dae1ad275fc21d23d93af6093812f00590e36379838c9d5304b4092802c921b014c486454b8736152a750c05d03ca079c02388849d3b082c05885f69d3315b431549b7917226da74ac2c12a1d3a4e31a8cbd09ae2d3231ac4df0c6939fe379949a9cf323ec3154e5d80823972736c6470b1d0f6632383d89cd714f42a4862a9ccb45a444d4e478be200b408081789c47016c02c8f6c9c33139c8c0430782a6192c16083069c2b16043264ced85e22a02601cc03159e2a7c1868ab8980733b41858311180537c69a58983233a2aea4c1c983268d378660583029b7f12543714db78ad21a9c47e4dab861a2dd26cec42520ad3636325876c8d0f1a1c34585a09b071b542e38c0a9aff1a349fe4d698c7a0992591c01b1645358e28a83e49abb008c06f4d51929a219a6a6c63328cd3516a0d84749a83302c3714d139a2637841f88ea09a4715248a34d219cae40cc1f8906a9a273a4c74d83ef1bbd144e28986470aad27164e28c8087b30f642c74b1b97ea2c6c63c4d0f8452275a683c68b0aad270e4e18e5699cb3a746f34c0fa672219a4c1c983181d338e77b8f0298d7398c73584271cc9303e1878bec87c723541f14c0b8c9219142ab4bff9112067c26245c18b821b8a333c54d0c99198e33186670dc52fee7aa8f3d07d63d125f4ce0b1eaa0fc479e4be78b76155a591c02302a92c7e79e8ec5090a3d4a58dc30f158527064e08e32893701bc24d4aa797020c2c54b4a71a02212147754a1ba09e408472083eb1c8d273675794771d2d272e4e18ff09393286c1858a38938f17742b549c597f60c3c56449c382c23c324e0c1611dd526fe49b84fe937b07540e5821893770b1c01649b782aa08624dac2311f4126ce228845893633cd41f88e02935f2e545448311175d26b648682649357221410c4105820a00b2211c88908450e0e1c182c7013e00b2384c5f10e1126a650b8a43061a28ba4d3c0b10059269614485c693474cac12449a1a6022a9c6a0499f98d60c2c607499d907e0c142c085a6933331441868bfe932f18fca2541c18b5a07024cac0ad015223c21a0c34106860a7a211c5c1084512f625e82108bb31a542ec4993911213121a3c3470519264601d90c6931f39b479581b31d7906860d0898d833a00b224dc49b24bd262e71983ed200925de025816f02e2027c4bb80cb038a22e24c3c0ad084126162b3930493070c2c1888c0a92ff0e140a3821892fb4da4088497b882a1a24abd845092f34a5c8e2914492ef007c04f804b0246032a4b9c6fd09ea149a4b3d4ef02f9259624a84b109661b8c28a93c292c713bc89e495f846a05240bc406d888a4612034c06d00d208624add3df08f1255e0e2821892ab4cf419190dc929f02ac10c476d86361db24a6c41f083a170426149478c7e19a249fc3f9094524e68858e0a926b545431549318ac6092a28ac51512a9235628a88d48b6b14542da49118a2a351230ac5150c29240e28a8be691fb1454a96409f8a2a027a309c5150c2523ee28a955291eb145483b48f18a2a4352472c51527a1237628a92ac9183145495b469d8a2a1a7245ec515245522e628a91008c0b145430248b38a2a4332080c51502011b8e28a86e28433145410c48ad830e19cc93c48a782362c621c7c22106aa0e3c8bc48a384624f1c0bc42df9e420b7c78a489f8a2a25541f148998ec242b468242bd8c120af244bc035244d22562cf8556911f10d49ad488b87da4d6a443c17f113521161878d6a905f0cc4498435186a22d1202bc0570e0d1e9601f9226854317ac150477f86163022265c4cb197a135466244cb89c2132c65f463589c6132c5a545518bce42ea287c3830a1e1bf434188d48a8b17bc2f681be86a32c7c59442f1a6ce29c41ab8a72856321b43d888691016)))) (q (q (ReplayFast.packedGroup 6 0x167c130827693df534c4f78a2d06aa27ea961d1d3159d31d657a8a7d06b62b1260ad46f1655136663a84d9167130463628c1518212d9e5ac850496bb311430a8b6709be2d720e8c1d108b931d626d84f118e9136626c8b30a56f0fd49464cbf89ae32fa826cb6b2172305459b49b3a6de066c82641d187ea26ca00cc0191ff9071e0e881c711714326319813921914ad60cf84c6a55f019c1fc93c2a55b51d4a538f2aa54f0a1c1638fc6a54b08cc0ef529d803e4c7445252978d461aa447e528f825e15ec80b510da21a00b28cfc7bd112136fe360919e964f2c9c58445fd8dde17f259ecb3d1676135c6424b3d89a613b459e46138c2636fa8a0c35718953c5e11981e522823c5a90fd21f1e614a1e98e944ca50300dc0208deea4ff175c7ea5265818e03240164177818e03240bb4fcb8d461aa431092649d27094c0298fca82ef08c409181768c6b18d4749504da2964dbc2a489928edf1dbc97e4b59841a081c0ef435186a22d64826832f06b20d4293dcc53194a0d6c5a050f588a643d293cc5972a790cde19b8392a4e717a4418490781b6241a79dc2cd1e7549ae39a8e6c8c2b49ac3d189608213042430a526b98c22e5c8728c5e9ff753fc90f935b1ff548ce3199234959f0ca4139826721e215b4138829900ba0a4c14d830905ae0c6c19381e7159e524c919862b225e31249638b24a467002c35186210d5222c446a8ea6959f43c40f38dd900ba102491990f10ada172435186210d5222c429385730436082446a8401159e115c58f916f0e6a09242af858f0ec218b485692350b322fac55c8b2919a71bbc4534c15a01653d2608cc11182a18e46695189a3124db2919c4090c42117491988b09cdb0f6c7365265921a22c2904d3b12411405e0e981c9043136fe8ab84b11b7e405a92fc0b10af525261ab8948959f2ebc65185e9159d3ece7fd8fb2a4b33e8c0138fbaa49f1e8c595509b8dae426a80bc61322953ffe71a8fff07e2405a5b2c4eb09da134c5b24b5996b2315a926cf3326b63ffa8d2d1a528d52d764b0924d09da29ec7f58b5ca4871b3c9214617a6d204441a583490c2e503a926cc5f09da2cca749ce9309a613b45b04f1f89be3c7a260c19b098148ce9198400a4871b5436d8512a4670f5422c522f87025682915c0bd01cd46968d285faa43f3d3c78d8f49004e3c8290ec7af06c5003600695b48dbb1b5436d86dd0a25261e2dc8986a43739cc79e84291e9125f64be9306a3ab23542ab519b815e0d1414649f994560d544fc514d85823a5436a834a92c3317c4b08b4ca00f2f3492b8b909a5334a449344c79112131a774c4271dd2120c80349999332327a41bc0590af220da588cb11061a2d0a6fdcf0324f63312689c6f11bf61bc432a48bd917a466c6894c8b882a13fa44fc5150432227c06d802c97fb2ff4625830d191544362f880729c7f302c8ea4d298192031c2f8914c929f029c4a74d13917a443250dc30f17b90f8650d8d13086e10d471f43df87be0f842a38d28961f38ac5878fdca413112410c51ff98ca30341858ade8eff1dfc62f51f598ae2b441858c04a3db1bb4acb51e98b7a43f2587c3ed1fc9234646893869487290c18889d894df29bc5878a73061e2cda7fac61505b53a7620b80b09d1b084c74e4e8981520862741ce831d1210cc21a8ff49d133a342188e88a38f317ca728cc2a36b087c4f14fe390a619524ddd4cb13760d2a41bc8370b313f7e06480c711053a0e7f18fdf086e3a0a8d7c8fb2b01468e144834ea33b3f0c065519b8512155a4c5c98b1ff93f2e09386049f87029414585c69e472c145c68355173d33b67e5935b1e45040606f8100956f0bc46768ac906aa2ada624cc491f85126624c9152a243555c8905199a396234a24dc49b08a1465e2b8930ca32b160c2285169848a43fc0df5133840e44ca8adc5831ac545568cb817aa2a31904a3c513d9e524d6c7ee512991ca155a892cc0b060944869ef83df27921624182511f884e414a88cce0b07de3d12886d2210aad442e37188d50c99441e008956ca203302c18050ff8b7e170c45950fb92b64c1a87cc109059543d68c28400a1cb17a4a6e50df8c2a0b2c2a094c8a16b50bc66c4fc3a16a309c1ac8c8081ef03d407b8fc2918b231481150d5a03a4e1c7bb4a7194e23ff246bcfd522464d6c46b50cd890240aa865cc8d18960d6c59d4c3d987a31941aa8b52a18f35fc147958ca18330e46308357199142fe62f8c3706ae331285ec55f0af24d3a85dcf4f0c123c8285cc5e90bce2c0a37dc5df0df53fee7dd902b2046009c7d14fb3a94a53fa44dcfb311363fea85acc49166d40861059020a13f067c2634d838db6360a7b9c02d021304247b9509b87b2180250fc6ff143d31ae6358ce399c610bc21a8ef08db34f542a686d8a11f16f421045c1a6d623ea2dec5bd0b81342e8558dc288ef12bc23b453d8a7a342a83bc04320ed42363688450a1171b049064acf99462b3c86f8c549a8311149a493dc870b0e146a049a7910a269a37dc5e10df5420e75681b11e110d0e1a18ceb99d60b2a840c6410e15397601e8e5ca0ef00ec01f8e62a0df066478b504fa09e4d4282ed3392b1a4d420a6c4a3093a05343be504fab1a4e0a826c35b18313bb623c82da8df71bec77650378412077a812d067205e0fac8234fd5a05e4d6c7a94fcd9f9a) (ReplayFast.packedGroup 6 0x142c2848cb284a300ec9968250a09b179c826449b8426126a861c12f00a1421e1fc845c82130424313863aa107197444846798be619e2838c3112469236e06985e911b541b637485d3257d416e112807b0de60c4494c91b683ef18c43388461259220244058813105a07dc8a2504d81aa0894188948d29ea1eec39b87f327e203a281ccc9d2302314a81ad45b060218442ab500f8b5e0a1272ec8b3235d1f2e01e87ca9bdb4bb424e4c6fa0ee39721cac39523a1319ea6b83a2983f307c62f822715b1307e1178dec965f3ecc838418f98ce2e6c60f8c6f031e2cba7f9d0871fd93b263688ec89d1b4bbc7464fb39f66507c8194fb3886610c47584b0d8b060fdc586477d91821df27d6c4f725993e9e041877a9f3300d496a495b92b625f27c9c06101bd289e7558a271d0115f62be94852091128e1ed84a2822708340894c1586fe0dec5f544d989b230527c7c8af258509fe378827e9f034aec71e4e259c4a289c7284f7b843e02f40dd49ada3e6542c91442f78dc60bdc4d64f6d94ea0d6c55c4f3b9e764af48414f3b9dd63a3c0d990108b0b10ac811444f8b0a113a78fce7b1bce4e5c739457d8aee15f47c94ddb9bb602fc7144eed824605e2773c28b053d3b4e0a18f6c9bc71064228410fa5be043ca2a4bff91aa0f921a3cde317fd084605582110b860d1a32dc5970cb53ace7698f8f09063dea756cca718ae0c346024243848601c40164e89a1863a22369c6d324d136762188d9c9c0f381c70844b7896e02b2752cea51d363adc2188eb29d4b3a9481c843320d93a9621b843520693a867f98ee703663a2a746d1cb04ed20be2d7882e8cbb165c32e4e89a25e155a6aec05d19e20db48d1853d0aad2d761758b5c946f0bac6ae8225146d044e1098113120d39f610e91b49abb0bac5ae8ac29a1f28c48c08a4c99af109c77f4ccf9daa10d472f4c119c5210c47124bff9c8238ec2178dde96cf3c7c7d64b63a69e1eda5aec22d1a1d291e6b9885f148d2b3e2da91d49547402c53949b395462af24d3d2f1172d26369a292fa91af141c285850d199d22be14c80f6858b084c16241e989e207a230ac90d04c9175e3208e888acf1b9c34b44818b1a10021a4ce6b261a131a12dc34919ce263210dd02921d9042637f866881ef0424567827104e6099c184829b0526007c8c7832906360c9c16684090d5e177c46c86211e7622c42b783b900261a8c357801f07ea03dc36e926b22ca491420f941481ef0fd42b783b9002a1aa4357868f231e37642e48cf901ee149c229821b2312120490f82490eca1ebc12d89b31d0239f475580271d49096e8268363182248d207bc481188a37645ae86151ca63c24756905b1ea62d8ca4f80f7016e0e74470410982120ff4084801f231e0b6c308825b0bbe3f2c2b3827684b70a6c084825b08111206808900f09023baa12dc56f0c9e1694312861f0d9a09dc8c783b92b5214f40088265143e096c0f392b707ea506c31a90671ca63d4c912904684b756a47a18b6703a10426084829b05260fa400f85d70d5e177c7e586210ace09dc043808f011a335c12d8df12279096e12d875b9fda3a1c2198fdc84b7172412d46fba8ea529c862875a84b728744d080750df6495475086e10436137c84a88e326923e447a98fa7016e02ec068825a8df729bc96e84ed1d59175e204810985360a4c00f85a525e63d0c36686fb1f3209a4043808d137604222ddc3f912a1042630f808d010e16947a192f30c9e15b41f4801f0a7a4c1474689a70dfe4d5c22981090bae16ec16992b502be140c46b45d785b649247fd459b86b230d2084c56d260a021c1f485d70ada4c1429e85250b36437c6ae81088b370f9c16d9249115d09b62af826d0b3522be90d8fb3008622bc67e94d91f01269e00f93050a7a0fa477689a717fe4492776c01f0d9a3bb492f863f127d3a36746883e9f331694979801f1e861bec366856d05360a4c1f482770802163499e8a1f0c3e55d422c83d31dda506ca8b927f05a63e6293fc1e7224b18d493f4f998bae3fea776c4fd0a0a4cc49818f991dd90406a3a81010261269e0f3907f024e269a66bc56d224a18842b693df035a163c67c918889a7137c26984eb19ad27264e489e4a53b02dc03b88e0930326040df499fa696267a840d33725393f2e1218fca868702ac1a14d4187f235027f5c31f210139b61888fea8bdf17bc736519b8b8a466a9abc6ff128d468e34591a297cf13244334105848e0412122c24517cd4d3e18793fa9f3322247cc4f358dde154a002c245000936de2df8f3492d31ab46db4383848e0e0a49ac569126924ae052892a91ef25a447b48a98ada22a229cc2270a7126ce0d881b71e11159e2b388948a8326cc2a0914a80e70fdc03951259d1a44929a5c31126ad2a9e5538ba2a4bf082c109925e8b7725f42dd9446a6931b8487289a0934700ec4d1415f8466057a744ce8d060514864c38e890eb510ee26f843b0a4101f603e8458a68f40742668f768c0b302c22c405384a6014c3025341920e116236ec6cf0db94cee22c933587ee1142995c4e727ad302e043825f029e01f22c7cc0b0aae1cd42cf826107aa163a980c22d287d2ffe29e930517fd4bf613592fba30e0992973c1470ef3302c3bc52e5817a2bf2970c40108a60f9a96eca1d017a29ba96dc26b27bd45561fe9154a58f)) (q (ReplayFast.packedGroup 6 0x431462547478566046c5fb914906221e4c4dc8747147630f42ef85e106a6017409981390ef236a23c9cbf7229219e4159821d147630f41a9811b114e36a43c9835506224d6461a8b21066a25823c9c2b317ee452451d8c3d0cf2229c6d4835313722e5c2f48793164225842718a649643437415294ac94cb37a440e9117156a28c23c9cc1b0566452433c8a3b187a0d4c62d877118ba0a945fa477186fa135c3c946798dde26e2159c9f316560dec5908a3b187a0d4c4dc86f717ee45241598b4d0dfa19e463982a51696142433d86191b6236a43b8867f0d6a132453287931692192c37185bf053d1e4e33d85090f251dc651d8c3d0c522cac4dc8bf722920acc5a68679147630f41a98c73054a2d2c2848b210cf618646d48c7914ee39b43b88b4898f32cac4dc8bf722920acc5a68679147630f41a98c73054a2d2c2848b210cf618646d4805d25cd186637b837b061a18cc30c889098e72cac4dc8bf7229219e41158a3b187a0d4c02e85c90bc2177ca7a830d062236a49738a76856745244f982b31676165c4828b00856731cc1868da9066a29dc4f98327164223ac4778a3b2a8220744119117109231e45a48631056619e62f48b008567141c379837b29aa0acc2ad85930cf131e64f993df29fa2c0412990b910bd31ce19d89f2984736a45fb914919a62caa5fbca3b0c4a30f25facb2b15d726e44b08353146211744578b9709c60bcc8d98ab5a76e239c8964a6593e629941848b2b064e0ca418d8a7722922c4c379934f0f6e22445a74a65960228ec61e8a650c4a2d42532cb2b016627cc90b90910f72208c11584c90de6147427d8b4d061a0c442928db11b5229dc0a3831d12ee05f251dca3b29522caa51dc35b2b652856921849c936f081c109817893230cbc9a848d9801201dc39d44918716472a1e7cdd11a0a428c97b83cf1ad502564078201012a124244cc55f27460fbc44c47298abe0fbc02d8f988da7025c84b87290ab24be406183592b55175622284008b1f3f7c842830486df447c834420fa36644b203ec4a100ba23cc810406586de13e4107821506ee0b6c088912306ee01f481b836f041e0b6c35286ab0c4208547a0862924aa163c032845d0baa0fa4125875f0f9a1164843843f04d243522eac05d0da5163e1b7913f206e085403e8f4104961d8c2ac83770b1e0dbc27c820f05b6044435286ab0c4218a4264862500ba495434783e92b5e223c69e86d307f201d422c87350baa0e1446c89a08bab023403a85a90baa23641618fc7120e378a46cca1d212a1b82369c277230e2434132855708b20bf42f686e28b1f0dbc27c820f06ee0b6c08882150a6d0dbe107821506de3b947ee84851fd90dbe03e90370c4a083c46c80c906ee0174063923b0eda49543708a1d05b608547a080b30c4206a4148923f12fa268422e82cb07d203bcaa08893104642443f780e701a201d46a18a151ead083e03e903706ee0174093858f0da6083c0638e93039e071434e8276841f40dc2c782d306de0ddc91d8625042a1a3c842829f06064d444338df1041d163e093925508ba26447e3812f06ee01740938991005a495403e821508ba163c2a3845904ee302c97e499186ee40dc0ec8ee70b1f13e41bb805d24aa11744c883f908b2163c31486dd1bd9163e1bb805d025e049c48381d30392002c4db86290c42163a4c8d25506ee01f410a845d00ba116420083d50e2f18a431085568c0b1abc0f34215842a0bae45791d2842b08542b890de842b0ddc8c781e7053e15c41dc801300ba2d64ac193bb042a495422c42158ae20fd42288735292218441b7420f9fe23ca47f38fed13223a1a104c9e315862a4c9508aec80fb0bac2b4837700ba44a42cf85a5206e4954310829f0aae09cc13a826b0516457c38b86ab00fa06b40c990c30c0a00b203ec29f0b7e0a24145807d1b6e082400a812f1fe9082602e857b04122d6499d420994ca405a03ec05d0412085410780d7025e01f4016471785d640dc1bb805d04ea44a42cf85690c420a7c2ab828b04d6236483f9085024e04bc039802c85d709cc51d925506ee017481b912905d648ec369871704d62ad4924918f1fbe16942c88ff30dc2268450e953d120a2a9a55ac1c5039e0324479821914cb049c9a04a3b86ee0b6c135903706ee0bac91d856903521844148827304ea48fc7ef82d305964c1c07790df112656bc50acec30ac61cec76381611fe520b6016825f05951c5e1bb9129018e0324047805d046209cc43f42eb818e03241bb805d03b2075417585f12a310bae148923f04d609cc27c84c9018e032405991290b4a16441bb805d24aa20b43168fdf142a1c5c50a82eb0d8a299451d86e121b128ee9bb8a3a94cb268486c4a3b943a436250ac6c5147618cc50a8bf526ee2fda51dca3b18fa4ddc63c482da4aa29944168a3b174631f44828c78905b50bc71b8655173e31cc6118c7710aa0e042f485090cf620b2532d25505d61c5c71b907113c62a4c57690af242d1c5e92a82eb14ca401c55a8add15d62bcc4f38717152d299666c93bd14ca2f4c07490afa15e0e8a803c6f92302147418588232122212480392170746299a803cb81200e36345e24e3796ba38da894d25508b940de1bb925501ee1172107c20f206d449635586a511f644a286fc0c9077143165188b9718c6318446d8aba9967) (q (ReplayFast.packedGroup 6 0x44be2d086cca25341cc200512586e64b6447b914c81db052424f80ed08a1447e37492c48e4b428c02d87249f4b16b47d249458ac646fc83d46a78cfe1a9c91c400b801625126d8c00b1b6116d600585b499a7002c66950f9801643e24b0c00b12c128ee0058a3a986b002c61a4995801626520e3c00b038d253e005894ea217002c8924a158016285272ec00b1cb92ffe0058bfe8efb002c3be42f780160bda567c00b159d040600581008a43002c29050ff80164a3a309c00b0c25405e0059016a173002c90450af801647a24dec00b1379227e005889e8933002c24c50978016442a84ac00b22b5423e0059168a10b002c87f507f8016423a73cc00b22a516f600585bc8b83002c2e0491180162442289c00b0a25391e0058e789ac7002c7234969801625a24dac00b1ac50f8e00583e28cc7002c3314965801626d2481c00b12c901a600580688a2b002c28a48d58016235247ec00b120523ee00588fc813f002c04f48f5801623ea478c00b11e9239600588f09183002c47248b98016230234ec00b0d3922ce00588b88dc7002c459421980161b8a0e7c00b0431071600581c51d7a073c28a4ec7912614dc0b08ec69fff3ffc926507d844a481a0b8c00b008e1a740b88130a0e3087c1108a30a0d3002c4a78e469357002c11889aaa00f002c0bd80891c8d3fd619b8eea9f6b19e4a598ea8976b0ca41b28d068f572ddca188bb487bf11141ef4285803e3ed2001c3310ac61a542d783610f561ebc8598765050a000c83d47ad807e1eb27ccd33d21a646127b9d0e921453da61f694209a0f017432088d328f20984313861f1a0d05d604181749e033ff480a888f1e613b5e1c092729cfb020c04481a080e70ffc0394e3f813216b493a48b5916a4efa4d9d34f0e6603a24cfc99f13662b8a551c563273d18163029439154538de0418089005937b60d4897090eb39ac43a4dcb8b72372a6f4c0f50241378e8838b0c9b6f1a94355890c9b63239433447778dee3b5a04ec8ab0eee02726d4c445221130466088e20813b0cc404e900e9b07046c55b4d699c6606c46f3483fa0fa1e1a36cc5e905590c7e18f883e8b6b155c30085b50d6914fe29f83b90026005436c482f8ac620ba69ec0a9120e107a69bd055085e3abc82a8427262e40c24a2c149013e2512674c5230d5614124c3c365130d09061ce82408383158c0e045118ac21442294c52925cd1266102849892ef002c4bb422989c208a243ac3f910e9126e36d849a993f0c2403244a38c8e128a637c3a718dd2d7606d953e833b06747b44a37946e0d0e28b8b5c8447088c73e410d821a0d0a4abc1cf0016255a51fc22f260126eeabb92ac917b017445e498780ba26ea24cc213093122560d2868d069d212e37f8669143e35a233cc31b0a5506560598194845308a4909444186fe1b9c31986ca880b03540c484051ef61d2c3f6881108821b0442545a38b462252302c21d043e08844eb450f915e0a6c96186051896322451f86f70b92143ca9287b910924bac5d3460586e6019409586048a1f0a4c1b9805d0bc219e4897836d26d222c4106898708ae1cd4228850f08b91be637c86f10de6314237ccc9f0df23152664cce90dee1bb46644ce998c21ba46324cd98d9a3d0c2e34cd3a64a12bc2a68d2f08f64f344604875888a4f720e0c42f0132464c0e085ad085e094426e91c2907334dc3f247e387de097602d80351f3241ec43a9225113208943af86ef26b2558a03fc57900b200d4127875f0ed609743b090ad0ece1c8c2af83f1107201fc9c7939f0dde1f8a63cc445243115be2b7930e894b50f498184510daa1292639c42f1dfd30f608d8f00986b347c6c5806100c626f2615c013014a4ad2120c24119d1308e8c2830097ef15fc8ca85a697eb053c17f4b4b9b06479a590d02901952bae9aa828c956b0dcc1b88b38856b19dc15a926e947715b494b4177803e05da512c27502f526e6118812b065a05e44d3c231003e0dac9589167019217c24b0c01f0d3a21fa440c2d319cd1dc60cf847a8e8f091c9a980af1ee5195e2758cde866f0acc19b865706aa2aec19385518aa228ec61e86790566195c1aa8bf722920cdc55d835313721bbc3a3954d054a316c62e877109ae21cc2f3881518b2215422987938aaa312a3a3c2b30cae0d545fb8aeb22911546159865706aa2fdc8a48da90c6628ec61e86290cf20cdc55d835313721d1c62585510b22023c13b933d22aa10022a8c6ef06fa45ac62f82a508a6317462c85090cf615423a3c6ef0c66165c32a88591092549c5cb46798566195c1aa833715762fdc8a48a3b187a0d4c02e85c9115e26e47c78c4b0dde165c33c8da90c66220432a46799462177c2f085c91c7e094c4d34657947630f432b86252291195e60d8a2513721bdc3a38da90c660c3444887b710aa195c60d89b9066e2abc51287471b520c3444887b3222e19e46158591064e023c13b82532a922e223a3c67918560cdc55788af183626e437b8a2505660d4c34989611bd2138c40e8b89222e2ad233ccc1b066e2abc4dc8a3b187a0d4c3a386791b511d1e4dc8a2518360c348414679864e0fa43278a250cf22e242cb80d32a96354c3c14679828e017415d86290ef10cde3a383090f260acc10e8329229219e418d83371b511e4e3a3831b184626e23a3c15717ee1e4c3a388af14cb) (ReplayFast.packedGroup 6 0x43a0b8c5090a0e03b405084b91979043e6b395670ff2003a076cd170a1a14240fe814301da043c52b8b57017a32aa087c0ed03fa050c11a80a1022a1b0c28681f903e21af408784b912e62d1c658943b06b20d4c61982d32b19043e0fe80ed003e050c11a833d0c1e452c0838149094625cc7358e9905b2259c9ee810f02e2253c14f433d814207f40768235022a127427a88d7067a052425194550c5620d44b3449da3de050c9ae84bf0dba1b5489a40ed8aa2114c0fe80a1093a050c11a89730b3652fc363810701d9128e31f8e9c81db0524251801f05ae04b4076889f07ba067a363c01f28aa44d41ee86d5025a427a2cdc1150d8607e40f886bd0a164924ac78cbb23de166ca1d449d814233bc24e8d168aa307f40a182350142345c9768a5b1b8e44d4367852721e214e68ea8d4685e333bc68b8429086636ba0fec0a119de143428481fd07d2114c25c8cab05e214342848cab15a61b0c0fc84f509ee32c429c8b46897333bc68b8429086a22bc6da41fd814233bc68b81fd093b10a46d641fd8d8614240fc81fd190a2b2c24e84f709ea2cec29c8c8c893b07f42848c85014233bc178d1bd11160b5c16c855126b634fa0fec115093a028468b86c903e207f456d82f1237a222c16c896d066e53dc6be8d9d1a7d0bc616c84f709ea360456f82d32b1a0bc20fec11503e207f40ff8165097114e629c896c8973142c524811503fa1af416982d721ba28644b6830b1169127628481f103fa07fc56b81651495028608a850903e207f40ff87ff0142480c24e84b9088a114c363887514962b5c0b28c8490eb127443a888b85b2496a43ac7ff0142480c24e84b9088a114c36382d319de441c94982d92b1a0cdc6bd8d3f111633d2363c6c90d8e1af428592df2882320c65b8cb90b2e53c457744b9893a02843ff82d3022a0b5c16c84bb054a496cac686dd097229e4a208875211129e6a3a9107161a4d5c6dd841e8973028424e82d90976496c25c46dd8d8614340fc81f10d7a142c5aa8cd114aa30fa25dd339053d12e616982d92b1a028424e82a50ffe480c25c81150d8614340fc81f10d7a1b7425d8b2d18da5414a1d46dd8d8614340fc81f10d7a29e45728ab7287512ee24e82d90ffe028490182a50a1a32c43ff80a124061b0c28681f90a722d1a25cc50d0a164b7c654449d8a0e127428687ff0142480c656449d8ffe02849018445093a1bec283928d181112762228449088e1ffc05092030df6045467783a70a0e127497684b909762d7420a899b0dba127c31f86e30d72011c56746dd8a0e266c37d928b11ca1b742b48acf8baa3a9c643449f8a0e330c0f886bd16322b6224ec4450ffe028490186fb022a14240f886bd0a0e1274acf849f28aa1b5410584c319aa2c6457346fb8a16141c65a40a18b72178c2b687ff191e183c8a592ed05b212e425d805d0dba144c567844701425324009928b206e1bea647c5b90bc622bc64745e38ada1aa42f14c8f99de1ffc66e8447199a32442dc856d191e1ac4351805d0a2532462858507240e324266ec5b90ada46242f14ccd8b7215b43ff8d172b0a007c92a86fd0d46144c52d84c30406149a3ffc2d319ba333468b8db91a8e359c00793950ffd33366e58dcc991f16e4ac24a5586b250ea46bccef1a2e1434284850b199a235c65484f70752295464752078a16141c1d48cb4a40733bc68b84350866374a8f4c0072ad1435e68b8cef007a0fac86b51d59b5a36746e64a61817a2982677cd8f009233ba8e0d1c10cd12d6e35791d494b714242858b5b196602f452d4a558a1a142c2298b55195202f452a51bf89ee066c11981e099df33bc6c750cf88a613dc20e4d09942a567c6dd4cfbaace433c98f4cefab060fec1fa8d1719de351c6d18d17237e1f543b4938d1b9133be1fd83f50ae24c6c6848cef19f64c9c3ea8769271913ce2848507036e1a54279400f8c1203fc00751d5926a36242dbc5b70dc546fe286850b2ac1255e031806112ad46d661a8143210146ce6698daca32b14342859410a1af35e486b9326a18b0fac993468d8d1a5332837c03d1af315846bc50698a1a142c02d83ed0795102e213840a9b3b14346d993950fc916166ce858520650dbe1b7902e9ddb1fb4408844309531b042544e9da26a4a2c11a86ff120651020b2c07b20fa480c0b2496d8a1a31642838c5f08a6312c2848c5d03e207f40ff8a3112da2aec862807b20fa1bfc3998fad0e862cac4d5c11b02c925b62868c590a1231742858c5b0a0e317c4b68143046a052400583271da642240448083005a241c0cf90691d3920fe41f885e850b22bc144829e82470ffc22e408b92ee032414240858116021409187088ccf43f42a390fd0cce42ba0bbc28f052241bc0ef4143828604ac0478176914708aca8e448189024b820a1d15b04e2456c0a18eed08ad050e8ad8089114646548ad8231135605e40a1801f005a46be1b89166a32b007c008801b028a405c38448a3a2b6020c8ad823108ae4654776801f135605e44518143008a031c01649ab803e04a40b789aa9ddb08c400f821300c2036c776519584e2456a8b5c01f0112020c4d551698c360202741c2991d054596095817aa2b704ac8a9c32702f505deacc8145226208c41b8817703bd45267358935136a3a9a49fc149127e44428a2c1fb20f944fe398874d1ef5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c46e680070002160c2b484451b5a007c21388891966140c0ec81dd00f9043e0508dc5001e199403586e30d4a05c46e680010a1a142476e810f096214942138911089a32aa035c0a11b8a000400783f72786112c03584552b3a2a94292860f12061b7a0b8c0a11b8a000400783f70ad22d6c35794c88143001c050829b1b99028600081d7001e160c0508275211e340c6a38d57006e16bc4a284850d2a34c416c8d808143000406e800e800300046d1400f8002368c01e80a11a8e36e42418d3105a6359c1ae9343001d02866a3860f014200f401b81db1b9237141f8810f02e237342b68dcf0c9e0d74913875f0ae642dc12295711aad076e01e80a11b920fc49ad81d7800e10942188dad18f23732050cd03007a37242ae8d470086439c00380011b46076c6d6957108160282094c1d70251076e0528d4083af050c87141c583ae01740e241b3803e012c0d994a3294e149c0e286cf0d7106ce11a8233294d05c645590e1081504a61fc931081bb15a42c18d928147255c9494001807a00046e490c50faa351c3b493d28143373414a8d56807b00f46c7402781421ac4013805d0e290286298853d0141009e51d86a30dc50006013860f000e0374000829d00ba1c5405085470b0214f42f186a30431028638a85691b0e16dc2ab4001800200f46cb80a31a1a09bc6a780a12329028e01e800101450376000803d07fe22bc68680a39b2e41a4050c7d50ed20282013c001004e028a000c275007a363c68180dd0002158483487cd0f822144218810f004e36e2087c0072366371206ec03d1b1e0fb468140018a1a142c2b084270816103485b83cb0f820002051c00705363702050c35d1a9500f62b89073000d009e00393171b1e001c241847f1a62371416982d91ace36048768d77014636b40138d56800f33bc050810f007a03740038525020e36e2087c4831a61041e2578d2f0ef900f601e80dd814233bc6e284851a6100f60508cef007a34c46d680dd090636e206ecd1719de10a4ab390b70f82001c27a85230962041c06e8dc8820f12c42598007014234c48df85230a4a33bc2ae9391214a340c1f483eb1166368c5ff92af0251037668b85691cba53246e68d9d1a8d00f668b8cef007a03746d6842919f503760d480dd0d66140a06ec1a90a06043c34786af01ba041a087cd1703623602083c0a11a2e33bc01e850d1a56551469d40dd800e02846778d170a1a142405e8cab08a632141d580dd036234ac68e8d3a81bb14346c28d1d1af9001e2848507000e03745b08d1714c232f206ec107000e02842858507021e037465a845d02e212bc25884730a0a141c2858cb50a1a32b41e9899b03662b6494586db08a2241c04491d68367141c2868cad0a1632d4a7e8c0913361af44538cc30c4616943318ef682e3142c2838cb50a1a32b41e986bd1a663024a2a8ad92b3e229c661412989621254674821881bb345c06e8cee821f345c6778507000e2d3406ec435020e02841d3845d097222bc25780dc820f001c0508d1719de00f4364850b0a0e117422c83e9115e480c65a8b4d198225b41e981071af21f1c40c81291a6a349c279810e8253345c36481b30362369c087d0d72359041e0508d171a7606cc6e9400788b2028467783a70d9214240f881ff0d7a142c283800703ce0d4c0839203197a32d49608ad9149a25b41c887bb0f721cdc424907d190e0f4c1e88cc0820f0284003829903cd001e00380ed915e1172003c45d014233bc1d38d170a12141c0038cbd086a12e469d93391ab613f491f86b318823614ac483312add001e22c83e9099206a46778d170d921b0c285850709f2001c25c8cb5198233141e980ed1b6a17e42ae836881db345c677803d0a1a142c2b08d7906d21f043e591e91b35001e22c83e90352028468b8cef007a14342858445095e37342b084351af21f043e687cb000e0f2c69384831b3d0376ac48d3a814333bc68b80a101da041c21484351b6a0374457845481bb03b4050810705e2345c6778429086a36d435793310a0a043c06e88af192103760ed805d0ada037426383db09490376357856d03b601741a4863f0c1e12c439a80dd21fe0864058828b0bc5041e0fe860f2296043c07680a10a1a141c656899b093246f408391a9281605c419b812882e3183c19e4129841a14342838cad08a2125425e86ad1b01041e0768507021e028424c91bd186e045436181f903e21af46628171093203b4283899b0a1a32b408780a1239e1b5c08380dd08a1041e0fe860f2296041c076850d0a0e32b44cd810f033604a424c80a119de0e9c68b83db07ba0f4c4c988a9190e4a4c2b491d517d1126607685071336143465684990a0a03740fe860f2296041c076850d0a0e32b44cd810f0966126428281290142045480b849702a6114460487350c4e127a06ec0dd01b63af2094c9650252241a24cc1fd021e12c425980ed0a0e266c2868cad020e183c8a580a1022a1aac19e82190c2618fc325849908a22d7460482070d3a259c24f433d8c521cd20fec10f01da028408a8d1703fa0cf43578538867b045405080ed021e141c0fe899b0a1a32b437d8d17263214143068689094a0f6c2ab856d0a7107f68f78507186e1b0c0fc81f10d7a4d742608cc502e329545a6410f81da14242838171192e4bb40508cef1a2e0ea46d68db905a6) (ReplayFast.packedGroup 6 0xc402d823b2746503491287290ebe038407187cd25ee18c409d809510b64ae235ec66d0d620fd47f2805b07321aa47f88d6f01660a447948f9d006a4e8ca0687290b5e1d7c11287cd047e428c97b80d5027607fa358c6a90d623fc2356c6a91fe21ab4358cfdd0d625144350c42708621a847f346b18cda0fa489e46ad8cda0fd47f288991e5119b63548ff11ab23dac12686ad07de0fc43368fe51fba3f9caab939d087e3a1c6d9803110723ca2356c6a91fe235647b58f2927461d9c3e495831fba209c4558fe51aca3f9a354c2eb1fba0fc47948d591ed622bc9d1913d0ebe1f3441e8fe71aca3dcc7f246a19fda334c6bb85368cdb0fbc1f88fe504fa3f72317c62f0cda1b9c08793608d0f16941b99580875f1a1c7928f271e3a39941d74687a0f64d6c3af8faf110e3f6a33ac22b01aa24bc8f046638b4a287a32ed11b0466569c88e81de8c472aec56d89db2a222b4a30cc04325010106020803f27d902b640d80ad083a54047ae81ce842f2ef45ed8a0f1612085c5c846138de61bb466d4607817a4a7c1a48187185117e65d18a0117422e945cb8afd170a1bbc05e948a8bc7123c92441e19d7a07822dbc8c111aa100229dc08f0ef514e629d85388b370dfc1bd837d17b9161606980eb22e248b22aec56304a1154635482188a9f13c47af91d0800f19842de800687cf43741f38589184514ee54d8311143514e64a58c268a632b5c2d98ad48a1704eca1144938d4a1aac10c432184be2fd2159caa71aea4c4a150c4ef199505060c4818718ba306c1608d7e81b72cac06d8b4905420504aa889f285432cac1848141061a0c445898a7705422d342498b3b169e27cc0a08b010b2e08ac069878318ce094c1a988d3066d0a864f98b4f29b655041a98337103a453488b8279225a2c0206dc1411656036c188832114ed036e0a080db169a488c59540db9656050406d8a7706221bcc113839305422cec32e8b4e854305041598b4d16560a8419a8a7685672cac150900b02821bcc53b831107261ee442487bb0fe627cc2298b4701aa123c47588ef169e142c2f392bf239a4dec9da88a30b5a164c2ca83bb25ee026494687d10f9e2c4c3ef853b0cea0da20a0c2b30612493c0a042b396560acc53b81410a622c4c18587a28a632d440a08b2b29b60d4c68383368a1b1a1c36642b39656050428b845d16a20504209808f0b4a0b643bd86cd05a60d34159450b93e62d3c37b8909168d05ae09d8227061618e43ac87b70e86202c2a7816a82832d445a6832916a22d3c4f9850b167616940a08a7716561bfc47588ef128e287c5a48b1306161d643db880b0f324a0c3128b53115e3fbc12c91eb1fe215dc30485cf0b9649c2285c50b028229dc59586f706461432285c50b160114369258b128a17050453b807b16561bdc069954b236e16441858a1f1625050659581410a130cb422b808f1142104c2d2918b231e01bc2004493861a1a4c589432186422d4406d830d169a2c4c3258e9505670acca6d42a196560a841908b5085432cac4f980db169a124c184830d16264f7c32594fd1d2a094c5808b470566034c15044938de627cc11583930f76209406d92cb1699036e11a800b029223b4193895f2112011c249830d162643749ef90d304c23634946808f02224f744ca80db0346253c0584493864e422403a8b4f13e614245a3845321062cea190c9f3169e18fc48e83bb064208d458081410bd2034c5a384570926110a190cb4d064220a43de89f30dee549419b835311d623bc31b8b0086430c845a64493927e1fd4184919e82831bfc196944111da15140a0891d1b8e184c4af414188a62cec4f98b4f16020c9458986f711da2d2431c81410a16124ca92450b846a0cb476986ff08a60d4c19b850b00ea020c0448e7d2a9600b448381cf0b2219a43668d390935142e11a8ed302f61dec096888112c1124e3db87bb0f72202c39b88490926205c1f783a28a1308ac06a8909214e1a8435d872f16a21fb491e891c88c7080c2314507a20e4a4a27ecdf7229e393a27cc8af053d13ce4fb8a69147229044f28f4d14b912fea7194db18c112f6acf860f248912e69f7803f28a512ce2008571225112c61958cd9037d12be2bb8e44894b1bcc451449f8b7a36a2048c01300362654048449d8432222483f44999e6e3d5a1efc3df161a1114008801d02a2115425b8525113d028e4bb80a31b15125601a931488e70324028447188923e4a220c889098611c444644259bce39247058e570382394a206c23512fd102e815842720a10ffe303893087d7044447443ab86ee0eaa1eed16b29810eae16982cd01170eac032808b16b240848b543dba12655021e8d09d002a33e21e5c41908b10eae02e8d2900c900060008ed686df000422041f7800207da1b4c0010c310256000809486930004917433d80024342178c00124810a760008754852b00049c440f3800203ca137c00128ad091600092e88403000497f41ff8002491a0fec0010e9107e6000875683e3000410041e780021c4a0edc0010d95075e000887082e30004418410f800220aa082c621067902861ba819680d704147d0406380c64a4a01ec58506dd003e71e8e53090a37da003c56911ea155a000c03d0002003c06e810f000e000400783f70b06265cace4007821e02846e2800f0cca01ac37186a50cc2)) (q (ReplayFast.packedGroup 6 0x10cc3588dbb05190a860088017002605b42b78ebd037a03f41848047009e0ab419b84330a060a847ff4433808e09dc130804f009600bc00b80130d1e129c91c8d190b5225147018f2f13622502156c011002e004c75e8309008e09dc07e8261055a140c31088f705050ab60b680fd061210cc15642a181b613bc15084d906222b7a219d42b0022005c0098ebd008e09dc02786ad09022cf424f8ea6855b05b407e856f008e013c08a80170026004409691c71d7a0ab44a184ff0c6a3c4c7ea42ad81b60cdca6d82ac82db04b40de8309008e09dc07e8261009e012c00b816d094e18a414f862122be15aa0b6c1bd01fa0c24023827704a615bc027804b0026430c0b643e18a4212ea0b6c16d1286140c6dd84090b1505b6302811502da31244f78ab7164a1bbc18885f9059e17a4978885f0ba61e2c6148b390ea2061c7bd416d82da0b3c307900108663a42167c4ed09d62ce20b6c309022a05b416990dc83d331fc0f48b3482db18140b641bd81fa0c24023827704a615bc027804b022a005c009801106a60a6414783731d523af41b282cf0c0a437435486b107c205b635e86c70d921eec3d98751222e05b40de9179017a07d44ff86d914511b261c891b90c251b1e36186c715022dbc7368b5e8d8f1bb41c887b50f7221044248cdf074a2bea361cb6b062229f235ec6050bf2181c59c89f1166e2cd4069866d8dce22ea303c1e9159231fc6388a3d0276181a0f4c1e9147231f461280bd0dce22b20f4c1e9253e28821f0c60504a613245f38ea500da100c1f0860f0bf219b49e78453183a2cb463681e918d1183e27686bd0ca60c4453689cf14fa183c54046bd89d62dba358ccc901b6050435882a1062213bc56f41419576306c63281410ce63ee2358c3910f761ecc3a89117037a45e40fa8c390db22e22356c27709023f5474694868d53141459791c701b63c0c8b982ac8c2b0e448dc90b4855b318ca018c1a81fb15bc07e82ac8b17108443342ad802e004c0088ea91d7a08e650e82b31be2268453782390dc103f6184804704ee0044132858b0a8e4564129856f0096004c30a82ad247203f473542ad86a6005c00980111d523af450e82b31be2268453785e901a60ab427689530f1518561328e6b0dfa1a0c30a46a1851e3c5a336cc53145e315c2e986e925e11876275957c8c1f174c978457b89da2da22b7c625061215bc008801700263af4023804f009609dc2a8845d08b2141416c83e9115e17542008867267a2ed4234456f8c3e0b6402580170b4a009c2d09085053d154642582768a233064556830b17bd12d60c383ac894f1884458449fa8560d948cc449d888e12721a5c289069511a619b94fe80c705bc03144678c1e3512214d4b5007e39c201cd0771cde00e476044238456103a208c64111050e6e17e827683ab0e6c0ea440f8dda562c1d043ed8c5216d20f4c6e90ba607a21cfc5dd0b8a42e212bd2dd130509367a1895083fb020c6b141ed8bd2034c38c91fd055501160bd805d08ce011438441d58062156c71f418d901607f2094cdb71cd5048e0fc8789055503f6351855081c728fc49e8b32812b18dcaa04085812a38ac126808501fa0fa41db8fdd08ae04a40918ff101c62624222883d1fcd04a607e83e9012a38ac22b8275049a025471583e9076e3f740ea843f1fde26242228fe702523fc414d829305323a1c7ce8fd1269a21943f2832f0e5a37b419b4129812a38ac79485ad1072103c6d9809302523a1a07ec18d01fa44f20eac0431e51063604a8e2b049a063498d8fdc831b02141d381231fe20a6c743875b0852372c7f34123874e025471585c9084e10c4a288fe71fda029484090cf2369021600f80951c56093498d845d08b23f744578ff1024651442138431008a3f9c7f68449014a42046bb81cb03aa26f404288b30af617dc0aa810b0a6d048e04a8e2b0246421c126931b131244f207ec0951c56093498d40e3812a436a013c0271b2218746af409581c602547f780fd2a6202547f780e31e523f742b280fd05363fc400f8d11031a1d7c1f690b71fca160c0f6845707be10fc7f38427269a0a447ce41ed81fa093404a8fef1fba038c14d818d07da3f942c185a71e521594688875f216e3fc47f684311fe612143078ee5211e199433091571f3a127c25393211fcd063604a8fef01c603f4126829b1fe23f7489e84270862095c22e8fe71fda169c2bf8523014a12d42c0821881fb038c07e818d03d9095e07180951fde109c2188fe71fda029495184b50dc507b67ee8ff107d21a8489e418d812a064c7f740fd8536038e07e88af012a3fbc07e826b1ed63ca42b78fdd06ba1d7c3b390b30f9a1cac0718fe507da43a49c340e38ade3f7414c8fd100ba0a4c7ce8e87049a038c4b8842303523f9c1cf832f066d03f604a8fef03263fc4a288fdd072e3ca411d8e87006202547f7824d232644f43af87670ec60fa41f690b70ab209ac7f28f6b00b203f407084231fce16b404c81c10a22095c6d984110e1e179c850818d03d9108e2c185a7003e1114586844f0036108c37141ed88d23bb442140fd9e523a1c7f891930ece1cac2b18031012a3fbca7680fd02ae3f9c0c98fdd28a23da40f6811b1fca06a46f18ee481c7160c7ee8e870eb610a41ef8fe6812b35bc3548ff10cda1ab42fa86b107ea3f9435e8e871e52) (q (ReplayFast.packedGroup 6 0xc3e18790c882270144089452d9e0615ec6fd42ad843e02f41564521965e42bc01e44db86e2569a206c77b2266103226cc85f24da0aaa0c5c18b03f6238a260c12b1a5112ee095841282eb0dc4095902116b205d20cac0cd032a2d62150c5e90f12212489682a129a906861b282c10cf252cc190804b03421c4438544b788b253f422e44b58a821302253c8f11f4e099224fc54d1c2a16f224bc9850bba0a7a24acf011d1d093e1278e9488ab1a2c4d243dd885e15720bac32707b905160a28174877318f46d84025804a1152085c10b077100e6637803886971a2c1a544878dee184a240c043092911fe1b28d5c8203441c08041f789aa07da123c2471059101626d840488ab006c61544418ad2442a219c05d1d11096e02e825a838f071c88343e387c63c3c77a847f1e0d0f8e816848520c1000640780008773125c691953487470e8c14b829b20350e8e74882991d6d0da61d2851b108602cc88b91dc86bf174c2758319a11653da141c2830c92191447b424f8c9244920efc4e5224d05a606d84ef197d05368e8835b24a605a204ac09515be2aec0ef8357155e2a2c1a9824f029a307c56c8adb1192233428f863713b5093e04a8adf029a138456c41df829a276c04a8adf157614b456c414d812a2b7c0d780db157647443da88410f761fcc39b835b2aaa276c127814d15b61ba446488cd03be2b4c31185e70f7e429c9da91ad0172173c6b585770e3a19bc34d424f812a2b7c0d784ef01b506be55d81af13b5077e0a68453159506be56d8a8b04660534565809515be0dc40ef8aaf0ce60d5c3c2827909f202cc0d741df86e22a2c56d88cb03320b248d185a3049e035c27c81df04f20a1c34e8ebd254201a448d424f919606648d182c90b460dc456d8a8b0bd2031c14892ab033a00843358fc724ca0b040348aa104ee0da41948adc829b093c1848abb13b608ac56d809515be1ba454585e9029a319c2ff954b06a60d5c1ad884d108601d455780db0e6e445c0cc921710be44b493380b304a609e413b8d89053d05364ed8a8b01a6093c1848abb04562b6c2c8859715ba4d5c1af80eb0e661cbc848880b222e1ee489691b9029a09e41a9831926d214c4550435f8b22093c1848adb0b2e2b749ab8ad5151617a44ed807507de0d7c55091eb101a09dc3c4927686bf2a2c127830915b6276c55d82170633025456f8357176a2aba127cadb13b62aec44887b910922a2ca938add03d70ca404241e1a41607ac4bc413d8b2e19543628aee812b18944ed81e100ca2b6c1278095066e095409e8a8a812b02541b9824f0a1e078403280db054a2b5c26b818913b62b6c55d86f723760d7c3d980b3222e0a7c13c912d1515093e56e81e100ca036c55d8adb06322abc12782b886332b6c4ed8add03c22aec12a8df121050956310947b0506192447b409595b20dcc4ed81e100ca2aec56d88c9119a536c19b80951515093e3dc884915b6549c54541e195762b6c18481e124aa036c3bb87bb0e6e276c12780b3242e2a2a127c37313b63e3c1848abb15b60a7c13c92a11515078655d83090f462b620d7c4530c45053655d8aaf066e101c64f8ade827b17a40698abb04560dec56e86f3119223346f88aa111224a848db88a306d21eec3d980970b6200c488b885f04aa0204383871b027a08fc0f84017a62e064cac185710772004400b83fd0aa1005e0c99583231e10a41fe817b07ea0fa432782eb002e0f44042814d035e3c2c824906b1caa016ca758d42835f489c12794130abe14bc3b28e4320963a7c77c903f23861e740b0831915b247c40d7414d92723d5c7a28f551c1653ac43c40178326560c31284590ae20ee400b801300220ff48c7817b1e860fd41f4864f074e4adc31f9533128e12f4684820b040a084c372845f03a2307c0a6844103c215cc06d8dfb07461dfc28e88211006121a1d1cea1131e225c71642cf888a115425b8d150a4a148c28a83e2855b174c88f429581a607a648295410b2207a440e421781a608ac37b952518ce1ecc2c881e9a22e213c13b40fd8bd21cbc39b9117109a244c36c404f808e013c02590c301f905b61c085e9028208ac1128aab15922b1c55f86730dce174c31882f0828317a4069851b01d21cdc42683a30bfe1bbc64040fd8ade045400b8013002205b4754860501fa37c450e82b314de4b7429c80d309da03a40c3913e81fb0b4c18480fd04d64f7c008801700263aa40b6856f009e012c08a830105fe18b436d8649042605040f481bd1a5a0a4c9a89335138d07a6302859106a60dcc10b81e90d860a5466d8a67017a153a0f4cba1059e07a214ac6c30622184c27689e5096a2aca10bc37306a6181410b82950622319c4e88a6d24022a6214ac35306e6085c37786050bf20b3c1c085e90c0e2ad458e86730529085e30282170bf20b3c3038b36842f1b243dd875118ce085a0a0c26b06120c04324862d0c0a164406d8337055a0a3c1b98cc902821b243db87b310aa19546638bbd199630ec2f48244855b34b41f494fe82db0d9407e826b0b2215bc025816d025a0c2430288d3143a0acc4d092dd01a603a43978737222e213489685fb054309e449041bd853e13e46c3416d81fa09ac2b78309002e004c0088ea911a637c207ec12d02da06f407e8309008e09dc129856f022a005c00980111d7a18141508943066e) (ReplayFast.packedGroup 6 0x5a2039c00700e60fec0b4c969126901ce003856904d609cc1b986c906e60d941b88007004a164403986871be101ce1b9800704e615a4039414183e21e2c36c4113828217e2039d30d0a6d001e00f800700e609d401385a5039a270c13989390226167413586610cca009431281bf0b5242142de93332616115c2b58545052e11542ae82db164a256c7ef84fd139201ec8fb40738226167413582750b4a009c330802504e60ecc00f80730c4a0b6416981bf053e0d2c180804b039607640b441cba20e2c944dd8fd107ca262c8fb4113822601cc16c801f004e0a7c0e581d908b5072e0898025004e0b64039829f0b4a05a6814804b01964b3c22e41138cca19842ce801f037e16f43128073000e09ac13a85a5004e0094139856903fe044ca958205133a05a414f86d523223b1a0b4c5a50ad209cca95801f0b3a080c4c98007259e09d401381cd138624e4498875f216e0a5c22b827319ca07344e1843f1b664c2c59780db02d230f2089c5a504e6189400f840504e6064c29280270b4a07344e1859d003e06fc312866106e211cc8d7829f0aba0b6c20881cb12b6468c03e89b5070e044ca294387a3ea14442e9914083ff169422e41f386e20a7a0e6c2730109044e0b084fc80e7007c2ce8072800f1694003805f8a2e1172003c02500be001c1a9827504e62bb456189e3042e2a4a003c2970226001c2d28456800f16740138665004a007c04a8193039a219c2238006839b1acc1398386822716943328fad259e08cc16882d9039a077422b801f0b4a4c2c13a805104e6198413583010b3a0094089908f07be113484a925f039d044e98586610cca15a425e95170226073c591849d0a8a114202fc59d04d609d42d280270cc20094139856900ba017c0f986250c3e06fc84281ff03520ec40d792cf0466115c2a286e30a1a0a7c0ec8fdf05b61b5487c82cb089a03bcad791230ba2174c39d945315a107fe33286610b3a01740df85bd210a18942d28027004a0a7ca98845b2a56080c0ff9221156d116e31285a504e6101622b83878a0615142d886e283ff0094292879f012907ce01289e504e60094562822b00ba16742d280270cc219942b48625037e2bd484285bd03e6149c26481ff1f5a115c5748545081e1b8c1ab850d156507fe5628af514fa31d48e887bb119e44120f9caf5158a080c119852514fa31d44c984ef081e2ba20c7c0d309f6228c30987b280bf00942c88aed00be28dc56181f31525017e2ce826b0b4a1984327802504e615a40c782dd25a614bc4ce903507ca082c842922115622b0c312831715e21e6c1ab8f6f00be40120c7c02515da009c3128af113c628dc54983690efd00b677790f71d9500961398a2504ea00940c7812b005a007c139859d03fe0e1c37185b125da371c99b83e4870f07fc012844b08ad07fe0ff818f004a007c2a2845683ff063c012859d04e6007c8998665000e114422b418f804a15a4095802d003e09cc15d857f04ea24d4899844122ba116c4ae8bf6805b0094016818f0c4a523a0c7c025005a063c15d867f0dc5063e0168025003e11048ae845c805b00940164073a10a06fa016c27304ea05ec49a859d004e423c9c9402587f61c2409680250c420b4c24b85a5025609cc2b4802704ea14ec135913326ca00b437d807308b209cc89983e902ae08d400583f71cf23f447988f6f031e38bc70f802b1c61063e7118aa310c2400a039c273226615a409586fb016645b4013811508b2457411a918b054a002c2a684c9066e39e4099859b010a063c1c3807313f24a240ff8c43164d063e0c78405098e28d4598821f0985131e39f8d6d1839130e6108a351662061c1a48b9c880b2dcc5ee8bef23f62fca039c6f3061a01cc58b8b1515f227b406a864480e739fc5f28a13080a2f8a016c01f004a09cc13a91330c42168c13580270e1204b40928497053e0a2c2f880730059125e16c8708804b1c2416c82730ad21c242d2853b02560094264862b261a1834261841b96ca05a2012c7090b4a106c1358275004e0fa40ab85e504e61c242d282750256007c2b4812d261a141411a887f0a0609cc29d859f003e15a42638025082e125a2f2ce351ee240645518f32883709cc29d8027025615a42c8862b19e22c944f7841b0bca4dac9bb84531825106e6dd8569261a18ac30688f50e02114c29184c3083600f419b470984e603e237dc01f0e6a44e499a46dfa61a342236ec05d088248da363c5e70d8d1b5e2d689448dab25f4a41404180823b02343ca1d13424b740b682b28a9b009c88e91090a9a36ec34382a48d970bf46d246c9a7663d2a363c6ef0bfd002e11a800a837303840dc44e789ce4162361c275161d1ade35b86c10bfd0e5655c839515591af60338bfe8d63114c28440a7814e02bc22846ad841a3fa2354d3230ef626d2013c8af004d1a6e5378084808b04ac118916700891a2e3288575244d1a2606480c71fd51a1687784068cdf061c0a6419589920652324c0d30c8b03f490b463781a6087c8e8835b0c471eec10b873724f9184e88b88e70555183e62a835b1685181e0ad80ea835f050c0d745fb90ae0d749718ef48b631a14344912e8b17061c339833c8af7073c45c87708adf1b0c59a455d93823f421b3c36711a6517c130868b1301154633989488a83202c285453189e2254a297c27325b5)))) (q (q (ReplayFast.packedGroup 6 0x2d0424e862524f5127664e917309d218946524497993a26e43128c2d0fc2329222dd481148202f40d4845b06aa49ec616824f00ba228c0698bac88b7520452080bd23c62eb2227c0bd24a1084610881ce889b19cc4b143ed916248ec37e83ec876b08ac06983b482470e04091419785a618a40ee41958a2e1be402e8309135e2e54a6d8a03028e0d4c226812b298245ac0cb8075032911365ca838715fe0d5412a8b86870f0d4c1a8837591a6097c06ec01f1f69017622680dd18060c2402e802b1621022e1ba808a814302cc150405d88b606a4050844d01ba300c4d4830917fa0174a70948129360e1c0b48025089d116e1b9844c8143113406e8c030992116c0508b1088b713b45fe444d9d5a26a406e844f01a6113458891d10f761cdc1ad822b061203ac03a821729c1113e6d58bae889b050c60141e98dda08ac1c887bb0fe61cdc2f395110f7e429c9da91ad0172173c43c40dd972a314c6018143180626a459481e918320d9406e8ead253e2ff21bcc671031211020f4cc1513522fac62a86330dde17a42198b29030e11043398c5706e60de40f4402b86e605d40cb83ab005507a64d480d30bd231543778beb0c66305418484331652061c220867b189e0a944cc84e304f601d40f4444181a6075c19e878d05ca217a06ecc55003e314c3778beb13520c240b484c116522e542f4837901ba1e1c3c5880b104a0bcc6289089054a31342d98c4e86f317241bc850e82d3007c73e81691ea110ce10f822b165110462bb85791ee9101605e955887f70d74124885700763a6a1efc38b23090f2e7c78276876b188ca924137865a04dc1d0c57122a904de1d9926302f504d609a81370e1d01aea3a806a872b061c0f84387983230bc1868bde86074f7c23c9291228d0b7e6df846e857b0fa41678ea68577025408d80da855333043d18c60839b0d6c0e6428d86162e0a12bc63f0979084e0038a1e83ff04ac64f40ff81fe0af20eec3031bc20adc91d8dba83b318ac35586a517fd07362788318838747141d041bd9dd631ac19b416d8d8626220b4c2c70d06532c71b40dd8d060dcc003827704a60aa413c94f880e7007c008801b003a020c899910c80bb26a405e8b11165100de10c844f098900ae0ee81d905b5009637b8648801f39dc04a400782d20fec01383e904ea001c06e826b04e6021400781c3293e009479e8f451e2a3d5c2b0802b006e24e4762876b0f86120c26684271e9e0b7c6d08f4880573c541698f2105be00ac3e985e31e9d0096003826b01ba09d40b483e9004e0fec1398085001e070ca4f803502da1d7c3b3876b0e4602040b080251de6407447f8f76804b05a41f48275004e0fec1398085001e001c13580dd038600d4a4f816d0ece1c8c04087c926b600944e188ab00b900960b4859f001e0fec0138073000e0094169821b037a072e82e856a80bb05a41f48273010a15a4003826b01ba09d4039802707f6003c0e1935b006a527c0b687670e4602040b0875f0ed61f3402e8ed10cbe3bfc8548ef9099a4a8c22086ab21ee0b74247849e838738f472b8e0b111e4d6c6f384271c92334c6bb84fc806f1c6c3af816d12723cf401b808082db00d41ae8e392065003e139808502d2009c1f48073004a001c06e826b0b2205b464f800f246e311446989a114de1b84271937d29c6411c7c885e911a1003e0398169004e05b491d8273010a009464f83fb07d2017413a800701ba15a413585910c42003c16983010b3e26842da86fd0dc23114a7185e90565003e04282db21f6003a0b6c2730ad2001c13586c90ad209cc012800704d601cc0b4802707f6070c042859f039a072c2b4800700e6017406e86df04e6021401289a10b2202cc50e82b302da37c20e6c2d3010a234c219829103972cbc6f841c384e615a40038073215105a60b48273010a001c01385690afe0aec039805d004a09d406e826b126a110416d81c318064f7c4698479039a003ead79123001e224c2b1949f1a85070e00385690afe01cc02e82bb126a11041398085004a327c0b480270b4e15cc13a80dd04d6072c16e88d3038607368c883b5002648e20e1c4b928a64fbc0e18e390ebe1daca4b84851c7a4a6c7bb41cb94de3cec8c894531316003c0da9495205d05a61398085000e009c2b485a70b0215fc15d807300ba009413a80dd04d616441d9893505a61a3c64f8441220251d460189a127de070c2b189310ec6156450e82b3120a1b8415286fd0dba148491c828d1f9e176c4ae8fa482270e545684073800e05a4003827304d6044c9ef8025010a268403986e107f6009c2c88df1052e0d4ca6d8b2f1f661acc28c85d31389044e03984590226001c2b482d1039a0fec013807306a6009413a80dd04d609cc00f8a370396536c37082d906020bfc88086db042611441e585f7052e01420e5c073004a09d40e58c7715860b644e185d306e631ea0e5c00705a209ac1398591039631f4a7185e91745072e689862d0c6218cc1808bf0822707340398353000e00942c88a37238e12fca6d86c51a26318a039c2d900e6001c06e8569003e044c92a86de82270a5c14c801f04e615a4003826b00e64f7c1a980dd004a16440e583fb08a618140ff809504ae3a0c43389a1143a267c96e840306e60d9433a811284af1acc36f41ff804a09d4003827319ca095c04241cb800e) (ReplayFast.packedGroup 6 0x183635186a68c030a4435045f986b222b22ebc1450bad17be0d48d828a9f0d6c2a7453587de1c92290c3231a0d07de37381f687b70fa456283db08ad14562e98ac487b7025428a9255159213ac2298ab90a421bfc56385970dfe148c1ed4521812a145492a8ac90ba63eb4560867109d61ba434b886b10920e94543451588a62ae404a85150a42560c04a8a7309da0ea4817451594e61454564452188a602544eb8a73017a2ae41d48521158e165c29a8007206114d690281931d5d148653984f51582062404a89d7017a181431f852113ae54cc0998349150d148622584928a2b275c94f8a8687b724d4833414187020b9c174814081c70f6c3f7403d927a28fc01e80e2898708d4261817c898314d4aa044af924e327a0fac87703ea4162240c1b70a3d11ee31f84c088d333c48d1838c88cf04dc20043e3a80e27aa1ecc4af1cb10bde8358f571e1a1e947ca41d9a5c21454200403d845627d2016c27107b21bf414b8f8f054a1894016803d0636199a01ec2971f1e0f64152925508ce4c5c139802d05ae18a43108625266e00f475383e3008211d437e8f41059a114410682071ea2149c35282f708d222740f18291224617bcad7403d88a6495422281d9246e00f419b8a7088cf0f6492a802d0c420a5c7c782a508ea4cdc37e9317059a09cc22b911d07d2100497088d50b121a9414885211ff50f8e75a810508ad0f66138802d262e188431482d704e61a3c7c7804108ba11642ea8401092e0f54219838d0b520f8c1ec8467163e2514ad743d98c4a18841ec43e39f1e1894310803d07b31aac18d9096805b00b492a8459005a495422e862904e609c41e9912884bb17a40c7402d84e20f643528621263a0a5c7c7825d054a11ec14893170c520b5c13383e3071a16a401684532b5e447416b93170082188498e847b052e0b3434785f88083186424080408bf33e3c1398f41224613f44a28d370bdf17bc8118f6324b2102a2f7cee9084e17e403f8483081500b6310862904e60b5c98b829104ba4c7414b8f8f054a11ec1ec86a504ce0f8c1c6848f08ae10fc2f6919d0b8e00bc7a082cf1d4e448c27e907b0ebe1f342f7802d1da201fc78545efa1aa0fb62418f8d270e40fa1f1c6fd0a8e23542d143d98c420a5c7c7825d04e63b241f682670bde0f6422b425d9f1e0a4431483e304ba1a9435584ff0a26171c2bfc41508b10f8e082845884bb3e3c14b8ec90522099c138931d04e64c5c7a086210c520b5c184845d08b20fa41ec857f07a610fc1c6919d0b8e00bc20a847b0c6a3b0c1f1907b04ba1d7c30087cd203e4e1c7bc425d9bf2097477d46019e823b0c1f1848320f639448318827208117e67b28f87267e3d822fbd35b1e321c120f1cd3720d5007e00f81e283fb007c0fe43ed803e0fb22f8c01f1c6d16c600f85b08af7007c2bd44b5803e12d22f2c01f0e2d068600f81a08a1b007c28644b1803e12c22f1c01f24c9041600f81048baf007c80345d1803e3af22e7c01f1cf916f600f8d3c8b6b007c5a545a7803e3aa22d1c01f1429042600f81088b43007c92f459f803e175a2c7c01f0ef1161600f909e8b03007c483457f803e426a1c2c01f0709158600f8f2a8a27007c28941bf803e06fa2a2c01f0a89155e00f88f28a9b007c458452f803e168228cc01f1149067e00f819e89f7007c44244c7803e18ea262c01f10fd130e00f886e8983007c35c44bf803e1db224bc01f0e69116e00f869c8867007c3004395803e17da1c7c01f0be10e3600f8556865752f45d0430786fa0e5217ac04702010066959801885030e5c88a906e83cb466c82e41e389820192029c3710466066c27b8053252a078a029c37103ca078c98480530b1d0876112843302862ae20ddc00726ad03ee1408acd18a608741958ca518a60a0456681bb003e322427582f50c3e189c1c68551185a06648d1863b0332468c0dd83070dfe03ec00f85a10cd10e361408acd01f60c1c629832b194a0bd411381bb23ee19041b392d3185a1a241ab84be8503050c5a08a4118a60cac652927b23a20a043dd432b8c4a06ea183c32b060e3272195cc9d03760cac1c68b4118a647dc8be8bb518590e3664f8ca509c206ec07d8c5323ee45cc1ab836718590cae0dd849718a506ee0dd832b1682314c22d8c888657050c0dd4283846204ac92e41bba93a021407dcc53037603ec1958acc81f703ec10ec37116820dcc1b28ca50cde30b20ddc0fb06e6328c18480fb06a6314c1c687b5108232941b883651682113461640fb98a60c9c5668329194603ec65284c324aa2d047c782a51932062426b811b043a1bf418494811b7a0e3c45a87bb185a04e43a88683180206ec16b958329963224141907f19c5130e64e8309060f1e8c62940fb861203ec64e84e1207103ee6298c8909d60c9c5668309044e1bb41c987b70f661ed488b884105ea08cc1948ca31cda4d3c07d8c93180230b41608153060e008446e825304f203341538bac897f496c92a8c99194a135420742f59682089c376868f24f60e443dd8a41050314c464441ef897e22bc7c785c90bd24bc4a918a2f13b207bc17a828129ea285c5218d070c4a288c1ab8a44897f22bc37b86e90dde315c3128c54897b001c13b41d5847a0752089c11314e912e62b890a8893f114c32e41fd811208d40fe449d8b0a354c9e74497892e)) (q (ReplayFast.packedGroup 6 0xdc003840d0ef608d413b812911e100de11a8173008e00dc4728ed30b02115a01bc173041a07f405581a3006e47e40a189770a0618948788974806f040c10686d108ae00dc22880910be100de0238067033e08d40b7817308ae173c22285230dfa1b3c372820d030225dc08a81430766106c01b886701b6000419b9071265e0e4201bc53d1abe1aa42bd84a080631aa42c185890cd1000601b8c5b0002318c6308167100e214c3c9803108a600c4039925501b600dc62d800118c6059409d8167101a21243f890911012204c63086ef20e21a3c4b5896f1462316406a90a723624ed495f86c701d201e41e385c90b5a165405980b523861f742ed8373107613e41528f3108da2e5c13c8c5d035606dc09141678002318c01b8c5b02ca00c403986312592117c0b3959b0a1631720b3c203006e316c0b2800118c600c403986310a1625cc62e4165812a00dc62d803100e60634625800118c62e5c2a18c6080e7000403980db02862994518803100e6036c0d78225000200dc0a18c6118c631943738c5b02ca317427b819b06e2569c92d8115096a4d6405292491be21744605894c82cb1b9c318850b03ee0ac48b188070be63f8a0a9c4f7127501ce630807318960004631803718b6150c5cb4073835231940008c63006e316c01884ef00e61a4c04a811b28b2118462e89431836054c8ed835880e700c4632800118c62fb4a368095011e0c9c8c580f9025a0e3c08a83e9035201cc1a98881066d01ce0008c63006e316c27781a91f6e3f0462e935b091a20143a98153050e2252000c0310dfe00041948134800300dc62d8073189600c42658bed0c721bfc5cb8c6102ca142404a816724aa3eb46328cc918ba142c338800082cf28c40188073189605942848095044a31645cb8c610bd200dc62d84cb17da18e42d288af01b6189419481bf18ca33247a1849d0806186422a826f18350596018807308a6312a04bd1a3037d01ce0188097065a1bfc03981358b3a18f43344073972e00c404b8c610bd214245188625199200dc62d832517da18e41bf814301b641c409b832d046a31941f486a9094e01cc0b6837918ba0cb42a28b5d01c7169c234409794621894632803718b60254112813b18c2332404b8bed06fe18e45cb80d30bd241f4397911703ce043c122912d030219ac60d8279069d025e5cb864106464b4c518862507d200dc62d80951992318409d80d320fa05943978737222e213489686d925d609e412985c9097a347c08d829f06e2036a01bc0311462025c01b8c4b01c60c943128323012a33245cb8c6126ae034c13a80fd20f9038e01b8c4b012e192c5188c6301c64d8c1298b9701a61e0c63040e394ca00de04b8031006e1a4c04a4037812e00c494683bb08a6316451880370e961fb49da8c60806f059c01881350dfa025c94680e301b6192c26484d70a4e31741018681006d059e07180db0236025ca18815381b641c460d833722ed04d607180db0236025c869845f20e23194277848b100a1d4c25594311835038e04b81530062038c37f8dc31f5a044415b40e3946200c40a18095044a495463281a9012e0b7463186e718c22994229928d18b20eec06a85e719ee110c03c87f50fda1e3439c884301d217fc2c98b97148e48a43b7929a812f00c45f68b97012e050c92a81af026a312c2298c5918c233240718df1027217ac5188c630c6620fc1128c6501a60dfc80693f9061e045c317885b10a6216439b87f3021e2124074922d0d6e075495f40e3806204d4625863f01c504d60188135065206ea09aca310062025c0d7807b044a49546328bed18c61b9c187409798c2036c5f68031026a1bf4312809718c6317437784f523f2229c04a409781b6062409a907114622e5c0698bed06fe00c426b862518c61bbc0b3809708a6312c2cb95270f06211c426885503e20b949f5416786fe02546f8813902cd04d606d8a31172e034c5f68031026a1bfc31f8259047e038c625423f81b6140c8fc823e84b318fc06d8a31172e034c5f6803101c6312c251823f812a04e408d8164826b2e5c6328cc917da00c4631863328da02543118c4b0b2e53c4a9340e38652228204bcc6104b2316203bc5a508cd00c65cb8c5f00620254518896f12d631842f480d3070208b4a0b84c121ca2414071881d105201dc03c9117225a217c2d78097026a08fc15a82ee826b0a740f38dd5026a1dca15ac0d3056900c663085e91462034c62f822d12d625bc0ab94170982439448280e3103a156c22e91170f420fa4896885f0af2016401842b5830e060c26c40318b5e025c01880810e0e1c6c38f90b30eba1b4c15a900e84b31bbc21f832704b221344198c4b011e11640c6908918b5096651880d5104a1cdc3f9851d214e317c03a908918b6469c625818d864e023c11a897318ba1184518845318b203540a180db031241c4206918b17da04cc1bf818d04b1188e0478235064e444230cc4ef0c4a3192309c0110036441c11a84c484bb1bdc12e45d789da254a254c0132139048e254812288d326dc2eb444f86ca11a2226c21f089d0d661ac844c89a7032486144cb8646198a1b3c32306cd11c67c7829e83430c6c0d0437789a6132a10ec22b0439007e1bb801e8017050c00540a9815211c21f7c12b134d0f3e1f783ce8b7300d494e40ad8b7202b20b2c22502c9) (q (ReplayFast.packedGroup 6 0x178400c8037125610848fc852728ea081479d858f0d3500de35185e106e603dc22b8037092e153437e88d508a2081c29340378bbe15242f2401986e603dc22b85e10d020064223947d092d006637e83730c4a03dc340806f23a617842ef8f8f24aa08641c288f50a2619342c48fcb127609dc14d8037055600648fc92dd2ab100661b99255066e0062155c75b066e3f3201bcf8f006e143a0eec3f52b0506ae168916c830b36f4a358cc68303027c8714079812a036c08d8001066e1c346638a51188601e20b8c09501b60cdc08d8eeb05a6463c16b81dd1be2245a0a0c9a10bd2287406983810282060401281710e5e1cdc88b884d0db217fc08782e70ca22fe20b8ca1d044a034c4d0907d00ba22bc15583691be1050611285e901a60e040a08bf902e219442ff884d0e6e181c0f84171844a05c419e87370c0d05062f480d3070205042204181993e29bc3028373134217a450e80d3070206040c3853906da09e4896878b222e1e2439b884303b641f407485ff017206ac3458f3081d729bc30289a10bd228740698381061218dc5638a9d118622fc172863306de061417890910f12172c07480eb01720ad2172c9a10bd228741c08ac7153a18cc22042ab856628741b9802513420dc4537929f1be100964e28aa9182d00864d082b30bd22874069838100ba0b9492a82331be20094155802104f2089411592ab138a2b1c54e82450cd61b9c31982f0804b17a4069878b222e1cdc421907d15de0e9457b40219be206641b289a1056617a450e80d306120aac13c819d00421fdc05980250a362712012c0b30bc622cc01242e594de181402e836513420acc2f48a1d01a637c496e80e90e5e1cc488b87e7055609e4172829f0b925062172ca1d0566034c4d086051be24b74074872f222e1b6412983091b1612f2165cb21024e178a0f2c1ad134100160f2800480ab1b6442f805481ab35aca0682252826428c97b8d0501aa18c484c951f01d10ade13284bc84170c4404a40e3865a038a0fcc17b025a1312071c2350dfe028409a80e321121aa409b81a3800e3a9a071c2350106068c07141b98946052468541a38c3e008c03a832501420a9416581a306a600c416d41a3846a0c94152859b288213240a181a3147a2e9459c8c2901a6087c0c381b901d5068e152944109921bfc0a181a3142229a44fd8a2d0bd2477c8dd91ad0b921eec2c887b10fe6189c36693570cd23d0c2638a5f05160ef443985c714b2105453141a3a882132411a81430456068c5ec8b6d188e034c40b818703731d3c397811503ce04cc0bc41a38456510426481430dee46e41da87bb1616254c5df40a181f6291402f8ca101422b440a1823518ae1bdc0dc81f91da6068c2f8820b054b1434a6541a381422b4402f8ca10372068a105cbb106a20ed2041c0110036020c26241f981422b4462b81f9037203ec37b8143148a01745d88387076907e662b8a4501f622443dd87370372017c65080a115a2050c5a28091191a48ac03a817a83d702f491588a3019e03448588706837302841938ad0814302840f5815716362ed48fa40a183d62914112815701f630c40508b4518ae2c6c8fa835105721edc3dd87b30e86445c105811b192a04ec0dc94de814330c402f8ca103d60c240ab8b1b0376325409d8c5723ea0df4522822501f60dc40298bb11936034c0c881f92122028490b41eb98ae07ac65380fb176217a452288910f66445c42f82530f6e21547368c95053a1964602429d86364f7a105ca4501f60c8c9ef82532a922ec20dcc751030e06e418340ad844e0e4c3db8743120246da037c56911f501a6034806f09ea4ce4359802d08e101a6034806f09ea4ce492a86b30d5e074a037c0ad00de082c35986af277600b414f406f815a01bc35982cd1ea1082e0568459088a117400386b30d5e09c4200931709520a9491c40ad8d6602b40228064815b01bc35980ad00d21a943578d5503a502b603486b30d5e0eac05681d30b8a02bc148923883a70a7c84084bc815b0eac037845908921174034836d097a023c0468087046e1d1a037c06f0d66080c105839f0d5e0a7a037d3b10416116422489bd054901a635586a5121a179403783ab24aa116420c806904ce3692034cce103a601a2037c6ab0d4a24342f282a500de106414e88f50d661abc249862922be0a7c99b90eb005a1b2c132406f8a4a13d414e84930c5209ac35586a5121a179422b841d015a004c037909d27510a966458458853b111c8d584f508b106d611d85770ab64e8c44c8cf30ebd000e0da800284df10cc2e3838c84b308cc94242458a2a2b2211fc09515e2174c57641ff835a04c20eac28f1d7106de6d99026834700c40bd419f81a203aa0c6c4c90a5a0ddc0cd939a8313334c706417d9cce31cc7864173a3e643dc6b9416f950e050c57e416d861207fc2574167a80a42040f141659fc23cb47fb888f1d1504a62008ea701f500360d8873d0e560034090403d807a459451b4123888a01b486983f7230e36841f3406980d21742085cdb31c7502ae2f685c681230c9c01840798dee0eb2039c2731d4d00de02e875a806304b41d98037211208d4899817d0ef610342628031288245748fc84570da201cc7f988fd02162d72039d14900b900c611a8037025a13140a1908900e61bfc01886250a06115c2a28b5c80e7) (ReplayFast.packedGroup 6 0x4b9450041519a360b6a09dc5030a4d03c609d89aa80af03840f3815901e2015a08fc225228a568a088c6ff1f5904165d18a8704fe0c6c5b940ff841e550206bc7011c8d01f600c8e6a80df275c03e89e900de273c0828223012a035c4f289e30a3e20a43de8e19057203fc184823904aa275207fc07d01fd041600c807d13d103fe31289e880fb01bc4e789d706b601f44f08605081e035e03e89e100de273c26884dd13c600644f4407d93ca01f44f489d100de273c4eb835b01ae477a03ec01913c618944eb806f139e14cc8be8a1d12862752037c09500de278c03e89e9193e24944eb407d812a01bc4f184e513ca174c4eb80ff103e21041eb811113a901be1b8809513ca00644f485d302a21bfc08f84eb00de044431f89d51f5a19cc32b89e110da218c08281910f621e8422f833f23b2370c03e82790806155c09785a082a3279c1b889e5012a174c0378fd910d221ac42a88491e6a27644579014823f279406b811e829313540e18872823f277c08f86ff02222754339806f13ca1ba434c886d0f6256947d689e0823f04444ea867300de275c1bd89e50dd2279c318869910d2218c42a810f0aaa179c4ec845313b9044603789e513a217a40888095023e44ac4f0411f83320dac93384f70c024da2088c06f13ae4aa44f140d78ba60252037c06f13c628dc4f2809511be17a44e8406f93ae0d5c4ea835313ca08cc04a85d313a201bc08892b124b6035c09789e10b0223e44ee4111812a066493389e5019204442c085bd13ba23e434689e082230a440ce406f93ca0d4c1ab89d513a217a404a85d304660dec37488dd00de03240638557072a277c0a989d30c72278433882f080df08cc1ab89d511ba27942f480950ba60d4c1bd86e90d1e496c4f0867111f227740888151029e277c03789d2822308cc95885d129660a1c9188453252607cc29e898504ca0f2a082c9e50dd207844eb40ff93ca278c51b893281ef001c36640d183ea033c06890b102321e5438340df817a139a018c461006101e642a8654806f19cc0c3837d006e0ba417181f10f4d00de339837d03ae00dc3d482e1228501ce7ab935b206501be31c82f0806f087c2c54031900e20443fe4015802a008c6a4838f006205e200cc03705ae00dc00c85250dfa1a948c7806f012214ec04785b72222001c0ec406f803213d401b918f0d4a01a4312803909921bf492a821b00de115c2838105097a24342f284550ad601e2037c0370032149492a84f525da463c22982f5097a3e64003840080731abc00c4037a4aa006401b803909ea0fac037832f059a00b413980691f1e10a40f184990abe41ec3af817f144e01cc7e480ff20bd01ce05f842f01fe4142037c2cd26ca00b413980691f1e1a3c214806f256644c415d8eff1e1a1b5c762406f9e82448cad7907b0ec615642ed85ad118900e601b8019005a3e3c034806f0ad600dc00c802d00de00e41398f8f1e820b5403484f524aa1a3c039848f2a2e56bc8918e390ec615642ed85ad066e4022039c03704e2006492a806f006e1a9431284f50a4a132437e80732a2e4b5c03c4073805a00e47c786290d1e56bc89189450b5217942db88d500e6168c641406f806e006401682d51f1e0a7c13382cd0c4201a431284f50a4a132492a92b3213a560c009801508a6069ca4890ab28fe073c24982f901ee16a42a3864d091e052403c958307d237640ee8f8f093209cc7c782490ebe1d9c3e6872301be01bc8b4861b21e604441ce811f1d463bf408b85b8823f4bdc87b8f968223419497b904481bf09243af87cd01be04442178eaa81bf09cc2b182490ebe1f3411d839d0afa037c3ae92f50c123ef2088cf8721ee40ea07bc02d05aa3e3c91c40df9f1e376c0378e49085e152c3048de480df3e3c72b403f8222437447e82c508e900de00c85250dfa1acc314803703260ec416d845301bd00de03780f90032047c03780370d4a01a435785250dfa495415d803f0ad64cdc98e8155030216dc15b403f823e00dc03782dd24aa0064357806909ea545c15d86a52b5e448c2b1803f20f61d7c3b5856b266e001c20580f709060fe41349346823f01bc2298037003213d492a895f0576081cac986b30c4a1abc4cf8a6f023e189450e848f07d20b6c08895af224638e43af82b30f9a113439791170fda05ca103c0690d5e3a1498e90ab0a6d01be01b86210c52006435286b300d2189435785250dfa495422b88fb020a124c24d8179057601bc32586470a2609bc10382911d09081e92a8019057613244d08a6f00ba4b7408d83db0dee526c22a853880df02142b59337186a2ffc16d8ea70736017201bc0190d6601a431286af0a4a49547728eeb00de115cac181050926126c0bc8f0d1de63bfc2138037066d01be37e8019000e1acc292845300de0b6c06fd09d0026004498b92b30c521a943578277121a26344ba80df05f60bf42c3821080df189477280190d663bac03780690d5e3c3466b8ef281ef1bf42db92e080df495419b80f9006f09546f8401980de0dcc00c80370dfa1ad491b9255005a183414f8013015e42744338f3b01b501be16b8037a2ba0dcc00c92370dfa1ad492a803728ea43ac353403786e6006491b86fd0d6a495401b82db0cfa008c98e860c806f0dcc00c86fd0d6a19fc29382050c52163a00cc3730c4a1bf492a8f8f0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x40542e98b7682d30d5c1ad80e115f2066404b410f865204dc3128bd5021e045408d8085160a0c2c0b08b7d0a42052c070831f04d20d5c719410f826e18945ea85a50652020c0a3822b07d2193c37b837b010a0c2c5be852101c219cc1ab840723da404c7e087b30be609b42ba810e82b70cec5da828c8293020c270822b03b2020c19d830b16ed051e3128147141605140a484bb00de0ca45da8085061627f20a4c147141618940ad8a10828f1bfc09b862514221694194862726ae042409a8f43140e051c4ff88bd050a06640d280b313d611ac5044147810619cc1ab814914123eb44f58a050442187209bc0830dee0d4c312813714220dc41b282d913d6038420981870ce63ee4037413786e2189404186f706a604dc265814716ee1ac40e182bb061604e445a413782d2189409b8bb882d30d4ca6d414781061bdca9287b91092051c585906d08a62c0a0a3c0830dee54943dd8737240211340e7413786a6020c5ea8a0b0ba608aca7b86c123d9020e0418bd900322f4405cc625028e02e2041c137160e0dc40418a9502d22f5c188808501062a540b48bd706222834115831b24662dfa0b4c32902d2020c54a8a0d032a2dfc5da864101c222841ab80fb00f638cc13a8a1e832b020c54a8175861602120b4c137160e020c54a868f17a2051409584e102d104de8e887bb06b628342988bba8107020c0a18175160d020e0418b7f064a077a041c083026e06545dd413797ae0c3419380848107020c0cb8bd6810703ec3768a0d04560cb40a18b0706b6077c37f8235288204d409b8083099207e407086731da6187c31381b9071a0f942d4920d293602f4692800717f507e611a81e1865a3b4c15285f103f1077e0a18b0723e22f420cbcd4d02862c1a0caca0d082612ec08a8b07017a153a0bac17517ad062e18d808482eb47443da8841141a08ac0d383591a9a2f2c5c7894316fd05a68c0830b06ce2dfa0a2c0df0a2e03b4070814514222f645d2816916160ca40a18a9906760c2c5c1864125a61a240f9935108ba2c2c06f85a50a2e03b4320832925a61a24508822d177e12dc5e39257179e0ca4366856b07a24c0a0b4ca1106aa48420add1f113d50516070867302b62834500814506ae077c502415b845a038433984e102b60cac237415b86ae458206fc20f01bd0416435884910d221542a940e181c22e440ad820f171a041457d8143150a2e3c4ff8b8520b62e1c5c4904d08a62e2a082c9ff171e056c5c981051709056e0708b9100322e340a3c057016903860708b89171e051c5c689ff045a13940ec414780322e4c0a38afb02862a144ff8b8504562e3c5c485d309d6056c5b8830b0eb253d43da86c110820efa0adc3290425051e5c28b8f13fe04169008b8881c318945c940df82562f6a05cc625005702d40ab81e100322f5c494892d00562c2405c8bbc81a3098c7e240b989c61bd405e932b01a2037a015c02b016b02e405a8105010902e605a8ba3193e0c2405a81e10de22e8457e8a870566138c08d8255031607d45c2815b01c20df443d40b5816a2a5c05c8b090f460c24159825522fe2e4205ac0b50173327c3d140b5866a29b40f08335152a536c19d8355061235d412a8a8480af083c0158057160e2e84179882110aa19645bf824f22fa2e3a02bc20f06e60c9c0f09541028e208440e84e310162154042817522c2243c4858197173615540ca808f1c66015c5c2824f02d20b4c5b990c70b662e7202bc4e3045a0df40c3911322ea02d405c8056832f083c0f08327010a05d41b9814709c604ac28b80ed032e0dcc193808f22f638cc07c90111e6240542f28035231e01a42d48f63128905d60f08175011e065e93c819482eb0784107817522a505a6193816902f505d61a9832705a605d467381690696169c25e82630bc905d63788353028e138c08a82d30c520c9c28b80ed032e2e140ba81f516e202cc294832112ea0a2c2d34197aa82207c3a68355030e3dec00041478c5200ac193851701da2bf4a9e81750b2e2be457f81470a52023c25e825f0422169c0cb82d3051601a42da4211811e454a015c3270055083e0f0812b174a2f6419a8a990676536c184830d1706079c1418b0a83cf0d4c1aa837517250786507812b142228040f089eb02ea27f418d825522fa27fa0f0ca0102ea27f418d802b00c905d61178633061a48d2095c1e1028a04ac5024145845e2802095c1e1141a24cc41487bd025627ac0f091d1140104ae0f08a0f141a24cc41487bd103e21042e984e50dd60dc450083d713fe079ca9c806f046204ac0ba83ef028a0b6c064838283cf2804184839283c307840a181e717462f5c0f0833b29b60c241598357172207c616094b30cf20c842e841e783e2079c54a83351741079e0f3822d0d1e081e270832b05bd07c60a181e183c22c245838afd03cf0dec11686eb284a13843d194db05be54f440e86510d2217cc08741e183c247c400041e1a3e22e84274822d03b3174c16f41cf88a62f0a0e1ca9914da480404a406b8c82479c03541a786b613bc20741418ba60282075c14101d5064e2d3817a83232e6ca398ba282cb3d040b2935b0fc63f5a048c09108b90606a3a804b1fd609920b9c007046a1dd400c8e6b064e09dc0a28264806300c4429415595822b141e08abc829f034c260414b8296053c2f1902082a7) (ReplayFast.packedGroup 6 0x2e742678b98806300c402b80b901bd015e01580570c4a2e9202bc03100ae1a3c1b2814480af01e4059803100be1a3c0a2812b0dd600ac500822d0652015c0cc89b90592499c5b38a870656000429782290876207c41184030fce4244a1a8b950c4e0e340418075052209dc0ce82630bc5020e0728459019a15141ea845080af00ac018805f00f2280405986eb15fa020c02b8a868107017c018802b15fa4854410880b025601e43478145052200ac5da8b73112a185c5ce8dc7010501e6018805f00f20d0c347802b040e2e82041c5b3173501e6018805f02561a3c076832d028a0a7c143807905b60b1c2f8957e80f304ac3478145024a17c4196850d0ef605d202fc031005602e45d2405789c6046c0fa4031973e00ae02f8031019e030c015807900ae02d4582891f1246282c07180830dee043c791824f16fa0c3444887b70f7621543a8873702c62ee427681eb030604647bd410f8062017c015807900ae02d45828a0b045618543dd85d71771033e018805f005601e402b80b5160a282c115832723a20d6c3da8841019e069c2778359179203844a1836516fa0c347e940cf8062017c015807900ae020c05a8b0523a21ed4420835b064e13240a480e10d1e14044a1810f16f902d60a180798062038c02f80b5152500c601880e300be2a5c0a180ce806300c4071811100de08ac08b8079246a18cc0c58a8280f3038c037807900be0c2415980531522135421183570239045e071806f0032070c041411180f2020c0a183270d26021418689fd15f248045bb403180f2038c04180310222420c32d806f10ba050c3de83e2822301e40718a89140608740a18327246a045c3198b7480630c3403c805f010600c4159805d0286165c08f8af880630c2403c80e3010604f40378a890b2e047c5368053152213540888a8f0c6200c42aa411f8dee47441ad811e827b0c2403c8143022d047e3db87b510aa210432a86bf12c5045e08b89eb023e474208bc13d080e045a09ec0830dee1edc3dc88551092047c09e8afe823f1ed44208359022f0384160832101b901e600c80e301061bdc54c8a1102860c9c1158b0b022e02842cb9083061a2e0c0f391b9235a1edc3628078822f00640718a99064e1a4c5c1810f861a0212071c0e3021e0064041805f17b652343db8855062219640c58b82821f038c02f8157016a020c01580c3291a1edc42a8117160a019418d810e822f017c0ab80b51416020c5dc802b291a1edc3a18311017a12940fd8ebe821f19645be40e380be055c05a80e31772017c0718083005652343dc88490f6e215418885d30bfa1b149fc40e38106038c02f810f2402518c5de410f844e055c0878117062239b491a862d0c66062c08f41378636014a08fcaf916f62de41b895a724b604bc06381b30ac1045e041822702ae017c5848bcd04660dc40cd84f72b4e496c98480c71d260b5c5de845b04ee014c2e9859105664692087c08301c6055c02f86f7021e2c2408b82b31702224492587b9175e21242298bc120da2ef208bc05f063604445e28117023b07c407041178d0a5692088c31b2862437407082af06ae4e14203410f89aa020c11386f70622523473685510f6a48d407088410c66458c2e987aa81c7089c02f80830dee283c188946313d6038c5048671116e13547cf8a0706ae27fca188a0513fa174c9a7886922c5038e1b895a7022a0b5c806805313f9033e00c805f0106283c5848bdb24022ef2015cbd30056037a061c0df17a902d605a80de80bf030c087805e818704440878ba702b6051c08881af028e020c09b811101c61bdc925811701c2101c3dd8737010604dc03d86f7028e492c115811101c641f4073819f019e030c08f87430f6e101c070811786ce2dda061c1a9023a045c0618727122a24643814147828e056e0888bb8829319cc89b4147826e020c071811101b647443d987a106b61bfc19486250c3e189c09a838d028e483c07091a306ca2ed4144820316ee3e6c0f0830b0385051e19481350c4e0e34088810f174e04dc04180e306b647945d9854523a21eec3d8822b04f21e3c8e48bb70b62105410c80ab0c7e172418c84c9283504de502811181c604445058083021e280c2e9813713d6050c03784eb044e0c641ab89ff065206645da82c9234627f4297830b26ae46940b58a06826f174c11081cc8223043c22e808301c6480411585d3021e04dc57f814315120d7c1ab80e1065206645da81110592468c5ba8bab0a5e0c2c9ab889129ea2ea43db86c50a8104de07181370106480411586f706be0d5c0708bb515f2492c0fc8a6c826f020c11585d30dee050c1d4835f06ae03841948199176a044416491a30a5e4d5c23a813715222a0c54786390562458a09bc083021e1bdc03d924b16f62de4230862720560edc72740e38c4a2f540878625014228440718a9900f6020c37b80ad24960c241098b82821f020c0a3822b026e18942d2810f028a061c0ad84e123020b7c18485d30d9a45440a4809482b7061c312810f028a051c041815b1531061e09b8625021e05142d2832d082614ec366817585a60d32087c083028e189408784bb0d622f5458292011771043e0a386250106043c54c8a930dfe070c04a8fad08a62a442678a8c82d3263413b410f8652043c0ba83290dfe04d426581370c4a22bc0418b8302d2)) (q (ReplayFast.packedGroup 6 0x9a43278f4305b20b4c14f905d07f2116412680b9014e11440df807924921744106897b137e037a00ac271002a0ff400a80f9011200640668275002a0fa403a8085115e09a400583f900be033c2fd8f411b76114c3b090ad0afa038489d86510b32194c072928d035a030a072ca1d004a267c836910f2851030e2f48275002a15f42fd83e9115e3d041cb8381010e1d7c3e690b304763f1c67c80c3012656bc21385cd2a1a48b43ae900f0fe219dc0ed40e1806244240f140cf8bf61d84856875f0ed63d04818901d20663ddc68285d3099a0b74012405f8176017a02bd35b0176015a066c269002a09d404483e90c9e04247a186cd07f2017c1fc85fb0ec242b445783e900ae15f489d803122de059c0f18fc3219d022600a808f002a023484e8459087e00541fc808904ea17ec3af87cd115e021c03a808507d209a400590d526b6033414e8a1d0dc2268426f827a819b01d406181e5035a28740a786e0818733e4ad783ed084e197c28c8efe8177082c000408984ea005445783e90c9e0fe41348459087e022402f40b984ae2d7423d40898bf61d84856875f0f9a015c2be82f7227634dc0188f0b22de334c1f6405fa6b6017a03cd35b00ad017e03c903080af40c44ac8f76802b4acc00a402992be08d40a194410c4e3b4c67c80c2802b117405c801504ea02d402b82db0286006422b805f0522438c98e802902a241e428191f880bf09a404482db0286006402f85cf058e499c2f885812b0a48c414381d280bf00640a88023081236ec91c4057846a0c7200ac45d0172017c14b828f053208d400a80850172022413a845d08ae16042f8895f0176050c00c805d08c602c4222841719f2140c02b40bb846a050c37f94410c4e3b4c09a84b108ee030a05cc45d019e02ec11980cd08ba033c05d845704d209d405c8d4902a2052c18292610d9e1b6c0708c352599038600c92a51b761ab205dc27508ba02e405d86790042021205dcd8b019e002c13a845d0172006405d840901c1038e62489ef164a236c55b40e1853e4d442b540bb866e02ea067c00b04d209d422e85fb01721d943ce801906a60a641b28371052e02ec042835327c201d404193df1f6615ac6a082d10c0a020c16e82ff060204cc31680cf01c203ec2b7840509e5038630280e10626038c51785431465038e2f486ef0702236c06980a11652162c60c40e18dde0c441da806e819f0c5424383910f761ed439b8841102e299c5358149145502ee00c8cc9000202540428311198e0ed452840b99a9209a406780b9046602ec06681508177052c18f40b98c4e02e49ab8d4919f2362c06180bb25a2037c149847f040654aa06fcc0f053d033e05c93571a9233e414c8371052e189c59780c388ae4d5c37f80190a061b3433486bd12f6131a05dc21302a102e61348d49003201d405c80bb176a030c11980cd84b230d495840c38002036c15d8ee51dd60d6c8ff40bb82a20c7c0a582bb1fe902e604a8001044e0064664935706a60dc41c880db05761edc1688ee50e8604fc18580f1180d02d611a86ff064a189c2318ed301ee3d0c0a883b91179017e13481aa80af017c02b40839342009429c8a1d0dd219cc1da80ea80f31044136405f912612148124057912643348174031a80a4d6a015c1d10801002e015805f1746015c005803100322e945008225201a2dcc00084eb063601e457e8233026e00fc5ce90d3032101e6018801900be00ac0008ba51746002c5008ba100ae08948068b73055a0384a18894300f22e72005c02b000200c400c8ba500be2804195805702de2a1c0d480bd01062e54457808f00323c3475880071cd6463c99b800b25c1020e27583a9286e123440187e880bf020c3a0802b0062017c3588a8709962dcc09c8a01044a169437f80570652189c09a946902d1020e018805f005622bc00080190656015c5d08ba50dd22104275869722c619cc5ce8f0d05a6431c070405f80562e54041805f005600040188019174a2e84500816f150e0ab411a81e101c1017e3eb8741005628040008057044a01ecad183f300be04cc1dd95331735020e04184c900562e545d08001006200641958ba50dd21f9c420943502a613dc8b18b9c810700ac5ca80311402015ca208a8700f6020c5cd805f0e821d143f388010fb600ac5ca8a01000200c400c832b00ae2e9448784eb075250d41f98489087202cc05d80b7078a1194ac1840311c210b2041c02b140200c437f800100322e845d2863f259e149c22b8afd040a0ab4a9980e108960864194850c80f300ac0188019174a13bc5cd805723421184a16881480bf089403d943280af00c4015805717461bfc08a80190656017c5ca88af0b4a132c1948627026a263417b405f80be00ac00083a9006200645d284eb14020cac02b8ba3022a21a443687d90f621fac21e80b302a602f48df823302de2e74958807b01c20fccad2837107762e6c810953280bf00ac000803100322e942758ba10656015c5d181150dd2458c34b869f173a19cc1a995a701c22bf408d81f9150d015e0158ba1006200645d286e900ae2e542cb832b0002041427585670d7e1b04a7d4057805600c400c832b115e193c08a805701f22a1c08d808515fa0acc4e18233026e0ff401f95ae80af00ac02b8327150d015e0158ba1000200c400c8ba5022a046c57e84db08a6) (q (ReplayFast.packedGroup 6 0x146ef8df3002a388416a8e3303620f7471d910320ba385a030c01505aa09cc002802f008238e43b387c90ebe42dc3b587cd1f1e0c24133808b01323ff48188fbb00c206c488183dd1f46408ca86904f2146111480e4099805e3a5a045c563002a3bac76f8e631dea440c04587e31db226b47778db31de21114827408ba5763b2c6679390811300540028e291c9a4e2c70e403b9f923eac9c59056805f4c5c16b8005005e001c01d8f8f1cb60b547198deb002a389c8818e1b1bba0f7482e8e4a807700140178f8f1cae0b5c0448005005e0ca401d808b085e004c724408b80760b54044802f0abe0ca40098069800a37dc7248d6904a100ee16a8089007600147c7802f10ae1d943d7855f1c660ca46eb806908e20cbc9a88424811300bc0028de680d3005400283610d1e1a548cb8e24805f001c7c7802f20d6001c01783290112022c69b80138ae242740349583002636ec20f844708a6035a045c2d7005e001c16a9013011600d412487630ac61b4c3b3872b002a001c8098fa91e1656d404c905d20a9022e0038eae8113001c0178eaf011210dc833408985ae001c16a802f202600d412487630ac63abc36985632026419c7d48f0b1e76070434a87ad13224152017c2d7005e4e8c3b090ad0ece1c8c3af876b0abe00d41338f8f01463ac4ac183e903ba45a4044808b1baa4aec4ac938f0dde4bac9a788468147005401793a30ec242b43b387230ebe157c01a8267014602fc21780c32b0607741f487cd293e528405b8241079e40f429f903e818700bc051842f086e005416a905320ba11c2051c3092b0607741f493a30ec242b43b387230ebe1f342af803501aa3a7a017d3a30ec242b43b387230abe00d416a8267000e0c9c19483090ae20ec4000809503ba0fa411381850afa52843dc802f0b31025e0be827d1df1022e76a8f8501ea0e6439485b9281902263b090ad0ebe1dac7c78309002a3b8c7b38fbf1baa4aec1cc87291a0250346e8822501b203cc2dc407d873206d203cc0bf1cc1016e99e840100b901361fa8490805f0a840054015859a0052011d387079a016c709401d8032117200dc4870725005600a82eb010a0b4400d82d3002a001c002827702f615c4011801d20e600542b88007000a09dc14f8341068a029c486807d0e0205b411c401d802a15c400e4023802a15c401180192151008e00a8007000a09dc17d85710b1e0bf412f82c1058618440bd8023009a178c0618056804715c4002817b053e4d442df85c304321c040b6849307624adc67c941b02e218d4321401b802a001c002827705a2193c366862705a6006c33c82c729964cf4839829f1bb201e412485730ece1c8c01183e9244e41247858cff1ca9008e31383b08037005400382d30c4e3d0c002827705a20074161825f0426006c2f18b59053e4d441d883f5005500760a88023003a41cc575829e8037001400382d302f6189c16886250c9e09dc00582dd04be0bf417d82130b1e08dc00d870b005e09243b2879d062e028c2ae40558bd20152030cf771f0240c200ac2cd05a60b440038005097a0054239806101160b0c12f80890bc6057c076408b800a4cf475384010171022600282d1002a11cc25e81a905860b0412f80570bc6024c14f93511e8217ec3b387c9000a15ac4d18e671d2e27348524061800a0b4425e8007002a022c3138f4300c203b4457829b08ae06ec8e58b59260a1142030c01505a2001425e84730112189c04581a91e82027c99e81291d4e10040304089858e066415280d1012d018605082d1000a4c1c0a8808901de018439d8ef2813f0bf417d84bf0b1e031c7734079821a113c675401585a6005200dc09f1dcd0056168800700f2001425e933d00163a9c20081290bd2005405c80190c22189c42586ff0022006c00e8263048e029c10181a50275005600a8625017301740424015800a05ec30280a1002a15740308b3f11be4d6a00acf6d0029029e132844f003a0542051c005017101e600284bd04c2001c05380191f9618a42f2843300f2028c14880cc8147001405140798032001403c845c814f0b44002817b0c0a0b0400582af014e287c2048dbb019e037c05980471dd63d8c15d40df837a15ac15d40cf800a05ec302800b26a20a7c0599109008e1754a49855d0225029e002817b05a203b422e83e9080211641e984450a5a141423c80a71d8e2ada051c051014625d2066c0ab08b1030e11b809e808f00145928c49008e27ba05ccb2513de0a5460940a78f3e4932051c28b00ad02261e1935a80f3175422c401581f6001455c801500dd0186a738e3c80af0bf425f404781a603a437780fc802b085c0054005800a023c00a8091000b005400283fd076500160308087002a011c1658061000a114c13a88af1e82092c3b090ad04e202141f48015008e015c03c89c703e501e609894a728ea040408185251aa1018e00080bb199229446638f3f0769018600a929300ce018403180a3000a115c88383710466496c80b852707c2423202fd29300ce018403180a3038e141c119925b07c2115c2a28450800b00141fe845c800b03b4134827104ea00540238f4104961d84856845d07d2021c04282cb00be015c03c837109f607cc002856a80f307fc11c405784d209d402b405f802a011c22e8087059609c41f4827501da3d041258761215a) (ReplayFast.packedGroup 6 0x2400a803100220fec3af8767216e1f2401a83e907be001421f8445068e4f6c720810b1bbd00d60188003000a015413b4031800a00441fd8ea7080200d43b387c9006200749ed4031800a002471e4011a31e000c00a857105b600140bd8277010a0dc41b9800b2b06009c01a8031213a1414291801108a61704425862a806b00140048e568063000c00a800502f60b6c004806119ca10dc7294027802e018a004c009004e002414d8003000a09dc0048015115e124400488af23a615b4002800d9d4e04a40768039260a000c002829304ee094c076801505320b6c00681ef0015003609684c28013001c039800900620034020801505b200d4124875f21660a4401d90148083012c05281c5227100360018005097a00340398041002a00142b58d650baa0f7a039c0070062003483580050802115c21f8d012095015600a8490808300340038031000a01ca018c00d0012000c00a8005006212f402a80b300963a4c0208079019644e499b8291000e339c005801d080216341c583df089643d401e807b00fa011c2828ff880fb001c258818080f71884314826e803b00740214079801a00c402080550006001425e800904d64d6c0018005002a12f4749804b006a38e43af817f052201e4200918707164cf412d924905ba0cdc44d4079a6b6012c01a91390ff6251434790cb1ff901060018005097a09ac0204055802a00c4006829f0396003401880150006001c020800b053e09e400284bd04a600d471c87630ab21d7c85b817f0ac600249ad80550802461c1dd858d07164cf44d6887d24920b74000889b075e0e2403c807b036e3a6a03dc563006a1a2c10087c5204501560068031002a000c003804126b6002c1c08005097a094c01a8e390ece1c8c004811501f612442f4805502ca1e2424a8079206217d434581da80f316ac34889448087050407d404187d2000c00a800504ee1244753403185b20022006d18f001300d40018015000a0b6c1a984bd04921d9c39e872302f600344e5806f0086010403c8081001200c403d8121017a09ac1d1407b8006003400284bd008209ac7884079800a001c69040418086000c002817b001a272c0378035002a12f412487670e460b6c2c8855f0e5234840408079052e010477e8c6b088a0f7a03cc005001a010c2c880739a4201ca021c00d000e41ac0018005001a272c00a84bd0e520134825404191b202f47584031800600344e58040801b005400182db000a05ec0068031008601860378353000600141b8836506e60914302800b042e29f457a8ab3017a13c437685f88087000c0068031008300140bd809480630584042402f99b206fa006c00d0006001425e826b1e150036001801505b60a5c017865f001900be98b800d1cce10dc00a807902fa025c784853f00fa1824782400d806a09243b387c927223bcc001801505b60a5c00180150ae20b6c733800d002e3c246d2930d0c5607741478f050c063be46ca8eda801b158c00180150092399c772803504921d8485687670e461d7c3e681c11dfe09f47708ef9281a37441e7884507fd000e00280031f1e395c16b800d000a09cc7c78003005e3484133835d0ebe1dac01880b320d6010c2b28f9505ee4aec03090bc8063003400282731f1e000c0178d2105aa099c020835d0ece1cf40218565072e0054018807b1d6240540d88f951f9237a49cb80f50b7101ee03f8ed480c34e5c6b0939e808300341ae87670f924f6c001802f1f1e09cc0028d20801b3e3c017903300070b5c0178f8f000a0034030802d00f62274002802f001a018404c8005005e010471c875f0ece1f240068061000600b41398329064e0c6c16a8e33011601ec1d48427014600546dd90fd2b1a17bc052841f087e36a43b090ad0eca1ebc39e87cd1f1e304472c8e4507b237a467e83c920ea39b41b140a3805e00146fc8df50133334c27e407b86360c9c1948309012a332400080ad044e28641878a5080d302546648001044e006c3dd87bd0e6e039c5278a1914a617cc176869103ad0186001800d000a00bc0208e390ece1f243af87cd064e0ca4184827304ce01a4030802d013201ec69b80a519a60af42418eb31b76107c6d4843f270e410a03dd3db012a00040ae807b21b2294204cc00304e601a4242906700c3000c0348485000a00bc0208e390ece1f24006826701661d84856875f0ed60ca41f8882711560184241802d1b7602640518da91f11028e7be8cd31efd02667c58da91f0501a613980691e15022e3b185590ece1f2421886950bb24f6c04a8a53181a1e446654069800a00bc0208e390ece1f24006800304ce0ca41f8882700fe22ac7668ecf005a36ec6d440618ac6375495d8aa329d24e3c3d280d302ba17d44d94003802a0184034800d000a00bc0208e390ebe42cc7fe8fbb05223e8c9c5882f204640ac6698003205d01a60178ef280c30a5c006c061005e001416a8273001a022c24285631bce10d444783e91d4e394c1678068811700146fb400d80c20b541398005005e010471c87670f921cac133808b013210d44479391202606c4006807b018102661398e390ec242b43b287af0ece1f243af876b0ac600bc1848015000a39ec7578e8f1d0227342bc8dd51e3e4e7c4ac907505da089408d923506c5022e045843527223c2a045ce6900fe397a030c061005e)))) (q (q (ReplayFast.packedGroup 6 0x268450e8025000202cc0738df10e6e21341d24001943a268427c8279006244b451b822b044a1e2c229925b00021fcc0aa4015801e02341348013005e007c0ff80850016005400c8238806326840f68a1c803f000c00783fd04d2004c00282db003e0a444ad9122802b268450e8a6f004a18dc00a401f80060b6c1fe84f9254e43ec8914015a53e0002007c003005a004c13b800b005e00141f4803304f20a4400a801f0062100402d9187077626b400780390ba20a1c0578e77006a42fc05d90c1052a294201ac453017632ba007c00312724634091800e802b000c0098033052200b413b802f000a0fa400a805b006a00e401b825526a239dc19b40378006004c13b840100160b4c1c5806d1cee018a01ac00304ee0054200858d07d2016c148800b05b60144295805726a20a2c73b85e500c500561488277231e000c798860504f2094c005893905b601bc308857101a60a9c3c588250e6e03a425c8019006a4b1c8af8014806b18144d08a6f09021b82019c02d002609dc017800507d213e4019805b006a3a4c06480c700ae0b6a01ac003034202cc009827704a6002c01a9287127100d6302806f01a603a4397911710be1b6435d856f158a2acc1aa91e28067001427c83f5096500c600f918f097100be0018013011e00b41f4802f04ee016c20691870a7603e40028045032600c44ae84b7249224dc4df8635018a3f52018c00301ba00141f484f926a20a2c73b85290c52141419b818d249900be00983a0805b004c042402780063d5a002c2d9004e0a3c14b800503e6004c0168237006200cc13480031e860fe44a8802f037e02a42bf825711fa448a019c3fd000900c6001800500260b440138365051e0a5c0f98373010a0d4c1f480311e8209a400580830602182c1818f551eae3c547398f1b1e7a42ec11e85790b5e0a02018c0850ae209a400586c9010500b6001800500260b44147829703e6009c1b28373010a00b430f8a1f021206ec66c83fd006200cc0004031800600c4019cb2f1b32448a018c003012a47fc06d82bb061605340ea8ebb06722f82016c0050026009c147829703e60dcc1fe800b000602140318e77165e14940839122804f023c002c373000a004c16882d904ee0a5c14780270802014499e895500da167a013c0130c4e002414b837105a20b640018013127209dc026801b8a0a000c327852d1eb63d642ad801a8013228450f863d02d1001600182d9002624e407c82d104ee0a5c0028401071601b40074005852e0dc416c801301f20d4c004800312720014011c0031ce50026005829706e20b641a98003002609dc07c80850c0a24e4037825308a600240138023093a100c24c402380de034c570866d15c900760698036803714140018e0d1cea3d649cc8f46802709c416b8003061200b41b8826706520c6c005803500260a4478a801b08ba02cc00183e91c163b140ac815d00663c6c78a82a31eaa15e47ab94eb0072116421f801d1e8a0fd4222803d1e7a00049f485f70dda063a00ec0230a6a1f541a4878101360ccc807401b80063c6c1518031000600647058ec502ba3d5c1b8801d003500c60018f1b0546000c00c8e0b1d8a05747ab8371093e3d2400d8427262e3cf200dc0011992063c00d8a5116c62862009c329061207cc018800b00261172018c0190061004e0018f57231a13240f9827908b200ec79b8013007900ee0008d0f25420aa201ac003005a456c005832904ce0dc4184806f007602cc04a80411eae117400c803504560912020c003005a456c1848267012a01bc005837103520fa478a8f551eae382c7988ec529d601640198081106e1c842e9825d243900ee8c681f322b6025401d803108ba000c8ad81f304f2463404a803b006208246ec806f00160fa478a8f551eae382ca7580ff106d00ee0018215277639da018c2331b7605da016c02d00160c240188297000600e422e8019001a3d5c00ec01d240a2fa2018c02d00160c2416a800300720a7c22e8019001a3d547ab8e73002a00749949118805b0b540058031007600b4001845900720c247ab800d007a0afc7a4842b0a0a3d4a01ec0030baa4fd201dc0031ce60b5427c8015059a4172018c2d5064e099c0188291000602cc00c83e900160e0418d8329061200e401d8e111c1e37bc6ff8dfd0b5e156c2bc82cd1c0201a419887971c12465c7028e07090a062201dc003007200641948f151eaa3d5c7628f1b0af253ac2d782cd1e420cc43cb8f4f232e3cf404e84851e92334c7a9403980063cc201ac06f012a034c07490910f72006c5648369158900c600184f908a61774739801580063d5c7988ec51e6e06c406d400d80023ce406d825d06b6294a004c06f14fe2bcc57b8ac703d22b8a002c06f012a02f45398a81095a29ea001c00d053600e40188003000a12f401a858d00e2001c00680b30012005414b829104ca002c1c582db1c66068403692e11d6a3a4c017803d00f6011a01ac031000e001401c84008063000c00284bd002a12440018005097a003400a803105b6012c01a8e93227100d60068031052200240028e33000e00e475380351e82092c3af90b3003a022201cd317001900d600280091d4e4d6c71e4031852e0036003800c8023140c00c84fe801b00444578003000a09dc00a8491000a0044175856d00190046001800504ee) (ReplayFast.packedGroup 5 0xe41a895a708fa00da00ec1bb08f200da009c2d9000a0214009800100120a640088019001a005e013804327fd004e1b8836506a60004008801900120284005800d000a084c0dd80850c0a03ec37485e90a22004c01889d914ea007454f40139a92005a007c3511382044a004c0490022002c00680050002002400980191a9209d413480850066019c0118d1f2526007c01c82db0582498481080e28013004400c800b001a00140008353052e0a3c14c836506e2002401d81a3010a003c0419121088a15ac010400f837603dc30f959d0a5e1114055400986a6006413a8269010a00cc011808327be4984004800f0041008e37f91c080430064031401f8042054200dc0012b05005e67c8036802b23c425e4013800e00ea006c00d00020242006c005001a001c00980b50021004e0088005001a00544db801305b6184411a895f03fa0c7487c82871f6200da00ac1730021004e0008571076e454a006c00500020034003817b00521172006c00d0023000422e400d800a08d44af8297051e00040bd89b708c611a40bc831d04ea02c495980b9001335c401940059f1e09cc0094001800e22bc009800100123d0c07b8005002a021c134800d0022049c2e885e3053e0a2c2dd81be80230b4c04694750262529c081834d07fa43ac04680870c4a22bc14f93510b0a15ac19b80110836007a006c009115e004c00080f7000a0b6c00d8269001a005a00dc08d010e4a9c4c3401785b643ec01b400d87fa002600488af002609dc0028001001a049c0978e93053e463c200858d04860a2c0df400d80120004457801305a6002c13b80050c4a00541f49107231e10042c6933d07be11140c0806b0ad6013c0068cec8013000445780050026189c16d8277003600242008473013e4cf2004c01b115e004c00080050c4e00247a190df053e2d6400b867926a2074200bc8af002609dc129800b002a00c403780d3000a0004313801b21be0a7c13c82a70f161fac412918d09922d641d38009146e3d0c16d8625267a043401580a7002e100c09a84390dca147411f401b915e004c00080050c4e002401882770c4a005401c8ab70a424cf4259801a802b000400a88af0026023c03b84bd267a0b4c8c14015915e004c07c400f806a009a000c0150046031c016800b115e004c0178065000a003c03a82691f8e06b40004023915e001414f8015005a002c009802f00ca06a41f4800f00ea0ff413480011e82234c0d693511f8e15ac04980230f960092016c8af0059005645780148007000c463403b80062fa201bc003224500d60018f368067000c5fd4031800624e2012c0031e79007e0018f328003)) (q (ReplayFast.packedGroup 2 0x3db4307958d062231340fb8c4e800f003c00880050dfe084c09a801d000e4b3c11981c90029001e00e800f0022001400384bd0c26212a00ec00f00220034000805e801f0014042800500260b6c1578009002200640068001003a017429582c3003e09a412f800f0bc6134c0af401f8002017416d801927be) (q (ReplayFast.packedGroup 1 0x4400c800d000a000402e800b0466014c01f800321e2005a005c0010012001c02e800f0026002c07d85e900220064050800d000a0b4c86e803906a2) (ReplayFast.packedGroup 0 0x36001404280070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33618 : (runProg 6 (evenMask 217) (s33618,get4 s33618 0) p33618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h102 h104 h106 h108 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,Z7694,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1868 u108 108),(R Z5614 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6751 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z165 u20 20),(R Z3915 u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1045 u22 22),Z4920,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2143 42),(R Z5752 u96 96),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3153 127),(R (R Z6966 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4182,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5093 u87 87) u102 102),Z1389,Z1389⟩,⟨(R Z2397 u106 106),(R (R Z6010 u44 44) u108 108),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7148,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z618,(R Z4540 u96 96),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5441 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6515 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,(R (R Z7365 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,Z7739,(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R (R Z4838 u72 72) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1922 u102 102),(R Z5658 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6808,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4016 u72 72) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R Z4982 u102 102),Z1141,Z1141⟩,⟨(R Z2238 u108 108),Z5785,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3203 u58 58),Z7006,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4354 u87 87),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u84 Z1428 84),(R Z5129 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6127,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3355,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z658 79),(R Z4616 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2688 84),(R (R Z6582 u44 44) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3589,Z7445,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z7783,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4865 u72 72) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),Z5698,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),Z6846,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4078 u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1262 90),(R Z5007 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2343,(R (R Z5811 u102 102) u120 120),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7043 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4448,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,(R Z5154 u120 120),Z1479,Z1479⟩,⟨(R u113 Z2527 113),(R Z6194 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,(R Z7254 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z696,Z4714,Z696,Z696⟩,⟨Z1772,(R Z5486 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2743 113),Z6667,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,(R (R Z7607 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,Z7837,(R u65 Z115 65)⟩,⟨(R u84 Z952 84),(R Z4894 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u42 Z2084 42),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u122 Z3099 122),Z6888,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z354,Z4138,Z354,Z354⟩,⟨Z1344,(R Z5033 u120 120),Z1344,Z1344⟩,⟨(R u42 Z2360 42),(R (R Z5935 u44 44) u108 108),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3261 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z579,(R Z4504 u120 120),Z579,Z579⟩,⟨(R (R Z1525 u22 22) u26 26),Z5183,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2547 49),Z6414,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,Z7299,Z3489,Z3489⟩⟩,⟨⟨Z719,(R Z4746 u72 72),Z719,Z719⟩,⟨Z1813,(R Z5589 u102 102),Z1813,Z1813⟩,⟨(R u86 Z2797 86),Z6722,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3666,Z7649,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R (R Z7707 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R (R Z4808 u72 72) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1875,(R Z5621 u102 102),Z1875,Z1875⟩,⟨(R u49 Z2932 49),(R Z6758 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z181 84),(R Z3963 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u86 Z1058 86),(R Z4956 u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u42 Z2158 42) u44 44),(R (R Z5758 u102 102) u120 120),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u127 Z3164 127),Z6978,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4322 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5100 u87 87),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6019,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R (R Z7163 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),(R Z4548 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1619,(R (R Z5445 u87 87) u102 102),Z1619,Z1619⟩,⟨(R u113 Z2634 113),Z6538,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,(R (R Z7372 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z7746,(R u65 Z31 65)⟩,⟨(R u15 Z765 15),(R (R Z4846 u72 72) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1931,(R Z5662 u96 96),Z1931,Z1931⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6816,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4034 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),Z4990,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2318,(R Z5790 u102 102),Z2318,Z2318⟩,⟨(R u122 Z3214 122),Z7014,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z496,(R Z4361 u87 87),Z496,Z496⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5138 u96 96),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2509 49),Z6138,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z671,Z4646,Z671,Z671⟩,⟨(R u42 Z1723 42),(R Z5467 u87 87),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2700,Z6590,Z2700,Z2700⟩,⟨Z3596,(R (R Z7480 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R (R Z7788 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4870 u72 72) u102 102),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2007 104),Z5707,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3062 127),(R (R Z6858 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4085 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1268 90),(R Z5011 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2348,(R (R Z5815 u102 102) u120 120),Z2348,Z2348⟩,⟨(R u63 Z3244 63),Z7057,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4460 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1494,(R Z5159 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R Z6222 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3446,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z704,(R Z4724 u120 120),Z704,Z704⟩,⟨Z1786,(R Z5499 u87 87),Z1786,Z1786⟩,⟨Z2753,(R (R Z6679 u44 44) u108 108),Z2753,Z2753⟩,⟨Z3639,(R (R Z7625 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R (R Z7844 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4902 u72 72) u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u42 Z2090 42),(R (R Z5729 u96 96) u120 120),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R Z3122 u108 108),Z6898,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4150,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1351,(R Z5048 u120 120),Z1351,Z1351⟩,⟨Z2364,Z5954,Z2364,Z2364⟩,⟨(R u63 Z3266 63),Z7120,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4516 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u90 Z1533 90),Z5189,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6438,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3496,Z7332,Z3496,Z3496⟩⟩,⟨⟨Z723,(R Z4750 u72 72),Z723,Z723⟩,⟨Z1818,Z5597,Z1818,Z1818⟩,⟨(R u63 Z2815 63),Z6727,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3674,Z7665,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R (R Z7723 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z4812 u72 72) u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,(R Z5640 u120 120),Z1896,Z1896⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6762 u82 82),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3990 u72 72) u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4961 u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2212 u44 44),Z5775,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3186,Z6989,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4328 u87 87) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,Z5117,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6066,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,Z7170,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z634 15),(R Z4556 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),(R Z5452 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,Z6554,Z2647,Z2647⟩,⟨Z3555,(R (R Z7388 u44 44) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R (R Z7760 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1941,Z5671,Z1941,Z1941⟩,⟨(R u63 Z3024 63),Z6833,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,(R Z4042 u72 72),Z244,Z244⟩,⟨Z1247,Z4998,Z1247,Z1247⟩,⟨Z2327,(R Z5795 u102 102),Z2327,Z2327⟩,⟨(R u122 Z3221 122),(R (R Z7029 u44 44) u108 108),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4366 u87 87),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1452,(R Z5143 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z688,(R Z4684 u120 120),Z688,Z688⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5472 u87 87),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2718 49),Z6618,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3613,(R (R Z7573 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3854,(R (R Z7803 u44 44) u108 108),(R Z87 u82 82)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4874 u72 72) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2029,(R Z5713 u96 96),Z2029,Z2029⟩,⟨Z3080,Z6870,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z305 15),Z4106,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5020,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2352,Z5827,Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4472 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z5163 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6310,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,(R Z7279 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z709,(R (R Z4736 u72 72) u87 87),Z709,Z709⟩,⟨Z1791,(R (R Z5503 u87 87) u120 120),Z1791,Z1791⟩,⟨Z2765,Z6694,Z2765,Z2765⟩,⟨Z3645,(R (R Z7638 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4909,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2121,(R Z5742 u96 96),Z2121,Z2121⟩,⟨(R u63 Z3127 63),(R Z6909 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4158,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1361,Z5053,Z1361,Z1361⟩,⟨Z2368,Z5970,Z2368,Z2368⟩,⟨(R u63 Z3270 63),Z7129,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z602,(R (R Z4520 u96 96) u102 102),Z602,Z602⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5431 u87 87),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z6474 u44 44) u108 108),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3503,Z7349,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4757 u72 72) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1834,(R Z5602 u96 96),Z1834,Z1834⟩,⟨(R (R Z2855 u87 87) u120 120),Z6737,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3684,(R (R Z7680 u44 44) u108 108),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,Z7728,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R (R Z4829 u72 72) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1913,(R Z5653 u96 96),Z1913,Z1913⟩,⟨(R u113 Z2956 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4006 u72 72) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4965 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2231,(R Z5780 u120 120),Z2231,Z2231⟩,⟨(R Z3199 u58 58),Z6997,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4335 u87 87) u102 102),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5125,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6090,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3341,(R Z7194 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z647 79),(R Z4600 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5456 u87 87) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),Z6570,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3575,Z7412,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z7766,(R u1 Z40 1)⟩,⟨Z811,(R (R (R Z4856 u72 72) u96 96) u120 120),Z811,Z811⟩,⟨(R Z1945 u40 40),(R (R Z5677 u102 102) u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z3037 63),Z6837,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z258,Z4070,Z258,Z258⟩,⟨(R Z1257 u26 26),(R Z5002 u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2338,(R Z5805 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z7038 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4432,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,(R Z5147 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2522 49),Z6162,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3399,(R Z7249 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z692,(R Z4700 u120 120),Z692,Z692⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5477 u87 87) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2732 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,Z7586,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,Z7813,(R u1 Z91 1)⟩,⟨(R Z938 u20 20),(R Z4882 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R Z5717 u96 96) u102 102),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R (R Z3094 u44 44) u58 58),Z6878,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z320 15),Z4114,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5025 u102 102),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2356,(R Z5869 u120 120),Z2356,Z2356⟩,⟨(R u127 Z3256 127),Z7072,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z567,Z4492,Z567,Z567⟩,⟨Z1510,Z5170,Z1510,Z1510⟩,⟨Z2541,Z6338,Z2541,Z2541⟩,⟨Z3464,(R Z7287 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z715,(R Z4741 u72 72),Z715,Z715⟩,⟨Z1799,(R (R Z5507 u87 87) u120 120),Z1799,Z1799⟩,⟨(R Z2777 u22 22),(R Z6714 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3654,Z7644,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,⟨Z1023,Z4913,Z1023,Z1023⟩,⟨(R Z2133 u106 106),(R Z5748 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3139 63),Z6921,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4176,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1377,(R Z5089 u87 87),Z1377,Z1377⟩,⟨Z2384,Z5994,Z2384,Z2384⟩,⟨(R u63 Z3274 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4532 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1553,(R Z5437 u87 87),Z1553,Z1553⟩,⟨(R u49 Z2598 49),Z6498,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3519,Z7358,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z734 15),(R Z4766 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z1851 104),(R Z5606 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2881 u24 24),Z6744,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3701,Z7689,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7695,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z4803 u72 72) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨Z2912,(R Z6753 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u84 Z175 84),(R Z3931 u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1046 u22 22),(R Z4953 u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2145 42),(R Z5755 u102 102),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3154 127),Z6972,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4186,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R Z5094 u87 87),Z1390,Z1390⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6011 u44 44) u108 108),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3317,Z7150,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4542 u96 96) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5442 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z6522,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,Z7366,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R (R Z7743 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R Z4839 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z5659 u96 96),Z1923,Z1923⟩,⟨(R u122 Z3002 122),(R (R Z6813 u44 44) u108 108),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4018 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,Z4983,Z1142,Z1142⟩,⟨(R Z2240 u108 108),(R Z5786 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3208 122),Z7007,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z486,(R Z4355 u87 87),Z486,Z486⟩,⟨(R u84 Z1429 84),Z5134,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2494 104),Z6130,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3357,(R Z7227 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),(R Z4618 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5462 u87 87) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2689 84),(R (R Z6583 u44 44) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3591,(R (R Z7448 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,Z7784,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4866 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),Z5700,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),(R (R Z6851 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4079 u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1264 90),(R Z5008 u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2344,(R Z5812 u102 102),Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z7047 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4454,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1490,Z5155,Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z6210 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R Z7255 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z697,Z4716,Z697,Z697⟩,⟨Z1773,(R Z5487 u87 87),Z1773,Z1773⟩,⟨(R u113 Z2744 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R (R Z7618 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,Z7838,(R u65 Z116 65)⟩,⟨(R u84 Z953 84),(R Z4897 u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u42 Z2086 42),(R (R Z5723 u96 96) u102 102),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u122 Z3101 122),Z6891,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z364,Z4142,Z364,Z364⟩,⟨Z1345,Z5034,Z1345,Z1345⟩,⟨(R u42 Z2361 42),Z5939,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3263 127),Z7105,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z586,Z4506,Z586,Z586⟩,⟨(R (R Z1526 u22 22) u26 26),Z5185,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2548 49),Z6426,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,Z7321,Z3491,Z3491⟩⟩,⟨⟨Z720,(R Z4747 u72 72),Z720,Z720⟩,⟨Z1814,Z5590,Z1814,Z1814⟩,⟨(R (R Z2800 u102 102) u120 120),Z6723,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3668,Z7650,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,Z7708,(R u1 Z11 1)⟩,⟨(R u79 Z747 79),(R (R Z4809 u72 72) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,(R Z5623 u102 102),Z1892,Z1892⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z182,Z3971,Z182,Z182⟩,⟨(R u86 Z1059 86),(R (R Z4957 u87 87) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R Z5759 u102 102),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R u127 Z3165 127),Z6979,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4325 u87 87) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R Z5101 u87 87),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6022,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R (R Z7164 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z630 15),(R Z4550 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1627 u24 24),(R Z5446 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),Z6546,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z7373,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R (R Z7754 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),(R Z4847 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1932,(R Z5663 u102 102),Z1932,Z1932⟩,⟨(R u122 (R Z3012 u106 106) 122),(R (R Z6824 u44 44) u108 108),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4036 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R Z4991 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,(R Z5791 u102 102),Z2319,Z2319⟩,⟨(R u122 Z3215 122),(R (R Z7022 u44 44) u108 108),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4362 u87 87),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1436 90),(R (R Z5139 u96 96) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2510 49),Z6139,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z7234 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z679,Z4674,Z679,Z679⟩,⟨(R u42 Z1726 42),(R Z5468 u87 87),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u49 Z2705 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3598,(R (R Z7481 u44 44) u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R (R Z7789 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4871 u72 72) u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2009 104),(R (R Z5708 u96 96) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3063 127),Z6860,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4086 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1287,(R Z5012 u102 102),Z1287,Z1287⟩,⟨(R u42 Z2349 42),(R Z5816 u102 102),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3247 63),Z7058,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4464,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R Z5160 u102 102),Z1495,Z1495⟩,⟨(R u113 Z2532 113),(R Z6227 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,(R Z7268 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z706,(R Z4726 u120 120),Z706,Z706⟩,⟨Z1787,(R (R Z5500 u87 87) u120 120),Z1787,Z1787⟩,⟨Z2755,(R (R Z6682 u44 44) u108 108),Z2755,Z2755⟩,⟨Z3641,Z7633,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R (R Z7846 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4903 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2093 42),(R Z5730 u96 96),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨Z3124,Z6899,Z3124,Z3124⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4153 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1355,Z5049,Z1355,Z1355⟩,⟨(R u42 Z2365 42),Z5958,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3267 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4517 u96 96) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u86 Z1534 86),(R Z5190 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2570 113),Z6442,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3498,(R (R Z7338 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4753 u72 72) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,(R Z5598 u96 96),Z1821,Z1821⟩,⟨(R u63 Z2826 63),Z6728,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3677,(R (R Z7673 u44 44) u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R (R Z7724 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4826 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z5648,Z1897,Z1897⟩,⟨(R u113 Z2952 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,(R (R Z3992 u72 72) u87 87),Z194,Z194⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4962 u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2214 u44 44),(R Z5776 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3192,Z6992,Z3192,Z3192⟩⟩,⟨⟨Z455,(R Z4332 u87 87),Z455,Z455⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5118 u102 102),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6069,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R Z7177 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z643,(R Z4578 u120 120),Z643,Z643⟩,⟨(R Z1631 u24 24),(R Z5453 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2652,Z6558,Z2652,Z2652⟩,⟨Z3557,(R (R Z7389 u44 44) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R (R Z7761 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R (R Z4853 u72 72) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1942,(R Z5672 u102 102),Z1942,Z1942⟩,⟨(R u63 Z3025 63),(R (R Z6834 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,(R Z4046 u72 72),Z247,Z247⟩,⟨Z1248,(R Z4999 u120 120),Z1248,Z1248⟩,⟨Z2328,(R Z5802 u102 102),Z2328,Z2328⟩,⟨(R u122 Z3222 122),Z7031,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z512,Z4422,Z512,Z512⟩,⟨Z1455,(R Z5144 u96 96),Z1455,Z1455⟩,⟨(R u49 Z2516 49),Z6154,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3394,(R Z7244 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z689,Z4690,Z689,Z689⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5473 u87 87) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2719 49),Z6622,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,Z7578,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R (R Z7808 u44 44) u108 108),Z88⟩,⟨Z917,(R (R Z4875 u72 72) u102 102),Z917,Z917⟩,⟨(R u104 Z2061 104),(R (R Z5714 u96 96) u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3089,(R (R Z6874 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z308 15),Z4108,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5021 u102 102),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u42 Z2353 42),(R Z5860 u120 120),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3252 127),Z7065,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4474,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5164 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6314,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z710,(R Z4738 u72 72),Z710,Z710⟩,⟨Z1796,(R Z5504 u87 87),Z1796,Z1796⟩,⟨Z2767,Z6695,Z2767,Z2767⟩,⟨Z3649,Z7639,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4910 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2122,(R Z5743 u96 96),Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4166,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1364,(R Z5054 u120 120),Z1364,Z1364⟩,⟨Z2372,Z5978,Z2372,Z2372⟩,⟨(R u63 Z3271 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z605,(R Z4522 u96 96),Z605,Z605⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5432 u87 87) u96 96),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2594,(R (R Z6476 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3505,Z7351,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4759 u72 72) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5603 u96 96),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2860,Z6738,Z2860,Z2860⟩,⟨Z3686,Z7682,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7730,(R u65 Z24 65)⟩,⟨Z758,(R (R Z4835 u72 72) u120 120),Z758,Z758⟩,⟨(R Z1918 u102 102),(R (R Z5654 u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2958 113),Z6790,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4007 u72 72) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4979,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2235,Z5782,Z2235,Z2235⟩,⟨(R Z3200 u58 58),Z6998,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4336 u87 87) u102 102),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5126,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6102 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3351,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z648 79),(R Z4606 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5458 u87 87) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),Z6571,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3581,Z7423,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,Z7770,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4857 u72 72) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1948 u40 40),(R Z5678 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3045 127),Z6840,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z260,Z4072,Z260,Z260⟩,⟨(R Z1259 u26 26),(R (R Z5003 u96 96) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2339,(R Z5806 u102 102),Z2339,Z2339⟩,⟨(R u63 Z3234 63),(R Z7040 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4434 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,(R Z5148 u102 102),Z1465,Z1465⟩,⟨(R u49 Z2524 49),Z6163,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R Z7251 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z693,Z4706,Z693,Z693⟩,⟨Z1765,(R (R (R Z5478 u87 87) u102 102) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6658,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R (R Z7592 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R (R Z7833 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),(R Z4889 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5719 u96 96) u102 102),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6881,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z341 79),Z4116,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5026 u102 102) u120 120),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2357,(R Z5872 u120 120),Z2357,Z2357⟩,⟨(R u127 Z3257 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z573,Z4498,Z573,Z573⟩,⟨Z1516,Z5178,Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6343,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,(R Z7288 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z716,(R (R Z4742 u72 72) u102 102),Z716,Z716⟩,⟨Z1808,(R Z5508 u87 87),Z1808,Z1808⟩,⟨(R Z2778 u22 22),Z6718,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3656,Z7646,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨Z1037,Z4917,Z1037,Z1037⟩,⟨(R Z2134 u106 106),(R Z5749 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4178 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1381,(R Z5090 u87 87),Z1381,Z1381⟩,⟨Z2390,Z5995,Z2390,Z2390⟩,⟨(R u127 Z3291 127),Z7141,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4534 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5438 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),Z6499,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,Z7359,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z735 15),(R Z4767 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1856 104),(R Z5607 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6745,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3703,Z7691,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R (R Z7700 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4804 u72 72) u87 87) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,Z5616,Z1873,Z1873⟩,⟨(R u49 Z2927 49),(R Z6754 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z176,(R Z3939 u102 102),Z176,Z176⟩,⟨(R Z1048 u22 22),(R Z4954 u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2154 42),(R Z5756 u102 102),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3162 127),Z6974,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4187,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R Z5098 u87 87),Z1392,Z1392⟩,⟨(R (R Z2400 u102 102) u106 106),Z6014,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3318,(R (R Z7158 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4544 u96 96) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5443 u87 87) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6527,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3538,Z7368,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7744,(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R (R Z4840 u72 72) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1929,(R (R Z5660 u96 96) u120 120),Z1929,Z1929⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6814,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4026 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,Z4987,Z1145,Z1145⟩,⟨Z2241,(R Z5787 u120 120),Z2241,Z2241⟩,⟨(R u122 Z3209 122),(R (R Z7011 u44 44) u108 108),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4356 u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1430,(R Z5135 u120 120),Z1430,Z1430⟩,⟨(R u104 Z2495 104),Z6134,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3359,(R Z7228 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),(R Z4638 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5463 u87 87) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2693 84),Z6586,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3594,(R (R Z7463 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,Z7785,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4867 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2004 104),Z5704,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3057 127),Z6852,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4080 u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1265 90),(R (R Z5009 u96 96) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2345,(R Z5813 u102 102),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4456,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1491,Z5156,Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3436,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3436,Z3436⟩⟩,⟨⟨Z702,Z4718,Z702,Z702⟩,⟨Z1774,(R Z5497 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2745 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R (R Z7623 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,Z7840,(R u65 Z117 65)⟩,⟨(R Z969 u87 87),(R Z4899 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u42 Z2087 42),(R (R Z5724 u96 96) u102 102),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u122 Z3108 122),Z6893,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4146 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1349,Z5035,Z1349,Z1349⟩,⟨Z2362,Z5943,Z2362,Z2362⟩,⟨Z3264,(R (R Z7113 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R Z587 u44 44),Z4510,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5186,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2551 49),(R (R Z6430 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,Z7324,Z3493,Z3493⟩⟩,⟨⟨Z721,(R (R Z4748 u72 72) u120 120),Z721,Z721⟩,⟨Z1815,Z5593,Z1815,Z1815⟩,⟨Z2806,Z6725,Z2806,Z2806⟩,⟨Z3670,(R (R Z7655 u44 44) u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3721,Z7710,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,(R Z5624 u102 102),Z1893,Z1893⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6760 u82 82),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u84 Z183 84),(R Z3974 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1075 u87 87),(R Z4958 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R Z5760 u102 102),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R u127 Z3166 127),Z6980,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4326 u87 87) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6023,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R (R Z7165 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z631 15),(R Z4552 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1628 u24 24),(R Z5450 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R (R Z7383 u44 44) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,Z7756,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),(R Z4848 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1933,(R Z5669 u120 120),Z1933,Z1933⟩,⟨Z3018,Z6825,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4038 u72 72) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z4992,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2321,(R Z5792 u102 102),Z2321,Z2321⟩,⟨(R u122 Z3216 122),(R (R Z7027 u44 44) u108 108),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4363 u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u84 Z1440 84),(R Z5140 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2511 49),Z6146,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R Z7235 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z682,Z4676,Z682,Z682⟩,⟨(R u42 Z1727 42),(R (R Z5470 u87 87) u120 120),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u49 Z2706 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3601,Z7567,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,Z7792,(R u65 Z68 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4872 u72 72) u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2010 104),(R Z5711 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3068,Z6861,Z3068,Z3068⟩⟩,⟨⟨Z300,(R Z4087 u102 102),Z300,Z300⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5018 u120 120),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2350,Z5823,Z2350,Z2350⟩,⟨(R u127 Z3248 127),Z7059,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4466,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R Z5161 u102 102),Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7270 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z707,Z4730,Z707,Z707⟩,⟨Z1788,(R Z5501 u87 87),Z1788,Z1788⟩,⟨Z2756,(R (R Z6683 u44 44) u108 108),Z2756,Z2756⟩,⟨Z3642,Z7634,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,Z7849,(R u65 Z128 65)⟩,⟨(R u84 Z1004 84),(R Z4906 u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2099,(R Z5731 u96 96),Z2099,Z2099⟩,⟨(R u63 Z3125 63),(R Z6905 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4154 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1356,(R Z5051 u120 120),Z1356,Z1356⟩,⟨(R u42 Z2366 42),(R Z5962 u82 82),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3268 63),Z7125,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4518 u96 96) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u86 Z1535 86),(R Z5191 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6454,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3500,Z7344,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z727 15),(R Z4755 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,(R (R Z5599 u96 96) u102 102),Z1822,Z1822⟩,⟨(R u127 Z2846 127),Z6729,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3680,(R (R Z7678 u44 44) u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R (R Z7725 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R (R Z4827 u72 72) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,(R Z5650 u120 120),Z1911,Z1911⟩,⟨(R u113 Z2953 113),Z6782,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z3998 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1112 86),(R (R Z4963 u87 87) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2229,Z5778,Z2229,Z2229⟩,⟨Z3197,Z6993,Z3197,Z3197⟩⟩,⟨⟨Z459,(R (R Z4333 u87 87) u102 102),Z459,Z459⟩,⟨(R (R Z1416 u20 20) u26 26),Z5119,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6082 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z645 79),(R Z4580 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R (R Z5454 u87 87) u96 96),Z1659,Z1659⟩,⟨Z2658,Z6562,Z2658,Z2658⟩,⟨Z3559,(R (R Z7390 u44 44) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,Z7763,(R u1 Z38 1)⟩,⟨(R u79 Z791 79),(R (R Z4854 u72 72) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1943,(R Z5674 u102 102),Z1943,Z1943⟩,⟨(R u63 Z3030 63),Z6835,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z249,(R Z4047 u72 72),Z249,Z249⟩,⟨Z1254,Z5000,Z1254,Z1254⟩,⟨Z2329,(R Z5803 u102 102),Z2329,Z2329⟩,⟨Z3227,Z7032,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z513 15),(R Z4426 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1456,(R (R Z5145 u96 96) u120 120),Z1456,Z1456⟩,⟨(R u49 Z2518 49),Z6155,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z7245 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z690,Z4692,Z690,Z690⟩,⟨(R Z1761 u102 102),(R (R Z5475 u87 87) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2727 113),Z6623,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,Z7584,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R (R Z7809 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z934,(R Z4877 u72 72),Z934,Z934⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5715 u96 96),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R (R Z3092 u44 44) u58 58),(R (R Z6875 u44 44) u108 108),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4110 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5023 u102 102),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨(R u42 Z2354 42),Z5864,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3253 127),Z7066,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z562,(R Z4478 u102 102),Z562,Z562⟩,⟨Z1503,Z5166,Z1503,Z1503⟩,⟨(R u113 Z2538 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z712,(R Z4739 u72 72),Z712,Z712⟩,⟨Z1797,(R Z5505 u87 87),Z1797,Z1797⟩,⟨(R Z2775 u22 22),Z6702,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3651,Z7640,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4911,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5746 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3136 63),(R Z6913 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4170,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5055 u120 120),Z1366,Z1366⟩,⟨Z2377,Z5987,Z2377,Z2377⟩,⟨(R u63 Z3272 63),Z7134,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z612,(R Z4524 u96 96),Z612,Z612⟩,⟨(R u90 Z1545 90),(R Z5433 u87 87),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2596 49),Z6482,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3506,Z7353,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z732 15),(R Z4764 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1845 104),(R Z5604 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2870,Z6740,Z2870,Z2870⟩,⟨Z3688,Z7683,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R (R Z7736 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4836 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),(R Z5655 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u122 Z2992 122),Z6791,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4008 u72 72) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1122 86),(R Z4980 u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2236 u108 108),(R Z5783 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3201,Z6999,Z3201,Z3201⟩⟩,⟨⟨(R u42 Z474 42),(R Z4350 u87 87),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u90 Z1423 90),(R Z5127 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2477 u44 44),Z6110,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3352,(R Z7215 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4610 u102 102) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5459 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2682 84),Z6578,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3585,(R (R Z7429 u44 44) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R (R Z7771 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4858 u72 72) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1950 u40 40),(R Z5679 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3049 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z262,Z4074,Z262,Z262⟩,⟨(R Z1260 u26 26),(R Z5004 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2340,(R Z5807 u102 102),Z2340,Z2340⟩,⟨(R u63 Z3235 63),(R Z7041 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4436 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,Z5152,Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R Z6182 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3418,Z3418⟩⟩,⟨⟨Z694,(R Z4710 u120 120),Z694,Z694⟩,⟨Z1770,(R (R Z5479 u87 87) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2738 113),Z6662,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,(R (R Z7600 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R (R Z7834 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R Z941 u20 20),(R (R Z4891 u72 72) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R Z5720 u96 96) u102 102),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z3096 u44 44),(R Z6884 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4118,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R Z5027 u102 102),Z1341,Z1341⟩,⟨Z2358,Z5883,Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z7096,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z576,Z4500,Z576,Z576⟩,⟨(R (R Z1521 u22 22) u26 26),Z5179,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6403,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R Z7290 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z717,(R Z4743 u72 72),Z717,Z717⟩,⟨Z1809,(R Z5587 u96 96),Z1809,Z1809⟩,⟨(R Z2779 u22 22),Z6720,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3661,(R (R Z7647 u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,(R Z4918 u120 120),Z1038,Z1038⟩,⟨Z2135,(R (R Z5750 u96 96) u120 120),Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4179 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1382,(R (R Z5091 u87 87) u96 96),Z1382,Z1382⟩,⟨(R (R Z2395 u102 102) u106 106),Z5998,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3293 127),Z7143,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4536 u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5439 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6503,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3522,Z7362,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4800 u72 72) u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1857 104),(R Z5608 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6748 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3704,(R (R Z7692 u44 44) u108 108),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z7706,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R (R Z4807 u72 72) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1874,(R Z5619 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2930 49),(R Z6756 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3943,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u86 Z1057 86),(R (R Z4955 u87 87) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),(R Z5757 u102 102),(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨(R u127 Z3163 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4318 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R (R Z5099 u87 87) u120 120),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6018,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,Z7160,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z621 15),(R Z4546 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1618,(R Z5444 u87 87),Z1618,Z1618⟩,⟨(R u113 Z2633 113),Z6534,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3539,Z7371,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7745,(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R Z4844 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1930,(R Z5661 u96 96),Z1930,Z1930⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6815,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4030 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),(R Z4988 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2295,Z5788,Z2295,Z2295⟩,⟨(R u122 Z3210 122),Z7012,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4358 u87 87) u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5136,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R Z2503 u108 108),Z6135,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3372,(R Z7232 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨Z1712,(R (R Z5464 u87 87) u102 102),Z1712,Z1712⟩,⟨(R Z2694 u120 120),Z6587,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3595,(R (R Z7479 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R (R Z7787 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4868 u72 72) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2006 104),(R Z5706 u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3061 127),Z6854,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4084,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1267 90),(R Z5010 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2347,(R (R Z5814 u102 102) u120 120),Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z7049 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4458 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1493,(R Z5157 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2530 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,(R Z7261 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z703,(R Z4722 u120 120),Z703,Z703⟩,⟨Z1782,(R Z5498 u87 87),Z1782,Z1782⟩,⟨Z2750,(R (R Z6678 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3637,(R (R Z7624 u44 44) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R (R Z7843 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4901 u72 72) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u42 Z2089 42),(R Z5726 u96 96),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u122 Z3110 122),(R (R Z6896 u44 44) u108 108),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4148 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1350,Z5047,Z1350,Z1350⟩,⟨Z2363,Z5947,Z2363,Z2363⟩,⟨(R u63 Z3265 63),Z7115,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4514 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1532 90),Z5188,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2568 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3495,Z7330,Z3495,Z3495⟩⟩,⟨⟨Z722,(R Z4749 u72 72),Z722,Z722⟩,⟨Z1817,Z5596,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R (R Z6726 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3672,(R (R Z7662 u44 44) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R (R Z7718 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R Z4811 u72 72) u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,Z5630,Z1894,Z1894⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6761 u82 82),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u84 Z187 84),(R Z3978 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4960 u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2189,Z5762,Z2189,Z2189⟩,⟨Z3177,(R (R Z6987 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4327 u87 87) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R Z5116 u96 96),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6062,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,Z7167,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z632 15),(R Z4554 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1629,(R (R Z5451 u87 87) u120 120),Z1629,Z1629⟩,⟨Z2645,(R (R Z6551 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3553,Z7385,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3769,(R (R Z7759 u44 44) u108 108),Z35⟩,⟨(R u15 Z768 15),(R (R Z4849 u72 72) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1934,Z5670,Z1934,Z1934⟩,⟨(R u63 Z3019 63),Z6830,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4040 u72 72) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R Z4993 u102 102),Z1235,Z1235⟩,⟨Z2326,(R Z5794 u102 102),Z2326,Z2326⟩,⟨(R u122 Z3220 122),(R (R Z7028 u44 44) u108 108),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4364 u87 87),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1447,(R Z5142 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R (R Z6150 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z7238 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z683,(R Z4682 u120 120),Z683,Z683⟩,⟨Z1735,(R Z5471 u87 87),Z1735,Z1735⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,Z7568,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,Z7794,(R u65 Z70 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z4873 u72 72) u102 102) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2015,(R Z5712 u96 96),Z2015,Z2015⟩,⟨Z3071,(R (R Z6869 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z302 15),(R Z4088 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1320 90),Z5019,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2351,Z5824,Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z7060,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4470 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R (R Z5162 u102 102) u120 120),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6287,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3455,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z708,(R Z4733 u72 72),Z708,Z708⟩,⟨Z1789,(R Z5502 u87 87),Z1789,Z1789⟩,⟨Z2764,Z6690,Z2764,Z2764⟩,⟨Z3644,Z7637,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1006 84),Z4908,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2109,(R Z5738 u96 96),Z2109,Z2109⟩,⟨(R u63 Z3126 63),(R Z6907 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z406,(R Z4155 u102 102),Z406,Z406⟩,⟨Z1357,Z5052,Z1357,Z1357⟩,⟨(R u42 Z2367 42),(R Z5963 u82 82),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3269 63),Z7128,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z593,(R (R Z4519 u96 96) u102 102),Z593,Z593⟩,⟨Z1536,Z5192,Z1536,Z1536⟩,⟨(R u113 Z2573 113),(R (R Z6473 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3501,(R (R Z7348 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z728 15),(R Z4756 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,(R Z5600 u96 96),Z1828,Z1828⟩,⟨(R u127 Z2849 127),(R Z6731 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3682,(R (R Z7679 u44 44) u108 108),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7727,(R u65 Z22 65)⟩,⟨(R u79 Z754 79),(R Z4828 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,Z5652,Z1912,Z1912⟩,⟨(R u113 Z2955 113),Z6783,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4002 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4964 u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2230,Z5779,Z2230,Z2230⟩,⟨(R Z3198 u58 58),(R (R Z6996 u44 44) u108 108),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4334 u87 87) u102 102),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5124 u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2454,(R (R Z6083 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3335,(R Z7191 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z646 79),Z4584,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5455 u87 87) u96 96) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,Z6563,Z2664,Z2664⟩,⟨Z3561,Z7395,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,Z7764,(R u1 Z39 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4855 u72 72) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1944,(R Z5676 u102 102),Z1944,Z1944⟩,⟨(R u63 Z3031 63),Z6836,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z251,(R Z4062 u87 87),Z251,Z251⟩,⟨(R Z1256 u26 26),Z5001,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2330,(R (R Z5804 u102 102) u120 120),Z2330,Z2330⟩,⟨(R u63 Z3232 63),Z7034,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4428 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1457,(R Z5146 u96 96),Z1457,Z1457⟩,⟨(R u49 Z2521 49),Z6158,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3397,(R Z7246 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z691,(R Z4698 u120 120),Z691,Z691⟩,⟨(R Z1762 u106 106),(R (R Z5476 u87 87) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2731 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,Z7585,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R (R Z7810 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z935,(R Z4878 u72 72),Z935,Z935⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5716 u96 96),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z3093 u58 58),(R (R Z6876 u44 44) u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4112 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5024 u102 102),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u42 Z2355 42),Z5865,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3254 127),Z7071,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z565,Z4482,Z565,Z565⟩,⟨Z1504,Z5167,Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z714,(R (R Z4740 u72 72) u96 96),Z714,Z714⟩,⟨Z1798,(R (R Z5506 u87 87) u120 120),Z1798,Z1798⟩,⟨(R Z2776 u22 22),Z6713,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3653,Z7643,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4912 u102 102),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2131 u106 106),(R (R Z5747 u96 96) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3137 63),(R Z6915 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4174,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,Z5056,Z1376,Z1376⟩,⟨Z2378,Z5990,Z2378,Z2378⟩,⟨(R u63 Z3273 63),Z7135,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4530 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u86 Z1546 86),(R (R Z5434 u87 87) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2597 49),Z6494,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R (R Z7357 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4765 u72 72) u120 120),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u104 Z1850 104),(R (R Z5605 u96 96) u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2880 u40 40),(R (R Z6743 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3697,Z7685,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7737,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R Z4837 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),(R Z5657 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6807,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4014 u72 72) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4981,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2237 u108 108),Z5784,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3202 u58 58),(R (R Z7004 u44 44) u108 108),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u42 Z477 42),(R Z4353 u87 87),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u90 Z1424 90),Z5128,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2478 u40 40),Z6118,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3353,(R Z7216 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z657 79),(R Z4614 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5460 u87 87) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2683 84),Z6579,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3587,Z7442,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R (R Z7782 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4859 u72 72) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5681,Z1977,Z1977⟩,⟨(R u127 Z3050 127),Z6844,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4077 u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1261,(R Z5006 u96 96),Z1261,Z1261⟩,⟨Z2342,(R Z5810 u102 102),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z7042 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4438,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,Z5153,Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z6191 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,(R Z7253 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z695,(R Z4712 u120 120),Z695,Z695⟩,⟨Z1771,(R (R Z5480 u87 87) u102 102),Z1771,Z1771⟩,⟨(R u113 Z2739 113),Z6666,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,Z7603,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R (R Z7835 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z951 84),(R Z4893 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2083,(R (R Z5721 u96 96) u102 102),Z2083,Z2083⟩,⟨(R (R Z3097 u44 44) u58 58),Z6885,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4130 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1343,(R Z5028 u102 102),Z1343,Z1343⟩,⟨(R u42 Z2359 42),Z5915,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3260 127),Z7097,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z577,(R Z4502 u120 120),Z577,Z577⟩,⟨(R (R Z1522 u22 22) u26 26),Z5182,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),Z6410,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z7296,Z3488,Z3488⟩⟩,⟨⟨Z718,(R Z4745 u72 72),Z718,Z718⟩,⟨Z1812,Z5588,Z1812,Z1812⟩,⟨(R u86 Z2788 86),Z6721,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3665,Z7648,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3895 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1044 u22 22),Z4919,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2141 42),(R (R Z5751 u96 96) u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3152 127),Z6960,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4180 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,(R Z5092 u87 87),Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u106 106),Z6006,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3296 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4538 u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5440 u87 87) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,Z7364,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4801 u72 72) u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1863 104),Z5613,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6749 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3706,Z7693,Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33618 ok33618)
