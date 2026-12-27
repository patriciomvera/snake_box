import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s18842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298059812248247402512) (lf 57349) (lf 57349)) (node (lf 131954281660560) (lf 119860189937736) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398212635) (lf 3758407688) (lf 51133398212635) (lf 51133398212635)) (lf 974943)) (node (node (lf 702640716170477700) (lf 113259898847256) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33539064438813) (lf 107758515421192) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 882786897804951572) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 48929945329673) (lf 113254932578348) (lf 48929945329673) (lf 48929945329673)) (node (lf 7896134315035445444742) (lf 12818251814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 107759119564868) (lf 7449731119) (lf 7449731119)) (lf 3195229)) (node (node (lf 1564823) (lf 16107044916) (lf 1564823) (lf 1564823)) (node (lf 7584096273) (lf 909834889686761540) (lf 7584096273) (lf 7584096273)) (lf 66528440295513) (lf 1116999921649516590))) (node (node (node (lf 872488965) (lf 9150287705672744402968) (lf 872488965) (lf 872488965)) (node (lf 64325255864371) (lf 117661569302606) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555816989) (lf 103361072824328) (lf 53332555816989) (lf 53332555816989)) (lf 1958079)) (node (node (lf 13892706439) (lf 9298275989428408090648) (lf 13892706439) (lf 13892706439)) (node (lf 139101174472861) (lf 134155384815624) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 846770194340085802) (lf 16443547845) (lf 16443547845)) (lf 3326259)) (node (node (lf 10537361547) (lf 1135012667535654956) (lf 10537361547) (lf 10537361547)) (node (lf 57730333745221) (lf 134155384815654) (lf 57730333745221) (lf 57730333745221)) (lf 17248952557) (lf 3309929)) (node (node (lf 10805813401) (lf 9150485880549023481910) (lf 10805813401) (lf 10805813401)) (node (lf 8929206034056095482002) (lf 945864779774967878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615707) (lf 13825064995))) (node (node (node (lf 4765048839) (lf 900803493190074392) (lf 4765048839) (lf 4765048839)) (node (lf 135252682399894) (lf 136354475212896) (lf 135252682399894) (lf 135252682399894)) (node (lf 1135030266232520860) (lf 76971719835660) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018097)) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288241696) (lf 76972794044428) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044872) (lf 1062952873400696888) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3506497)) (node (node (lf 86322065875085) (lf 1135043453861691436) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519691862294538) (lf 1004423675128807474) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16846315699) (lf 3187075)) (node (node (lf 32438747504683) (lf 123157785346106) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761367) (lf 120952655151192) (lf 1761367) (lf 1761367)) (lf 68727329366109) (lf 1008923977362178134))) (node (node (node (lf 11476770955) (lf 7379562404179991855128) (lf 11476770955) (lf 11476770955)) (node (lf 103916399648923) (lf 9298276029010826690656) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589668572) (lf 891789699013197836) (lf 140752589668572) (lf 140752589668572)) (lf 3227913)) (node (node (lf 5838675991) (lf 8855337961075482624028) (lf 5838675991) (lf 5838675991)) (node (lf 11953940559313576148996) (lf 1004418175557320724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314408036) (lf 129749620686904) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)) (node (node (lf 8117414155484147122316) (lf 1135009369000722484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 113813078204559) (lf 122610311200824) (lf 113813078204559) (lf 113813078204559)) (lf 1135043461982863588) (lf 13087408144)) (node (node (lf 11068532865973856059404) (lf 131954281152576) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 66526963769431) (lf 134155384815720) (lf 66526963769431) (lf 66526963769431)) (lf 139104664527037) (lf 85771570872336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154966773776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 63225878437907) (lf 138551887888456) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439179) (lf 93465468026888) (lf 121510733439179) (lf 121510733439179)) (lf 2105591)) (node (node (lf 85771571798148) (lf 131951596797976) (lf 85771571798148) (lf 85771571798148)) (node (lf 35738221977629) (lf 6376062984) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990851) (lf 6979780646) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 84628054252200188107210760) (lf 900819985864507436) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1646665) (lf 122608700391462) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 108858631192646) (lf 16040943823) (lf 16040943823)) (lf 3375457)) (node (node (lf 8191210140627507527822) (lf 1135026961187029044) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1513271053890682896) (lf 107758515585092) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 70926621024345) (lf 1008913531129298998))) (node (node (node (lf 4630618117) (lf 864774695634173976) (lf 4630618117) (lf 4630618117)) (node (lf 64325524332597) (lf 136353267253326) (lf 64325524332597) (lf 64325524332597)) (node (lf 1567305453124927516) (lf 107758045659144) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 8658067553)) (node (node (lf 1140957193) (lf 10469343260) (lf 1140957193) (lf 1140957193)) (node (lf 138551351550108) (lf 122604942196748) (lf 138551351550108) (lf 138551351550108)) (node (lf 7986815079) (lf 93465468403754) (lf 7986815079) (lf 7986815079)) (lf 3359031)) (node (node (lf 14698111123) (lf 1135017065582231596) (lf 14698111123) (lf 14698111123)) (node (lf 5973286921) (lf 1004410480452206634) (lf 5973286921) (lf 5973286921)) (lf 7852679251) (lf 3285391)) (node (node (lf 10805780625) (lf 9150512902146787754038) (lf 10805780625) (lf 10805780625)) (node (lf 16443400389) (lf 1062972121162809418) (lf 16443400389) (lf 16443400389)) (lf 16980599027) (lf 15033172003))) (node (node (node (lf 40133852274697) (lf 1080947480969248792) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737953558553) (lf 138555109113976) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 882782497342423052) (lf 778327) (lf 778327)) (lf 17248952513)) (node (node (lf 1220629) (lf 8264979100320919928860) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 1099000914021089292) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 107759119401016) (lf 7315742763) (lf 7315742763)) (lf 3195205)) (node (node (lf 88521223348365) (lf 105564793733166) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314768011) (lf 1098976173398679602) (lf 129207314768011) (lf 129207314768011)) (lf 68727597867109) (lf 3441021)) (node (node (lf 102816082649227) (lf 9150566947541339553850) (lf 102816082649227) (lf 102816082649227)) (node (lf 103366625961301253300994070) (lf 129749620613208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 114852675792889672658419772) (lf 1135030264486920288))) (node (node (node (lf 11476885643) (lf 8265006119719660945432) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029098) (lf 122604941836296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668512) (lf 8707854071681992327180) (lf 140752589668512) (lf 140752589668512)) (lf 3260685)) (node (node (lf 10268893319) (lf 117658213859356) (lf 10268893319) (lf 10268893319)) (node (lf 1630279) (lf 1004423673115541524) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 882808888037507132) (lf 139104396091621) (lf 139104396091621)) (lf 3359063)) (node (node (lf 221207) (lf 1080969471201902644) (lf 221207) (lf 221207)) (node (lf 1071978770998050958) (lf 129755190755384) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 7986667575) (lf 878304192119652376)) (node (node (lf 11142328850567594819598) (lf 8855365002464456196160) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426882073) (lf 76969572139016) (lf 66526426882073) (lf 66526426882073)) (lf 9445872513900345131196) (lf 900799095143563280)))) (node (node (node (node (lf 1597573) (lf 9150548910053085855760) (lf 1597573) (lf 1597573)) (node (lf 92487031319405306755432466) (lf 9150548940839411433544) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410684874907) (lf 103358120001544) (lf 120410684874907) (lf 120410684874907)) (lf 2056439)) (node (node (lf 5301723143) (lf 8043744270026546003992) (lf 5301723143) (lf 5301723143)) (node (lf 68723839311901) (lf 12818645000) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 1062952873400696870) (lf 7852597349) (lf 7852597349)) (lf 3375405)) (node (node (lf 10268885140) (lf 900822184887795756) (lf 10268885140) (lf 10268885140)) (node (lf 40136939708425) (lf 14965997606) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040714415) (lf 1099008059235991656) (lf 16040714415) (lf 16040714415)) (lf 3514795)) (node (node (lf 4362346525) (lf 105565330604086) (lf 4362346525) (lf 4362346525)) (node (lf 12470404365078690807826) (lf 107764958167108) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 113643749955258445145505848) (lf 13087801408))) (node (node (node (lf 13221601413) (lf 1080947480969183256) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593337364) (lf 131955757547606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890977949) (lf 108858631045128) (lf 123709890977949) (lf 123709890977949)) (lf 8658034753)) (node (node (lf 1204243) (lf 1134992876326191132) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 1004410478438940684) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 846774592386596914) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 33537050976269) (lf 15033172012) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490503876) (lf 105014769811498) (lf 13490503876) (lf 13490503876)) (lf 7718199347) (lf 3178869)) (node (node (lf 15101075617) (lf 9298276005921082507318) (lf 15101075617) (lf 15101075617)) (node (lf 14832672917) (lf 122609640079442) (lf 14832672917) (lf 14832672917)) (lf 16846315739) (lf 16643981347))) (node (node (node (lf 9740205143287027277830) (lf 7084369463003828371480) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 66524816023605) (lf 9150566958536455831630) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 1098955282677432332) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 10268876947) (lf 105563585773596) (lf 10268876947) (lf 10268876947)) (node (lf 1614019) (lf 1004400583371014164) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 111056580591672) (lf 15906726091) (lf 15906726091)) (lf 3342661)) (node (node (lf 103914386137229) (lf 136351119769646) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053962173196812426) (lf 122608700391480) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13724936101522781798452) (lf 3383707)) (node (node (lf 128655344099466) (lf 8265042170506912530496) (lf 128655344099466) (lf 128655344099466)) (node (lf 118211661586583) (lf 122610311299164) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792886373586534460) (lf 6715299469142098378768))) (node (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 14965587976) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 765693304271880212) (lf 942187) (lf 942187)) (lf 3326229)) (node (node (lf 14429642899) (lf 136349911810076) (lf 14429642899) (lf 14429642899)) (node (lf 118211393167559) (lf 1062930883168428052) (lf 118211393167559) (lf 118211393167559)) (node (lf 138554573168874) (lf 103361073053756) (lf 138554573168874) (lf 138554573168874)) (lf 3178841)) (node (node (lf 1319055) (lf 927851479636181044) (lf 1319055) (lf 1319055)) (node (lf 7583948873) (lf 882810542942093372) (lf 7583948873) (lf 7583948873)) (lf 16712130743) (lf 963877532842246168)) (node (node (lf 1433745) (lf 9150566950839874437184) (lf 1433745) (lf 1433745)) (node (lf 66526426767385) (lf 76971719622664) (lf 66526426767385) (lf 66526426767385)) (lf 9445872510601273245884) (lf 7379562399781945344016)))) (node (node (node (node (lf 1597579) (lf 85772107743256) (lf 1597579) (lf 1597579)) (node (lf 133053122240658) (lf 9150593976835685220424) (lf 133053122240658) (lf 133053122240658)) (node (lf 9224371956933029609626) (lf 129749620293640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 13892722831) (lf 8265123213309972791320) (lf 13892722831) (lf 13892722831)) (node (lf 68723570745373) (lf 129749620613128) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 129749620555814) (lf 7852564549) (lf 7852564549)) (lf 3408175)) (node (node (lf 3959660571) (lf 12885426220) (lf 3959660571) (lf 3959660571)) (node (lf 57729259986953) (lf 129749620613158) (lf 57729259986953) (lf 57729259986953)) (lf 70926084186217) (lf 3309923)) (node (node (lf 6509830169) (lf 9150449851752004452406) (lf 6509830169) (lf 6509830169)) (node (lf 14698602707) (lf 1062972120760156228) (lf 14698602707) (lf 14698602707)) (lf 16712122612) (lf 963880277192015907))) (node (node (node (lf 1105927) (lf 95667712540696) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 131956025983066) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 129749620686856) (lf 16980386013) (lf 16980386013)) (lf 17249050873)) (node (node (lf 5570453523) (lf 900805692213329948) (lf 5570453523) (lf 5570453523)) (node (lf 1564847) (lf 76972190007308) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 882808885621522488) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 85835946946058649289785356) (lf 1117010363385823276) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1646788) (lf 1004406082942500914) (lf 1646788) (lf 1646788)) (lf 16443662515) (lf 3449251)) (node (node (lf 1867908) (lf 8855301948771138011194) (lf 1867908) (lf 1867908)) (node (lf 120960373522580) (lf 1062964968028889170) (lf 120960373522580) (lf 120960373522580)) (lf 16846119099) (lf 16913031292))) (node (node (node (lf 5033271307) (lf 8264961083723387158552) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 8855446081551400173658) (lf 33539064487979) (lf 33539064487979)) (node (lf 70925010313305) (lf 8707709956493916209164) (lf 70925010313305) (lf 70925010313305)) (lf 3449251)) (node (node (lf 10537312389) (lf 109961632350236) (lf 10537312389) (lf 10537312389)) (node (lf 1613893) (lf 882810540257738772) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 129749620555832) (lf 16846250155) (lf 16846250155)) (lf 3178833)) (node (node (lf 6936696433977169445004) (lf 1008906378532012084) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7449731143) (lf 5906096184) (lf 7449731143) (lf 7449731143)) (lf 139104933028069) (lf 3539327)) (node (node (lf 59926403964941) (lf 113262583201856) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108007568553951382) (lf 129755190755432) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224719085) (lf 7895891089861657165840))) (node (node (node (lf 9887652997285959254020) (lf 8265042148516679974936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723839311931) (lf 12818251784) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 81370840236052) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 7896026202252887867526) (lf 819750793317302316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 118210990497927) (lf 105014769303590) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211051) (lf 1098981670956892220) (lf 7584211051) (lf 7584211051)) (lf 3342681)) (node (node (lf 1269903) (lf 13825065012) (lf 1269903) (lf 1269903)) (node (lf 7583948817) (lf 105015977771068) (lf 7583948817) (lf 7583948817)) (lf 16577781943) (lf 13087506460)) (node (node (lf 16174669969) (lf 9150666030031676768320) (lf 16174669969) (lf 16174669969)) (node (lf 1794139) (lf 846758097832804360) (lf 1794139) (lf 1794139)) (lf 1007735) (lf 7896107262643771342864))))) (node (node (node (node (node (lf 90119) (lf 113259361976336) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 67626072694811) (lf 103358119854088) (lf 67626072694811) (lf 67626072694811)) (lf 909407)) (node (node (lf 79174300680324) (lf 117657945423896) (lf 79174300680324) (lf 79174300680324)) (node (lf 68723570860077) (lf 122608700391432) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 103358120001574) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 48932092846101) (lf 131948911951916) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486430125394151096454) (lf 14965735462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 1062957271447437380) (lf 16175194347) (lf 16175194347)) (lf 3244381)) (node (node (lf 1826967) (lf 16643981364) (lf 1826967) (lf 1826967)) (node (lf 1513271053890732104) (lf 909834883244310596) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 66528306077785) (lf 123158389325876))) (node (node (node (lf 1409359877) (lf 9297861658262689251352) (lf 1409359877) (lf 1409359877)) (node (lf 33538661834773) (lf 119860592590926) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605853) (lf 1062952873400696840) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 13892968591) (lf 85765396987932) (lf 13892968591) (lf 13892968591)) (node (lf 105565801365660) (lf 1004384090159480844) (lf 105565801365660) (lf 105565801365660)) (node (lf 2007269) (lf 7305793452179133595690) (lf 2007269) (lf 2007269)) (lf 3375413)) (node (node (lf 12550643867) (lf 13422362668) (lf 12550643867) (lf 12550643867)) (node (lf 48933166948361) (lf 105014769418282) (lf 48933166948361) (lf 48933166948361)) (lf 140753663541484) (lf 3342697)) (node (node (lf 10805813393) (lf 123157516910646) (lf 10805813393) (lf 10805813393)) (node (lf 14832787653) (lf 122608834773062) (lf 14832787653) (lf 14832787653)) (lf 8389615675) (lf 13826023502))) (node (node (node (lf 13355835527) (lf 10200973336) (lf 13355835527) (lf 13355835527)) (node (lf 35737953558581) (lf 138553498501216) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 765688906225369100) (lf 1826911) (lf 1826911)) (lf 17249018081)) (node (node (lf 12013723795) (lf 7084387479601361141788) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 122604942589964) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860028488) (lf 1098981670956531768) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3522881)) (node (node (lf 121506572230805) (lf 6863008546213539004462) (lf 121506572230805) (lf 121506572230805)) (node (lf 129207314800843) (lf 105015306682418) (lf 129207314800843) (lf 129207314800843)) (lf 16309182643) (lf 3219847)) (node (node (lf 25841543503883) (lf 131953878499386) (lf 25841543503883) (lf 25841543503883)) (node (lf 48934106587207) (lf 122610311200856) (lf 48934106587207) (lf 48934106587207)) (lf 68727329366077) (lf 1117010368419266646))) (node (node (node (lf 13624254603) (lf 105563317338136) (lf 13624254603) (lf 13624254603)) (node (lf 138001394393259) (lf 122604942254092) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709958095008) (lf 76972793987084) (lf 123709958095008) (lf 123709958095008)) (lf 3293449)) (node (node (lf 5838659603) (lf 9150485866255372320796) (lf 5838659603) (lf 5838659603)) (node (lf 1459221259480481796) (lf 81370236518420) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429734148749317144620) (lf 1099008059235991608) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195219)) (node (node (lf 8117414157133615890572) (lf 900825483422728244) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 131405532717199) (lf 12818645048) (lf 131405532717199) (lf 131405532717199)) (lf 2023543) (lf 878297595049787416)) (node (node (lf 1351139265865949196) (lf 136352327729216) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 53332287348761) (lf 1099008059235991647) (lf 53332287348761) (lf 53332287348761)) (lf 139104664395965) (lf 9664036880)))) (node (node (node (node (lf 1106053) (lf 131951059927056) (lf 1106053) (lf 1106053)) (node (lf 92484965266054652776169490) (lf 7896134315027861192776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733439131) (lf 846774590507466760) (lf 121510733439131) (lf 121510733439131)) (lf 2105583)) (node (node (lf 3154255887) (lf 136349643374616) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311925) (lf 14965997576) (lf 68723839311925) (lf 68723839311925)) (node (lf 1089999768121016514) (lf 129749620293670) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3260711)) (node (node (lf 87971199107220) (lf 12214255660) (lf 87971199107220) (lf 87971199107220)) (node (lf 4899528773) (lf 122608834625574) (lf 4899528773) (lf 4899528773)) (node (lf 16040943791) (lf 1062958370959196230) (lf 16040943791) (lf 16040943791)) (lf 3408225)) (node (node (lf 1318945) (lf 7084387493895012302902) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 122608700555332) (lf 1728595) (lf 1728595)) (lf 66527500640313) (lf 1116999922186387510))) (node (node (node (lf 4630683653) (lf 900803493190008856) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864341) (lf 138552290541646) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567320846489067548) (lf 107759119400968) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 8658067521)) (node (node (lf 9731956877) (lf 981870486713892892) (lf 9731956877) (lf 9731956877)) (node (lf 532543) (lf 1004406080392364044) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1062942977796276266) (lf 7047274567) (lf 7047274567)) (lf 3408183)) (node (node (lf 12550627467) (lf 13825065004) (lf 12550627467) (lf 12550627467)) (node (lf 7047028745) (lf 1004418177033715754) (lf 7047028745) (lf 7047028745)) (lf 7852679219) (lf 3441009)) (node (node (lf 15100813465) (lf 9298140897932261146678) (lf 15100813465) (lf 15100813465)) (node (lf 14161584277) (lf 1098989367538212938) (lf 14161584277) (lf 14161584277)) (lf 16980599019) (lf 15033983072))) (node (node (node (lf 79791760533807327459983364) (lf 1116976278525083672) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 66524816023607) (lf 8265105228598277226574) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 76971719983116) (lf 778319) (lf 778319)) (lf 17248821441)) (node (node (lf 29139004497941) (lf 8855274910680699322396) (lf 29139004497941) (lf 29139004497941)) (node (lf 581699) (lf 105013292875796) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 1062957271447273528) (lf 7181262891) (lf 7181262891)) (lf 3227973)) (node (node (lf 121506840682645) (lf 109962840309806) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173398212802) (lf 1099000916571226162) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 68727597867061) (lf 3473789)) (node (node (lf 102266259726474) (lf 109964048269376) (lf 102266259726474) (lf 102266259726474)) (node (lf 103367511432038939215151126) (lf 134148203995224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658288700) (lf 1135043453861691459))) (node (node (node (lf 13624369291) (lf 8855301930079440338968) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150620029082) (lf 105013292728328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1098955282677825548) (lf 843877) (lf 843877)) (lf 3326221)) (node (node (lf 12282175639) (lf 119857237147676) (lf 12282175639) (lf 12282175639)) (node (lf 98531217821735768226848834) (lf 105013293416468) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135039063399416036) (lf 8707746011679214305340) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424599)) (node (node (lf 86441664369572614215221262) (lf 1116998268757737524) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998018190) (lf 129757338239032) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130803) (lf 900827138058944536)) (node (node (lf 11745452175) (lf 9150512907644345892928) (lf 11745452175) (lf 11745452175)) (node (lf 66526963769417) (lf 846753699786227720) (lf 66526963769417) (lf 66526963769417)) (lf 9445872513900345000124) (lf 9664102416)))) (node (node (node (node (lf 1138823) (lf 6715317487938654404632) (lf 1138823) (lf 1138823)) (node (lf 102816619585683) (lf 8265123239698251857992) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 107756703383560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431)) (node (node (lf 5301985295) (lf 8265105198911463276568) (lf 5301985295) (lf 5301985295)) (node (lf 33538661785629) (lf 6980100104) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258181) (lf 107758045659174) (lf 7047258181) (lf 7047258181)) (lf 3391789)) (node (node (lf 10738671766) (lf 12482723884) (lf 10738671766) (lf 10738671766)) (node (lf 7047028807) (lf 122610311200806) (lf 7047028807) (lf 7047028807)) (lf 1974385) (lf 3162467)) (node (node (lf 6509830173) (lf 7600923349557583544374) (lf 6509830173) (lf 6509830173)) (node (lf 12470512451469747699730) (lf 107759119622212) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 140754200477940) (lf 927848738507571264))) (node (node (node (lf 1220741) (lf 1116976278525018136) (lf 1220741) (lf 1220741)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 1062958370958917640) (lf 16980353243) (lf 16980353243)) (lf 8657969249)) (node (node (lf 3422724115) (lf 95667980976156) (lf 3422724115) (lf 3422724115)) (node (lf 1581247) (lf 891789698409218060) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 882803389405626418) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 51129237020685) (lf 16107044908) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490503876) (lf 1099000916034355242) (lf 13490503876) (lf 13490503876)) (lf 16577896691) (lf 3277173)) (node (node (lf 319523) (lf 7379562422871689527354) (lf 319523) (lf 319523)) (node (lf 16443482261) (lf 1004423677276291154) (lf 16443482261) (lf 16443482261)) (lf 16846315707) (lf 16644595832))) (node (node (node (lf 9740205143287027277828) (lf 7379517368183718068248) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 66524279119897) (lf 8265123247394833252438) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827023) (lf 7231970430594467725324) (lf 1827023) (lf 1827023)) (lf 3252619)) (node (node (lf 10537312403) (lf 8265006121918684200988) (lf 10537312403) (lf 10537312403)) (node (lf 1630403) (lf 105013293023252) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 115454627168312) (lf 15906726059) (lf 15906726059)) (lf 3162439)) (node (node (lf 121506572181645) (lf 864791188308672564) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 122608834625592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104933028083) (lf 3408255)) (node (node (lf 1053944579064422538) (lf 8855337980866691924032) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 135804116066455) (lf 1062972122370768988) (lf 135804116066455) (lf 135804116066455)) (lf 139105067245805) (lf 7084234350616960499728))) (node (node (node (lf 24740957921293) (lf 7600959361861928157208) (lf 24740957921293) (lf 24740957921293)) (node (lf 35738222026805) (lf 105014769303560) (lf 35738222026805) (lf 35738222026805)) (node (lf 942147) (lf 846758097833099284) (lf 942147) (lf 942147)) (lf 3375385)) (node (node (lf 12282159239) (lf 138548935098396) (lf 12282159239) (lf 12282159239)) (node (lf 127007486189767) (lf 1062972117538930708) (lf 127007486189767) (lf 127007486189767)) (node (lf 138554371817700) (lf 1062952873400926268) (lf 138554371817700) (lf 138554371817700)) (lf 3211609)) (node (node (lf 1564833) (lf 1008916274136809524) (lf 1564833) (lf 1564833)) (node (lf 5302198289) (lf 1004413780195098684) (lf 5302198289) (lf 5302198289)) (lf 16577880279) (lf 981891931351760920)) (node (node (lf 1974447) (lf 9298140903429819285568) (lf 1974447) (lf 1974447)) (node (lf 12691900407449987498056) (lf 990868890009567240) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1056891) (lf 105562780467216)))) (node (node (node (node (lf 1597587) (lf 7895909108658213191704) (lf 1597587) (lf 1597587)) (node (lf 133053390676114) (lf 9298167929425630068808) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956382669815962) (lf 882808885621522440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647)) (node (node (lf 11745222795) (lf 9150566928849641881624) (lf 11745222795) (lf 11745222795)) (node (lf 106115557187741) (lf 129757338238984) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443613413) (lf 846770192461004842) (lf 16443613413) (lf 16443613413)) (lf 3522863)) (node (node (lf 6107144219) (lf 1008911876090232876) (lf 6107144219) (lf 6107144219)) (node (lf 5973286981) (lf 129757338239014) (lf 5973286981) (lf 5973286981)) (lf 7584194665) (lf 3178857)) (node (node (lf 4362346513) (lf 109963377180726) (lf 4362346513) (lf 4362346513)) (node (lf 16309215443) (lf 1098986074036666436) (lf 16309215443) (lf 16309215443)) (lf 17181909238) (lf 963880284506996808))) (node (node (node (lf 2617319431) (lf 819738698689445912) (lf 2617319431) (lf 2617319431)) (node (lf 104465887019158) (lf 136354072559706) (lf 104465887019158) (lf 104465887019158)) (node (lf 15101304989) (lf 666609714423037964) (lf 15101304989) (lf 15101304989)) (lf 17249050865)) (node (node (lf 10134659219) (lf 10469408796) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 122604942458892) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820872) (lf 103359999082552) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 1008926169741606956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519692063694914) (lf 882810542271004722) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16577880275) (lf 3473785)) (node (node (lf 10847144907794593103878) (lf 9298023806540972556346) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 134155184259220) (lf 1062972121699680338) (lf 134155184259220) (lf 134155184259220)) (lf 2072701) (lf 963883583041880142))) (node (node (node (lf 5033517067) (lf 8855256894083166552088) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550665754) (lf 9150593986731289870426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800609) (lf 7305793435686459179020) (lf 53332555800609) (lf 53332555800609)) (lf 3383707)) (node (node (lf 702645114753925252) (lf 7896107269240841109532) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1459221259681833026) (lf 1004410478975811604) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15772246187) (lf 134148203937848) (lf 15772246187) (lf 15772246187)) (lf 3211601)) (node (node (lf 8117288054694580748428) (lf 1080963973643681844) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 61028197556295) (lf 12818513976) (lf 61028197556295) (lf 61028197556295)) (lf 16980582645) (lf 878307490117713936)) (node (node (lf 59927477723149) (lf 117660629778496) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553853078) (lf 129749620686943) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224719037) (lf 9150269686876188377104))) (node (node (node (lf 86321394720907) (lf 8855337958876459368472) (lf 86321394720907) (lf 86321394720907)) (node (lf 33539064504365) (lf 14965735432) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990885) (lf 1062930883168108564) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 1253401) (lf 102258474123308) (lf 1253401) (lf 1253401)) (node (lf 127008023109831) (lf 122606955348006) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 891820484265033796) (lf 7584211047) (lf 7584211047)) (lf 3490139)) (node (node (lf 1564827) (lf 14362001460) (lf 1564827) (lf 1564827)) (node (lf 7584096329) (lf 1062972120223285308) (lf 7584096329) (lf 7584096329)) (lf 16577650871) (lf 100060054863916)) (node (node (lf 1581201) (lf 9298239982621621616704) (lf 1581201) (lf 1581201)) (node (lf 51133398278219) (lf 882786895388639240) (lf 51133398278219) (lf 51133398278219)) (lf 1007727) (lf 8043681215233716191248))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (node (lf 32439284441139) (lf 131954818023496) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 882798990016725000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950)) (node (node (lf 85771571798154) (lf 119856968712216) (lf 85771571798154) (lf 85771571798154)) (node (lf 68723570860061) (lf 115455096930312) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 107756703383590) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 48932092846089) (lf 837769590141796396) (lf 48932092846089) (lf 48932092846089)) (node (lf 8486466154191170060422) (lf 105015977410598) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 1098986069003272260) (lf 16175194343) (lf 16175194343)) (lf 3277149)) (node (node (lf 1564815) (lf 16912449588) (lf 1564815) (lf 1564815)) (node (lf 1513262256589701136) (lf 945863680263340100) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 66528306077753) (lf 837769590745808950))) (node (node (node (lf 4630585349) (lf 83566373732376) (lf 4630585349) (lf 4630585349)) (node (lf 64325524299827) (lf 123159127523406) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057693) (lf 1098981670956531720) (lf 68725987057693) (lf 68725987057693)) (lf 8658067577)) (node (node (lf 1187857) (lf 864776894657429532) (lf 1187857) (lf 1187857)) (node (lf 138551351550138) (lf 105012756004876) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876165) (lf 882798992432857130) (lf 1876165) (lf 1876165)) (lf 3391797)) (node (node (lf 14698127515) (lf 963880277192015916) (lf 14698127515) (lf 14698127515)) (node (lf 57729259970569) (lf 122606955462698) (lf 57729259970569) (lf 57729259970569)) (lf 1990771) (lf 3178861)) (node (node (lf 12953329821) (lf 131953610063926) (lf 12953329821) (lf 12953329821)) (node (lf 16443482323) (lf 122609103208522) (lf 16443482323) (lf 16443482323)) (lf 8255332443) (lf 14362894422))) (node (node (node (lf 13355901063) (lf 981868287690702872) (lf 13355901063) (lf 13355901063)) (node (lf 31339772813337) (lf 136355548954736) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 765688908372852748) (lf 794719) (lf 794719)) (lf 17249018049)) (node (node (lf 12013756563) (lf 7379535384781250838556) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705568800) (lf 1062972117002059788) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 891820483057057848) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 103914386186381) (lf 7084369475098456277038) (lf 103914386186381) (lf 103914386186381)) (node (lf 120410416439435) (lf 1062954527366152242) (lf 120410416439435) (lf 120410416439435)) (lf 2007157) (lf 3391869)) (node (node (lf 90068884478223274941366282) (lf 136351925076026) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426915254343) (lf 6980100184) (lf 65426915254343) (lf 65426915254343)) (lf 68727329235005) (lf 1117012567442522202))) (node (node (node (lf 11476787339) (lf 7600923333064909127704) (lf 11476787339) (lf 11476787339)) (node (lf 102816351084699) (lf 14965792806) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 1062926485121859596) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326217)) (node (node (lf 5838921751) (lf 9298059818845317169180) (lf 5838921751) (lf 5838921751)) (node (lf 13490495621) (lf 122605479329812) (lf 13490495621) (lf 13490495621)) (node (lf 13429788191944845590572) (lf 7305793462074738245692) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227987)) (node (node (lf 270351) (lf 12885426228) (lf 270351) (lf 270351)) (node (lf 1071978770998051014) (lf 6980100152) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121147479) (lf 107212584681496)) (node (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 1099008066416705644) (lf 66526426882121) (lf 66526426882121)) (lf 139104127525053) (lf 819734300642934800)))) (node (node (node (node (lf 1138821) (lf 136349106503696) (lf 1138821) (lf 1138821)) (node (lf 92487031319406406334308386) (lf 9150512912042392404040) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003542139083) (lf 882803388063301640) (lf 138003542139083) (lf 138003542139083)) (lf 2105567)) (node (node (lf 5301739535) (lf 138548666662936) (lf 5301739535) (lf 5301739535)) (node (lf 35738221912093) (lf 120952655151112) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 103359999082534) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 87971199107220) (lf 1080963973643681836) (lf 87971199107220) (lf 87971199107220)) (node (lf 48933166964805) (lf 122609103093798) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911055) (lf 129749620686936) (lf 16040911055) (lf 16040911055)) (lf 3440993)) (node (node (lf 2214830105) (lf 9150422830154240180278) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 990899676537126980) (lf 50033618214931) (lf 50033618214931)) (lf 113643749955258445950943288) (lf 1008913531397734458))) (node (node (node (lf 10000375941) (lf 10200907800) (lf 10000375941) (lf 10000375941)) (node (lf 64325524299797) (lf 119861129461846) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101305051) (lf 1062957271447273480) (lf 15101305051) (lf 15101305051)) (lf 8658034801)) (node (node (lf 10805715085) (lf 1008892084880769052) (lf 10805715085) (lf 10805715085)) (node (lf 516155) (lf 882810539720867852) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 846774590507515954) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 14698373275) (lf 14362001452) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745161) (lf 122606955724842) (lf 57730333745161) (lf 57730333745161)) (lf 7986896979) (lf 3457393)) (node (node (lf 12953329809) (lf 9150593966940080570422) (lf 12953329809) (lf 12953329809)) (node (lf 16443400341) (lf 1099000918181838922) (lf 16443400341) (lf 16443400341)) (lf 16980599003) (lf 16107044931))) (node (node (node (lf 9740205138888510980100) (lf 1134990677303001112) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524279136281) (lf 9150548944137946316878) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 76972793724940) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 10182728842672787832836) (lf 9297996768450533867548) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 614467) (lf 122605478920212) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 108857557303352) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 103914654638221) (lf 123156980039726) (lf 103914654638221) (lf 103914654638221)) (node (lf 981897982089117834) (lf 122608163455032) (lf 981897982089117834) (lf 981897982089117834)) (lf 13724936103172250681444) (lf 3539325)) (node (node (lf 128655344124075) (lf 7600959383852160712768) (lf 128655344124075) (lf 128655344124075)) (node (lf 103367511432038939215052822) (lf 134155384815704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672121417788) (lf 5756068777307456864272))) (node (node (node (lf 13624500363) (lf 9150449835259330035736) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150619963546) (lf 122605478772744) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 81367618863124) (lf 876647) (lf 876647)) (lf 3195157)) (node (node (lf 14429659287) (lf 123155772080156) (lf 14429659287) (lf 14429659287)) (node (lf 98531217785703672605851654) (lf 81370840555540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 891816086218522684) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490135)) (node (node (lf 1319067) (lf 1135012667535654964) (lf 1319067) (lf 1319067)) (node (lf 8781650092016033906830) (lf 134148203995192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130791) (lf 13087473688)) (node (node (lf 1071961176664260750) (lf 9150548936441364922432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287234073) (lf 882782497342062600) (lf 53332287234073) (lf 53332287234073)) (lf 9445872513899808129212) (lf 7084369458605781860368)))) (node (node (node (node (lf 1597575) (lf 7084252369413516525592) (lf 1597575) (lf 1597575)) (node (lf 102266796662930) (lf 8855419050058031251528) (lf 102266796662930) (lf 102266796662930)) (node (lf 8191345281055680184474) (lf 5906038792) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056415)) (node (node (lf 9731956875) (lf 9150548914451132366872) (lf 9731956875) (lf 9731956875)) (node (lf 68723570810925) (lf 14966128648) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852630117) (lf 108857557303334) (lf 7852630117) (lf 7852630117)) (lf 3457325)) (node (node (lf 10738671764) (lf 1008908577555300396) (lf 10738671764) (lf 10738671764)) (node (lf 4899528713) (lf 14966128678) (lf 4899528713) (lf 4899528713)) (lf 62129856946281) (lf 3195235)) (node (node (lf 2214797329) (lf 8265006136212335362102) (lf 2214797329) (lf 2214797329)) (node (lf 12470512453668770955282) (lf 122608700686404) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 140754200477940) (lf 1080971125838446656))) (node (node (node (lf 13221666949) (lf 6715398552731947221016) (lf 13221666949) (lf 13221666949)) (node (lf 31339772796967) (lf 138552827412566) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 6980042760) (lf 14832853149) (lf 14832853149)) (lf 8657969217)) (node (node (lf 5570207763) (lf 837755296490618908) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 909804096918732812) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 882803390479368242) (lf 66528037642343) (lf 66528037642343)) (lf 3522875)) (node (node (lf 51131384569877) (lf 16643981356) (lf 51131384569877) (lf 51131384569877)) (node (lf 13490503876) (lf 105015306289202) (lf 13490503876) (lf 13490503876)) (lf 16846332147) (lf 3252619)) (node (node (lf 352291) (lf 105565599039546) (lf 352291) (lf 352291)) (node (lf 16443285653) (lf 115455701016658) (lf 16443285653) (lf 16443285653)) (lf 16846250203) (lf 16912449571))) (node (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (node (lf 66524816023577) (lf 9150566962934502342742) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 846753701665669132) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 10537345173) (lf 8855301932278463594524) (lf 10537345173) (lf 10537345173)) (node (lf 1663171) (lf 122605479067668) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 120952453791800) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 121508719730837) (lf 900819985864507444) (lf 121508719730837) (lf 121508719730837)) (node (lf 1695823) (lf 122609103093816) (lf 1695823) (lf 1695823)) (lf 16712114419) (lf 3441023)) (node (node (lf 33538124898317) (lf 9150485886046581620800) (lf 33538124898317) (lf 33538124898317)) (node (lf 1108007568553951430) (lf 1098999263142862940) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139105067245757) (lf 7379382255796850196496))) (node (node (node (lf 9887580933094851559428) (lf 7896107267041817853976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35738222026797) (lf 105015306240008) (lf 35738222026797) (lf 35738222026797)) (node (lf 106994141370981130044981282) (lf 882786895388934164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 14429642887) (lf 9150548916650155622428) (lf 14429642887) (lf 14429642887)) (node (lf 113812943986823) (lf 1098959680724262932) (lf 113812943986823) (lf 113812943986823)) (node (lf 138554573168868) (lf 1098981670956761148) (lf 138554573168868) (lf 138554573168868)) (lf 3227993)) (node (node (lf 1826977) (lf 1080973869248479284) (lf 1826977) (lf 1826977)) (node (lf 7584096335) (lf 1004418178241675324) (lf 7584096335) (lf 7584096335)) (lf 16577880247) (lf 1008913529116033048)) (node (node (lf 12953444497) (lf 8855446067257749012544) (lf 12953444497) (lf 12953444497)) (node (lf 12691792317210438467608) (lf 76972793364488) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1056879) (lf 9150449830861283524624)))) (node (node (node (node (lf 873778601320824964) (lf 8043483061248158040088) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 33538930286643) (lf 9150666034429723279432) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810525) (lf 103359999082504) (lf 1810525) (lf 1810525)) (lf 2023615)) (node (node (lf 13892706443) (lf 9150593950447406153752) (lf 13892706443) (lf 13892706443)) (node (lf 139101174472891) (lf 134153237331976) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676933) (lf 93464394399786) (lf 15906676933) (lf 15906676933)) (lf 3162419)) (node (node (lf 6107389979) (lf 1080969471201902636) (lf 6107389979) (lf 6107389979)) (node (lf 7047028805) (lf 134153237332006) (lf 7047028805) (lf 7047028805)) (lf 13577380161132323242088) (lf 3211625)) (node (node (lf 6509830161) (lf 8265042165009354391606) (lf 6509830161) (lf 6509830161)) (node (lf 16309248211) (lf 1098986069003329604) (lf 16309248211) (lf 16309248211)) (lf 17181909236) (lf 1008916280780783688))) (node (node (node (lf 4764803079) (lf 837753097467363352) (lf 4764803079) (lf 4764803079)) (node (lf 135252682399922) (lf 138553095848026) (lf 135252682399922) (lf 135252682399922)) (node (lf 139103322218653) (lf 76969572352012) (lf 139103322218653) (lf 139103322218653)) (lf 17249050849)) (node (node (lf 10403094675) (lf 1080949679992504348) (lf 10403094675) (lf 10403094675)) (node (lf 11806208975238779568160) (lf 1004423672578670604) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282160193960349040712) (lf 990895278289027128) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 1135026961187029036) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175256455500754599946) (lf 1004410480989077554) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577880243) (lf 3506553)) (node (node (lf 10847144912192639614982) (lf 109963645616186) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 134154513055892) (lf 1098993765584724050) (lf 134154513055892) (lf 134154513055892)) (lf 68727732019293) (lf 1008919579315667022))) (node (node (node (lf 9597722763) (lf 9150404799263056248856) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550600218) (lf 9298167939321234718810) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8657838173) (lf 882782498684698636) (lf 8657838173) (lf 8657838173)) (lf 3178761)) (node (node (lf 1237015) (lf 8043681221830785957916) (lf 1237015) (lf 1237015)) (node (lf 1459205866317692932) (lf 1004413777510744084) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1941613) (lf 1062970465587003448) (lf 1941613) (lf 1941613)) (lf 3244369)) (node (node (lf 8117414157133615939732) (lf 1116992771199516724) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 43435743043599) (lf 6376063032) (lf 43435743043599) (lf 43435743043599)) (lf 16712114405) (lf 900799095143424016)) (node (node (lf 1351112876580225036) (lf 119859653066816) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 9076798001593970114710) (lf 134153237332072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224653533) (lf 6862891436130552741904))) (node (node (node (lf 86321394720901) (lf 9150485864056349065240) (lf 86321394720901) (lf 86321394720901)) (node (lf 33539064504349) (lf 105015977410568) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 7231970434992514236436) (lf 1876163) (lf 1876163)) (lf 3440925)) (node (node (lf 13745439023113) (lf 109955995041836) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211393151111) (lf 105015306240038) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 891820485338775620) (lf 7584211023) (lf 7584211023)) (lf 3539291)) (node (node (lf 1826971) (lf 14630469684) (lf 1826971) (lf 1826971)) (node (lf 6510157841) (lf 1099000917242314812) (lf 6510157841) (lf 6510157841)) (lf 9150697582724241866934) (lf 123158389325868)) (node (node (lf 1974465) (lf 113263120072776) (lf 1974465) (lf 1974465)) (node (lf 67626206978131) (lf 990873288056143880) (lf 67626206978131) (lf 67626206978131)) (lf 1007711) (lf 8265042144118633463824))))) (node (node (node (node (node (lf 155659) (lf 119856431841296) (lf 155659) (lf 155659)) (node (lf 32439150206995) (lf 136352864600136) (lf 32439150206995) (lf 32439150206995)) (node (lf 104576584825608357357895706) (lf 891806189405683720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595)) (node (node (lf 85771370446980) (lf 123155503644696) (lf 85771370446980) (lf 85771370446980)) (node (lf 35738221977645) (lf 122609640030216) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925315) (lf 5906038822) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 84628054252200188107210772) (lf 864791188308672556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8486466157489704943750) (lf 122608163455014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 1062957271447568452) (lf 16175194319) (lf 16175194319)) (lf 3318163)) (node (node (lf 1826959) (lf 1008926169741606964) (lf 1826959) (lf 1826959)) (node (lf 1513271052682723344) (lf 1004418178778546244) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 66528305946681) (lf 13087719478))) (node (node (node (lf 1409392645) (lf 819738698689380376) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412501) (lf 131955220676686) (lf 64324987412501) (lf 64324987412501)) (node (lf 1567320846489067610) (lf 891820483057057800) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 8658067569)) (node (node (lf 1140973577) (lf 900805692213264412) (lf 1140973577) (lf 1140973577)) (node (lf 138551150198940) (lf 122604942049292) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449944167) (lf 891806191687614506) (lf 7449944167) (lf 7449944167)) (lf 3424565)) (node (node (lf 12550627475) (lf 1117002666804314156) (lf 12550627475) (lf 12550627475)) (node (lf 7047159881) (lf 882810541734133802) (lf 7047159881) (lf 7047159881)) (lf 7986913395) (lf 3244397)) (node (node (lf 15100813469) (lf 138550679928886) (lf 15100813469) (lf 15100813469)) (node (lf 14832787605) (lf 1004423676739420234) (lf 14832787605) (lf 14832787605)) (lf 8255135803) (lf 14631329882))) (node (node (node (lf 108861718642823) (lf 1008889885857579032) (lf 108861718642823) (lf 108861718642823)) (node (lf 66524279136309) (lf 138554572243056) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 846753699786588172) (lf 778331) (lf 778331)) (lf 17248952545)) (node (node (lf 14161436819) (lf 102265050841116) (lf 14161436819) (lf 14161436819)) (node (lf 1153027620231151776) (lf 1098955282677751820) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742795) (lf 107758045659192) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 121506572230797) (lf 7084387489496965791790) (lf 121506572230797) (lf 121506572230797)) (node (lf 129206509461643) (lf 1062972119552196658) (lf 129206509461643) (lf 129206509461643)) (lf 68727597867123) (lf 3416479)) (node (node (lf 90068884532266470469812234) (lf 138550948364346) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106488855) (lf 14966128728) (lf 48934106488855) (lf 48934106488855)) (lf 68726792364093) (lf 1117015865977405536))) (node (node (node (lf 13624270987) (lf 7896071238244798824472) (lf 13624270987) (lf 13624270987)) (node (lf 7010609527555859234970) (lf 105012755791880) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 1098955282677694476) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244301)) (node (node (lf 10268893331) (lf 113260167282716) (lf 10268893331) (lf 10268893331)) (node (lf 1026930679425286276) (lf 990873288258060308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091627) (lf 882808886963765308) (lf 139104396091627) (lf 139104396091627)) (lf 3277139)) (node (node (lf 778273) (lf 1008911876090232884) (lf 778273) (lf 778273)) (node (lf 999912930287337614) (lf 14966128696) (lf 999912930287337614) (lf 999912930287337614)) (lf 8121147447) (lf 878301993096364056)) (node (node (lf 11142328850567594852366) (lf 8265069192104676802624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106505241) (lf 666609712007053320) (lf 48934106505241) (lf 48934106505241)) (lf 9445872513900345131228) (lf 864770297587728400)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (node (lf 92487031301390908245950482) (lf 8265105225299742343240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855819) (lf 97863514603528) (lf 138003407855819) (lf 138003407855819)) (lf 2105535)) (node (node (lf 5301723147) (lf 9150512885654113337368) (lf 5301723147) (lf 5301723147)) (node (lf 68723839311917) (lf 122610311200776) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315726437) (lf 103361072824358) (lf 7315726437) (lf 7315726437)) (lf 3162411)) (node (node (lf 87971199107220) (lf 1116992771199516716) (lf 87971199107220) (lf 87971199107220)) (node (lf 57729259987013) (lf 122609640030246) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 134148204068952) (lf 16040911023) (lf 16040911023)) (lf 3490145)) (node (node (lf 2214830097) (lf 7379562420672666271798) (lf 2214830097) (lf 2214830097)) (node (lf 12470512453668972421186) (lf 1004423676336767044) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 113643749955258445950812216) (lf 1116999922454822970))) (node (node (node (lf 1155205) (lf 963853888912719896) (lf 1155205) (lf 1155205)) (node (lf 11363716799950966136882) (lf 123159664394326) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218715) (lf 108857557303304) (lf 139103322218715) (lf 139103322218715)) (lf 8658034785)) (node (node (lf 87970662170764) (lf 1116978477548273692) (lf 87970662170764) (lf 87970662170764)) (node (lf 516151) (lf 882782499154460684) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 97862440910898) (lf 6912794663) (lf 6912794663)) (lf 3506487)) (node (node (lf 1286173) (lf 14630469676) (lf 1286173) (lf 1286173)) (node (lf 13490503876) (lf 1004423674591936554) (lf 13490503876) (lf 13490503876)) (lf 8255332435) (lf 3482023)) (node (node (lf 15100813457) (lf 9150666024534118629430) (lf 15100813457) (lf 15100813457)) (node (lf 16443482309) (lf 115455096979538) (lf 16443482309) (lf 16443482309)) (lf 16980598971) (lf 16107724912))) (node (node (node (lf 9740205143286557491204) (lf 6863008534118911098904) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737953542169) (lf 8265123242996786741326) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 1062926485121597452) (lf 1827035) (lf 1827035)) (lf 3187075)) (node (node (lf 10182836929063844724740) (lf 7379562406379015110684) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 680003) (lf 1004396185324437524) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 108858631045176) (lf 16846266603) (lf 16846266603)) (lf 3293509)) (node (node (lf 121506840682637) (lf 131953073193006) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053955576127045770) (lf 107764957872184) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 13724918087124272316468) (lf 3359103)) (node (node (lf 128654538793098) (lf 8043681241621995257920) (lf 128654538793098) (lf 128654538793098)) (node (lf 135804116164807) (lf 120953259155548) (lf 135804116164807) (lf 135804116164807)) (lf 114852565098911132447113276) (lf 684626311687372816))) (node (node (node (lf 7453250302387237781643) (lf 9298023787849274884120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227823600260169882) (lf 12818104328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 846758097832951828) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 12282159251) (lf 131951865233436) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821732469624815622) (lf 122605479460884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957302051044) (lf 891816087292264508) (lf 131957302051044) (lf 131957302051044)) (lf 3539287)) (node (node (lf 1319063) (lf 13422362676) (lf 1319063) (lf 1319063)) (node (lf 6510207049) (lf 134155384815672) (lf 6510207049) (lf 6510207049)) (lf 16712130775) (lf 927848735823216664)) (node (node (lf 1581231) (lf 8265123235300205346880) (lf 1581231) (lf 1581231)) (node (lf 66526963769369) (lf 891789696731021320) (lf 66526963769369) (lf 66526963769369)) (lf 9335178535360133824700) (lf 9150404794865009737744)))) (node (node (node (node (lf 1204363) (lf 7379400274593406222360) (lf 1204363) (lf 1204363)) (node (lf 133053390700723) (lf 9150566955237920948296) (lf 133053390700723) (lf 133053390700723)) (node (lf 9224371956933029675162) (lf 6979780616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056383)) (node (node (lf 9731956871) (lf 9298122867041077215256) (lf 9731956871) (lf 9731956871)) (node (lf 68723570810909) (lf 129755190755336) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 6980042790) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 1269787) (lf 900825483422728236) (lf 1269787) (lf 1269787)) (node (lf 57730333745223) (lf 129755190755366) (lf 57730333745223) (lf 57730333745223)) (lf 7584211049) (lf 3260771)) (node (node (lf 4362346521) (lf 8855301946572114755638) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020456222074355730) (lf 1062957271447494724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 140754200477940) (lf 13423370312))) (node (node (node (lf 1613957) (lf 6862972505321892069400) (lf 1613957) (lf 1613957)) (node (lf 93696104730989123407855638) (lf 123159932829786) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 129749620555784) (lf 139103053766813) (lf 139103053766813)) (lf 8657838145)) (node (node (lf 5570256915) (lf 864776894657495068) (lf 5570256915) (lf 5570256915)) (node (lf 1564855) (lf 945832893937762316) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 97863514914866) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 51131384569869) (lf 16912449580) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646790) (lf 122607492333618) (lf 1646790) (lf 1646790)) (lf 16443662547) (lf 3424633)) (node (node (lf 417827) (lf 8265006138411358617658) (lf 417827) (lf 417827)) (node (lf 134155184259268) (lf 122609640210514) (lf 134155184259268) (lf 134155184259268)) (lf 16846250171) (lf 16912449603))) (node (node (node (lf 2885787659) (lf 7600878297068635340824) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 9150593984532266614870) (lf 1531963) (lf 1531963)) (node (lf 6510321753) (lf 846753702739410956) (lf 6510321753) (lf 6510321753)) (lf 3293443)) (node (node (lf 10268876933) (lf 9298023790048298139676) (lf 10268876933) (lf 10268876933)) (node (lf 1728707) (lf 1004406080929234964) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 6980042808) (lf 16846250187) (lf 16846250187)) (lf 3162443)) (node (node (lf 121508719730829) (lf 12214255668) (lf 121508719730829) (lf 121508719730829)) (node (lf 5302214727) (lf 122609640030264) (lf 5302214727) (lf 5302214727)) (lf 16980549875) (lf 3506559)) (node (node (lf 59927477723179) (lf 9298059838636526469184) (lf 59927477723179) (lf 59927477723179)) (node (lf 999917328870719638) (lf 1099000919389798492) (lf 999917328870719638) (lf 999917328870719638)) (lf 139105067180253) (lf 83572547584016))) (node (node (node (lf 9887652990688889487364) (lf 8043681219631762702360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35738222026781) (lf 122607492284424) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 909808493555810324) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 14429905047) (lf 9298275991627431346204) (lf 14429905047) (lf 14429905047)) (node (lf 127008023060679) (lf 1099000914557960212) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 1062952873401057340) (lf 1957999) (lf 1957999)) (lf 3277145)) (node (node (lf 1269911) (lf 1135017065582231604) (lf 1269911) (lf 1269911)) (node (lf 6510206993) (lf 1004423675799896124) (lf 6510206993) (lf 6510206993)) (lf 16577781975) (lf 1116999920173121560)) (node (node (lf 16174817455) (lf 9150593972437638709312) (lf 16174817455) (lf 16174817455)) (node (lf 12691900403601495359512) (lf 81367618715656) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1056863) (lf 109960827043856)))) (node (node (node (node (lf 1089541) (lf 8264843990133075312664) (lf 1089541) (lf 1089541)) (node (lf 31339638579221) (lf 9298276015816687157320) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 990895278289027080) (lf 68725987057755) (lf 68725987057755)) (lf 1958111)) (node (node (lf 11745222791) (lf 9150666008041444212760) (lf 11745222791) (lf 11745222791)) (node (lf 139100906021021) (lf 134148203995144) (lf 139100906021021) (lf 139100906021021)) (node (lf 1941733) (lf 1062942977796014122) (lf 1941733) (lf 1941733)) (lf 3277107)) (node (node (lf 10537361555) (lf 1116998268757737516) (lf 10537361555) (lf 10537361555)) (node (lf 4899512329) (lf 134148203995174) (lf 4899512329) (lf 4899512329)) (lf 16175194349) (lf 3260777)) (node (node (lf 6510092321) (lf 8855337975369133785142) (lf 6510092321) (lf 6510092321)) (node (lf 14698569875) (lf 1099000917779185732) (lf 14698569875) (lf 14698569875)) (lf 2056315) (lf 1117002671837872200))) (node (node (node (lf 4764917767) (lf 864774695634239512) (lf 4764917767) (lf 4764917767)) (node (lf 1107989974220161174) (lf 131956428636256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353181) (lf 846753699786440716) (lf 16980353181) (lf 16980353181)) (lf 17249050817)) (node (node (lf 12013707411) (lf 1134992876326256668) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601592) (lf 105012756545548) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196222757368004680) (lf 103361072824376) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473729)) (node (node (lf 85837127663781805736230924) (lf 1135039055815114796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12175328513094792527882) (lf 122607492595762) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846315731) (lf 3539321)) (node (node (lf 1400875) (lf 8265042167208377647162) (lf 1400875) (lf 1400875)) (node (lf 134155184144532) (lf 1099000918718709842) (lf 134155184144532) (lf 134155184144532)) (lf 70926889492573) (lf 1117005970372755534))) (node (node (node (lf 10403029131) (lf 102264782405656) (lf 10403029131) (lf 10403029131)) (node (lf 103916399648939) (lf 9298276025712291807322) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095537184) (lf 882782499758440460) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3211529)) (node (node (lf 3691192343) (lf 8265042150715703230492) (lf 3691192343) (lf 3691192343)) (node (lf 11953940559313576148996) (lf 945837291984273428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930605) (lf 1098999263142838328) (lf 68727060930605) (lf 68727060930605)) (lf 3260753)) (node (node (lf 8117414157133615939724) (lf 1080966172666970164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 131405532717255) (lf 14965997624) (lf 131405532717255) (lf 131405532717255)) (lf 16980549861) (lf 900799095143686160)) (node (node (lf 1351139265865949226) (lf 123158187999296) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 53332287348809) (lf 134148204068959) (lf 53332287348809) (lf 53332287348809)) (lf 139104664527069) (lf 7379400270195359711248))) (node (node (node (lf 702640716170477700) (lf 9298059816646293913624) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 68723570860085) (lf 107764957872136) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 846758100785922068) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 31337759285257) (lf 426028) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466157489772093634) (lf 122607492284454) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 8707755023276515573828) (lf 7584210991) (lf 7584210991)) (lf 3178845)) (node (node (lf 1237135) (lf 15033172020) (lf 1237135) (lf 1237135)) (node (lf 7583899665) (lf 1004411581708681284) (lf 7583899665) (lf 7583899665)) (lf 2039929) (lf 13087653934)) (node (node (lf 1974417) (lf 117661166649416) (lf 1974417) (lf 1974417)) (node (lf 67626206978123) (lf 81370839941128) (lf 67626206978123) (lf 67626206978123)) (lf 974959) (lf 9150485859658302554128))))))
set_option maxRecDepth 524288 in
private def p18842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5e22883d6858f0acc163441b889e106a20bc44f082d105622784148833113c20c4d2385aa348a231c44d08c51186226846088cf11342334d4988a235226a7c2b71a9d19de39c86769b07035408646858d0a05aa6c0c6af0ddb1c4437646ad8e721ab26bfc0b31af107ae0f58d7d80ca073a04fc4e709d2122a04dc09f01360072170c2c905c1117e222863708bd119621c846497e72fcc2914d7b8b5a10dc2f546818d8a1a026bbc19f1aed2ff62d7826897e71414281848a97cf0adc075823a8e6f1ce439b41379af62fcc09a813717cd2fce5fe813117e535ee5fc8beb0266307a6bcc2c90056033c66d82e09aef111431b845f0c9e2662135c2b504d535666ac81a102ee0572107c1b7041d35d62d7826a882318ec2084d738c7e0b1a6b8c04f1adf1c84331c7070cc507a604581e884db0ad41364d6d856a16bc1364d6b8246057a6b3c4db00da07426b1c6250a96172a287c493097d142e287850b09150fde1e183f699f706d402b81c688d3191c234495d8fee236403989229037358c680831919f5204640d895d10220fc44ff495d87d20f9c503481b92ba206c1f288708d1f07643474d63864a0c4468448f587e2283a408c8f5127201cc408496b87d20f8c1f38a189037206c3ec8073105d257641087db00e620ca4a9c32509260b8241dc851107625ac4a9825512b925ae124824d12d520ee428884b1076092c41f4d618066036a6afca39148e107c51f4d5b81da0f62171c029092e0b8a347c49709920b240da805700521a3a367c7070d9d35360b681770225351e25185609a6700bc0dc4cdb8da219c635b867086d3113404c8368999b0acc32581b1058d32be3258466993b18fc2f64b5989fe0ac404581e6858718a4155819f051e0b0a3dbc62b05810b7e164849705bd1eb6169845308a20c1a38ec64b0e39019e0f6806701460d3a34ec7410d391c9e49884df14851c7622681b108d1045604c80ae822304440b781148e1f031c1d04237855e08da386c0550d911676155859c8e13009416f434d80c60d32374c12502420d32369c45101e2007408f81888d2f0e041ba88028d131d4434b467b82e60614057465f8e8e19ea32dc0ed022502262d585a909150216042800d01111966031834e8cab018c1a846538b620e7420b465189ae122a327c6c10e221c3a2cec19f0589166601680bb003913962d3811d04b51046281862287f3113421d8464879300d417341638a86031c10c416182c205b40b140e388ea358c27240a7895e010417740558e86197a025ccd7182a1294663832500aa012c66882cd091a127c66c82df0d96194c39384c701c6029c27040e3891a128c66d8c1500aa012c668849f19b212946638325059a0b7c363864f0e261b24328871d190e06cc2568d610a8e12fa053c0e3014d08ce2ce86090b31029e24f8cd9182a1294663832500aa012c66882cd091a0b7c363864f0e261a242518cdb08f6029c64384b5007606f46b082330a56357c10c8cae81c706cc64340a7891a305402a804b19a20b342528cc7064a0b7c36686550e661b24328871d094634cc66d4055804a029a025c0550946336c23e847900960b241678cc719a6127466c83510812103c66a85c10a361edc3d680b78c76179a025c04b014f1294663404b80aa11f423c83510096128c02a8c15064a0b6423e847908ee0d3c19c83b7077e0e2c2088399019227fc0538039007a356a053c2d9182a0c9464e86c70c9e1b4c19c83550d92194432f82ed014e038402740a7982a11f423b8b5b16be2d7466683c9060a0d8437480450cb60624339818b020e013a025c4a319b630541928c9d0d92194432f86c70c9e1b8416c8b5916ba35341fc84091a8e334c2948395071e001407180b70672107421a8433085a23645048a03032618a422f87090e1a029c32c804b0cee041a6a6c05508fa11e41a84c9d891a0b8202acc15091a018c6258021094a331c164832505c21b2c3298667182a018c625806d193a353402a8d669ad317042724d67804202a403b42db85920b6a6b2c4751ac71c943a087129ac30b3426384749abf14a42958cd3018e32ba6aec2c905c5356e1828ccc9ab306840874d5785be13946aac6cb1aa71cd43934d518352044a347c1c70d1e193c36382e29a9f15ec07b823e9a9b076424f8cd89a97126401582e29a9315ec07b83d88e13064c0b5845f0d061d443844d4787f2102466982cf0a5202d41ca466f8e5219ba6a2c03105cd1cf62c886790e221cf203fc06100fd350e22684688b6f16dc13440bb817a02ec0c44d3b897e17c669d86888bdf17bc30385f09a83114c1b446d78e821b5a69fc4a3037134f632786d29a771d0438d4d398e821a3a373c6550dcd0bb625582ec9a6f12fc69ac6510e3934ce25f846f0a991a7e32a869e9a631d0434444f5834601f40ad40f181e203d400e44f189ea11e42784d2f81e603bc00e40e781d2039c00e4d2d8b5a049420b499985560b0a42ec0bf0431214642e899904a6091c428499990ba2664122886c90bb0944121824f10b934ae05f8d298a720862693c16f02ee057a692c88b14820f8c5194d23824204941a84d21892216142a64d1f82e205e40af4d1d9a3a339c1938ce89a3b0c7c18e8c209a3732fc28d8cc09a33280c1c087f69a2f0dec1b88a249a2b03ac08842dd85920b72689c19f0581) (ReplayFast.packedGroup 6 0x36066c083cc8e9f0fa43a7471185161c4229ec5410a7938662d185cc9c2f191c6ab4e158aae157c2854e138c120f6a708c1711a81383e37384749c1b0c842874e0b825a16e420b4e098c72381e2ad8596812b025404b801c9bfb10ec689c6431a251cbe0d8872e9a23190c6a142398ad2039411c474f81c215941e546b38d661d3a2ccc0610b311c9e3938a3e94af295c67085871a21295e2c1858b19c5224e47a889d10f20f9444948f592d623d452b4dd39ba637f2455c41f084a22aa6e9c3ed1ba5381607b83dc9c07107c4114e01833204226fecdfd14220fbc43a4dfd87c20f8c43e4dd387d60f7c44a4d8787de34926c1c39907a9271615a812303112546091826c809301246d847538c66137c2d0841f0b99077621e87531bfa361c04c81f103f6373c700807100f625444f18935033e37146d789c5038209d46c186bb0d2607726e2c1cf0a1237126c3c43d1482361c1ba8a289b0f1d4c522425d833e070413a85a7023a360c12e86b30d751a4603086908d2b374c170469189a6073a0b2c4ff04ea07040f086910d2a1a2435f81e702ca361a3a9c1ff0ea536be14f8dae9bf3067c6c14753901a38040fe81f3033a0ddc6fc84dd09ce147c4a88a2913c624d43a989c5038209d46c186bb0d26077a3a9c5af053e1d4a6fcce0106ee18ec3a38a288ea7048c6b68df90ea6073a700c43d148137f66fe880c9bff048c6ba4dfd94820e045224dfb84861fba6fcc17903d609b234cc5a70d31034606880d7003937de1cc83d89bdb37b409482149beb00ec0de4ded82c637b410b4df389b207426f8c0cb031a04ea6f7c5a10b9919e633c86ae9bdb150420b4deb840a13926f4c0bf0429379e07b83da96b30e6430884168d3307045ac869904b93796089811101ae039a33ac6750271378e303860b1bc310646efc1791a8127262d185a113911d363a6813c8d331acc34c4ddd840608fa6edc1790831376669a87129baf0e646a44dd58cd61b426e9c4bf1ba334d43644dcf834604526e6c1a708c5372e17883649b9306bc2314dc78cee1af41624dc589b635026e1c63d08c1370632384609b7f06bc6d34dbd83fe13c26ddc49f037136e6178832e9b6f07f42784db5933204f46d9c67f0d811b4e03e86d29b63037c0844daf824635b208fc11f01a605726d6c6090c2217b26bdcd7b075a05726d5c5730c4514f629e86229b5300cc0dc4da78c7a11926cac2911b29369626981cc9b47191c1fc4da18c56367e4cc85cd1b3b1ccc35d443d8c7a10f26cdc56901ca0f32342c47b0431020601680808cbf197c342474d8d021d326ccc17102fe04326cbc0eb0481365631589989b27049420c4d9182f202ba203c5a1080d363e0d3843b08c5363609685b90831362e178836b0c320f6a6c4c1911b0f18d44cc4d85835e350a21ec43d1a25078e4cc81e30d2a1afa6c1c637133135a603180869aaf06bc23346758cbe19d2689c1a708cd32be33c86c092a706ac23347b78dce1b323acc17f02251c2e399870a8eaf06ac6a147558d9e1a0a3a9c06d1a811d460b58718834306846c147478a0e148a3a2c2f107b51d0e063854304351d061648d5680cf0b540334739892a35a2232c44d08c91cd60128952882316ac20841e9856207a2397c44d195d1c4615587b68e130b2438442ed85960bb2383c56d0b25082e0db820a858b0aac16241e78562079a0e3c1b5038d07160da81c485d70b2c17542ef85960bba11cc2af047106f60d981bc837706cc0dd433f859a0cfa108c1b7042108360db820c8df70aac68942c185560b0215fc2ab057d0af615582bc8d8b00ac16e4393859e0e4a1c7c2cf071d0e5e167839687230b3c1c84407888e101a361c6c50d851ad636286b48d371b1434d416b8e2205aa33fc7110cfd1ade38886fa8cf31c4433c466b8d6e19aa332c6b70cc91a8635b86a080131c1c004472d8e5e1cb234ac72f0d291a9e39c86a68dd71ce437547338e8e1d12359c7470d651a963a386a48d271d1c34947158ea21c5232bc7510cad1ac63a886b08d531d4435447298e521cca382c7290e091bde39486f68e071cd438146dd8e6a1b72333c7350ccd1bce3a186f28db71d0c36d46878e821a1a326c7410c991b863a086e08c0b1d64302474f8ea6181238cc7570c091c5e3aa86048e2b1d3c30244758e2e11d2389c71508e91a1e38984748d071c6423a416b8d0e05aa32bc68302d5002632b80088c9b1934004425b855a096a12ec2ad04b910162238404879711241e543cd88920f3219ec2cd06790d06166834086770b3419d4395859e0e5222fc19f08bd2ff615a8bfc88d311342344d73856635ca6adc4511ab535d615a8d748b3b18dc2ce46e985aa1ba21a6c2d506991c3e2a1870e8cab0b5432a4d4b8592352a1fcc1a707f1139615684e48cb30b5432c40a78596029a1e4c2d1079135161688d448ca7113c32945b7856a16da696c4371a5907b615c81ec86db114c1b642e785a20b9a209c44f08250d4e16a835286970b541a5436788a60d9a1b2c45306c90dae229836a847b0adc11e4241856e0902137c2b504dd09a615a826884cf0ad413343a185ae0e82182c2d306090f7622883dc87b711441ed43d988a20f6211dc2b7047508fe15b823e860f0b4c183430385a60c0a17fc2d305fd0c061698300869f0b541a7435185aa0d421eac45107a9)) (q (ReplayFast.packedGroup 6 0x2b6a577c49b1a6206e400f803715aa29b45668adb064a00ec25681bd092636946ae434188a2113c1a08aef15c10d0626382cd06821b5c36382e315b63a362508be09d1702fc10d4bc78afe143a577c53707422a560078d3e81232f1c0488e2d1d150246577809102022a52745ce8b012211342288bc707d20fbc5174e8b812203ec306844d08a2186c5e385931a4902467408090963b11dc58e4e8992fe22ec210897c9cfb03041d0847b1b51394624e8be099b712945f0c03703711ce60ec873897a339443684bb7889e114c03684db06a52e5605f88138a72086a362c18302ea0432048c0910b76204c73e844d089e11040978887178e2f441ef83af07660e945ca8aef176e00ac36280b519b502465f0861f0c1a11342918091110e3a161ba88888123114c440408f811e02443264be1911a204c2ef8e7d17a31834226861b178e164c4fc4b679b3a1722561c17502fa39d447d815a909b128c699484b88a2113c73b447f88a2113c22982ff060211fc009835290431084442481d9c5a179a409c813103a2f845b3884304563a14577481d97a21134306861b102616545f08b671042211440e889c908b107c4464821889e183430d88130b2a2f845b3889b103b161c5e3481390262f4473e844d089e211c422841f109a156c42583e1178d204e5e88813103a128c7168e88903b1134227881d094634cc56181331b522bba409cbd11d162d9c0c1861b094634cc5618e2d15de04cc2ad8821048e09044094e8b8c2a18340ba817d1d16057c47d85ec9d170a8414f8b670306186c2ad855f0aae20ec744823f01a6086a744c17502fa34cc0ad4e8788a2113c516841f14693a1630a860d0a8a3a0e73a85e69d03060c0ba811299b7336c06646f38de61b2273ece7d03fe39fe228880508a2114c73f8377144139fe2268451145d39f62268451145e39f4228845306ea288273ec451146137ae0c38175015d1ace2d386b31bd539be31a82be91eb15fc226845107de23d255dcac30926380c55d8e6f1cfa0b8436886c91a6a19945348ac3089a11442298aa7095a00ec25e804f009a0fbc1f48379149539f60128a689cdf39bc5614e7b81820e82737c2c91cde1c84367873514d139e605f8d609cef0b5c3874e75893e36a2739c44f08a639c6268834a9cdf124c55384ad097e380e1928a6882131594070863104aa0b1435e86770dd61cdc08483cd063216426cfc5b9025a09b240fc62b0b42367a40ec81d1c06207a736c6410b3539ae16d8e699ba212f2718c321092638c26c8c16d1b21399e0d78d10917f144c45f434180b20d02337c257043519a633786689ccb086c24281d09cc719042c98e618c32148a6b2cd651cad397e2c183f29cbb134c2794e5b89a613ba72cc05900ed395e28d84e2872b12b401d81ba85db0e5436a82ec99f713240ec8cfa9cab12b46fa4e538656146c25e4e518ce2033a702c57b1c0936d60c88db49c9f08d45b440b9817214c41ca4e4d8202013a108c0070421392e361873e9c9318c42c7873f0d860b12723c03b1bb1085615a82b7042a085c007847b0371391618e80ff1af1390e00780170105390600980829c7f04bc0424e3d801e005c0434e3b80760c7c6ec4e39856a0adc45b4e37856a0adc6f44e3588f61214279454f8b0a153a39cc4c90e710d061fd83409c670ae415982009adf01346b784bc9c63162c25f4e2f9c5e00940108aac9c5f29fc0148a669c57263c12689d49c4f015c02c8b2703a62e026ecc02505c21c340264ad381662b4a6d2c0250da21b243328d35009e09342874d878cca013a483c24d04aa241a58ec47f09e513ae23f84ea962f11dc23f84ee960b16144c14b01890a158257ec05700ed2be636782e083a70ad415c84db00da074a565cdd9097d2a96264868694df27e45178d8711050cfe265833e93f30f0469283e107d2221a48fc491044e247a36ac6e70da925b61f18a5a8127112c049816a8fa71f4412587d2923f14ac48f496189a21952175c4ab05d510262048654923f160c2a7490f89a213aa45fc5bb09d522d64fc824d132d228e48f8249121d20fe15a82b91b4920f62528d32839b073456588a3160a22d40c082b502e60acc537810b160203fc41f883d04ea2092451c1cd1146060415a860f02e605ec15b861d0566389c45f810b16020a8c41d815b0bc6165245fc617056a183c1598d330546128c0ab85e691470ad415988a3054a228c47d8aa515960ad40b9817b05662c140ac81311c5222d615a82b7117d228e56582b5056e22d458288a3117f08b41118b1d15fa22de29c8216914723ec5528acb116a2c14098817302f6056415988a3116d22d647d82b502e605ec15985e51c55228e47d82b502e605ec58288bf02b222d413a88a291f7127c69948bf856a09dc14688fa839b00cc0e68dbb162d07360e68e2d163a0adc15a8de915fa185c30782b309ba2be458285e9044a170c4b688bf04ee258257cc1cd056a0acc15141cd9c5a0adc15a8de915fa00cc30b860f05720acc0dc8479093e073458b8af91c5e05542f382a49c5f137458e8617056a183c58285e9044a170c12c896080f3015c03c4e2d806634fa715c15b054538a645b88b504f222fa713c2b505660a92712c0610395388e29880b9072538860c081730225387e08180ce9c3b2554420824912c5386e307861d0b2d) (ReplayFast.packedGroup 6 0x16146d289b080ff18540be815105520a9c0fd808100fe005c10c826e836f183430d80331a7e165404881b704ae198c156828516ea2efc5658228850b113c22983fb050a0d345b942858122187c3068b0517ca2eb45db8285166508a61148982855b2d345ab82ad07f62d52156cb6b0122187c3068bb7164a0a1629181d70a3624fa12bc1750c1a0b1c227893d14be27cc12b8b4d050e262212bc1830c36113c1258241135507a60308086836f11340ba817d089e2b24554815f0b0a298452f842111ed046612780e3820e32bc160407980ee015c04886150c1a11442278453154611645798ae9091e01e457b85e70b820d3456e82cd098e1ed43dc8a3d07f62b843878ad10a5611d43948d2115a901e602b884d154501de02b8e7511f62a8a02bc3411ce6015c57280571cfe0d0404886150c1a186c03b8af70b26160c03c8ae90bce17045244079976e2b3c26481b508b2123c16a807907460f1c57082cf08b501e6228844f15b60ef416482e30e1e1b1c0db8ad080ef0d0402b80911cfe01dc1d28ae1059e2edc56784c903b2123c1d78adb159a0b8a03bce7f00ae2ba4048861f0c1a1134291851b08ae28fa02bc0911cfe123c1a08bb71d22038c1d3835300ae2ca41ae8b87036a076426482cf1ac9015e04883411cfe3a4407181e900ae2edc1d98b33091e00a419082e10d9234d42c1851b0985015e0488e7f091e00a41a08e9101c607a419082e10d96354c368866b0d8e34e41648353083a1834221861b089e06d402b81d909920ecc25a8cfb00ee1d0403c84e30d0e164c156825713920464142818f0a2a1464254813b0d0218121a9c1e9074e123c5db84710a4a0d4c014832105c21b1c69c846f0a5214c41d98b4b166602fc3378cfa88df123c01482e10d96354c5db8b2b03b2395a0f4c3a703d22ec429483b317990d4e1d38b870a520ecc5cf41e997162edc59682c9091e06d426482e30d8e1a1c2568b10838b374428740e39d2202445db8ba301c62cb45948029091e07a42568afa81c72e8c7488091091e2edc0da80e308e611bc2928e7d0e7207141a98b8b170e2e6438d84bf06120c5c23f8b7e86a7149473e846f091e00a40f48bb10a622cfc5ca82570d1d07a61908a9b1c1907165e688ab17ad038e5d18e910122123c30a860d0c3607142f3859301c61d542a68e8e81c713240ec81b5091e0d745c78b9f0b821f2c07141c5899206d424783531cfa07145c3835d0e260b3c5cc847f0e360c2425f41c58992076402b848f088600a469b84a7095212b47478b1106420b843a0868f0d8e1b442df85bd055a34e43358605038a2bf434d81e886a713240da848f089e114c24084850a6e0d4c00987ad0e2634dc25684ab161534de24787548e272e1c1ae8b8b16fe0b3c38983171a6d1d5616484c9036a1d5239cc4c9036a123c6aa82c90e723a3c5d985290eab1d541714d55899207640da848f170e0d746aa8b8e97473a445d14d55859e170429480e2959b2b343654ba3976e02445d18583165a2e2c5e1873985921ce46aa82e297472edc0488e95165a2e2c5e681d900523a64184830f08fe2e8a74cc4c90afe123c3a084b50b7614946a34e958122162c5b08091176e38b445544b5899206d424782c905c21b1c36586871aa612d427148ab891e2e7c599802906420b840ec84c90da21d043358079025e22aa748c4a51b5139fe1a08af3089e114c1a584791b512e662648d390d0e33ec298852904ae2cf45ca8b9e959b354c72b48ab889a113c21188ab12752a6e6e882e092db0c943844341959a0d044b68e9515352c161148b04953739fc1d880911d222e646ae8b6b0d8e34c458d8a9b1caa12b401d8e97864a369274acacd00e2024430f81870c1a11340ba84530a36148c5138a3f06ee02bc4054e7f876239fa748c493092238b45cf4e7f805200845414acd9cea25b2565cbbf0b0a2d5a506c19f0c6e0b14327845e836f06dc34385310a562b841d28af692db01c40c38183089a05d45368ae5021a02bc05487d71cfe0f8c404445b88b20ebc57b8ae50a52160c565440180763a421c6c32514d90d06038817502fa0d041c68ae902b6100222cc4ad1599100657b80910c1a113430d8ae50b26160c22c88f1084229021e3c32d14d90f16471842114310e361a0838d12da0f141e383ab0c1a186c2c98401089a114422c8d251482035421088f088b3113c51d4401889e2ec41fd8a3a878f0e341a0896d078a0eac04883c70b062ec41fd8071030e05d42278a8b015e02a440343c7889a113c5e68bbf07f628dc228844f07c228b21e2c091175a0f1c1e2858317490f1e306861b0b250f165d2844d08ae29021aec4ad16110d6e22684510886113c2298a0d1432285c508835d06b6116c22c840107fe0f1c1e2875092db0d044b64e91815237622a6c49308de12b459080291aba1b34394854d0b8239d458d4e7d88a2113c73d496d876e198e228844f1cf90e361a08091174e2f5c02c84911d1e3a441c68b8f1aba1b2469a8bc30b0638321c6c09117ae1244306861b07562ecc2c98bc30b060e341968a8e871b3a3c166844d089e3a4c5898a8f036600ec25f871b0e421934331838d12da013a749c45114653a460108a8e9d1f12b45894aef89a613b21a0ce2d15d22b741a08af301222bbc3638ae906822bcc04882cd093606e401b8a6d0e6a))) (q (q (ReplayFast.packedGroup 6 0x1d0626f8a08825b04b4137470d8e1a014a39ec5670e7a0122130c26104351ce633b86ad0e6e12d408382270b1d1cd62b380df0ea11ca602f8145010d1c4e12588268e1f055c1df46fb820e05a409c469b86320c9467f464f88be193c296468f8e1a1c22342c061010519f649b891304f22462337c0c3043119ae13689510256021a331c025064a00ec1ca8285850a01320acc1a302b1196e73482e08a9f12442a745f1891e394a084c3e5021116fe2478e568093065402440678572019a2dec4ad1c6116960148d5c81270ac4049458981e609022a6c28d1b11150e0c88d948a6306ac32d42e385920b8a296c6370df5149e2278d2c8a3300fc58a4515854a0aa4091826e8a1f124c4b644e3806235a225dc57b1bcd12a621a84a8896b159c11b44a98732129e092841686030114180447f903630bc1858c288087010c0c4447588ea20241b98a2488eb0df41b7880288e711cc1be837b101511ce404837f147d11be239847508de0c4c615447588ea11ce18f847288eb11bc613447386560c5467e446f863a0c2c618445b88a602640c443f7832e041a1e2c77109150e4e0c8819b032e1f32118c20504610d6e284848a86b3184c6a043578c72164a177c1a5058d0b2e125824911390a9e295820e8473114422784211459064e22888e882630ba419b40cd8a6e0e82047c5390ac100fe5888131007e2c241538076807f01dc1ab8493026203f418b8a6505960ab422684510886114c17086c70da21b343648d3d0dc219c439486f71a6a0d6c589845b04722c3c1e1839307221e645058a0f05de14b42d2808f007e0f1418b80cd07ee162408d819302d60d6438c423988a2113c16b870f074a08e21e2c13101fa0c5c156844d08a2114c47a84bb078a282c1ba8a0e878b1834226861b078625ac58783a50b250d6e1ab80fd062e124c17086c71a7a0ab41ad82ef007a29c21adc41d06ae03f418b849305c21b4433880c905b204c4228844f07862c3c16b870f15fe0efc059884d083a0324226817502fa2a9c0ad813311be0f8c066413181fa0ba4098832e86af00ac03b423995fe247c590413181fa183430d823902622c4a11cc35b161a08e407e4131875e164c09883a306ae3a4a1adc0fd05960ba41568bb715f606d403f8aa700ae0d6c7398b1b091e132419783af07462c8458780b5078614a4707839286b701fc553805701922c4c226817502fa01fc553815b0266115c47642a781fa0c5c064860d089a11440ba817d0c36113c1ad8b13054e2c3403f8aa702b604cc46d88df11ba0f8420f83c51c0e23921adc0fd062e1834228861b075e164c0988a1107460d5e1e18b0e854f03f418b8a65019211440ba817d16260d5c59082a707522a9c0ad8b0f02660f0c46d4357862e183430d85450b06164c1ad42a780fe2c341d78b1304731134229835708ae2892098cb210b062c4207ec0fd09262c242468be081fb336c538807700462c2416487350da219c407e8b0f0262128c1d28b1116260404239413181fa2c3c58482c914e21cd4366872908ea2c8207ecb09059229c439a86cd0e5201dc22d823915fe04c4590891f01f904c62378b09059229c439a86d10cca19c403b845b00462c4408080cd02621204153423996120b2453887350da219c403b845b004608e429c813108fe0332098ca7100ee2c2419282c90e6a1b4433884a709461b2469a8023019611cc58984a9160e04c44268aa6895329c419282ad0bc62f1c6a344a788b611fc6bc4239964229c403b823908ff03fc5814239961229c4192807708b635e41158b0281fb0b2439a86c70dc21a7419282271c8a35e407e823888eb01dc228844f05ae1c3c57f891f162111ce22d80cd026634cc553446f96120b2453887350d9234d4192807701920ab40c1844d08a205d42298b11021a0cd4080887510e621e41f08375097508e6298820f072608e42b48d8088b702d4059845b161e150c57f445b88a2113c05880b507422c3a22cc0b51c3d0f1e1d083bc871b156c154435d80aa19b21a9c0c900ed0d063658d5309c10ab603b818302ea032408784ad16222c0c081861b0c1a166c2c5844d08a227e444a42a788a2114c17f87ad061200e402742859a62197212bc03b097e17c40dd422980c2073a09fc5130b7613c203fc44f08a60d3203bc07f109a0244114807f00ee015c306861b0b2a2bdc56a858509221164017841d089a11442278453069a2b7416688fb15e6131c12b827102ae021c0308acf036a0a1456d838d146623c452082db032604fc74086c70cfa349444580790dd60384294852707950a1625283a305ce2b84184845a84af2bcc57b86150c1a2b5c2f485c3149108a603b807f02a600bc0c18175010e005c08980da80ff01dc02b807f1545020636382da80ff2aec1d88ab080f306d42478aa480ef1854306807700f2207403c807700ae020403f8abd158a17047168ac880ff060c30d8241006618340ba8d3f1b5211ec114803300fd08a6163822917ca2f5c2e38b7c8453095c2e085c5158a08a45bd4257957a2f4c2e18b7704530544154408180f200cc03b80570122183430d8d3f0b2a02045eb8b610b0a2d840c1861b04822c4c4d88235168206de05f86851b510206306861b006634fc2ca8091030606dc6d4848d08f61294120807f15922ac45538a691c0612b401d87091552) (ReplayFast.packedGroup 6 0x2bfc5ce83b101722f8c2928aff173a0eac0588e0b088e111451b8dc1147102c605c80b0917f2bf454f40b197962f8c225844501622f7c28d8327140a27f450186e58c8e1d1a058caff173a0eac5f186e50dc602c2372c3090896111436d83830a4b146c5ef40b997aa2bfc5ce82d1088e112424e84d107920c241d58bbd01720e3c292848b0dca382c05846e5888e11241a58a2d05f615dc1ea40b181622ef205cc44b088e111437186e50db61c0c1c188bf084d02c6223844907220e3c05c80b10a4a086c5a44aff953e2f7c5b6850f15ee2c7a57ec32917952bee010804c95ef12b401d86c71d2e34c46fa47db8fb6280c1bb89fc885f10bc3974ae9856e15c4311473d87e21cf240dc3f110352b96708846295c306ac2314add9946329418c8c048a7f15dc1ed426384c637ca29dc53f0a76188a1c4c38915931b743654a0d8a6a14cc3114999831e0a64039813c8e9f16bc137452f83360ff6147899887ef2d7c5ad818885db18dc0cf82c50d7a1cdc2b2859101c22b2425c82550aca18dc0cf844505560dd428b8a0d058a1af435c86770dd61c541fb83cd0e9e14bc1fe80b5007a0bb2564c25515912b462b6856b091501260cd82491b8e0122567c43908c1164e2b785928e0f18e42ad870710f60d5c291856b013d2b362b7874585e21d140bf836a95971af42ce4ac99c0232bc2ce43cd81c20fa41e6455385e20cda201c6390bcd0f2e12a859c80a7140415884470d7a1b0435c86eb01261c5420183ca80a3154c1ab400180a600040284abb8c8611824fcc2ff13f22ac62598622954f190c23340cd877e03341dc4929954a23f448b828b12512a965528963051e25da552c287052a275a275c47709d51d360c7829900e61d32551c6130c0e148a4fdc4390e5d18ce0d58d10862718cc31489fa86170c4c664830b199d0e6e2b9839a8ceb093433a48f58ae623d2232c1ab08c922ae2d688aa923f15cc48f47e78af61f9a530c29f1bfd0dbe5308d1706de289a54dc2f10975298668b8a3e93d305dc20b48ad915a273618d8329182526de0d78114915b30541958cd6914722b445149b397d20c94624491b97de0c3c5fa4109832e0422219c9e914090cfe02d833e878f10cc1e3491194c2281a469cc81063e2ffa462c8c5180a0c7460448c58656273242bc24b10ad229e24784971a011c3638480250e19228e45388d284ef09dc4678917050226ca414c8a31051229e4db8281123509de453828d04ee2442453c8a704ea23124c9c24d13251c4e451871310650c4e18e83131989216649a83ef10591fd614089b485970b2c3fa825510b127d631a82c493d30dd44fe49d3862231824e6c31f1949209e41389d306f60dd44e649d393a60dbc4f4482793ea209c4e84a71893a0ce2534c9df13c20dec4e5491587de0fc44e848c98e5a1472456c915119209d44564915851a09dc48a412b97fa04ac6ba4a6582de05fc0574a6187de21c252fc4b90a39287616982d10661267e2d0811b084610123fac2cb1359023e24d808e84b712d40b4825a8fdf0fc40244041808206f23f6c4390bd509f613e827f11ad1f7614482730fb910c62188d928ce319c439147e5933e27923d6c7e50f5a1fd23f2c7ed04a2092c3f247ed9bf6260a3edc4750fed1f3e3e78d428fa71f6c3e98255049a1fb23edc7f50fb609243f746fb831a032c37d49398c3224e41ad4a1181820eda507c743172a0ee246dc6130c32236a4dcc20513450b0631882c091ab10844ee44d589aa25a44dc827d11a922d642d824b10d521ce43988b49417291c21288ee93f312c417f40478026002c697804693e7330c63982271959237646e88869127374c44948cd84e60a2414588cc93cf12b464a479f892637623cec79f0f3a279c1f0879a8f3f1e7c3e349e787d61e724b6c25113411f0e318863514391e7e3e183df0f3d1e763e083e50f39257e4f089df06ea2762465c4971bb122f60c8828912da36cc09c44d589aa22f413b895e89ab0a2413988ca869f13541a749c98a72351a02fc05f00ba0622034c069031126c616b82d1076d26be1928bf0935710bc70b497d883e25f24cfc42313b9225e1f288969313137c4c2473981be159c39c40eb81d635424b6c19105120b024b5c24f130504ae09581ce87370e6c1ec415582aa179a49fc02d01b524f626684ee92730bc447a435b8a1a0d6a071c24f01c5229614b88a481c7065c065828901c5242648b82491211241e16b82d307a9228e48388a28efb1df4245491f8736356a47ac39b07a9237e0d5846891bb280c1f88a4091b7106c0bb83dc904b09541288824915710dc6c946b3888e1aca44ec1b108d1225607283ca90f7182c30c85928d670abc3594879853a086a43ac16d082d21ce12a8249135d116e0d1845a8c9f1094148864e8ceb037c25a41078196041a1e6c5650799041e0c68675020d02ee05d80f8904f0dc44f3481d87da0fbc4ea481b8ace09342c8480387ce24e22e3c5c70b86337a3f3c0f704811f4661c8d070622342a2f6c29f0bd91f3e0b783da8f9b05bc6a14261818a09823a6c11b0e9a37ba3e5c8711396095450347ad8fda091c3f3479993a6267c124887a8ee31dc43cc87cf048e1f423ccc24d04a61f923b8c7ef130609143ed47558eaa260c4ad824d10911d563aa8253048e216a3aac9af048a227a3a8c4df13c9)) (q (ReplayFast.packedGroup 6 0xdac1a1817f0a7e122a1acc17702fe0d6420d43db80022f145498329071f1114501436182f20d8420d4007888a001c1dd434787ae0f540bf861906d5007e126873c800f11c42258447144613141ed83d902de350c323860b02fe241c1ea83f3000204fc003844705e235042148bb5071e1b9c366890f17b614ec1a380f1003e10546a289b6882b000420a82df172514ee32a89b6898b182430c8d4302e214ec6a084c48a770f6c3048d4302de0f5c1698d850aee15cc30c813f088e122c26884c505e2148c21443db87b611c6223844914590fce31e8ace87b7112c1f983c907b60bc423843db87b6118c1d1833087b7112c223816f02e20f6c30c853a87e70f2422383f30c8e10a40d7846307461054500453b86d6288a20ac00108290fce1e483f305ae04fc2238443089236146a1842902e61314283853b1a820dac51683cf05f619443114525888e2802262c44b08e3111c51144299402201c1bf8a38882b2f1418d8b9287e705c46a18647088e0fcc500844b088e0dfc5118099100d0fce2238a38879311141ddc447146d0d9e1b283670c320e460bf83dc87070d941b386131bb50da620984150c26377a19ec8db06c90b6e2d885b5091502f62838d40810302641b5405d8892111451740318c320d7c1ee400180621bfc000851b000e112c222805d175e0e3c37186db07050176003858300ba0002018c001000e00c42c1832700bb146c24885ab0dee1c7c2614031800e00040408b8900ba2ae405e8007000202045c480310a3604fc225844507221c0436d838306120b9a02eca89000e00040408b8900ba1b7c3828391017b0e8c5e0408189220c74379405d88961114195833c80031bfc04082db0002001c02e83a307e616ac37886e1071e23ec55b40b98142007202ec2d1027e001c1f985830b561bc4370838f00ba0eec55b8525006a0f2421484c501720bd4179848b0b62194c20980bd00d6007205cc4710cb2104c20a861102ee0f6202ec00707e616ac3788d3d0172160c168813f075601741b48ab280bb0b440188d45066e10a41cf839d073211c417a835b00ba0072238c44b089211145268abb149510a6225844712c222fc230860b0c862b9452843f391f62ae2000c6ff01020b6c09f80070896111401b82e7066e10a400085ab17822a241f980a907560e145d784710db10006214813f006e0b9c19b80070df219942a783ab07e62a345738bc1015200022a7c6f10dc20e3c37a86dd0896111419e8a848853001c20e83b1074610a4054854f0b561bc437c86e10cca0e3c56f8001820200022a7cae3175e14a41c786e10e62153c5ae45259a7a1b8405c838f1741131626784d1082510a65448a8d0b560e8c378847115090fce168813f083a0da62258447089211141dd836907e628bc5108a2d08c20bcc1ce8de30813134424543f38896111c178839914450da6223844908110cf6054838485b72f2454c80070dfe1124222858307e6020437886e1071e2ee437c83ab15e219940118101009e00ec58c40818dfe0da4040800709220b6a19dc51f0c45020609f800708961124222833d085214941c28383014a144c277893d098a134419d8085010201cc4ae88e71b9623a219dc447088a10f44558a36810312442258447156a0cec36b80808a4b124429242eb80c60baa214c0070922112c22284f10a2610a21b4c33906d122fe22584470892111452982f1149d1ede6df84f086d32e5c37f836911f62aba381c1ff01090da609f84451406112c2238703099e133426889fd14020da4218895c8e07111c27784f3087a28044d5895c8a9f08ac2a746ff864e0cac544413f894a04fa213c6410b2510264ff839914010e5e1d88aec827f127c09f433d8896112449689231b7224aa09fc13f067a001c1fa844b088a2e5c21383970db20e0c28d8b92872f11e436b86e1072e2e0c20486fe884f0cf4557833d000e0fd4222844b084e0e1436f86f7172616ac5c446ff871e2e122d5c449088a397a213c33d084d04fe19e813f1725109e0548a80827f0cf40038b8d07ea112c2238449088a16ac5cb8b890b060fcc37a86dd0e060e0c09f84268b57112c222851b07061b7c382839085b70b6c2d546f38a4a112c222851b07050cf624f800707ea0cf424686ff05b71124222858305b61bcc1f946ff891a16ae225844505b61b2436d83830a362f22214c52507050cf600383f5091a111c2228a93067a2f3c38485ab0d9a02940548705158238fc214433d891a0fd401286ff176a112422283a715da0b8436686f7067a2f1237fc2e10f6e0e3a2d5c44b088a0e14292cac905b50e3e294844708920e3a1c8c447088a0e42238c529088e1124370838e87eb0fd45c4832915010fd618f831b15110e462e0842685d707fc04140b18892111408083f501621b843784007953e2f7c0038af5117e0bac36f86f70721017602e80631a810e5e2258447098e0cea1c8c449088a2f2c19ec10107e90bae57f8b9d117e112c2238449088a0e0c1c285130a3602940548be3158e127404284f109de363c2d58a37095228ba05cc44b08920baa058c447089202d41c84007917e2bfc5ce80b11756001c36c844b088a0e1454f8aff173a0ec45ea80b11756001c37f8447088a10a409780a50152021456340078896111c22486d70dc20cec19e8471000e0e5c1d58bbc8163) (ReplayFast.packedGroup 6 0x42c004820b041a02cc2958ad91c5a2e6a004c009169e085459d8221109a2e6a085c009039a2e44256821516762d3c11a8a7f007606f4345869f030221345cd8221054d00260e68b91095a085459d8b4f046a29fc01d81bd0d1a042c0d982b7155a38bc713815503020024166877b170207040e98b26830307345c8821516762d3c53f8207041202cc56c8e2d17361614248832b00fd05565568e271c5e07345c884ad042a2cec5a7823514fe00ec0de868d03660ad430782b70c3a1e1400480b315b238b45cd85950b0a2632085c1cd0c2e0ad430782b705720acc5a7820f042a2cec11a894511f209d45b8810b1cea38b415281550545042e53f8b4f030205cc15b82b915b2042c07f8834841f2d3c0e68181056a05cc15b82b90566250c4a3823504922cec41b8e37021506ee1248830827f242c48c824b126902e625684bc81630aec389407f895a08d425f871b1a621a740de8005041d016e54782c100ee008c09f80b101220ab405c807f174e2c4c5b082cd036603fc027865d0cca34c432687230376016c2f881e5165e1a445e942c199b62af4054813f012202e43cf8b8e84b70d7402741678cd2033a09fc03b162502e65e18329151d02c605a80b31682212c5d9406b893a243a02ec247040a168c2a5805d0d4608ba02ec6a90d62096a018c5c90bf61472003c55d0aaa122a000c0010896111c511844908960004003803107322882018c0b102da10b420b860708c1001e2258445144a0006018806b0002001c09f8129071d00c60038609027e241c02e80b90062182c303839909160d0c16d413f88921114517800180ba001c325863d0c8e112409f82e51462276c51a842d000215142fe81670bee11245708dcd110623a412a829105ee2d9c16042e5827e001c3218449146504fe02e82e5000d017600386090002111c02e82f3067a11c409f864b0c120bd4094887704aa273a19ec445088e001c02e82f30892294c3048001067a22646ad83ad02210cf6222844704a6261a179c007088e112422282f314a60cf40948a12867b0bcc02e8007088e11141a3833d14ba18fc31d89ef05ee296219ec34700ba0d2439f86c305e6111c0b3844506b20cf44f74359800e111c222864914b2137c49d434780ba0d2439d872d05e6001c301844702ce17dc222834714be29621a3c63b0c9229741a389ee869300042a286010bee163c193858c868f1cfc361833d8e22261a179c471000e191c22382f3067a04a450a433d800e1824000813f87ea0ea41d7813f07b10bce003844702520bcc50042f78002151430081670bee146c17b42f3800e192c02e80010a8a180422381670bee12e42c6873f0d860b144ee405d800e0f24325805d05e61824223864313e20bd44b5889a85eb03b40d58ae1021e0e9c6ad405d800e0174179c44708921114529864314a9017602e80070c16111c2228a5b159a284c5b2832716b9017600384470c8628ea018c05d08e2001c179805d000214dc305860900620bc41ec816f08c6000422383af07ea2802179c445077601760008537000e181c02e841702da05dc2318449088a0e6c517405d800e0004222842d076610d42aa805d123e04a4476888712fe23740658ae285b70d941b08d4080630e441b5400780020e0c1cb803105b614dc299800706ce0bc4179835907b10bce0008447088a0d24509400780020b6c29b83970886001c1af834685b70e5c1c18001088a0b6c250806b1b72280a16dc39705e60bd422182da85eb0b5c16a82d306790b6e1ad80b9082a0b6c24583431a82061417a862285e700c41cb83830002111c22283a5075e0d1c17883f5142501ae00084a107e900c61c18445088e28dc1cb803107320da2018c397070600c40bc836316b20bca018c343072e0e0c000806b0062184c29a836b05e20b540008445091612841ed4031888600041cb803100d60d0c16a848b09420f72018c537082e05dc0bd803114190f761cb8383088a0e6420b817700620dac17883db87ea280a1cec2db09160d0c20c439780ba0e0e2308383085a11c21c1c4611a8605bc0b883831b1610b4292438388c200041a4c3af07e90bee0b9846685ef0b14725858c85eb18441e7836085e702640c2817f0886188c17982d305f60bc4000844505b6126c291847314050bce1ee840f06c901ae28682fb06d500d616a849b0811001e50685370a6606041ec4001800e000401a806b0002001c172c609085a37dc09fc16f08c504a630586090e8902e624082fb082902c6216846280d7112c2248a2100d60004003813f089210b44d8846108c6378c323816d02e206bc1a1865306d62014518848b06fe0bcc4ff406b8002001c3058035885a1182000c42900d60f6c003813f05a2000401a82f5073e0e74172801d06b60d1404e8d40806b0b441cf839d05ca0e8c1ad838306d60d1405c400180d60f6c09f8001000e0b441848bc5066e2a4c5da80b105ea0bcc57682db076200d41b48417068a04a2035c3db000e000409f844b0892111452587bd085201ac184839905ca0d2417b82db178a2a4c5da841301620e5a035c429089611143de844914960f6c1848007000204fc1cc82e506920be417b82db178a2a4c5da80b115da0ec420b806b025304a400e442986720f6a1a4c39911ea360c1eb86110aee05dc078848b0692106a20ac35b06ca)))) (q (q (q (ReplayFast.packedGroup 6 0x113c22987271abe14ec26f853f86ea28aa29dc92f083e24da29bc97f13020dd44bc453586ea23bc2108a38890b121423d84ee8a5f113422784531446289421088e6826b11342278a3711da0fec09a8b748a5723b4473837511dd03f624e84ee807b00ec01e80fc8a4b002c72042398472064a06dc0db0a4512562b488948677148419d41c78a5612542e184c90aa21cc469c869d038d14364be897e8a170c14237410d81c20462073c1711a850116073810c8087011402144c388461d3221bc1a50c7e0a840928527086e35ea260c0a1003912d6216846702de37da235c4c308d61302258c0231c9900462588ab0800f0044003439d80220e72245c0110da512260088ad0890f00443834483802224e2023c011008d0d6e008835a88fb004470a409580220252068c01101a111d6008859888e30044285446d8022379204fc011013d0226008808888bf004469740e78022039a078c01101e10076008801c8897004424544499b3a0db2223c6410e8d111618e835885bb00a416e443b88ea1f6a074c0e91aa101462b58050862718dc189426380c2098a04dc0110135106e1238738883309343f74415823a1a6217ac0991a8109ce139824305e9103622485650e29102611e823b0c1205bc16343c98ab608ca1e2c74f05450f06315852e8727066c4fa436d8ba217cc2e7404186221264012823500822be434643418ab618441ab40158246005413642d7802219045f942d588da0d02169c1290e8d0b461c982bc858319042ca4237864a329a118c57104810836045865f1331013e012804e83eb18442f5401f8c5a12e400f4177832e27d206ec629051e117c3858dee81b713746d0401b8c7a355a00ac60705dd0046206801b05a2004416b8015041a10241dc80c901b600541068415088a0834204841505a60b5c70280150912006c1688219076e29842a280dd085220ea06ec2c105a60b5c10683d702de0054483860908ce102430c82d502fe0db40bb8611082603742b184151c0a0f043bb878b0f8a260c3c78199023a081411b86af0d56024c3528781046209cc0fa43c185820b4c16b820d07ae05bc00a89070c12119c204861905aa05fc1b681770896184420980dd0ac638141f7862f0ece1dcc3b28769055e169c10284b50d561ab435287170462140413981f50ec50b0616982d7041a0f5c0b78015120e182423380dd081210547028489003611f424382d1090600443ba87c70f1209341db83b90a8a032469582c10f92036c3c18a610f1a081425a86ab0d4a08c413d877c8583005416b82d1041a10541db848908fa16ec2b0420d802a083429282c107ba1eaa160c20d0a6e0b5c00a82d1076e122423e81ab154e369c2b0420d802a0b0410687c1078210f468984448783005420c420d802a106400a83c1041a10f422243c1802a344c3d542c185a20b4c1e0832f05810f06244847d090e120c1ef83ed07890b063cd83e30ed508363ba83e90f8d05de3de84710edd006614882c0802b00540bb83c10a69005650e8177002a1e5c1f286330f65005650e801b002a0064008879707ce08320bbc7a5082a10240bb843b0036005400c80110a7608320bbc2d3120e0b5416b83d702ee184420d812f0a7e1104204801b002a0064008820d0a1a063416989070c320b5416b83d702fe0db40bb861108360abc0b78609082a1ecc3d387a30f72111c08d86250b4211a46c287af0ec20f2404687348a7f10e4204801b002a0064008820d082a14ee3d583ef0f6514de50e879c8a6b1eac292c2d105a61e941ef83310f2d10ee21d87788a1b0b4c16b8e050f0d136e2b885968277064408d813a89b3168431585ca89af1b1c2d244cd8bbe13ca206c2d105a611fc20644c59882076c64644a195ee143a23bc5711cd9103650e8796879313fc27e877f07921e8a027c68f009d0106257804083eb10340fa879088e30fbc1f187bf082a1eea232c0df055e197c6f84445891211f416882d70ac20eda214c1a5054235ca206c1ef0819106600d82d100220b5c06d83b8882b15bc483440d83e61d6c1e4879306f21e52204c2d305ae0fd607683d687bb06ac55343db8c7a11921e4c51105a60b54051836c877705dc0b7815c8767126c27743a98bba175c311439b87360fc41f58846873725cc1f78840870f2b241c34397899a133c31143918bb217741df438f90b224c21b4c47916010d8e1b18369049209144b443838c32182c2cd420f8c8a083a1b4c849048621aa1b3c84d0e1d0d8e4ad885b049e265a1b0c4d904d50d76259856f060d0d6601482e0869338b411943478052084624984ad0cb5071e12c8211038d0886076856f07b101fe295822100fd071619281c50a1d0cf61788080839f135c206835080db01b426d81ce85ef09246d842eb89a20bac277427d9c52233413e88c285eb081465642f388a236aa172c873113d0b6e4438e8511010b06315811b084636d2153c5af193909fe01d8279892601a61928dd880bb09fc02e406583960194034420f8ae2166a106c76d00390826104896b1115082612882551085081e350872283a7218c4c8824512c902ee05d8188837b00a41708dd500e906060c0893704f2244a0c0c28f04ea271a058c0b11051055623b8304821724644128934806f00dc25282e68013073410a8b3b172229fc5a784ad007608d40de868b0d3e) (ReplayFast.packedGroup 6 0x114401c8b371cee2d5c0538b6f0a520b3c2298091055a1244064810f1a662aa409c8b25036a01e45b58e7116aa336c2658b510d0e135a03cc1a1014e2dbc156844f08a200e459b8e7716ae14a4167807903b2132439285be8273097c0dc82a5001a07bc0e5410f8342113c2288039166e39dc5ab80a716de336c5a8805300b617945b580c901220ab429482cf1a662aa417186c700f22c9412f81b9001a003c73240c9814e06845b78039166e0324029805b0bca2dac2dd84790122113c2288e7716ae01dc2528b5109220ab429482cf089a113c229834b16aa131c6a586c70d961a1c6a987a10f520dd427040c988f2014c02d849f094a03240ab81a115522d445b580a716de024424882ad0c3618342ca844f08a200e459b8e7716ae14a4167845306962d542d284c70d9e1a0c3da854b0f610326227805300b6113422040a7834200e459b85390c36060c1208138807300e41118076807306845a681f901220684029805b044e2dbc1d28b57030e060c0ba817d007e00e45a980a707ed00e60d0884d1552009c25181a100a6016c2f180c9030e060c306844d08a205d40be861b08a6043c1fb859b0ac20ebc449848116a20c24183849305c229ec04980391b0e1b42053c317014d07e60d0835315a9068628c8077045602440d08cdb173e128455041a18c36060c1208077043e0d4c048805300b618340ba810f0b36214416383af0bc6272453b84a1167905ae44983f682732a5410c4135844e35fa08ec11d00560094536411d95b6008c5414119820635e2053c3c3014e1b54711410d848a2652053c3c3014d041e1958a82820307c434840e59a9600ac5e840938202040c53d4057832e0432029c44d00a6015c4bf408d8492268a02bc0570232187c306852280af014c08c808d0936015c049811d089a041c07289a2823b18540be8a611cba09ba083c1830c3608fa072c44d1262270413d8205167217840fe82a48127015c046844d00a624c430a818302fa186c2a788ed0bc20a4c59c826b138208fc4dc4057811a11340298931023218540be809301922e5469581f301ca153c47685e10526015c13686911555039608c844f08a639c42268053146e11441fd80d508ee29ba049c44f08a239dc049808d089e114c738844d00a624c42a788ed0bc20a4c56b813516e5024e20e8ac2811b10740468ac30a9d0236226805302320234049844d0c3609441608a40811b11340298451145e023407289a3020e221c30d8d96811b1134029844f146e1854306841d0bd604741388119027223b40fe89df0322023209cc44d00a6113c51b86150c1a10742f5811d04e2046415089df011a066c0ff8808823b046c08e88ed053e2702049c1fd13bd0236155844d08a6289422182bd0d82024c0b5808d1299041e30a860d083a17ac138844d00a6046409c8107158623b2046c08d03f22022083c451089a014c51780e1089e28dc065811b00ae0c4c083413981f61144226861b058229ba029c44f03420464297854f047204e41a6855100a607f42804053833203841f1844f0c6e093c07188a911d60a1c1bb852d0fc2121c47881f90aca014c459450191aa23421a6c8211031068609c8119089e14040d0856b0a1a113c12781fd06990686280813908520684104c20913c6218c12989648a03115c0c3818302ea05f41fb43fb875a2e941fd8bb08343186c7044193901e107c4034139832604e408c81a10a5e14040f988b28327064c0d0c183034113960ff843a869b277420f89e4832704e408c854f069a23c40c981fd11a209442a8419382720464454819307ff07f4468419383260a1c2a841938556064c2a7834d11e2159431783e1089e23ac30f860d0886114c29686b90a461c5473883ff17490d3630d855b058104e608c812f084214bc227837703fe201a08cc44f069a0464097852f0a9e154429a844d147e186c0648931052613f409c8e09148218b42288a2f0aca04bc29d84e503f60212272c44d089e28dc0c184430c362aac531829d1382169c359860513461ad46ee84e48a77113403880731bd6202209cc44d089e28dc08d8a3f1262061c0ba89df0a9a0644360867f027201c403980af10110c4e0c1844d0c36091412089a282330d34064844d089e15542b985991abe03542c7853b062615ac2868e8701c20f8c22784530a7e066420f8295023227722c7c4f10192113449889df0e4e290c147858e8b330d34716841d069a18543068e828ae711342b98931069a032421484f10e4e290c4bf82950b1f2dec0a88057158915ce22784530ae60dd4511841f085228aa2b9c44d089e10a46af456b908a22122aac44d089e14bc29a88ec869b10740ba817d089e0d340ad852f0a6a01dc20e817d02ea0d340ad844d11da154406586c5110d153e226844f0a9e290c51b842311d9153e2b988f3083e23aa1a6c61511f6183420e855511f60d342a78af2869b23ec20e844d069a212c2b5858f0e4e25fc42685988b1f1134227841d11f615ac2c78d5e8b332d1c1138be48b1f113c2298599083e163a2ccc4530a7d15ce210842514791436226844f0a1a26122b5c6150c1a15521a6c8fb089e114c1a6841d0c2a18342b9856b175115ce47d8573089a113c22983fb147228dc2c7c375144515ce20e86150c1a2eec2b5c54f0aab21342f34551889a113c744454f889a)) (q (ReplayFast.packedGroup 6 0xc063f382ff060212cc12044c38926130a0f6c8a7098a07b426384c9064a130a264cc5d03b6339a263cbf103b63072261caf70e1107b663181db19e1028e28880a283b3076461a831d18510766195831f1a0107560f681d91956075467941d983b6076465041ed988a31940eb8c548147028c0f644a59222280a23ac493092e3382149c02500562fda140c2810526313a238c75113c1110e2d7866a8823137c31384c286270c4c628435382a20d4a0e2c4ad03890d962088442850711c4141429786b60d92145c28b13ae0a5c467447186121292145c28b05122392205c47103d9100e3f9837913b10a1e143896511760a444c2409f8c76027c291414d877e102c1de4145829a051401e421788ea13c20adc125086a056a062c4c9018a200c41940c587ca0fc441740c3818a030c20182168817102c1d04433898e1a5c4058377144d0dbe1b7843285070a0c50140f98bbe03e226bc7d711120e0444344cd856e15c406744cb93021fac1c0897e8993249441583e9124d129614184a5110d131e4048a2506f228fa219c433140511d624d85d9019e13ba112ca4913c60a4447841cb863a072a0e3c225038d0d9e0a8836688cb262447f4287850e11d2106c18f04190a6e0c68464802b0a6c00a403987d200e21f0c3e106ee28a41f7888087c31f5c1f7880c861f24d449883e112590c3643080cb119d0b2e187824312d9091e128824713210436165830c811b023408644b79c3a090c1278852811b023444344b1884a282202ec96f140e26f4504805d13350c5e18b8a1a894b0f9c5174411903a104443044918332218a1efc8b912c60a444bb428385060f7c1f6888285070a0c43842f385e600fa23ac475114a2482245c07b00fa007209ac2a9026a0a9207ac0f507ed12060c882c488f322bc148894088eb0a2c14488b088b330741958cf0857f18c415f43c5878a0aa216bce630ab20b5a1d4c0110751114e29180078a0a001a13ac1af015d09a613a828d118d049e27484e70a42122415e85d3020501de136812700ee09a2228c43f02c1113e6c8815a860f364433d8115060d100e15a803c8713156c20143699a3a075c46243598c1e188429143198c123982116c31f04590b3e1c483588527310c0eb8c4685070f8c4ff4265856a09941b442818502076c0ea8c9e850333040ec8c9a846f0c6411b81d9059d09f6140827c830306044da828313c90a061468299050226ea143c28705260a5446b444d9c56092412a89a0888721a448a89f6888321fc4308817003221da208c3eb10d90fee316859085cb0b9460c43f780f6122a1b4c03d018601da096c5b9025903e624d836909d9017e02f8086800f140c0034013802603e2183c023060d0c5e4df899d062e25ca1e1cc630b0a319a1d4c0230609056e0d1815a874f192c3ab43198632246c19289d2872f002c1814387986e340c1928d0c86a738f449f431998b6317c18c8bec821b259c0868868869b133c2d9844a85e70bcc2bb844a8307060c4fb40dd883e03721a5cd05198e32cc680807f19250cee0178684861b265418689f6862f017450c43139896160c626430380220c0a188c5790aea112a003c00710f503e600b80f8861f263c12389d4861b093443442ed853221ba172c31f199509ae13582e519f2161c67842e58b0a162c67a42e385c633a418b8ce485c70c341908cee859f1f4434d8c2d061e30ca11bcadd059e08dc60342cf861e0c4460442c189e616a422542bd89121652156c073119d0a8663189af18b909be4d98c4c84d7330c65f8583197501fe2c2849100fd096e6b6821b047508fe1a48110847318e42f4422d892e0e1c384422982f205760b8815c840b18443038594829f053c10288ce829f0a3c14688e4828f053c0a3803c844f15ec067422389361332102c29913ad07e6249865a8397124c7348358836b00ec2568d6e8343017c0414189817e00720c3c0ad015600f20c1c247132905ee0bd817302b505f643988b505c905d64f58249135105ae07883d680ef01dc10c41678e86363473b4027804e059c72c413988c611840b78e12826b068c02d409b813607b208ec1790dd2348c284836a821f192c6c2410792461d0450240438ade166a011c0230085004601180108207008c19d40cf80460e5a05dc0230751029e01180ba80cb008c032405f8046017a049c02313f101e60118ae880ef008c29e405b8046271202ac02308e9014e0118410807f008c311403d8046062201cc25505d9008e03b817d030e00fc0c1817500a62d5c1fb803d1d0229ec03c83090072008c04980b5019e19b402a84b100762c0a029c03d1d0200fc03c830916de014c02d8187030605d40be83a710960e8c56a8b3707ee2d440498091893204d203cc18703061834226845102ea05f430d859702d500fe740803d0072060c306861b007e07f4048859506a6090428c8cdb13061d5408e8585097212dc5508b9f15ee0b8201fce81007a060c306861b0b2e090441d403d8122014c02d83a5007201dc1a9803f075e01e45a8811d15062e1c08180a708b200f412d403f807e014c02d83a5030e060c0ba817d020e00f4192850f0da22bdc33284b107ed041e015803914f62a1c54585bd0ce21162064c22908f234ca053c321020d01e6029805b075e2e2a01cc1a1014e2dbc01c8b4d045a01da01cc1a1089e) (ReplayFast.packedGroup 6 0x48400e40f581ea349a0b1c1631c1637b2073c30501cd034644980d11b3104a61d5833081cf0bc409480e706d50c16178860b0c321f3a17fc4d10765067e0cf89df032e221a0cfc19f092106ee48e804503fe06ec48642fb8492093c4ab42958c561732144c42d073212d4233861110e90a1620c86790ce9052e0a589e71a11071e0e38d0c836b06d4491428383fe1eda13dc8ef06f623b2136c97f06f62602135c90312020dc447e41078672041a0aac15505cd01860308dc483eb13ac57781f484cb0dec26a401991c6275450b8019143d06d6498837b126506a628d81b4829712ac2578c96824f0a1472a4095812a049a089c5f90b1901966be836100c9010667a8ced183a32c465d8ce700823232075c011060903a60a5896e81af1284648405598063094608807f181501160d4805501aa044c03e807b008901560758265067207ec089811101ae09b40d48e21098a03a402a8265025609ac13b8443051509ae089826d04ca04ac426823304d6281a136c1fb02220a8c15a8113035202ac0748d4d00aa06dc1e2426984d2303c18e8c0c84d30cac18f8cb484730d0411c4265907a044e0d48a650225096e23c828f051a23da0e8ce0b1ace07442da8412838f32a468781c7196d092e099842a80ef02140168076844f0a5413d89c68327215c43240d39a3e034a0bac1931011050e0a18174838f075c0e3420d886a0d920fcc62b07f905b6158820c829f0c7c465414d89f213ec343414384aa264a069c06f003b0364069801c811339d404440cf87021f82044c111011213c431f82b3162e121424f81b919b613bc72d800f019e050c2be83bd079e0cca0a1cd7302da05bc12d4089893e2c5c278808909962c5c24f84f1011213bc0dc800f1cb607e42428143107608644f985b7029d050e24f84f10372003c72d8cdb090a05346b6821b1a9e08f41e38142829b0adc24f84f109de06e40078cdb090a0e44113814c848f01cc47f41f991f639d422884f083eb0d3413641c5838a11620f6c40313c107663f288d0838b0c9c1948c2080df0484037409d886602741ad8d40827307141d18138838b0f541eb86090f99022631e80890fd9068646e83eb07da222a0aec3b7074228441df411d86d604740ae40c1877e0edc0608d60825704ac0ec418587e20f943ec41839a56058c1dc417989fe1c6204ec09d098104fe239813e829f132c45184d507021f743f9414b93960a2446c41438c1207d209fcd19140904ae194831b064e30aa093c14b028600f207dcde910ba15044a840c38c12184430c82f28127030c10c407782920682021c077047e010a03bc077008603540e240778086049c0d5853103da024c27484e7029e07f407d83090c7622b423789530a3e17942eb8d1d02f204fc0f982b50256099403b417982f206141d4412783fe010c0f6809309d2139c0a781fd01f622b43d6837d0305024e0f680fb0c76049c3f38092824f07e40fe80fb0e0607fc15087ad024e01cc1418247117503ee19c81fd01f607b4021824b0086131c1344225844a25ca165c9cb140e09444b74269867207f405080fa849713a4273814f014104fe09f82690fea2342112ca1904a2274207dc703008603ec0ff8513049631346248be9187a124c012803b095a12f20f6c1ed0a42010c3ab81ed0086127c27984d103fe0ce426282fa83db010c11281ed0a62191c04941ed83f207b40fe82ca83db08940fc81fd0e06010c0ff82a903d90bee05e843a83db04441508d1d03da38b414181db14ad089602188df03f207f411282cb926e22a4498813f1232109414887e7061e35da112c1fd055207fc021870303f207f408881ed1c5a08941418a5703b609aa141c4b710190896261822504df161c2c58c6a83f31c0c0ff8513115a07e4125c33912b907e613781f8838b044402141838306260c4b3824b12b100ae015802517f1060e0c1824304a226b20a7c3111b2d049e0fe813e81430b2c4c189550496258a021c283073e37f4229839f0506028402182a90e3a0a0a050c64709ce13a415e812704460bea021c2830c8e0e7c02181ff068e114c19c8ccd0a3e37f424f80851c6a2c742bf84f309a2133405082ff08de0f7c0a7895d18ae2fac62981c5187d0bb617684e110290bb614682ec8987314c61f8c5709862faa049c30915461d1c1ac809308dd114e1cf82830c8e114a150c2a109922fd41908bec89930c8c1968c5e896f01cc478439f83fa08241a3435d86ba166a1a3c8ad073e0ce40ff8513068d0e7e14181ff1b460212141c4c908ee0a0a156c1270ab6386a141c1fd073e0a0c19c81d9048b387425b8861048a263a14bc2ad0fe102866a0829701420c12276c5c719c6171466e44e1851e208a1efc909105507b60f6838703da340c64c8c3709863432145c28b07bd1326264839f067207f43e544c9850607621cfc2830a2622b460a8c87198e0e7c66b4347868e1fda0fcc1f918990d1e26481f90152304c1a38c0083f32fa4624802503f230f2264cc17015231320fcc4ad189a07e4624444d8b5e0a8a0c0c1810cf90e7e012821086cb0e7c25342d585c20b540fc428386ca39b419c856f05050d960ff833903fa132444983650fce1132264c3390991113608687d306fa1134429824b10f913264e684a4897b35c425e444b8aae157c22544c78632365a262c1710eb1))) (q (q (ReplayFast.packedGroup 6 0x1ec03b406f8bc2177c06a404784560bfc115849b1cb6156c2ef85e1162e23ec29981611a3e01bc1d680d9003a05ac023857c8003000405c416d800205b212ac0010535090e0008656846b000430242278bb6175401f40b78512182430380b681fb08ac07e422380520b7a10ec09902a6373a10bc46513010856188810281ab03546ac418184ce0602105c05105ad05a610585ee81c7032c3e180e300ae05a449287f900e622f2105c44d0bcd081e3f4897106f225d20bfc7e111ce0de44774009801205fa0ebc00908b503d600480f481d7002407540658012019204ac0090129051e004814682a700240a94145801205120e6c009042d017e004805e8387002418141878012061a011c0090045004600480108207002408140bb801202ea01fc009007d00f6004803c816f37dc1cc89e880a7002405b8053089506ee0cb82f6833313941b7418d8332063447641ab86fe23620c8c18f0322218c02287f28343210c121885483270bec0e9417b835611b20bcc0e10c6e0f8c07141438c72156c2c9413d8342129209dc3090a15049e5fc8c7f19b631f463984a118dd048e1bc833e804f108c2d0811b03221b0435d867f0d6e1ccc09d813d080e101414a8d63016a137c0134113910a222440c87d70822223205ec1130b9102e615881788163146c05c40918286064c4474009812220f400440918cf60024728825a80ff124c34a406986f60912004c00900d20adc159804314f238cc022807f107602444268e1a81230ad415b861d05660a8c41d82a5017a05ea004c043001238cc038867a80ff0adc1598e2d1c3620ea004c0431c66002410a80b1157e2d0c5b1807f109a2bac5ee80ff012102c6052812680d301a400481cd056a0adc159883f008638cc02280b1152229f453c8a73092612b410a8a7500fe087411a825914d6262c42780b3063a09541058207097d02c60048069008638cc0528045016220fc16481cd0366009401d812316c62c8c19286630386013410a865d166a01fc569864c82470024034883f008638cc0528045039a00ec13c821500fe073415a82b716f206ec59840b1907e073415a82b70566048c0938b7916622d8c0588e1b1c5a38e40ddcaeb168603fc11a8259109d049e13f81cc8247073415a82b7056629f453c8a730162386c71c8a75046a0964482406984ca010c71980a500d20acc15b812714f206ec0228009042a146c0914127814a073413f8008824707342568493056e0acc54b8b6904460c94058857f024501a600481cd044e08540348a970446009401d8325024d01a624981cd056a0ae40348a6714fa38940eb8a72844f124c0e6822703b601a453e427389261112132cbd9001207340218a911c6608f601d80a5029d089e0e68a9709422da2111c1cd1c9e2d120f5c6350901024618f809083d300bc0f441c7864a084204ec8d306560272034c03b00d105fe03d814108be061a089c5f3022501de03f807682cf0a74153410183fe04020aec48f05a9054e0d183f682a316843fd41018f6e054402284d31cb629c424e812b03d6040405781ad04661f2c252804a82a3126c72d410d821a07ec07dc1fd01f5052e504841f140104360fd8db712461fdc138829d137a07bc0fe894b140a0e0420a8a03085e280207dcccd027d03de0be837b0219029e2ae8232813b2ffc18e8bfa8107194c1ce40639c86027202ec96f049e21c2020c8a304ca09da00ac33b010a035402e8da9009638b4119802d0106018c292807f00ee02140a481510282054c23d88fb19b60edc00a883b01ee05740b38d930c2208f200ace2d046605fc2f78da908f6336c00a8e8b0812029c1e8814b066a11fc246804b069601043e581c7199a1024735831707021dc202ec08501aa00b404180631c8601fc03b8e2d11f605440a985ef1b5211ec66d83b700ba1cbc6fe83f90c0e2544218821b1cf603dc41d82bd138e269c4c2827313c901760a98e2d00fe01dc47d81510466336c71683b70bde29bc07b83d101f6088c1c7822705c60cd402e422399b6260c19a839a80ff336c10a8009058238b471980a5039a088c03f8a9d09422f7203fc1cd09320b1c53a8a91063a01fa163ce3b0399088e11181cc858339d41ac42bd89da330c65e85c11981096e1ac8e32824734ec72a40fb824603ec13341c983920802115ccdb008504e631f813884472d8c13f8a7882e7336c19c4139835a0b1a07ec4d101f903160cb8e48818700d411940bd8bc60d5a00cc647003202f427485df09ce0af205ec0190c8e1c7446f83f9046607fc0428223075e1334095895d05160e341228c46803300643238d4302e602f427484e70bae147c17940bd8c8e0fe4216871d017a350c0c5841d09ba0a2c16040bd8032030c0628b1d0c8e350c0b9817109e608ac26880bd02560b9c1cb8138818b127409540c38032191c6a1817309d2139c2eb80c3020500663238d4303160fe446f871d083a07fc26e83f3085a0314408801906620bb41f883e704b627b2198c33107e20f9c519433186620d0440f889711410d0643383e510d90cc644883e51135006600c844107d227fa160ca091402207c4e5422b899e0b0204dc017001a072404d40e584560392194c57106ad06a605481a8837707fc0dd411d823a1962193ce4304350c6e2d785ec861f1fcc1bf89e0860b102c100412182be) (ReplayFast.packedGroup 6 0x331a053c0b519a5020e089882c80ef10b405b406f861e272a033c351039e103c0e8806680db364420b406b80f6117c0a2406980d2336c63a406997ee0c7c63c849300d230ec054806e80d331e4249806b18f62fdc18f87090d8e1b5c698849f00d200bc03682eb00de31c40918c7680df391c636406d97ee1a440f2839518d901ae034851b18f101a65fb8c79004a071c63640538792014a031c0530ab618e4214843d0b2e15c4046806906c5014e21482088093068c08f848b0242058201fc019105a218c315819109be0a640f180730fae150c35d869303be06fc39985bb007e386440f82a910be367c442404780e60aa462c403f883a10946e48886805b10b46e04019805a23a400c804911a2011c476822b11de0e0401c803f0fc1011e023804911a200643188053103201143f0819b058a1aec39983db11e622ec143854b15c2107421684d911d5014e00c8631008e00b4474819702120b1446c86bd0dd604c41e64049808e006401688e900ee20641f488a9009207f447789fb11e613c426f8cd8809323b40358048808f0064023881904a622ea023c0470032094445d402d805a1f9c460404983fa23ba023c07711a100b601680471032011402987e0808f236400c824d008e23bc1f8856709720fec39f86c302ee234400f81fb0fc1011e00c80df055e07fc3f08419032a0a1433982030d12011c2fa86310c4a234447981f7116622a404581e7048606fc0e081170e9e231a023c01903fe1f841f8804907fd00b602387e1005a23b41bb855311cd00b61f9802c808f07fc023860b067a14ac6df802d91e600b44544047803207fc477862d008a20646c288ed031a14ac1f781fb11a20f2c35e88bb08362a6c460403f808a206200cc03f11de0064023838100c61f82023c047103200fc477801906f6236422a88f107c623a4053852b09062b32031c06d11a2011c40c803f11de006403188c1049205dc1bd88d90d7a1bac22a88f10a560e0c19b833d05d2366c474406380c601b600c803f11de01ae0fd80ce80c7018c478803f11de006422a852b070209ec46c87e10ae207c41c18e0906720bd403588a909c601b415481d480c7006422a8047103200fc1f183ed11d2236454d852a808f0064023803f83fa018c01f88e70a0e234400c88f1088e137445482ad11e638d458e828f01ba39b46bb88eb0c2210740618de080c723c432080190b3615bc47483e3047e206201fc1ff0fc20ddc00cc8f111da00fc0ff87e100c6236400c837311cd006603788f300c623640ff87e10c662064321871d1576234431587470032012446084db075e04aa037c4391b81018e6e080630416139c274851f091202ea031c8a900de23ca01fc8ed07e623c4476871d11e60a1c01f863310321c74468819700c62aea01fc8ef007e23ca03bc077074e23b203bc1fd008f011c477406f805a23a40ff84691b82191c3f0818b0362107421688d111d60aac315828f0782168440f86b90d76137439984d90a8a036c73184f7081a23c2016c02d11de07fc44e8dc10fc2234420e842d078218ac14788eb0d76168439985cb0a8a109c4788d63117500b607388e700ee2344016806f103101de07388e7021e0de43f0406f89be065c14783790fc23724031c41d085a207c47540318c4e00c439b80bd0b1a1d2c2ff88c88063189c39587490061014e46c805306fa23b2016c02d008a1f8402988ed00c60e04477406387ea04a446f88ed1b3201143f080ed06ee362c473402d808a1f84178802d11cd014e46f88ef008a1f8402980e70355014e022817e808f0114067403f89be22a2016c355014a05fc1bb88df11d900460088323064230e2008cd07065a30b2006c37d0295002e66d83390bc617842ea83890016178c66d81828017157c66d85db008e14e41138579002209842f18a0f0426002c6ab8da9019a020c0cc400b808e089c2f085e30a72283c12f8213053a0a7c2ed85d50af2004413082710a8a00b410181b91b52010c005800d019a34540758083060a00fc23080d0808f004429c85e309460d6c0dc8da919b6003400780cd10260d3c6c640119a9214e406388790bb6175425d80110af6089c2f085e30abe11f4029835b0402355c0cc403f807e08dc10387cb045e1a9c35e82d1061a0a5c61d403f9152042c135830b1056038c48b402d810a00b414f8539152a086a016c02d0c7610fc18d88b7087e00b431d831b172a0eec6d68240805b10fc6d6803f005a05846958b9501b236bc2c481c9031100fe29c81a502ce047c10d402d9b5a14e401f8daf0d0a003c01683bb0482086201fc539064d00d62ec85d3093600d401f8103127900d601a85e10bbe38b40b04035845614cc2f085df0ab6011c0a48141005a00d40558187001203d458b857c806b011c016803512c208ac299849b087a018a023c06f03f601bc01a89610c320bd4022822b008e158c2ad8545087a01dc0ee82db12be0944062407792c20bd429b406f8456126c72d85e10bbe08a429985d905de0c1201ac5330c3217842ef88ab0a4e00d426884b3075a04740b04047845614cc2f0849b0bbe156c21e8e5b008e12cc01a806f00ee02e453782fd05f2066205cc0d302c101de30c85e10a6612cc01a85df0ab601bc21e822b027a01dc1da82291a8229bc17c8153086501de21e8a6f079e0f4c17c83b9003a)) (q (ReplayFast.packedGroup 6 0x146c06b8c228077011416c8d1d0f9600ec12240839822311c2008c8280e33644041401d9b22007402d8071010739d40ac407183fe09f40468040803b0074140807101d20b6418f831d06d230e2038cd9114ca01140d1815902be014c0388180803b07c46c88a65010600640d1815902be01c400e408383fe0a3414c8a691b7e279202dc1ff0202127c6b681f480a30b6419c404f86721f2a005c00b047500f628d803c809701140ff80f70f9500ee0ff804a80371f7c1c088e0800b336c0278cf71a3a30840218ce9003600ec62b8015000a016c67c403b991e00ec0548afb0cca1b4416e404f99d232fc68e8c21092e006c647803b0802013c62b80ff00a10016093849905b2308468e8cbf010603fc002804e810703fc072401b808a001c6108083197d00066108ce9008a0c7c04a8173197e001c08689cb020a36f402c801b0001025667b8ce9063e125c0528e47191d020e0828cf08103010c27840018002280a00bc0a10f96365c5f386190aea005c0bd822480ff063c0cd88ce80fb054440040799ca20ce2038c033008a39e405f8094800300046bb406d84461c245f440679d1a08ca004c015008a00bc0db80091cf101960a281470bdd018e256807e80c310f4041405b89e200d4042405791f6113a026c0791b75012602281fb1075009e0138018807f046c0b6403d863a0842011c9330fc60dfc491401d80ca00f2006c64306b9000622a809b03fe008c02681fb14d20004127896e8003026c0ff8455083a003400e8023000223640fd8a69009a16b422e845703fe28140f586c10cfe1af433b896f01d2032c02b86fb13fe01c41cc806c8047115404d81ff00fa000400c809b008a07fc1bd8889001a008c4d282491596026c0ff837b001a0074000801900462694022888908ba115c33b86eb0e6e06ec02281ff11120cac18a881b1b3629140a18a3080470dec0ff80231bae28c2011c04503fe0dec444845502f209b200ec001013607fc00e837b1415007600084b111b1000604d81ff08aa0664022800d08ae107409281d70002020430984a7095208341c5803f01e606d4024837b1462269424a86ef0d8600740118a46809311540cc809b0002020420e800d024a184c10681ff036a075c01f80f3094e0e2c254804508ae266c4ff84950dde1b0c00e8a0900470b0c03e401d88aa10dc031859d14d1000622a8199083a003404d809900b60d7c0d18125004601241a1834503fe00041bd801d043a00fc0ad84f502aa083413185b9036a019c4e1894f03822312000c41d08aa0664006809b0132016c22e84570001016e6a086131b2500060ff8a050346049401182e90332075c1a2834306be087401f89ff041a03bc2cf899b00ce366c2b4894b0dda000201fc48b1b9d003622a803f00b600340ff8174807f026c0fd809b03fe00fc1bd8a39084200640d184550332026420e8a6903e206d44a7825d138636bc14f80611ad5026e22a8082807f115422b8a010842006401f8083845604fa03ec1fb14d1016e22a814b06f6357a01fc04503fe018c0104027848e1faa003c0071112027c4468083007e009c443800711120dd404f888d000e222404d8027000e220426b8027110e016c0df808310c6068c05380991bf21aec34980af00e20784416405b816a068c02d8027110e001c4448375022a220202dc0071112027c446809b004e001c16d8071004e020c0cf8863110e027c4468007111202e441c83810fae068c03e807b013220b4147816503f2217c35d805b0e66117c3a988851b3e04b40ab8162817307c405ac007004e135a041c027000e07ec26b40279b1e0064013809f000e13c43eb80b5111222344168083010a137c039842d18d1009e7338027111502d604f888d1b1e10743978007007e2222013cd8f0032027c446871d10c60a442a18007111202946e48027085a2212053c09f016a223204fc3f3110e001c444837b02e621c2028c015024d001e0fe8007041211dc04440078042029c44380b903fe001c53783e105a60bc4728832e800f001c05d8e0900a215b404f40bb814e221c431859d000e223422b86410d761ccc431852309ba20b4119828f0a8a0db205cc0a7110e07fc3eb837d10e102d6147882c814f029c44080430dc9029e66d80a7067221c2053c1ff06e61f5a021ce510085026e26f882c811b017c00d408983a6064c0d0408782d20aa203cc0330221016602f85e501f601e42ef82331076016203cc5d700f213a4273821480f3017c2f285df00f2022421c813e80f3177c1944017802e026c10d405f8bae05cc2f285dd0bbe017c02c813910f601e4043407580ea0912043c045048a07fc1b1843900eb0dec046405f808a01642f281390411016602c85df046610fc0b9805f12ba02141898a0680bf05cc2ef82330042016402284390949016618480371159013602288708027021c009805e809713c42b881cd0651008660a8cd7190e02d466c88fb0656012c05a8cd9059a00ec0d98c4b004202a402c804d0cba1984332864d0cce1b4403a8273198e02e466a83b10746029c03440b9826639d4034404b8656334401d804b017202ec62580210152013433286d104e603f466340bb805e0baa05cc4ad19b217c405b872118961b3c05c850f198d02e602581731a8902de010848f065606a205ac4ad0be21c84367850f19b6) (q (ReplayFast.packedGroup 6 0xaac00d862d0b02145c2c182350006016c20e846108c62b84304816f1bee0002006c4550049002e01d83f300490016002800b001e0fcc01e800c800b0074002400f80160d2401b8011001634fc0078027003e001404e8269043e22b2008c23300150036006800b000a019c02682a11a3a076c0088386801b002c426823280170054002837f00550016012871d0009002601283f31549001601283f314120014145828f1bfa2752002c02507e600ec026800b00120014648802d0926336c675400b803600941f98a090c4e00ec00680130052275400580a903c5004e01f8024801b006422a8013002e0fcc006403f87e600f66fe82a8805b00640f284ad04ad009e1078d28803f007c01e804d005a0aec013402d9b1e007a013c01f07e60a1c154802d004e010462c403d8e3a259201dca0909be006a011c22b004500b61158216804b08ac027401f8456012a00ec22b00890066115803a802b08ac522400d9bfa0aa400640138026336c60940138026013460c401385b2300460b8c1300260054149803c8027304c5f48c17003a3002003c00707e60122003c043003e01240f989490026276c46f800712320384016801913ca00944ee81d9007d010e0248da3003f010c00f80188087020409789e5004a246402084710532011a009c013009235241c5801f0032009403b83f313ba07644f2811b133e1bf43408058803f363c02440138092004c0d3801f1396039c2348050803f012400983091b46014a009c01f13c2012400c80250086246402084691b8201cc0b783d900ee0fcc00983a500ba278a00fc0490a26014402b8054802700644ee811b03b20124321802500262524045899112ca0a1c12a800707ba08841d285928027012401281f313c2004c31e89e51b1e006403b806313b9004e0f9805100c2006402481f313c2264401280e71396004c4f1801f000e01944ee83db00c62792032c0770091004e024801300ee2772009c04901ce272c012801313ca00640f989e100c7104448c406187f2012202cc9991231015607389ca809305cc01289df06fa272a009c309090e013c18480550026013431c855b0872021a009c55b0c7208e4102801302e617ac319805880030124000400b8336002a021c0430631017e316851c809b013403c8013010201646e1405d862609bc1e14013808605cc02740018002004a02dc00100f9015e000830e80ab000403040238002008a029c00100dd009e0008026802b000400a4051800207b2027c001027d012e00084ca809300040c24045800211ca020c001010900ee0008200807300043af403580021d72019c0010fe100be00087fc80570004406402980021ffa012c0010fe50036143800880071124737400199b60ce400181fb0002003402281ff00ba29a2006ccdb0255000e66d800d02e600040ff80a5000607ec45688fb1b2201c402d80411906001465c80090926391a006c8ad001a0ce400d400d801a00a46658475004900a628d8cc9047a3222006cc170a363062000c173006e05cc0018ccd005626dc13a8097000222b42378301001a012a000c02b000633340b980290506248c000805e805700ac456817303fe28140018ccd0506346c017843d125100be017828b04ee16bc0f4866a805704ac014c1730006333401d402585ca00a200dc22b1409002666d800918160014608801b024e087c0598c1b1a3a124c08c8c1c803700240028e2d038a0152004c01b00660024002851b1b76308a004c01b000a300c2568cdb1836072c0048bea8037001400d8c2319b6306c015803d1805006e00d8c1111f6336c0128c1a8037394419c8e51183600ac68e80050036394460d80631805006e0028e511836124c68e802b05c21b343828c110086049c2bf8585184a023c47d80f90b7600d45f58c1f026e006c12540138faa0fa43fc400b833a01fc6c789d08007002c028804f0006213401780ab015a07ec0f88d33019211ec049801300721ca41e2403980ca01ec07840138006336c017800b06ce02b40228012800700e40d781ad0016013c02281ff19b6000c1b1833900e900e605781fb012e04540058051009e011466d800300a6012415186390b5e0ce402281c308de0912005c1fb0fce0144005884d065202ac017806b008a0d4c104804503fe01a40038019019636fc4b2898312f625fc01c89808017299402b800b00a1015e028804f008a336c19482090005014602b8a6500a207ec022813519b605c404b808914ca01143f38241046215e4183813b06661f2a02bc1fb005e02ac02b80ab005e213402881fb008a0aa40f8806b019220ec102851480a3336c0284003915a000c02fcccb1892304c64280b71991015e0dc82a9026a11ec035866e80a3013c052805119963384645827f183101460ff88ad020d00a60148cca809f07fc2788e7500be015c02f85e1008a336c060404b808a07fc0be80a100960dc44db8090804b07ec16c812b05b2299402280250462013a01dc0451cce1f2a012c04500a20912001c475005201b43648d350006305c0588c0080070b6423a802900da1b2469a81ff014a00940a78e470e1a000c6448c3d037a146c167822d02ba11ac22a83ef06aa193c19c88268053029460c8e47191500060b98000803b00a401e400185b2299402281ff003a3474000849301061f2c01d82310f32) (ReplayFast.packedGroup 2 0x5cc012871d0046006466d812b03de002400380050002006c2bf82cb07261aec349800b06f2077c0df80a313f9000600580050afe0b2c00d8033007200d4006802f07e6282414782bf0d7e1cb4010800100be00c427e85470a92053436c838480030afc36183f31412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18842 : (runProg 6 (evenMask 217) (s18842,get4 s18842 0) p18842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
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
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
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
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4867,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5756 u38 38) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2304,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2304,Z2304⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z295 u102 102),(R (R Z5021 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1508,(R Z5991 u68 68),Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R Z7134 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨Z580,(R (R Z5332 u86 86) u90 90),Z580,Z580⟩,⟨Z1813,(R (R Z6246 u83 83) u92 92),Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R (R Z7760 u108 108) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3743⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z2050 40),Z6538,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3079,Z4364⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4919,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1292,(R (R Z5790 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2352,(R (R Z6836 u68 68) u116 116),Z2352,Z2352⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z344 79),Z5056,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1542,(R Z6028 u68 68),Z1542,Z1542⟩,⟨(R u113 Z2575 113),(R Z7439 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3561⟩,⟨⟨(R u79 Z646 79),(R Z5372 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1832,(R Z6292 u83 83),Z1832,Z1832⟩,(R u88 Z2900 88),Z3799⟩,⟨⟨(R u79 Z785 79),Z5615,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2135,Z6579,Z2135,Z2135⟩,(R u63 Z3127 63),(R (R Z4589 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4969 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5812 u38 38) u102 102),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R Z2398 u102 102),(R (R Z6927 u83 83) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5118 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1629,(R Z6091 u116 116),Z1629,Z1629⟩,⟨(R Z2672 u20 20),(R Z7641 u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3618⟩,⟨⟨Z702,(R Z5417 u86 86),Z702,Z702⟩,⟨(R Z1896 u38 38),Z6436,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2956 113),Z3866⟩,⟨⟨Z1025,(R (R Z5676 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2189,(R Z6675 u108 108),Z2189,Z2189⟩,Z3194,Z4680⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5002,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1479,Z5871,Z1479,Z1479⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7006 u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3353⟩,⟨⟨(R u15 Z519 15),Z5154,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1736 u42 42),Z6148,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2774 u38 38),(R (R Z7685 u92 92) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3697⟩,⟨⟨Z722,(R Z5531 u90 90),Z722,Z722⟩,⟨Z2016,(R Z6480 u92 92),Z2016,Z2016⟩,(R Z3013 u90 90),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R Z1100 u24 24),(R (R Z5722 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2248,(R Z6708 u116 116),Z2248,Z2248⟩,Z3221,(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4872 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,(R (R Z5760 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2326,(R (R Z6790 u68 68) u116 116),Z2326,Z2326⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5026 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1512,(R (R Z6011 u68 68) u108 108),Z1512,Z1512⟩,⟨(R u113 Z2537 113),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨Z590,(R Z5342 u86 86),Z590,Z590⟩,⟨Z1818,(R Z6256 u83 83),Z1818,Z1818⟩,⟨(R u127 Z2846 127),(R (R Z7788 u108 108) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩,⟨⟨(R u79 Z757 79),(R Z5580 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R Z2056 u38 38) 40),(R Z6551 u108 108),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,Z3088,Z4456⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4941 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1301,(R (R Z5794 u38 38) u102 102),Z1301,Z1301⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6843 u68 68) u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u40 Z366 40),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6056 u92 92),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2596 49),(R (R Z7480 u108 108) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3572⟩,⟨⟨(R u79 Z657 79),(R Z5381 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1836 40),Z6312,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u49 Z2920 49),Z3823⟩,⟨⟨(R u79 Z789 79),Z5630,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u106 Z2170 106),Z6624,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3151 127),(R (R Z4605 u38 38) u102 102)⟩⟩,⟨⟨⟨Z159,(R Z4976 u90 90),Z159,Z159⟩,⟨Z1400,(R (R Z5816 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6972 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨Z459,Z5134,Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6100,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z7649 u92 92) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩,⟨⟨Z708,(R (R Z5455 u38 38) u102 102),Z708,Z708⟩,⟨Z1917,Z6447,Z1917,Z1917⟩,Z2976,Z3876⟩,⟨⟨Z1063,Z5700,Z1063,Z1063⟩,⟨Z2211,(R Z6683 u108 108),Z2211,Z2211⟩,Z3199,Z4720⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5008,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1495,(R Z5956 u68 68),Z1495,Z1495⟩,⟨(R (R Z2505 u104 104) u108 108),Z7032,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3376⟩,⟨⟨(R u79 Z543 79),(R (R Z5159 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1765,Z6156,Z1765,Z1765⟩,⟨Z2790,(R Z7694 u116 116),Z2790,Z2790⟩,Z3716⟩,⟨⟨(R u15 Z731 15),(R Z5539 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2027 u104 104),(R Z6486 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3037 63),Z4076⟩,⟨⟨(R Z1154 u24 24),Z5729,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2252,(R (R Z6719 u68 68) u92 92),Z2252,Z2252⟩,Z3225,(R Z4816 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4892,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1260,Z5777,Z1260,Z1260⟩,⟨Z2339,(R (R Z6818 u68 68) u92 92),Z2339,Z2339⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z318 15),Z5042,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1516,(R (R Z6018 u68 68) u116 116),Z1516,Z1516⟩,⟨(R u49 Z2543 49),(R Z7351 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3527⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R Z5353 u86 86),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1822,(R (R Z6276 u83 83) u108 108),Z1822,Z1822⟩,⟨(R u127 Z2852 127),(R Z7852 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩,⟨⟨(R u15 Z761 15),(R (R Z5599 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2105 u42 42),(R Z6558 u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3096,(R (R Z4520 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4949 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1311,(R (R Z5804 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2378,(R (R Z6853 u68 68) u116 116),Z2378,Z2378⟩,(R u63 Z3271 63)⟩,⟨⟨Z406,(R Z5087 u86 86),Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6064,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z7583 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨Z688,(R (R (R Z5386 u38 38) u86 86) u102 102),Z688,Z688⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z6338 u116 116),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,(R u49 Z2932 49),Z3842⟩,⟨⟨(R u79 Z794 79),Z5652,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2180 106),(R Z6656 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3162 127),(R (R Z4613 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4980,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1407,Z5830,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6981 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨(R u106 Z489 106),(R (R Z5139 u38 38) u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6120,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z7662 u92 92) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3641⟩,⟨⟨Z714,(R (R Z5479 u38 38) u102 102),Z714,Z714⟩,⟨(R Z1922 u102 102),(R Z6456 u92 92),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2990 u42 42),Z3881⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z5713,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2230,(R Z6692 u116 116),Z2230,Z2230⟩,Z3203,Z4738⟩⟩,⟨⟨⟨Z247,(R (R Z5012 u38 38) u102 102),Z247,Z247⟩,⟨Z1500,(R (R Z5968 u68 68) u83 83),Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R Z7070 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3420⟩,⟨⟨(R u79 Z551 79),(R (R Z5163 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1796,Z6163,Z1796,Z1796⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7724 u108 108) u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3725⟩,⟨⟨(R u79 Z744 79),(R Z5543 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z2036 40),Z6494,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u127 Z3051 127),Z4100⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z5745,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2262,(R (R Z6726 u68 68) u108 108),Z2262,Z2262⟩,Z3229,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4912 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5784,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2345,(R (R Z6827 u68 68) u92 92),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z335 79),Z5047,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1520,(R Z6023 u68 68),Z1520,Z1520⟩,⟨(R u49 Z2549 49),(R (R Z7390 u83 83) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3538⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1828,(R Z6287 u83 83),Z1828,Z1828⟩,Z2870,Z3773⟩,⟨⟨(R u15 Z765 15),Z5606,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2110 106),Z6564,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),Z4565⟩⟩,⟨⟨⟨Z88,(R (R Z4957 u38 38) u102 102),Z88,Z88⟩,⟨Z1366,(R (R Z5808 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u106 Z2386 106),(R (R Z6881 u68 68) u116 116),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z426 1),(R Z5105 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,(R Z7633 u92 92),Z2664,Z2664⟩,Z3614⟩,⟨⟨Z692,(R Z5406 u86 86),Z692,Z692⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z6408,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,(R u113 Z2947 113),Z3861⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5660,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6667,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u127 Z3166 127),(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4987,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,Z5863,Z1452,Z1452⟩,⟨Z2466,Z6990,Z2466,Z2466⟩,Z3333⟩,⟨⟨(R u106 Z503 106),(R (R Z5148 u38 38) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R (R Z7680 u92 92) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3689⟩,⟨⟨Z718,(R Z5517 u90 90),Z718,Z718⟩,⟨(R u40 Z1983 40),(R (R Z6473 u92 92) u108 108),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z3002,Z3886⟩,⟨⟨Z1086,(R (R Z5717 u38 38) u102 102),Z1086,Z1086⟩,⟨(R Z2238 u108 108),(R Z6702 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3214,Z4745⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5017,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1504,(R (R Z5982 u68 68) u92 92),Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R (R Z7115 u92 92) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨Z562,(R Z5314 u86 86),Z562,Z562⟩,⟨Z1800,(R Z6234 u83 83),Z1800,Z1800⟩,⟨(R u63 Z2808 63),(R Z7731 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3732⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z2040 40),(R Z6522 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3062 127),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u88 Z1218 88),Z5750,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2295,(R Z6737 u68 68),Z2295,Z2295⟩,(R u63 Z3237 63),Z4862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4868 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1235,(R (R Z5757 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2314,(R (R Z6768 u68 68) u83 83),Z2314,Z2314⟩,(R u63 Z3244 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5023 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1509,(R Z5992 u68 68),Z1509,Z1509⟩,⟨(R u113 Z2532 113),(R (R Z7332 u83 83) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3460⟩,⟨⟨Z581,(R (R Z5337 u86 86) u90 90),Z581,Z581⟩,⟨Z1814,(R (R Z6248 u83 83) u92 92),Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R Z7761 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 (R Z2051 u38 38) 40),Z6539,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,Z3085,(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4920,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1294,(R (R Z5791 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2358,(R Z6837 u68 68),Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5074 u86 86) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6032,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7444,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3563⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5373 u38 38) u86 86) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1833,(R Z6302 u92 92),Z1833,Z1833⟩,(R (R Z2906 u104 104) u116 116),Z3800⟩,⟨⟨(R u79 Z786 79),(R (R Z5621 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2167 106),(R Z6584 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u63 Z3128 63),(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4970 u38 38) u90 90) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1395,(R (R Z5813 u38 38) u102 102),Z1395,Z1395⟩,⟨Z2401,(R Z6934 u92 92),Z2401,Z2401⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z446 65),Z5127,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),(R Z6092 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2673 u20 20),(R Z7642 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3619⟩,⟨⟨Z704,Z5431,Z704,Z704⟩,⟨Z1911,(R Z6438 u116 116),Z1911,Z1911⟩,(R u113 Z2958 113),Z3868⟩,⟨⟨Z1026,(R (R Z5677 u38 38) u102 102),Z1026,Z1026⟩,⟨Z2191,(R Z6676 u108 108),Z2191,Z2191⟩,Z3195,Z4688⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5003 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1482,Z5878,Z1482,Z1482⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7028 u108 108) u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3357⟩,⟨⟨(R u15 Z525 15),Z5155,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6151 u108 108),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2776 u38 38),(R Z7687 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3699⟩,⟨⟨Z723,(R Z5532 u90 90),Z723,Z723⟩,⟨Z2019,(R (R Z6482 u92 92) u116 116),Z2019,Z2019⟩,Z3018,Z4064⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R (R Z5723 u38 38) u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2249,Z6711,Z2249,Z2249⟩,Z3222,(R (R (R Z4790 u38 38) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4873 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1256,Z5762,Z1256,Z1256⟩,⟨Z2328,(R Z6807 u68 68),Z2328,Z2328⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5027 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1513,(R (R Z6012 u68 68) u108 108),Z1513,Z1513⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7341 u83 83) u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3503⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R (R Z5343 u38 38) u86 86) u102 102),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u40 Z1819 40),(R Z6260 u83 83),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2847 127),(R Z7794 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩,⟨⟨Z758,Z5587,Z758,Z758⟩,⟨Z2083,(R Z6552 u108 108),Z2083,Z2083⟩,Z3091,Z4464⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4942 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,(R (R Z5795 u38 38) u102 102),Z1304,Z1304⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6845 u68 68) u116 116),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u88 Z382 88),(R Z5083 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6060,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7481 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3574⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1837 40),Z6328,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u49 Z2921 49),Z3828⟩,⟨⟨(R u79 Z791 79),Z5646,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2171 106),Z6627,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3152 127),(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨Z163,(R Z4977 u90 90),Z163,Z163⟩,⟨Z1401,Z5824,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6977 u92 92) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨Z471,Z5135,Z471,Z471⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6106 u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7650 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3635⟩,⟨⟨Z710,(R (R Z5464 u38 38) u102 102),Z710,Z710⟩,⟨(R Z1918 u102 102),Z6448,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2978,Z3877⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z5708 u38 38) u102 102),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2212,(R Z6687 u108 108),Z2212,Z2212⟩,Z3200,Z4731⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5009,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1496,(R Z5958 u68 68),Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z7035 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3380⟩,⟨⟨(R u79 Z544 79),(R (R Z5160 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1786,(R Z6158 u116 116),Z1786,Z1786⟩,⟨(R Z2800 u102 102),Z7695,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3719⟩,⟨⟨(R u15 Z741 15),(R Z5540 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2028 u104 104),(R Z6488 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3045 127),Z4084⟩,⟨⟨(R u88 Z1158 88),Z5730,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2259,(R Z6720 u68 68),Z2259,Z2259⟩,Z3226,(R (R (R Z4817 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4908,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1273,Z5779,Z1273,Z1273⟩,⟨Z2342,(R (R Z6819 u68 68) u92 92),Z2342,Z2342⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z320 15),Z5043,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1517,(R (R Z6019 u68 68) u116 116),Z1517,Z1517⟩,⟨(R u49 Z2544 49),(R (R Z7357 u83 83) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3528⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z5354 u38 38) u86 86) u102 102),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u40 Z1824 40),(R Z6280 u83 83),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2859,Z3765⟩,⟨⟨(R u15 Z762 15),Z5600,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2107 u42 42),(R Z6559 u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R (R Z3118 u108 108) u116 116),Z4524⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4950 u86 86),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1341,(R (R Z5805 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u106 Z2380 106),(R Z6854 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5093 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6067,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z7592 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩,⟨⟨Z689,(R (R (R Z5387 u38 38) u86 86) u102 102),Z689,Z689⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6348,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R u113 Z2940 113),Z3847⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5653,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2181 106),Z6660,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3163 127),(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4981,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1410,Z5853,Z1410,Z1410⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6982,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3322⟩,⟨⟨(R u106 Z492 106),Z5144,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6122 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z7673 u92 92) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3642⟩,⟨⟨Z715,(R Z5510 u90 90),Z715,Z715⟩,⟨Z1923,(R Z6460 u92 92),Z1923,Z1923⟩,Z2992,Z3882⟩,⟨⟨(R Z1075 u81 81),Z5714,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2235,Z6696,Z2235,Z2235⟩,Z3208,Z4740⟩⟩,⟨⟨⟨Z261,Z5013,Z261,Z261⟩,⟨Z1501,(R Z5970 u68 68),Z1501,Z1501⟩,⟨(R u49 Z2521 49),(R Z7107 u92 92),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3432⟩,⟨⟨(R u79 Z555 79),(R (R Z5164 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1797,Z6164,Z1797,Z1797⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7725 u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3726⟩,⟨⟨(R u79 Z745 79),(R Z5547 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z2037 40),Z6504,(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R u127 Z3056 127),Z4104⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z5746,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2263 u42 42),(R Z6727 u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u63 Z3232 63),(R (R Z4850 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4915,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5785,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2347,(R Z6829 u68 68),Z2347,Z2347⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z340 79),Z5049,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1529,(R Z6024 u68 68),Z1529,Z1529⟩,⟨(R u113 Z2572 113),(R Z7423 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3543⟩,⟨⟨(R u15 Z622 15),(R Z5369 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z1829 40),(R Z6288 u83 83),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u40 Z2871 40),Z3793⟩,⟨⟨(R u15 Z766 15),(R (R Z5608 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2112 106),Z6566,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),Z4568⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4966 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5809 u38 38) u102 102),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u106 Z2387 106),(R Z6889 u92 92),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,(R Z6084 u108 108),Z1606,Z1606⟩,⟨Z2668,(R (R Z7638 u92 92) u108 108),Z2668,Z2668⟩,Z3615⟩,⟨⟨Z694,(R Z5408 u86 86),Z694,Z694⟩,⟨(R Z1892 u38 38),Z6410,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u113 Z2952 113),Z3862⟩,⟨⟨(R Z940 u20 20),Z5662,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6668,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3177,Z4628⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4988,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1470,Z5864,Z1470,Z1470⟩,⟨Z2467,Z6992,Z2467,Z2467⟩,Z3341⟩,⟨⟨(R Z506 u90 90),Z5151,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6132,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2745 113),(R (R Z7681 u92 92) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩,⟨⟨Z719,(R Z5518 u90 90),Z719,Z719⟩,⟨Z1989,(R (R Z6474 u92 92) u108 108),Z1989,Z1989⟩,(R u106 Z3003 106),Z4008⟩,⟨⟨Z1096,(R (R Z5719 u38 38) u102 102),Z1096,Z1096⟩,⟨(R Z2240 u108 108),(R Z6703 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3216,Z4749⟩⟩,⟨⟨⟨Z275,Z5018,Z275,Z275⟩,⟨Z1505,(R (R Z5984 u68 68) u92 92),Z1505,Z1505⟩,⟨(R u113 Z2527 113),(R Z7116 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩,⟨⟨Z565,(R (R Z5328 u86 86) u90 90),Z565,Z565⟩,⟨Z1808,(R Z6236 u83 83),Z1808,Z1808⟩,⟨(R u63 Z2811 63),(R Z7736 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3739⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z2047 40),Z6528,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u127 Z3063 127),(R Z4263 u86 86)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),Z5751,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2300,(R Z6738 u68 68),Z2300,Z2300⟩,(R u63 Z3238 63),Z4863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4870 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1236,(R (R Z5758 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2318,(R Z6783 u68 68),Z2318,Z2318⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5024 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1510,(R Z6007 u68 68),Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R (R Z7333 u83 83) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨Z585,(R Z5340 u86 86),Z585,Z585⟩,⟨Z1815,(R Z6250 u83 83),Z1815,Z1815⟩,⟨(R u127 Z2837 127),(R Z7762 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3746⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z6547,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,Z3086,Z4423⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4938 u86 86) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1295,(R (R Z5792 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2364,(R Z6838 u68 68),Z2364,Z2364⟩,(R u63 Z3265 63)⟩,⟨⟨Z353,(R Z5077 u86 86),Z353,Z353⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6038 u83 83),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7450 u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3564⟩,⟨⟨(R u79 Z648 79),(R Z5376 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1834,(R Z6304 u92 92),Z1834,Z1834⟩,Z2912,Z3810⟩,⟨⟨(R u79 Z787 79),(R (R Z5622 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2168 106),(R Z6612 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3136 63),(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4974 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1397,(R (R Z5814 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6941 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z449 65),Z5128,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1631 u24 24),Z6096,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,(R Z7643 u92 92),Z2700,Z2700⟩,Z3620⟩,⟨⟨Z705,Z5432,Z705,Z705⟩,⟨Z1912,Z6442,Z1912,Z1912⟩,Z2965,Z3874⟩,⟨⟨Z1046,(R (R Z5678 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2197,(R (R Z6679 u108 108) u116 116),Z2197,Z2197⟩,Z3196,Z4704⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5004,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1490,(R Z5890 u83 83),Z1490,Z1490⟩,⟨(R Z2503 u108 108),(R Z7029 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3359⟩,⟨⟨(R u15 Z531 15),Z5156,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 Z1753 106),(R Z6152 u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2778 u38 38),Z7688,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3701⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2024 u104 104),(R (R Z6483 u92 92) u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3024 63),(R Z4068 u90 90)⟩,⟨⟨Z1129,(R (R Z5724 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2250,Z6712,Z2250,Z2250⟩,Z3223,(R Z4813 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4874 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1257,Z5766,Z1257,Z1257⟩,⟨Z2329,(R Z6808 u68 68),Z2329,Z2329⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5028 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1514,(R Z6015 u68 68),Z1514,Z1514⟩,⟨Z2541,(R (R Z7348 u83 83) u108 108),Z2541,Z2541⟩,Z3505⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z5349 u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1820,(R Z6264 u83 83),Z1820,Z1820⟩,⟨(R u127 Z2849 127),(R (R Z7846 u108 108) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩,⟨⟨(R u15 Z759 15),Z5596,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,Z6555,Z2096,Z2096⟩,Z3093,Z4500⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R (R Z5802 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u106 Z2375 106),(R Z6846 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u88 Z393 88),(R Z5084 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6062,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7567 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3575⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1838,(R Z6332 u108 108),Z1838,Z1838⟩,(R u49 Z2926 49),Z3829⟩,⟨⟨(R u79 Z792 79),Z5648,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2172 106),Z6628,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3153 127),(R (R Z4611 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4978 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1404,Z5826,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6979 u92 92) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3317⟩,⟨⟨(R Z481 u42 42),Z5137,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6108 u83 83),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z7655 u92 92) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3637⟩,⟨⟨Z711,(R (R Z5477 u38 38) u102 102),Z711,Z711⟩,⟨(R Z1919 u102 102),(R Z6452 u92 92),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2986 u42 42),Z3879⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5709,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2214,(R Z6688 u108 108),Z2214,Z2214⟩,Z3201,Z4733⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5010,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1497,(R Z5960 u68 68),Z1497,Z1497⟩,⟨(R u49 Z2514 49),(R (R Z7056 u83 83) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3413⟩,⟨⟨(R u79 Z545 79),(R (R Z5161 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1788,(R Z6159 u116 116),Z1788,Z1788⟩,⟨(R Z2801 u86 86),(R Z7700 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3722⟩,⟨⟨(R u79 Z742 79),(R Z5541 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2029,(R Z6491 u92 92),Z2029,Z2029⟩,(R u127 Z3049 127),(R (R Z4088 u38 38) u102 102)⟩,⟨⟨(R Z1181 u83 83),Z5741,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2260,(R Z6721 u68 68),Z2260,Z2260⟩,Z3227,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5780,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2343,(R (R (R Z6824 u68 68) u92 92) u108 108),Z2343,Z2343⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z328 79),Z5045,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1518,(R (R Z6020 u68 68) u116 116),Z1518,Z1518⟩,⟨(R u49 Z2546 49),(R (R Z7365 u83 83) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3531⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z5359 u86 86),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u40 Z1825 40),(R (R Z6284 u83 83) u116 116),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2860,Z3767⟩,⟨⟨(R u15 Z763 15),Z5604,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2108 u42 42),(R Z6560 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R (R Z3119 u92 92) u116 116),Z4544⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4953,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1343,(R (R Z5806 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u106 Z2381 106),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z415 1),(R Z5103 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6071,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R Z7594 u116 116),Z2652,Z2652⟩,Z3596⟩,⟨⟨Z690,(R (R (R Z5388 u38 38) u86 86) u102 102),Z690,Z690⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z6402 u92 92),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,(R u113 Z2943 113),Z3854⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5654 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2182 106),(R Z6663 u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3164 127),(R (R Z4617 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z4982 u38 38) u102 102),Z194,Z194⟩,⟨Z1413,Z5855,Z1413,Z1413⟩,⟨Z2454,(R Z6987 u108 108),Z2454,Z2454⟩,Z3324⟩,⟨⟨(R u106 Z498 106),Z5145,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6124 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z7678 u92 92) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨Z716,(R Z5511 u90 90),Z716,Z716⟩,⟨Z1977,(R Z6464 u92 92),Z1977,Z1977⟩,(R u106 Z2994 106),Z3883⟩,⟨⟨Z1084,Z5715,Z1084,Z1084⟩,⟨(R Z2236 u108 108),Z6699,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3210,Z4741⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5015,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1502,(R Z5978 u68 68),Z1502,Z1502⟩,⟨(R u49 Z2524 49),(R Z7108 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3433⟩,⟨⟨(R u79 Z556 79),Z5181,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1798,Z6167,Z1798,Z1798⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7726 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3727⟩,⟨⟨(R u79 Z746 79),(R Z5548 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z2038 40),Z6512,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3057 127),Z4108⟩,⟨⟨(R u88 Z1216 88),Z5747,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2264 u42 42),(R (R Z6728 u68 68) u116 116),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u63 Z3234 63),Z4857⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4916,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1289,Z5786,Z1289,Z1289⟩,⟨Z2348,(R (R Z6834 u68 68) u108 108),Z2348,Z2348⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z341 79),Z5052,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1530,(R Z6026 u68 68),Z1530,Z1530⟩,⟨(R u113 Z2573 113),(R (R Z7429 u92 92) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3553⟩,⟨⟨(R u15 Z634 15),(R Z5370 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z1830 40),(R Z6290 u83 83),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R Z2881 u24 24),Z3794⟩,⟨⟨(R u15 Z767 15),Z5613,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2115 106),Z6567,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),Z4576⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4967 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5810 u38 38) u102 102),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2390,(R (R Z6920 u83 83) u92 92),Z2390,Z2390⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z437 65),(R Z5112 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1627 u24 24),Z6088,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2670 u20 20),(R Z7639 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3616⟩,⟨⟨Z695,(R Z5411 u86 86),Z695,Z695⟩,⟨(R Z1893 u38 38),Z6412,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u113 Z2953 113),Z3863⟩,⟨⟨(R Z941 u20 20),(R (R Z5663 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6671,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3185,Z4636⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4989,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1471,Z5865,Z1471,Z1471⟩,⟨(R u40 Z2468 40),(R Z6996 u108 108),(R u40 Z2468 40),(R u40 Z2468 40)⟩,Z3351⟩,⟨⟨Z512,Z5152,Z512,Z512⟩,⟨(R (R Z1734 u38 38) u42 42),Z6140,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2753,(R Z7683 u92 92),Z2753,Z2753⟩,Z3691⟩,⟨⟨Z720,(R Z5519 u90 90),Z720,Z720⟩,⟨Z1990,(R (R Z6475 u92 92) u108 108),Z1990,Z1990⟩,(R u106 Z3005 106),Z4009⟩,⟨⟨(R (R Z1097 u18 18) u24 24),(R (R Z5720 u38 38) u102 102),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2241,(R Z6706 u116 116),Z2241,Z2241⟩,Z3217,Z4756⟩⟩,⟨⟨⟨Z284,Z5019,Z284,Z284⟩,⟨Z1506,(R Z5986 u68 68),Z1506,Z1506⟩,⟨(R u113 Z2528 113),Z7118,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3454⟩,⟨⟨Z567,(R (R Z5330 u86 86) u90 90),Z567,Z567⟩,⟨Z1809,(R Z6242 u83 83),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R Z7738 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3741⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z2048 40),Z6532,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3068,(R Z4300 u86 86)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5753 u38 38) u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2301,(R Z6744 u68 68),Z2301,Z2301⟩,(R u63 Z3239 63),Z4864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4871 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1241,(R (R Z5759 u38 38) u102 102),Z1241,Z1241⟩,⟨Z2319,(R Z6784 u68 68),Z2319,Z2319⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5025 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1511,(R Z6008 u68 68),Z1511,Z1511⟩,⟨(R u113 Z2535 113),(R (R (R Z7338 u83 83) u92 92) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3465⟩,⟨⟨Z588,(R Z5341 u86 86),Z588,Z588⟩,⟨Z1817,(R Z6252 u83 83),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z7766 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩,⟨⟨(R u79 Z755 79),(R Z5577 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6548,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,Z3087,(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4939 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1298,(R (R Z5793 u38 38) u102 102),Z1298,Z1298⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6839 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u40 Z360 40),(R Z5078 u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6040 u83 83),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2595 49),(R Z7458 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3566⟩,⟨⟨(R u79 Z656 79),(R Z5380 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1835 40),Z6310,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u49 Z2914 49),Z3813⟩,⟨⟨(R u79 Z788 79),(R (R Z5624 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2169 106),Z6616,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3140 63),(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4975 u90 90),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1398,(R (R Z5815 u38 38) u102 102),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6971 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5129 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1655 u92 92),Z6099,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2706 49),(R (R Z7647 u92 92) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩,⟨⟨Z706,Z5443,Z706,Z706⟩,⟨Z1913,Z6444,Z1913,Z1913⟩,Z2966,Z3875⟩,⟨⟨Z1048,(R (R Z5679 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2198,(R (R Z6680 u108 108) u116 116),Z2198,Z2198⟩,Z3197,Z4716⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5006,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1494,(R Z5954 u68 68),Z1494,Z1494⟩,⟨(R Z2504 u104 104),(R Z7030 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3375⟩,⟨⟨(R u79 Z539 79),(R (R Z5157 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1761 u102 102),Z6155,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2781,(R Z7692 u108 108),Z2781,Z2781⟩,Z3703⟩,⟨⟨(R u15 Z730 15),(R Z5538 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2025 u104 104),(R (R Z6484 u92 92) u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3025 63),Z4072⟩,⟨⟨(R Z1153 u24 24),Z5728,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2251,(R Z6713 u68 68),Z2251,Z2251⟩,Z3224,(R Z4815 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4875 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1259,Z5775,Z1259,Z1259⟩,⟨Z2338,(R (R Z6815 u68 68) u116 116),Z2338,Z2338⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z315 15),Z5034,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1515,(R Z6016 u68 68),Z1515,Z1515⟩,⟨(R u49 Z2542 49),(R (R Z7350 u83 83) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3517⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5350 u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1821,(R Z6272 u83 83),Z1821,Z1821⟩,⟨(R u127 Z2850 127),(R (R Z7847 u108 108) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩,⟨⟨(R u15 Z760 15),Z5598,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2104 u42 42),Z6556,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3094,Z4508⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4946 u86 86),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1310 u18 18),(R (R Z5803 u38 38) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2377,(R (R Z6851 u68 68) u108 108),Z2377,Z2377⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5086 u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6063,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z7573 u92 92) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3578⟩,⟨⟨Z671,(R (R (R Z5385 u38 38) u86 86) u102 102),Z671,Z671⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6336,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u49 Z2929 49),Z3830⟩,⟨⟨(R u79 Z793 79),Z5650,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2179 106),(R Z6655 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3154 127),(R (R Z4612 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4979,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1406,Z5828,Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6980 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3318⟩,⟨⟨(R Z483 u42 42),Z5138,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6112,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z7657 u92 92) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3639⟩,⟨⟨Z712,(R (R Z5478 u38 38) u102 102),Z712,Z712⟩,⟨(R Z1920 u102 102),(R Z6454 u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2989 u42 42),Z3880⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5712,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2229,(R Z6691 u116 116),Z2229,Z2229⟩,Z3202,(R Z4737 u90 90)⟩⟩,⟨⟨⟨Z244,Z5011,Z244,Z244⟩,⟨Z1499,(R (R Z5966 u68 68) u83 83),Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R Z7057 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3417⟩,⟨⟨(R u79 Z550 79),(R (R Z5162 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1789,(R Z6160 u116 116),Z1789,Z1789⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7702 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3724⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5542 u38 38) u90 90) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z2035 40),(R Z6492 u92 92),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u127 Z3050 127),Z4092⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z5743,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2261,(R Z6722 u68 68),Z2261,Z2261⟩,Z3228,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4911,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5781,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2344,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2344,Z2344⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z331 79),Z5046,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1519,(R Z6022 u68 68),Z1519,Z1519⟩,⟨(R u49 Z2547 49),(R (R (R Z7389 u83 83) u108 108) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨Z618,(R Z5363 u86 86),Z618,Z618⟩,⟨Z1826,(R Z6286 u83 83),Z1826,Z1826⟩,(R u40 Z2865 40),Z3771⟩,⟨⟨(R u15 Z764 15),Z5605,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2109,Z6563,Z2109,Z2109⟩,(R (R Z3120 u92 92) u108 108),(R (R Z4556 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4954,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1364,(R (R Z5807 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2384,(R (R Z6876 u68 68) u108 108),Z2384,Z2384⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z424 1),(R Z5104 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6079,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,(R (R Z7624 u108 108) u116 116),Z2658,Z2658⟩,Z3613⟩,⟨⟨Z691,(R (R (R Z5389 u38 38) u86 86) u102 102),Z691,Z691⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R Z6404 u92 92),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,(R u113 Z2946 113),Z3860⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5659,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6664 u116 116),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u127 Z3165 127),(R (R Z4619 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4983,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,Z5858,Z1447,Z1447⟩,⟨(R u40 Z2465 40),(R Z6989 u116 116),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3325⟩,⟨⟨(R u106 Z500 106),Z5147,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R (R (R Z7679 u92 92) u108 108) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3661⟩,⟨⟨Z717,(R (R (R Z5512 u38 38) u90 90) u102 102),Z717,Z717⟩,⟨(R u40 Z1978 40),(R Z6472 u92 92),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u106 Z2997 106),Z3885⟩,⟨⟨Z1085,Z5716,Z1085,Z1085⟩,⟨(R Z2237 u108 108),Z6700,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3211,(R (R Z4742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5016,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1503,(R Z5980 u68 68),Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R Z7110 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u79 Z557 79),Z5192,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1799,Z6168,Z1799,Z1799⟩,⟨Z2806,(R Z7730 u116 116),Z2806,Z2806⟩,Z3729⟩,⟨⟨(R u79 Z747 79),(R Z5550 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z2039 40),Z6520,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3061 127),Z4116⟩,⟨⟨(R u88 Z1217 88),Z5748,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2266 u42 42),(R (R Z6736 u68 68) u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u63 Z3235 63),(R (R Z4859 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4917,Z35,Z35⟩,⟨Z1291,Z5788,Z1291,Z1291⟩,⟨Z2351,(R Z6835 u68 68),Z2351,Z2351⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z343 79),Z5054,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1536,(R Z6027 u68 68),Z1536,Z1536⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7432 u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3559⟩,⟨⟨(R u79 Z645 79),(R Z5371 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u40 Z1831 40),(R Z6291 u83 83),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u88 Z2889 88),Z3797⟩,⟨⟨(R u15 Z768 15),Z5614,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2116 106),Z6568,(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3124,Z4584⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4968 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1390 u92 92),(R (R Z5811 u38 38) u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2393 106),(R Z6921 u83 83),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z440 65),(R Z5114 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1628 u24 24),(R Z6090 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2671 u20 20),(R (R Z7640 u92 92) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3617⟩,⟨⟨Z697,(R Z5416 u86 86),Z697,Z697⟩,⟨(R Z1894 u38 38),(R Z6432 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u113 Z2955 113),Z3864⟩,⟨⟨Z1023,Z5668,Z1023,Z1023⟩,⟨(R (R u106 Z2188 106) u108 108),Z6672,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3191,Z4644⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4993 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1478,Z5868,Z1478,Z1478⟩,⟨Z2477,(R Z6998 u116 116),Z2477,Z2477⟩,Z3352⟩,⟨⟨(R u15 Z518 15),Z5153,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1735 u38 38),Z6147,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2768,(R Z7684 u92 92),Z2768,Z2768⟩,Z3692⟩,⟨⟨Z721,(R Z5529 u90 90),Z721,Z721⟩,⟨Z2015,(R (R Z6476 u92 92) u108 108),Z2015,Z2015⟩,(R u106 Z3008 106),Z4011⟩,⟨⟨(R (R Z1098 u18 18) u24 24),(R (R Z5721 u38 38) u102 102),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2247,(R Z6707 u116 116),Z2247,Z2247⟩,Z3220,Z4758⟩⟩,⟨⟨⟨(R Z294 u86 86),Z5020,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1507,(R Z5990 u68 68),Z1507,Z1507⟩,⟨(R u113 Z2530 113),(R Z7125 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨Z579,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z579,Z579⟩,⟨Z1812,(R Z6244 u83 83),Z1812,Z1812⟩,⟨(R u63 Z2815 63),Z7739,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3742⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z2049 40),Z6536,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3071,(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5755 u38 38) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2303,(R (R Z6745 u68 68) u116 116),Z2303,Z2303⟩,(R u63 Z3241 63),Z4866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18842 ok18842)
