import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s35178 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506497) (lf 801717702841630732) (lf 90119)) (node (lf 4362346513) (lf 1597552) (lf 7453376426261984362564) (lf 4362346513)) (node (lf 13624713357) (lf 9298276005921082507318) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441600868452) (lf 860288695038050342) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 7453250299084138692628) (lf 7453250302387237781643)) (node (lf 92487031319406406267060242) (lf 1135017065582231568) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061571270) (lf 138552290541646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 990896933730746424) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 123158389325840) (lf 882806686598234148) (lf 10268876933)) (node (lf 32439015923739) (lf 7896134288639582126104) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 108858027065352) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 990902981514461258) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 963870386754863158) (lf 8560136024794692288562) (lf 12550627467)) (node (lf 1026930679425286276) (lf 9298167905236374257692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941733) (lf 882786895388991508) (lf 1941733) (lf 1941733)) (node (lf 3522833) (lf 846770192460890120) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3490121) (lf 8707664920497642422284) (lf 1597587)) (node (lf 160535408844834) (lf 1135030262339436640) (lf 8707836088069808390212) (lf 160535408844834)) (node (lf 43435743043599) (lf 927851479636181056) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 1044940128051331110) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 3539313) (lf 7305793440084505690132) (lf 1140973579)) (node (lf 103366442500244) (lf 6862891440528599253016) (lf 103366442500244) (lf 103366442500244)) (node (lf 12691792317210438467608) (lf 136354072559706) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712016089) (lf 1004423675799896124) (lf 16712016089) (lf 16712016089))) (node (node (lf 14429642899) (lf 13087473688) (lf 891820483057057828) (lf 14429642899)) (node (lf 35738222026781) (lf 9298140881439586730008) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 129749620613128) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 990910678095855704) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 1008908582051905594) (lf 7748479288848530505784) (lf 85835946946058649289785356)) (node (lf 7896134315035445444742) (lf 123151745286190) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 1004423673115541524) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 882806686598234120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 7748515293456293724172) (lf 13355835527)) (node (lf 32438747488267) (lf 819740897712504848) (lf 8117540285406610391122) (lf 32438747488267)) (node (lf 63228026216531) (lf 917568) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990867) (lf 1044940128319766570) (lf 1990867) (lf 1990867))) (node (node (lf 1224996691971784712) (lf 3383707) (lf 8707809040083765051412) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 6863008534118911098904) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117012018962432152) (lf 1135043453861691504) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980599003) (lf 990899682979577924) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 89620667170844) (lf 1062968266563715108) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 9150404801462079504412) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 882782499154460684) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 1062977070374420584) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 136352529055808) (lf 8707773031077955321912) (lf 270351)) (node (lf 13490512069) (lf 837769590544482358) (lf 13490512069) (lf 13490512069)) (node (lf 16712016103) (lf 105015977410596) (lf 16712016103) (lf 16712016103)) (node (lf 3244331) (lf 972885277557686280) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1812045835) (lf 3277149) (lf 747678904554389524) (lf 1812045835)) (node (lf 1941645) (lf 1116992771199516688) (lf 1941645) (lf 1941645)) (node (lf 8929206034056095482002) (lf 117661166649416) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 1044940128856637490) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161207443) (lf 89620666875920) (lf 882798990016725028) (lf 14161207443)) (node (lf 12416639129) (lf 900803493190172696) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 12818087944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050138345532) (lf 1004421477447696454) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269787) (lf 4496818222) (lf 7305793452179133595690) (lf 1269787)) (node (lf 565315) (lf 8043681221830785957916) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1044940126306500620) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 909808493555515400) (lf 3178761) (lf 3178761))) (node (node (lf 1564827) (lf 113260637323342) (lf 7969885255928744820796) (lf 1564827)) (node (lf 12175328513094792527882) (lf 9298059833138968330294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726091) (lf 118753631862820) (lf 15906726091) (lf 15906726091)) (node (lf 3178809) (lf 1044953867785797640) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 9518817198302440800262) (lf 3195205) (lf 891789696731217932) (lf 9518817198302440800262)) (node (lf 15100813469) (lf 981902377450422358) (lf 8560181070686570725444) (lf 15100813469)) (node (lf 1810629) (lf 1008908577555349562) (lf 1810629) (lf 1810629)) (node (lf 16980484325) (lf 882810541465698342) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094371930122) (lf 3178861) (lf 8707664924895688933396) (lf 1206980094371930122)) (node (lf 12550824083) (lf 14362001424) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 8265123242996786741326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 1044957721445335096) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691192343) (lf 138549404860432) (lf 972878680487821348) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 9150512885654113337368) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980386013) (lf 122609103093768) (lf 16980386013) (lf 16980386013)) (node (lf 974943) (lf 1044946171204460618) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 1008913531129298998) (lf 8117450195821876772914) (lf 1286173)) (node (lf 47834057990151) (lf 100059853537326) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 891817739512496148) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 972870983906312200) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 7969822179145682452492) (lf 13221666949)) (node (lf 56628540203047) (lf 138549404860528) (lf 7969903275824812474438) (lf 56628540203047)) (node (lf 13893198023) (lf 109958679560256) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171752) (lf 1062972118746890278) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3154239499) (lf 3449251) (lf 8117450179329202356244) (lf 3154239499)) (node (lf 65424767508531) (lf 8264843990133075312664) (lf 65424767508531) (lf 65424767508531)) (node (lf 136904298930391) (lf 138553498501216) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 1062952873400983612) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7896026202252887867526) (lf 1008895936929988632) (lf 990899676335603748) (lf 7896026202252887867526)) (node (lf 1423172670715281436) (lf 1134990677303492632) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 12987084341976450695256) (lf 1004384090159480844) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958079) (lf 1044957723592818776) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 1116994973108994106) (lf 8707709980683172020280) (lf 121506572230805)) (node (lf 1646665) (lf 13422362670) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1062954525352886292) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 990893079265738760) (lf 3522847) (lf 3522847)))) (node (node (node (lf 891803995751956615) (lf 3490135) (lf 8707745985290935238668) (lf 891803995751956615)) (node (lf 10994736874783047434250) (lf 10469212176) (lf 8707908156658962727000) (lf 10994736874783047434250)) (node (lf 12470512453668972421186) (lf 117655261069376) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 882810542271004722) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812111379) (lf 3506559) (lf 8560280123490093989908) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 100065759117336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 107764958093380) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 1044942872669577284) (lf 16846250203) (lf 16846250203))) (node (node (lf 119307280507029) (lf 927831143905607708) (lf 6936804525309719674918) (lf 119307280507029)) (node (lf 516155) (lf 102265050841116) (lf 516155) (lf 516155)) (node (lf 942187) (lf 1004411577950584844) (lf 942187) (lf 942187)) (node (lf 141304157634784) (lf 846753699786227720) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 778267) (lf 963880284506996808) (lf 8707836081472738623544) (lf 778267)) (node (lf 15638012103) (lf 9297996782744185028662) (lf 15638012103) (lf 15638012103)) (node (lf 15638241481) (lf 107758515421220) (lf 15638241481) (lf 15638241481)) (node (lf 3440943) (lf 909835981346619400) (lf 3440943) (lf 3440943)))) (node (node (node (lf 5033287691) (lf 3375457) (lf 846758097832935444) (lf 5033287691)) (node (lf 61026049810471) (lf 1116994970222805008) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587159) (lf 136352864600136) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896951) (lf 1062972119552196658) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 102265520603152) (lf 1062942977795899428) (lf 1220629)) (node (lf 136901614297241) (lf 1008889885857677336) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956382669815962) (lf 91265840758792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598973) (lf 1044943978019749958) (lf 16980598973) (lf 16980598973))) (node (node (lf 6107144219) (lf 1597486) (lf 8560172049193664806954) (lf 6107144219)) (node (lf 1614019) (lf 113260167282716) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1062926485121916940) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 1062930883167813640) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 14362001443) (lf 7969903270327254335548) (lf 1826967)) (node (lf 15772278987) (lf 9150512902146787754038) (lf 15772278987) (lf 15772278987)) (node (lf 16846250187) (lf 122610311200804) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 1062977062656868360) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1044912086343516172) (lf 1335429)) (node (lf 303139) (lf 1117010366271782998) (lf 8560199085085080240196) (lf 303139)) (node (lf 1810573) (lf 9298059835337991585850) (lf 1810573) (lf 1810573)) (node (lf 1957999) (lf 909832139229970470) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3342701) (lf 8117396136133673811988) (lf 10537246859)) (node (lf 12416606357) (lf 16643981328) (lf 12416606357) (lf 12416606357)) (node (lf 53332287348761) (lf 9298167932724164952142) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543862660726840) (lf 882810542942093372) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3691175943) (lf 819744752580083736) (lf 882808885621522468) (lf 3691175943)) (node (lf 138001260109979) (lf 10201464856) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 122610042732552) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 1062972121162809418) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069837) (lf 1116999922186387510) (lf 8560181060790966075442) (lf 51129237069837)) (node (lf 98531217821732469624815622) (lf 963870381587218478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 909808494965243924) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 846774590507466760) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3440975) (lf 7231970430594467725324) (lf 1543577607)) (node (lf 15503646887) (lf 83565970915344) (lf 8560262136579375169606) (lf 15503646887)) (node (lf 13893165199) (lf 981897974504865856) (lf 13893165199) (lf 13893165199)) (node (lf 1990771) (lf 882798991828877354) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 3187075) (lf 7969885233938512265236) (lf 5301985295)) (node (lf 30239992635415) (lf 819738698689396760) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043033) (lf 8265123247394833252438) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615707) (lf 909834889686761540) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759301641) (lf 1116982327987077144) (lf 990900775847247908) (lf 31337759301641)) (node (lf 1548475) (lf 10469359644) (lf 1548475) (lf 1548475)) (node (lf 12987084341976450662432) (lf 860278797688422412) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 1044956072647655516) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 1335360) (lf 8560172056890246201400) (lf 121506572181645)) (node (lf 57730333745223) (lf 14630469678) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454227529) (lf 122606686879780) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 891816085010481160) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3277145) (lf 8707754992490189996044) (lf 40133852274697)) (node (lf 15771984011) (lf 1134992876326060048) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020456222074355730) (lf 1135030259721961536) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2040051) (lf 891810589130145842) (lf 2040051) (lf 2040051))) (node (node (lf 3422773267) (lf 10939293760) (lf 846767993437601828) (lf 3422773267)) (node (lf 66524816023607) (lf 9150404799263056248856) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398212635) (lf 118760074371160) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 1062957271447494724) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007061) (lf 963859940924637212) (lf 8117414160427787976742) (lf 119309428007061)) (node (lf 1564855) (lf 900805692213428252) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 945860934504169484) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 972854491231649800) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 109962102440008) (lf 7453367414664683094076) (lf 86441664369572614215221262)) (node (lf 128107668906181) (lf 963870381587300406) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255283307) (lf 122608834625572) (lf 8255283307) (lf 8255283307)) (node (lf 3162419) (lf 1062958370958917640) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597722763) (lf 3490145) (lf 972858889278357524) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 524304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 8265123239698251857992) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 1004410481391730744) (lf 16712130775) (lf 16712130775))) (node (node (lf 151734215417874) (lf 109964249595920) (lf 891810587452260388) (lf 151734215417874)) (node (lf 16711622809) (lf 7600959361861928157208) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 101161445556232) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980484317) (lf 1062958370959122502) (lf 16980484317) (lf 16980484317))) (node (node (lf 6107389979) (lf 136352529055790) (lf 8707773023381373927466) (lf 6107389979)) (node (lf 1613893) (lf 119857237147676) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 860278798225293332) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 103358119837704) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 14631067738) (lf 8117513251714218213436) (lf 1318945)) (node (lf 15772246155) (lf 136351656640566) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 127558314950692) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 7231790286609372577804) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 8117315066942334484492) (lf 1597575)) (node (lf 1368227) (lf 123156241973344) (lf 8560235113882099269700) (lf 1368227)) (node (lf 15906414733) (lf 138550948364346) (lf 15906414733) (lf 15906414733)) (node (lf 7449960527) (lf 972882534013272102) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537246853) (lf 3441009) (lf 7453331363877431509012) (lf 10537246853)) (node (lf 12685090965) (lf 1135030259721961488) (lf 12685090965) (lf 12685090965)) (node (lf 66526963769417) (lf 136353804124246) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130777) (lf 909832140706365500) (lf 16712130777) (lf 16712130777))) (node (node (lf 10268893319) (lf 107212584779800) (lf 972880879511109668) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 963853890657894424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 127556167467016) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 1044950569250971730) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 900827140340645946) (lf 8707908135768241799218) (lf 33537050976269)) (node (lf 118210990497927) (lf 12482723886) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 972882532805312532) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 990889780730806280) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3162451) (lf 8560136003903971360780) (lf 2617434119)) (node (lf 1908903) (lf 10200743952) (lf 8707908146763358076998) (lf 1908903)) (node (lf 15101190345) (lf 1135020364117164096) (lf 15101190345) (lf 15101190345)) (node (lf 8255332403) (lf 909820589593149482) (lf 8255332403) (lf 8255332403))) (node (node (lf 9346855575561) (lf 3416479) (lf 7969903248337021779988) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 963853888912736280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903761928345) (lf 1008926170815397978) (lf 136903761928345) (lf 136903761928345)) (node (lf 8255266875) (lf 945863680263340100) (lf 8255266875) (lf 8255266875))) (node (node (lf 48929945329673) (lf 107212853067804) (lf 1062960569982205988) (lf 48929945329673)) (node (lf 16980091067) (lf 7379517370382741323804) (lf 16980091067) (lf 16980091067)) (node (lf 15101272225) (lf 860288693293219852) (lf 15101272225) (lf 15101272225)) (node (lf 8658034785) (lf 1062970465587028060) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 119857706909760) (lf 8560181064089500958776) (lf 8117414157133615939732)) (node (lf 48933166948361) (lf 16912449582) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 122607492284452) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211559) (lf 1044938474622779400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989885655097350) (lf 3391835) (lf 8707836057283482812428) (lf 1188989885655097350)) (node (lf 1941675) (lf 12214255632) (lf 1941675) (lf 1941675)) (node (lf 1089990970954113218) (lf 113263120072776) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2040037) (lf 972882534818578482) (lf 2040037) (lf 2040037))) (node (node (lf 10403094675) (lf 10939662403) (lf 1044926379994693668) (lf 10403094675)) (node (lf 1405189058732695606) (lf 102264782405656) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 138003542139091) (lf 122604941836296) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 1004413780866187334) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7969822190145161576596) (lf 1116999920441557020) (lf 7231952432688632627242) (lf 7969822190145161576596)) (node (lf 96718788228421268288241696) (lf 85769423683612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 1004421473555382284) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 81366276538376) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 13826023502) (lf 8560172059089269456956) (lf 1564833)) (node (lf 58829979639883) (lf 1135007169977516086) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 115461539381284) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 1062960569982205960) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11476787339) (lf 3309923) (lf 7231871355800711905300) (lf 11476787339)) (node (lf 11289668611578869858322) (lf 927851479636181008) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804250415303) (lf 119860592590926) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 972878680487878712) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876947) (lf 117658683621392) (lf 990889780730806308) (lf 10268876947)) (node (lf 67624059232307) (lf 8265042148516679974936) (lf 67624059232307) (lf 67624059232307)) (node (lf 12839492374438441861148) (lf 107764957872136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056891) (lf 972888576092618815) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 107214598045750) (lf 7231952437086679138354) (lf 12550643867)) (node (lf 1459221259681833026) (lf 138548935098396) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 6778560549) (lf 828743701672427540) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 120952453365768) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 15033983072) (lf 8707836083671761879100) (lf 6509830173)) (node (lf 1810635) (lf 1008906379606097974) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314408036) (lf 129757338239012) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 8117234002149041668108) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 828739301008506892) (lf 155655)) (node (lf 6509830161) (lf 16644595832) (lf 7748524331441874059332) (lf 6509830161)) (node (lf 15906611403) (lf 900822184887844922) (lf 15906611403) (lf 15906611403)) (node (lf 16980484331) (lf 1004403883113906214) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 3309929) (lf 8117333085738890510356) (lf 1155085)) (node (lf 12550856883) (lf 1008919572671741968) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 8043744299713359953998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295513) (lf 1004423675531460664) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537312389) (lf 10939662352) (lf 891813885987192868) (lf 10537312389)) (node (lf 67623924949035) (lf 8043708241229526974488) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353243) (lf 122608834625544) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 990902975072010314) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 7305793456577180106802) (lf 14698111115)) (node (lf 1630279) (lf 1116978477548830748) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 882810540257738772) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 882798990016725000) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 6936804511016068513804) (lf 7158066364012550996100)) (node (lf 160535408844834) (lf 1135030264486920288) (lf 8560280149878373056580) (lf 160535408844834)) (node (lf 12322848423038629232654) (lf 13422362688) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 131407344877774) (lf 1044926379995160614) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1140973575) (lf 3252619) (lf 7453367392674450538516) (lf 1140973575)) (node (lf 1499191) (lf 702645109048705048) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498008) (lf 138553095848026) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712016057) (lf 1044940129527726140) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282159239) (lf 963859940656201752) (lf 909834881834975268) (lf 12282159239)) (node (lf 68723839311931) (lf 1008889886931681304) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 129757338238984) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 990910671653404760) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 1008913531397734458) (lf 7969840217733447778360) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 7516717102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1044940126843371540) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 891813885987192840) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 7969876222341210996748) (lf 11208417415)) (node (lf 58827831894059) (lf 837755296490422288) (lf 8707908153360427843666) (lf 58827831894059)) (node (lf 50033618214931) (lf 16643981376) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990835) (lf 1044957720505810986) (lf 1990835) (lf 1990835))) (node (node (lf 1224996691971768328) (lf 3408255) (lf 8117540251321749930004) (lf 1224996691971768328)) (node (lf 7010591510958326464662) (lf 819738699360550936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9150593986187843141784) (lf 122605479125012) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980598971) (lf 990899676537126980) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054144109948558278664) (lf 900805692213190684) (lf 1044956066809085988) (lf 84628054144109948558278664)) (node (lf 16980091037) (lf 837755296893321244) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 1004410478438940684) (lf 827459) (lf 827459)) (node (lf 17249050873) (lf 666609712007053320) (lf 17249050873) (lf 17249050873))) (node (node (lf 778273) (lf 138549404860480) (lf 8707809059874974351416) (lf 778273)) (node (lf 119310502125765) (lf 102266795671606) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 103360468844580) (lf 15638257865) (lf 15638257865)) (node (lf 3309867) (lf 990899676335603720) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2885787659) (lf 3293533) (lf 765693303332306964) (lf 2885787659)) (node (lf 15906349197) (lf 102258876825616) (lf 15906349197) (lf 15906349197)) (node (lf 1761367) (lf 119860189937736) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1044932977064927282) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 13086605328) (lf 909820588183601188) (lf 12013756563)) (node (lf 16711622839) (lf 927825091357048856) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 6375637000) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498287898684) (lf 990900782491205702) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1946378259) (lf 109964249595950) (lf 7453367404769078444074) (lf 1946378259)) (node (lf 581699) (lf 8265042150715703230492) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1044912086343999500) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 972858889278226440) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 113262784806990) (lf 8117459208518689669180) (lf 1826971)) (node (lf 12175328519691862294538) (lf 113261912113206) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726059) (lf 122610042732580) (lf 15906726059) (lf 15906726059)) (node (lf 3211577) (lf 1062968266563715080) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 945832893064970252) (lf 1106053)) (node (lf 15100813465) (lf 981902379597906006) (lf 8707755023276515573828) (lf 15100813465)) (node (lf 1941701) (lf 102262098100282) (lf 1941701) (lf 1941701)) (node (lf 16980484325) (lf 882796792805621798) (lf 16980484325) (lf 16980484325))) (node (node (lf 147335631970314) (lf 3195245) (lf 6936804515414115024916) (lf 147335631970314)) (node (lf 16308986035) (lf 14630469648) (lf 16308986035) (lf 16308986035)) (node (lf 1777753) (lf 981897975981359182) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259417176) (lf 1062954527768805432) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5838675991) (lf 138551552344080) (lf 990893079265738788) (lf 5838675991)) (node (lf 103916399648923) (lf 117657945423896) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 115461539381256) (lf 15101304989) (lf 15101304989)) (node (lf 909407) (lf 1044957722653294666) (lf 909407) (lf 909407))) (node (node (lf 15944730714125) (lf 100066497790006) (lf 8560172053591711318066) (lf 15944730714125)) (node (lf 98531217821735768226848834) (lf 900819985864507438) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986815079) (lf 891794096455729172) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 990885382684229640) (lf 3326229) (lf 3326229)))) (node (node (node (lf 107762072780933) (lf 3293515) (lf 8117396131735627300876) (lf 107762072780933)) (node (lf 10847144907794593103878) (lf 1135043456478969976) (lf 8707773038774536716358) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 1117002666804314176) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723052) (lf 860285396771553322) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301723147) (lf 3473785) (lf 8560172037099036901396) (lf 5301723147)) (node (lf 31339772698647) (lf 702645112269930520) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 16643981424) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445854497302006923448) (lf 891820491177246788) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1253401) (lf 1008913529116033048) (lf 1044942872669356068) (lf 1253401)) (node (lf 1423205656265465914) (lf 9298275989428408090648) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 12986944728738600517664) (lf 105012755988492) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445859000902036996286) (lf 1062968272133914712) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 1135009371618508858) (lf 7305793459875714990136) (lf 88521223348365)) (node (lf 48933166964805) (lf 1008916274136809518) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 1062930883168428052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 1044936275599491080) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271623) (lf 3539287) (lf 7969885229540465754124) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 1008892084880637968) (lf 8707908158857985982556) (lf 10994736881380117200906)) (node (lf 12470404365078690807826) (lf 1008926169741606976) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315699) (lf 882803389875388466) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 3539327) (lf 8707854076080038838292) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 7896026202248525037592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978131) (lf 122608834625599) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250171) (lf 1044957722250641476) (lf 16846250171) (lf 16846250171))) (node (node (lf 119309428007063) (lf 10469269532) (lf 7231952430489609371686) (lf 119309428007063)) (node (lf 516151) (lf 8264979100320919928860) (lf 516151) (lf 516151)) (node (lf 942147) (lf 909832137485139980) (lf 942147) (lf 942147)) (node (lf 3162371) (lf 882782497342062600) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 981894683016511560) (lf 8560280143281303289912) (lf 188431)) (node (lf 128107668906183) (lf 900819985864589366) (lf 128107668906183) (lf 128107668906183)) (node (lf 16712016073) (lf 122608700391460) (lf 16712016073) (lf 16712016073)) (node (lf 3457327) (lf 972886377069330440) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2885902347) (lf 3408225) (lf 882786895388770324) (lf 2885902347)) (node (lf 11142112669538808283150) (lf 1135009369000722448) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254343) (lf 138551887888456) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 846777891391242296) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496403) (lf 107214866432016) (lf 828760191729549348) (lf 15944596496403)) (node (lf 1515673) (lf 83570400428056) (lf 1515673) (lf 1515673)) (node (lf 1810525) (lf 122606686879752) (lf 1810525) (lf 1810525)) (node (lf 17249050861) (lf 1044943972181205062) (lf 17249050861) (lf 17249050861))) (node (node (lf 3959644179) (lf 117660831105070) (lf 8707746001783609655338) (lf 3959644179)) (node (lf 1630403) (lf 8265069172313467502620) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 105013292859412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 91262015537160) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 14362001475) (lf 8117477222917199183932) (lf 1564815)) (node (lf 13893197963) (lf 119858981978166) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 127550328660004) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 666609713080860684) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1062926485121433612) (lf 1138823)) (node (lf 319523) (lf 1135024764781297750) (lf 8707773037675025088580) (lf 319523)) (node (lf 1941645) (lf 9298086856935755857978) (lf 1941645) (lf 1941645)) (node (lf 7584211047) (lf 909818390569893926) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246859) (lf 3285391) (lf 8560117993903508357140) (lf 10537246859)) (node (lf 1515699) (lf 16912449552) (lf 1515699) (lf 1515699)) (node (lf 66526426882121) (lf 119861129461846) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 882808887433527356) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838659591) (lf 878301993096364056) (lf 891816085010481188) (lf 5838659591)) (node (lf 138001260044443) (lf 136349643374616) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 120959097602056) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 972892981051457618) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569883) (lf 1135007172595253302) (lf 8117540267814424346674) (lf 51131384569883)) (node (lf 98531217821735768159698950) (lf 100063074762798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1004413777510744084) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 882803388063301640) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 7305757406889440149516) (lf 2617319431)) (node (lf 15503515783) (lf 819738698689216528) (lf 8707836089169320017990) (lf 15503515783)) (node (lf 8781650092016033906830) (lf 1008919572671742016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 1004410480452206634) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 3219847) (lf 8117459186528457113620) (lf 13892706443)) (node (lf 65424633258023) (lf 83567179055128) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930377) (lf 1008923971792142422) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389615675) (lf 909834883244310596) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945346057) (lf 1116999920173121560) (lf 1044943972181000228) (lf 48929945346057)) (node (lf 12685107357) (lf 1116978477548290076) (lf 12685107357) (lf 12685107357)) (node (lf 15101305049) (lf 1004393985764278284) (lf 15101305049) (lf 15101305049)) (node (lf 8658067553) (lf 1044956066809110620) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730837) (lf 548928) (lf 8707746009480191049784) (lf 121508719730837)) (node (lf 48933166964745) (lf 15033172014) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 105014769303588) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 909830483788398600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188963496839159814) (lf 3293529) (lf 7969903243938975268876) (lf 1188963496839159814)) (node (lf 1053944578863022218) (lf 376848) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 136347495825472) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072819) (lf 1004411580500721714) (lf 2072819) (lf 2072819))) (node (node (lf 5570256915) (lf 113260637044803) (lf 882796790993436708) (lf 5570256915)) (node (lf 66524279136281) (lf 9297978751853001097240) (lf 66524279136281) (lf 66524279136281)) (node (lf 50033349713947) (lf 127558314950719) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019293) (lf 1062972120760156228) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 119309428072601) (lf 1008895937198424092) (lf 7969876236634862157862) (lf 119309428072601)) (node (lf 70922862567481) (lf 927827290380304412) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990885) (lf 1004418175020449804) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 990868890009567240) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 109964249923656) (lf 7748515319844572790844) (lf 1319067)) (node (lf 15638143177) (lf 981884780365217846) (lf 15638143177) (lf 15638143177)) (node (lf 7315742795) (lf 111063492804644) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 972888576092618760) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10403029131) (lf 3514795) (lf 990873288056274964) (lf 10403029131)) (node (lf 1466419) (lf 123151745286160) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 9150593976835685220424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 1004411580903374904) (lf 16712130743) (lf 16712130743))) (node (node (lf 151734483853330) (lf 113260637044752) (lf 909824986230177828) (lf 151734483853330)) (node (lf 1531963) (lf 109961363914776) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 122607894986760) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980484285) (lf 1062972120894373958) (lf 16980484285) (lf 16980484285))) (node (node (lf 85232590957988797898440714) (lf 837769597188259894) (lf 8117540263416377835562) (lf 85232590957988797898440714)) (node (lf 1459221259681833026) (lf 123155772080156) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047258149) (lf 747678908379611156) (lf 7047258149) (lf 7047258149)) (node (lf 3260685) (lf 107756703219720) (lf 3260685) (lf 3260685))) (node (node (lf 2214830105) (lf 14631329882) (lf 8707809062073997606972) (lf 2214830105)) (node (lf 129207314800843) (lf 138550679928886) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 129749620351012) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244349) (lf 7305577262904345001996) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 8707628891700623392780) (lf 1204363)) (node (lf 1400995) (lf 123158389456992) (lf 8707809066472044118084) (lf 1400995)) (node (lf 1062970471896088716) (lf 9298167921729048674362) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449960495) (lf 1004421475300212774) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155205) (lf 3457393) (lf 7969840197942238478356) (lf 1155205)) (node (lf 1548473) (lf 138546787516432) (lf 1548473) (lf 1548473)) (node (lf 53332287234073) (lf 138552827412566) (lf 53332287234073) (lf 53332287234073)) (node (lf 136905775456473) (lf 909830485197799484) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282175639) (lf 900827138058944536) (lf 990895278289027108) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 9150548914451132366872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 127550328922120) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 1044957723190165586) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 7231970454783723536440) (lf 51129237020685)) (node (lf 127008023109831) (lf 109955995140142) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 972858889748545556) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 1044932977064558600) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 8707709956493916209164) (lf 4764917767)) (node (lf 1908921) (lf 981868287690473488) (lf 8560262138778398425162) (lf 1908921)) (node (lf 1843401) (lf 14362001472) (lf 1843401) (lf 1843401)) (node (lf 7718199347) (lf 972882534281707562) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143082815497) (lf 3506557) (lf 8117477200926966628372) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 1008889885857529880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570696) (lf 9150593986731289870426) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255135803) (lf 1004418178778546244) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846101) (lf 819744752848519196) (lf 972892974139195428) (lf 48932092846101)) (node (lf 139100906021021) (lf 100066027552796) (lf 139100906021021) (lf 139100906021021)) (node (lf 9445746397716005191840) (lf 1004403881369075724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034753) (lf 1062972122370768988) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939724) (lf 123156241842240) (lf 8707755016679445807160) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 1008923970718318638) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 105015708942372) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309863) (lf 1062952873400696840) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989885655154697) (lf 3490139) (lf 8560280119092047478796) (lf 1188989885655154697)) (node (lf 12684976269) (lf 963870381587218448) (lf 12684976269) (lf 12684976269)) (node (lf 981902380672499858) (lf 7896134315027861192776) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072805) (lf 1004421476105519154) (lf 2072805) (lf 2072805))) (node (node (lf 12013707411) (lf 138549404860483) (lf 1062940778772611108) (lf 12013707411)) (node (lf 1405189058262908952) (lf 8043618169236979400728) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 121510733439131) (lf 105013292728328) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227553852) (lf 945864779774967878) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 972878684850667668) (lf 1134996726765027356) (lf 7969822195638356869162) (lf 972878684850667668)) (node (lf 11806492703664705601568) (lf 1116978477548437532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 990896930777956364) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 846758097832804360) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 963883583041880142) (lf 8707746011679214305340) (lf 1826977)) (node (lf 50033081278475) (lf 109963377180726) (lf 50033081278475) (lf 50033081278475)) (node (lf 109412288176133265261412394) (lf 115455096930340) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424567) (lf 972892974139195400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476885643) (lf 3342691) (lf 7453232284685629177876) (lf 11476885643)) (node (lf 11289920815357227327522) (lf 13422362640) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441649815) (lf 123159127523406) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 972882535221231672) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 117660831105040) (lf 1044932977064558628) (lf 10537312403)) (node (lf 33539064422427) (lf 9150485864056349065240) (lf 33539064422427) (lf 33539064422427)) (node (lf 1567320846287716380) (lf 107758515421192) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056887) (lf 972888583004946506) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 900827140072210486) (lf 7305739413381651562546) (lf 14698127515)) (node (lf 178127595151426) (lf 981870488190664732) (lf 178127595151426) (lf 178127595151426)) (node (lf 15906709733) (lf 1004403881905946644) (lf 15906709733) (lf 15906709733)) (node (lf 3440913) (lf 127550328438792) (lf 3440913) (lf 3440913))) (node (node (lf 2214797329) (lf 917539) (lf 8560280145480326545468) (lf 2214797329)) (node (lf 1941707) (lf 9150593966940080570422) (lf 1941707) (lf 1941707)) (node (lf 1639371844329750628) (lf 860280998456541222) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3408193) (lf 8559955859918876213260) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 846753699786424332) (lf 548871)) (node (lf 6510092321) (lf 16912769148) (lf 7969885260326791331908) (lf 6510092321)) (node (lf 14832722061) (lf 927843783054721082) (lf 14832722061) (lf 14832722061)) (node (lf 16980484331) (lf 860290894061338662) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559947) (lf 3342697) (lf 7231925398996240449556) (lf 15944059559947)) (node (lf 12282388627) (lf 113257214492688) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 8265105228598277226574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295481) (lf 1044940129259290680) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 702645114753925252) (lf 13087146000) (lf 909828284765110308) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 8265069170114444247064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 111063492804616) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 1004423676739420234) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 981891933365026870) (lf 7748515314347014651954) (lf 14698373275)) (node (lf 47834058006599) (lf 1134992876326748188) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876165) (lf 882786897200971796) (lf 1876165) (lf 1876165)) (node (lf 3195157) (lf 891806189405683720) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 7231952416195958210572) (lf 10000375941)) (node (lf 1368103) (lf 136350381572208) (lf 8707854102468317904964) (lf 1368103)) (node (lf 12322920488879339945998) (lf 981894675969933376) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 1044957720237375526) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 3375481) (lf 7748515297854340235284) (lf 3154255887)) (node (lf 31339772796967) (lf 7379400274593406222360) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297584074776) (lf 15033303136) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16711884985) (lf 1044957721713770556) (lf 16711884985) (lf 16711884985))) (node (node (lf 14429642887) (lf 963877532842246168) (lf 945863679390810148) (lf 14429642887)) (node (lf 68723570860061) (lf 9150593950447406153752) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 860268902083624972) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 1004423677678944344) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 102265521045562) (lf 8117414170323392626744) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 136347495432238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 1044916484390510612) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 909828284765110280) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 8117450174931155845132) (lf 13355901063)) (node (lf 10994520702000933650442) (lf 85766202163216) (lf 8560280160873489334360) (lf 10994520702000933650442)) (node (lf 63227757748243) (lf 16912449600) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880275) (lf 828760194346844210) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 3441023) (lf 8560262109091584475156) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7379517368183718068248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454455960) (lf 105014501302310) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16846315739) (lf 1004423676336767044) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210772) (lf 900809546141335580) (lf 1062970465587003428) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 7379535384781250838556) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 891817738975625228) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 76968229961736) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 13423108168) (lf 8117540271112959230008) (lf 221207)) (node (lf 128106595147973) (lf 7896044233139708969014) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 122608163455012) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359023) (lf 1044942872669356040) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033271307) (lf 3342685) (lf 801722100888141844) (lf 5033271307)) (node (lf 129754989936780) (lf 900822184887795728) (lf 129754989936780) (lf 129754989936780)) (node (lf 48934106587207) (lf 123158724870216) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 1044957721042681906) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 100066497314832) (lf 972870983906312228) (lf 14161240211)) (node (lf 12416639129) (lf 10201071640) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 14965571592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 990900776048754758) (lf 16980599021) (lf 16980599021))) (node (node (lf 1946378251) (lf 113262784528430) (lf 7969876238833885413418) (lf 1946378251)) (node (lf 614467) (lf 9150485866255372320796) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1044957718492545036) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 990873288056143880) (lf 3227913) (lf 3227913))) (node (node (lf 1237135) (lf 1117005970372755534) (lf 8560181066288524214332) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 7896134305132256542774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 120959097602084) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 1044956066809085960) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 972854491231846412) (lf 1138821)) (node (lf 123156108116120) (lf 1008923975214694486) (lf 7969903274725300846660) (lf 123156108116120)) (node (lf 1613965) (lf 1116994970222854202) (lf 1613965) (lf 1613965)) (node (lf 1941733) (lf 1004410480183771174) (lf 1941733) (lf 1941733))) (node (node (lf 147336437276682) (lf 3244397) (lf 7231952420594004721684) (lf 147336437276682)) (node (lf 133603213598867) (lf 15033171984) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287348809) (lf 1008919573745631310) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872528070710259417144) (lf 1062972119954849848) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691175955) (lf 878287699444989976) (lf 1044936275599491108) (lf 3691175955)) (node (lf 102816351084699) (lf 119856968712216) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 122609640030216) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 1062960575552520266) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025429) (lf 107214598438966) (lf 8707746006181656166450) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 927841584031383598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 1044928579017981960) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3342667) (lf 8560117989505461846028) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1135043458626453624) (lf 7969939304621831503942) (lf 10847144912192639614982)) (node (lf 13893197967) (lf 1135017065582231616) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723048) (lf 860290894329774122) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154239495) (lf 3506553) (lf 8707745989688981749780) (lf 3154239495)) (node (lf 65424767508519) (lf 9150287705672744402968) (lf 65424767508519) (lf 65424767508519)) (node (lf 136903762043081) (lf 16912449648) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 891820484734795844) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 89620399128600) (lf 1062957271447273508) (lf 13745439023113)) (node (lf 1423205656064114716) (lf 819740897712652316) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 106390194929471084095537184) (lf 76972189581324) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 1062968266563772504) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 113260637044800) (lf 7969876246530466807864) (lf 121506840682645)) (node (lf 57729259987013) (lf 13825065006) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 1062972117538930708) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 1062950674377408520) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133315338247) (lf 3178841) (lf 8117459182130410602508) (lf 40133315338247)) (node (lf 12550758539) (lf 85769423388688) (lf 12550758539) (lf 12550758539)) (node (lf 12470512451469747699730) (lf 123152819290176) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16309182643) (lf 1004410480989077554) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 13086515216) (lf 8707908119275567382548) (lf 5570207763)) (node (lf 1515577) (lf 8264961083723387158552) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 122609103093823) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 1062957271447273535) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349909) (lf 10940022812) (lf 7969822193439333613606) (lf 101715631349909)) (node (lf 516143) (lf 837755300114546716) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 909804096918732812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 891789696731021320) (lf 3187075) (lf 3187075))) (node (node (lf 778263) (lf 1008916278633300040) (lf 8707908139066776682552) (lf 778263)) (node (lf 14564270277) (lf 927841584031465526) (lf 14564270277) (lf 14564270277)) (node (lf 1117020816129425608) (lf 108864469516324) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506479) (lf 990900775847247880) (lf 3506479) (lf 3506479)))) (node (node (node (lf 5033385995) (lf 3440993) (lf 891794094777729044) (lf 5033385995)) (node (lf 11142328850567594852390) (lf 109955995140112) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106488855) (lf 8265105225299742343240) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 882810542673657912) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243008891927830546) (lf 10939269136) (lf 846774590507466788) (lf 1243008891927830546)) (node (lf 2039993) (lf 1116976278525181976) (lf 2039993) (lf 2039993)) (node (lf 68725987057755) (lf 105014769303560) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050845) (lf 1044957722384859206) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959644171) (lf 119859854393390) (lf 8560181056392919564330) (lf 3959644171)) (node (lf 1663171) (lf 9298086840443081441308) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 81370236092436) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 97859890610184) (lf 3178765) (lf 3178765))) (node (node (lf 1826959) (lf 14362894422) (lf 8560199080687033729084) (lf 1826959)) (node (lf 15772377291) (lf 123157516910646) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 127556167467044) (lf 15772246187) (lf 15772246187)) (node (lf 3473723) (lf 6789068428839538032652) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 6936723446222775697420) (lf 1204359)) (node (lf 352291) (lf 1008926176385433690) (lf 7969939303522319876164) (lf 352291)) (node (lf 15906611397) (lf 123157785346106) (lf 15906611397) (lf 15906611397)) (node (lf 7584211023) (lf 945860936248999974) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155211) (lf 3375473) (lf 8707691946493453205524) (lf 1155211)) (node (lf 1548467) (lf 1008926169741606928) (lf 1548467) (lf 1548467)) (node (lf 48934106505241) (lf 123159664394326) (lf 48934106505241) (lf 48934106505241)) (node (lf 13872528070709319761976) (lf 1004410481660166204) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 5838921751) (lf 837759151089598488) (lf 909830483788398628) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 138548666662936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 120952655151112) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 1004421478253002834) (lf 2105567) (lf 2105567))) (node (node (lf 18143888187405) (lf 102265520652346) (lf 8707836078174203740210) (lf 18143888187405)) (node (lf 118211393167559) (lf 1116992771199516718) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 945837291984273428) (lf 16040927463) (lf 16040927463)) (node (lf 3277083) (lf 891810587452260360) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 7969840193544191967244) (lf 4764803079)) (node (lf 1035927981061849222) (lf 83567178874896) (lf 8560280150977884684358) (lf 1035927981061849222)) (node (lf 1695945) (lf 113257214492736) (lf 1695945) (lf 1695945)) (node (lf 7986896947) (lf 891806191083634730) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 3375485) (lf 8560181044298291658772) (lf 13892706439)) (node (lf 65424633258007) (lf 927825091356901400) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622395033) (lf 9150593984532266614870) (lf 123709622395033) (lf 123709622395033)) (node (lf 8255332443) (lf 1004413780731969604) (lf 8255332443) (lf 8255332443))) (node (node (lf 31338296188949) (lf 1134996726496591896) (lf 972888576092618788) (lf 31338296188949)) (node (lf 16980091067) (lf 6863008536317934354460) (lf 16980091067) (lf 16980091067)) (node (lf 15101304993) (lf 860280996711710732) (lf 15101304993) (lf 15101304993)) (node (lf 8658067521) (lf 1044957723861254236) (lf 8658067521) (lf 8658067521))) (node (node (lf 6936696433977169445004) (lf 1597504) (lf 7969885253729721565240) (lf 6936696433977169445004)) (node (lf 57729259986953) (lf 917550) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044900) (lf 122606955348004) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326245) (lf 972880879511109640) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205143287027277830) (lf 3342681) (lf 8117540246923703418892) (lf 9740205143287027277830)) (node (lf 1548459) (lf 100059853537296) (lf 1548459) (lf 1548459)) (node (lf 120410953375891) (lf 138546787516480) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582629) (lf 909832140035276850) (lf 16980582629) (lf 16980582629))) (node (node (lf 5570453523) (lf 119859854393379) (lf 891803990382395428) (lf 5570453523)) (node (lf 66524816023577) (lf 837753097870065688) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 105012755791880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 909835989198389318) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 828750302635278484) (lf 89620667564060) (lf 8707745999584586399782) (lf 828750302635278484)) (node (lf 11806208975238779568160) (lf 10469507100) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 972882532268441612) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 1044912086343319560) (lf 3260675) (lf 3260675))) (node (node (lf 1319063) (lf 1135017068199903304) (lf 7969876248729490063420) (lf 1319063)) (node (lf 1044953874296258756) (lf 1008906378532094006) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742763) (lf 111057050353700) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 990902974870536200) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11476770955) (lf 3539297) (lf 1044916484390027284) (lf 11476770955)) (node (lf 32439284424723) (lf 136347495432208) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215052822) (lf 9298167929425630068808) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 909832140437930040) (lf 16577880279) (lf 16577880279))) (node (node (lf 151734483877909) (lf 1335312) (lf 945853783786012708) (lf 151734483877909)) (node (lf 33539064487979) (lf 7896107267041817853976) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846489067610) (lf 105015977410568) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980353213) (lf 945866978798223434) (lf 16980353213) (lf 16980353213))) (node (node (lf 10537361555) (lf 878304194132918326) (lf 8560262121186212380714) (lf 10537361555)) (node (lf 178125716103234) (lf 10469900316) (lf 178125716103234) (lf 178125716103234)) (node (lf 7315693637) (lf 1004393986301149204) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 108856349065224) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 15033172003) (lf 8117540273311982485564) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 963870383332311094) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 129755190755364) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277117) (lf 7453151215494289850380) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 6789203536828359393292) (lf 1597579)) (node (lf 1466531) (lf 1117015863829921888) (lf 8117540277710028996676) (lf 1466531)) (node (lf 1695823) (lf 1135009369001164858) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 990896932522786854) (lf 7449731119) (lf 7449731119))) (node (node (lf 1286285) (lf 3482023) (lf 8117414150532183326740) (lf 1286285)) (node (lf 1515669) (lf 1135043453861691408) (lf 1515669) (lf 1515669)) (node (lf 66526963769369) (lf 123159932829786) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018089) (lf 1004418178241675324) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429659287) (lf 927848735823216664) (lf 1044938474622779428) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 8265123213309972791320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 127558314950664) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 1062964968028889170) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 12483584058) (lf 7305757431078695960632) (lf 51131384569877)) (node (lf 118211393151111) (lf 113254932676654) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 1004421474092253204) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1062947375842476040) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 7305793435686459179020) (lf 4765048839)) (node (lf 15570763942) (lf 1008889885857349648) (lf 8707836091368343273546) (lf 15570763942)) (node (lf 15034073288) (lf 14630469696) (lf 15034073288) (lf 15034073288)) (node (lf 2023667) (lf 990885382885965866) (lf 2023667) (lf 2023667))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 8560199058696801173524) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 1116976278525034520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627905540248) (lf 1117015860944175200) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980599027) (lf 972885278027612228) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338296188937) (lf 878301993364799516) (lf 990910671452045348) (lf 31338296188937)) (node (lf 1548445) (lf 7896026204447548293148) (lf 1548445) (lf 1548445)) (node (lf 843877) (lf 860290892316508172) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 1062977068226936936) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414155484147122316) (lf 10939662400) (lf 7748542339243313807416) (lf 8117414155484147122316)) (node (lf 57730333745161) (lf 1117010363385823278) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860028488) (lf 101161445556260) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326247) (lf 891820483057057800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138699) (lf 3178845) (lf 8707854071681992327180) (lf 1138699)) (node (lf 1548429) (lf 1008906378532012048) (lf 1548429) (lf 1548429)) (node (lf 1089988771729391762) (lf 8043708267617806041160) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110080740) (lf 990896933328093234) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 14161191059) (lf 89620398407696) (lf 828755793682972708) (lf 14161191059)) (node (lf 1405189058732695576) (lf 837753101091291160) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 138003407855819) (lf 81370235961352) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227422780) (lf 1004418178912763974) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 972878685320454294) (lf 107214597963822) (lf 8560118005998136262698) (lf 972878685320454294)) (node (lf 11806492703664705568800) (lf 7600959364060951412764) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 990868890211549196) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 882786895388639240) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 1008919577168183374) (lf 7453376421863937851452) (lf 1269911)) (node (lf 12175328519692063694914) (lf 8265042165009354391606) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040960235) (lf 122609640030244) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 990907372917112840) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624369291) (lf 3178857) (lf 8117315071340380995604) (lf 13624369291)) (node (lf 11289920813158002606098) (lf 1008916274136809488) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116164807) (lf 13825343566) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 972878680957845560) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 119859854393360) (lf 1062947375842476068) (lf 86321931657349)) (node (lf 67624059232299) (lf 9298059816646293913624) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101305051) (lf 122608700391432) (lf 15101305051) (lf 15101305051)) (node (lf 1056879) (lf 972888576562495562) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 927841589735833654) (lf 7969822200036403380274) (lf 12550627475)) (node (lf 15369576645) (lf 1008892085954936860) (lf 15369576645) (lf 15369576645)) (node (lf 1908965) (lf 860290892853379092) (lf 1908965) (lf 1908965)) (node (lf 3457297) (lf 129749620129800) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 1335408) (lf 8707854098070271393852) (lf 4362346521)) (node (lf 1663117) (lf 1116992771199991862) (lf 1663117) (lf 1663117)) (node (lf 1639378441600868458) (lf 860285396503117862) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440961) (lf 8707529812508821061644) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155659) (lf 3178821) (lf 882782497342259212) (lf 155659)) (node (lf 10805813401) (lf 16913031292) (lf 8117459212916736180292) (lf 10805813401)) (node (lf 15906463885) (lf 12482773050) (lf 15906463885) (lf 15906463885)) (node (lf 1941739) (lf 882796790993641510) (lf 1941739) (lf 1941739))) (node (node (lf 1206980094371930122) (lf 3506539) (lf 7305712375291212873748) (lf 1206980094371930122)) (node (lf 16308953267) (lf 1117005965339246608) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 9150548944137946316878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621024313) (lf 1044936275599810616) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1237015) (lf 136350381572112) (lf 945857082320945188) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 927825093638864920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 111057050353672) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 1044946177043005514) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 1008906383028650038) (lf 7969876243231931924530) (lf 8043618171440365453450)) (node (lf 56630687948871) (lf 9298275991627431346204) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1004410478975811604) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 909820588183601160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 7305739392490930634764) (lf 13221601413)) (node (lf 30239724199943) (lf 136352529055856) (lf 8707908145663846449220) (lf 30239724199943)) (node (lf 12322920488879339913230) (lf 1008916274136809536) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 1062954526560845862) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301739535) (lf 3424633) (lf 7969876226739257507860) (lf 5301739535)) (node (lf 31339772796951) (lf 85772107743256) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691900407449987383320) (lf 136354475212896) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956185305) (lf 1062954528037240892) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429905047) (lf 981891931351760920) (lf 972885277557686308) (lf 14429905047)) (node (lf 68723839311901) (lf 1116976278525575192) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313305) (lf 666609717040283660) (lf 70925010313305) (lf 70925010313305)) (node (lf 1958111) (lf 1044953867785855064) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 107214866874426) (lf 8560136028093227171896) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 927851479636181038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 1044957719029415956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 972878680487821320) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 8560172032700990390284) (lf 13356032135)) (node (lf 10994736881380318601250) (lf 900805692213133328) (lf 8707854113463434182744) (lf 10994736881380318601250)) (node (lf 63228026183699) (lf 1008923970718318656) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 860290894866645042) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 3473791) (lf 8707836061681529323540) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 7600878297068635340824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 122608700391487) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 1044942878508122180) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210760) (lf 900827138327379996) (lf 1062977062656868388) (lf 84628054252200188107210760)) (node (lf 532543) (lf 7600896313666168111132) (lf 532543) (lf 532543)) (node (lf 942183) (lf 891789698409218060) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 828739301008310280) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 13423370312) (lf 8560262128882793775160) (lf 221199)) (node (lf 14564270279) (lf 8264979114614571089974) (lf 14564270279) (lf 14564270279)) (node (lf 16712016101) (lf 107764957872164) (lf 16712016101) (lf 16712016101)) (node (lf 3408175) (lf 1062957271447273480) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2885804043) (lf 3318163) (lf 828743699055018004) (lf 2885804043)) (node (lf 25841409253391) (lf 12482723856) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254355) (lf 13422690376) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986896983) (lf 1062954527366152242) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161436819) (lf 107214597963792) (lf 1044928579017981988) (lf 14161436819)) (node (lf 16711622839) (lf 981868287690801176) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 105014500835336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 1004423676470984774) (lf 16980599005) (lf 16980599005))) (node (node (lf 3959660571) (lf 1335342) (lf 8117450191423830261802) (lf 3959660571)) (node (lf 680003) (lf 9298059818845317169180) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1062954524816015372) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 1044916484389896200) (lf 3260681) (lf 3260681))) (node (node (lf 1564823) (lf 1135020366734786638) (lf 8707755018878469062716) (lf 1564823)) (node (lf 14698537163) (lf 927841586313281590) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 120952655151140) (lf 16040943787) (lf 16040943787)) (node (lf 3326265) (lf 1062970465587003400) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 990868890009763852) (lf 1204357)) (node (lf 1335331) (lf 117658683834454) (lf 8117477227315245695044) (lf 1335331)) (node (lf 1941725) (lf 8265042167208377647162) (lf 1941725) (lf 1941725)) (node (lf 2072813) (lf 1004411579695415334) (lf 2072813) (lf 2072813))) (node (node (lf 147336437301261) (lf 3309933) (lf 7453313349478921994260) (lf 147336437301261)) (node (lf 8929061901273685835922) (lf 917520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 9150593980134220103758) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259286072) (lf 882808885621547068) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5838659603) (lf 107212584632344) (lf 1062950674377408548) (lf 5838659603)) (node (lf 138001260109995) (lf 123155503644696) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 118753631862792) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 1062960569982378058) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025421) (lf 1116992774085738550) (lf 7748524321546269409330) (lf 33537051025421)) (node (lf 98531217785703672605851654) (lf 12214255662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 909832138022010900) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 1062942977795899400) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 8707691942095406694412) (lf 1006706695)) (node (lf 12282290311) (lf 702645106632753168) (lf 8117540278809540624454) (lf 12282290311)) (node (lf 16040714439) (lf 13825065024) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200706664) (lf 882810541734133802) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301723143) (lf 3539321) (lf 7453376399873705295892) (lf 5301723143)) (node (lf 65424767508503) (lf 9297861658262689251352) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441666201) (lf 138555109113976) (lf 119311441666201) (lf 119311441666201)) (node (lf 8389615723) (lf 1004411581708681284) (lf 8389615723) (lf 8389615723))) (node (node (lf 48929945346069) (lf 107212585173016) (lf 972886377069330468) (lf 48929945346069)) (node (lf 1423205656265465884) (lf 900805692213280796) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 12987084341976450695200) (lf 122604942032908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 1062972122102333528) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386137229) (lf 524323) (lf 8117450199120411656248) (lf 103914386137229)) (node (lf 40136939708425) (lf 14362001454) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 105014500835364) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 882808885621522440) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852209159) (lf 3211609) (lf 8560181039900245147660) (lf 40133852209159)) (node (lf 15772115115) (lf 1116978477548142608) (lf 15772115115) (lf 15772115115)) (node (lf 12470512453668770955282) (lf 1117015860944044096) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582643) (lf 891817741525762098) (lf 16980582643) (lf 16980582643))) (node (node (lf 3422740499) (lf 10939293712) (lf 828753594659684388) (lf 3422740499)) (node (lf 35737953558553) (lf 819738702581776408) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978123) (lf 122610042732607) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298289549712696230074) (lf 1062957277017636932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119307817394325) (lf 13087506460) (lf 7231970444888118886438) (lf 119307817394325)) (node (lf 1564859) (lf 9150422815860589019164) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1004413776973873164) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 909804095508938760) (lf 3195139) (lf 3195139))) (node (node (lf 778255) (lf 1008916280780783688) (lf 7305793462074738245692) (lf 778255)) (node (lf 15638012101) (lf 12214337590) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 108858027065380) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 1044943972181000200) (lf 3522863) (lf 3522863)))) (node (node (node (lf 5033517067) (lf 3473761) (lf 909808493555646484) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 113254932676624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003847) (lf 9150548940839411433544) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 882806688410271800) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891927830546) (lf 109962102112272) (lf 882803388063301668) (lf 1243008891927830546)) (node (lf 16711622809) (lf 1134990677303099416) (lf 16711622809) (lf 16711622809)) (node (lf 53332555816989) (lf 105015306240008) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050813) (lf 1062958376529264710) (lf 17249050813) (lf 17249050813))) (node (node (lf 6107127819) (lf 123158389325870) (lf 8560199070791429079082) (lf 6107127819)) (node (lf 1728707) (lf 117658213859356) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 122605478903828) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 101158828146696) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627507527822) (lf 14630469667) (lf 8707773033276978577468) (lf 8191210140627507527822)) (node (lf 14698504331) (lf 12214730806) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023324234301610) (lf 127550328922148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 6936642381429482881036) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 7231871351402665394188) (lf 1335431)) (node (lf 417827) (lf 1117012567442522202) (lf 8117513256112264724548) (lf 417827)) (node (lf 14832672909) (lf 12483166266) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 1004418176765280294) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3408241) (lf 7231970434992514236436) (lf 10537246853)) (node (lf 1466517) (lf 1117015860944044048) (lf 1466517) (lf 1466517)) (node (lf 66526426882073) (lf 14362214486) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130793) (lf 891816086688284732) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268893331) (lf 89620398735384) (lf 945859281344233508) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 8265105198911463276568) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 122610311200776) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 1004423677276291154) (lf 2105535) (lf 2105535))) (node (node (lf 33537319477269) (lf 900822190994817082) (lf 8560280139982768406578) (lf 33537319477269)) (node (lf 127008023060679) (lf 102258876825646) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1004418175557320724) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 972875381952888840) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 8117414146134136815628) (lf 4764852231)) (node (lf 1515687) (lf 900803493189845008) (lf 8707854103567829532742) (lf 1515687)) (node (lf 1843407) (lf 1117005965339246656) (lf 1843407) (lf 1843407)) (node (lf 8255332435) (lf 909832139498405930) (lf 8255332435) (lf 8255332435))) (node (node (lf 113259295359110) (lf 3391869) (lf 8707754996888236507156) (lf 113259295359110)) (node (lf 65424633159703) (lf 10200924184) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930329) (lf 1117010363386036310) (lf 136904298930329) (lf 136904298930329)) (node (lf 8255332411) (lf 945863686705791044) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 1044946171204288548) (lf 31337759285257)) (node (lf 12685107357) (lf 819740898383806492) (lf 12685107357) (lf 12685107357)) (node (lf 17248821465) (lf 860285394758287372) (lf 17248821465) (lf 17248821465)) (node (lf 8658034801) (lf 1062970471157170268) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 117658683621440) (lf 8117459206319666413624) (lf 8117288054694580748428)) (node (lf 57730333745221) (lf 16643981358) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 105015306240036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162407) (lf 990895278289027080) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989885118226438) (lf 3359067) (lf 8560262104693537964044) (lf 1188989885118226438)) (node (lf 1400973) (lf 900819985864507408) (lf 1400973) (lf 1400973)) (node (lf 133605092909203) (lf 1135043453861691456) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072825) (lf 1004413779524010034) (lf 2072825) (lf 2072825))) (node (node (lf 10134659219) (lf 123156241842243) (lf 972868784883023908) (lf 10134659219)) (node (lf 1405158271937331224) (lf 7379535382582227583000) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 104576584825608357357895706) (lf 76972189384712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492541) (lf 909835982755938374) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 972865490711134356) (lf 107212853608476) (lf 7969885243834116915238) (lf 972865490711134356)) (node (lf 11806492703664705601592) (lf 1008892084880932892) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 972854491702034444) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 1062926485121237000) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 13825064995) (lf 8117450201319434911804) (lf 1319055)) (node (lf 1663051) (lf 100063074844726) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 122609103093796) (lf 8255266891) (lf 8255266891)) (node (lf 3277107) (lf 1044946171204288520) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624254603) (lf 3162467) (lf 1062930883167944724) (lf 13624254603)) (node (lf 63225878470707) (lf 138546787123216) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748167) (lf 117661569302606) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 1004418177973239864) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657363) (lf 1597456) (lf 972875381952888868) (lf 86321931657363)) (node (lf 33539064487963) (lf 8043681219631762702360) (lf 33539064487963) (lf 33539064487963)) (node (lf 1567305453124927516) (lf 103360468844552) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872513899808129212) (lf 1004418179181199434) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361547) (lf 100066497396790) (lf 6936804531906789441586) (lf 10537361547)) (node (lf 1459221259681833026) (lf 136349911810076) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315693605) (lf 801722103908155412) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 118753161674760) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 15033172035) (lf 8560262131081817030716) (lf 4362346525)) (node (lf 1663173) (lf 8265123229802647207990) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314408036) (lf 129749620613156) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 8560090967907697573900) (lf 1335443)) (node (lf 19596091426) (lf 1117015865977405536) (lf 8560262135479863541828) (lf 19596091426)) (node (lf 61028197556295) (lf 9298276008120105762874) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 1004423674323501094) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3506545) (lf 8707709960891962720276) (lf 1171471)) (node (lf 1548437) (lf 6715317487938654404632) (lf 1548437) (lf 1548437)) (node (lf 66526426767385) (lf 14630649946) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018073) (lf 972882535489667132) (lf 17249018073) (lf 17249018073))) (node (node (lf 12282159251) (lf 10200834072) (lf 1062952873400696868) (lf 12282159251)) (node (lf 1548349) (lf 981868289167409176) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 129755190755336) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 1062972121699680338) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 13087752250) (lf 7453331383668640809016) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 524334) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 990896931314827284) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 846777889042399240) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 7453367388276404027404) (lf 11208351879)) (node (lf 1400875) (lf 1116976278524854288) (lf 8707908148962381332554) (lf 1400875)) (node (lf 1728595) (lf 15033172032) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 1004423674591936554) (lf 2056435) (lf 2056435))) (node (node (lf 1224996691971784716) (lf 3359103) (lf 8707773011286746021908) (lf 1224996691971784716)) (node (lf 100617327796375) (lf 1134990677302951960) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570648) (lf 1135030259722092640) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980599019) (lf 1004421477313478724) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846089) (lf 837759151358033948) (lf 1044953867785797668) (lf 48932092846089)) (node (lf 2072765) (lf 819740901605031964) (lf 2072765) (lf 2072765)) (node (lf 876645) (lf 882810539720867852) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 1062977062656868447) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615890572) (lf 136350381572160) (lf 7969903268128231079992) (lf 8117414157133615890572)) (node (lf 12101532535098123534404) (lf 1117015860944044078) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835915977) (lf 122607894986788) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162411) (lf 909834881834975240) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006739467) (lf 3244381) (lf 8707908114877520871436) (lf 1006739467)) (node (lf 1941693) (lf 100063074762768) (lf 1941693) (lf 1941693)) (node (lf 1089990970752647314) (lf 8265069196502723313736) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 1004423675128807474) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 107212584452112) (lf 846770192460890148) (lf 12013723795)) (node (lf 1515703) (lf 9297996766251510611992) (lf 1515703) (lf 1515703)) (node (lf 120410684874907) (lf 122605478772744) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 972886377539240006) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 972878685320454292) (lf 107214866432046) (lf 7231970447087142141994) (lf 972878685320454292)) (node (lf 1597507) (lf 109961632350236) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1004423672578670604) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 891794094777597960) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 1008919579315667022) (lf 7748524327043827548220) (lf 1269903)) (node (lf 12175256455500754599946) (lf 9150485880549023481910) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846266603) (lf 118760074313764) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 990910671452045320) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624500363) (lf 3211625) (lf 7231889370199221420052) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 1117002666804314128) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211661586583) (lf 136353267253326) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 1004421476508172344) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537345173) (lf 123156241842192) (lf 846777889042399268) (lf 10537345173)) (node (lf 67624059232283) (lf 113259898847256) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103322218715) (lf 108864469516296) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 1004421477716131914) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 13087719478) (lf 7231970451485188653106) (lf 14698111123)) (node (lf 13490495621) (lf 9150593952646429409308) (lf 13490495621) (lf 13490495621)) (node (lf 15638241477) (lf 1004406080929234964) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 972868784883023880) (lf 3490065) (lf 3490065))) (node (node (lf 6509830169) (lf 917571) (lf 8707908141265799938108) (lf 6509830169)) (node (lf 14832722117) (lf 1135007169977909302) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441399517284) (lf 1004400584578973734) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473729) (lf 747674506507878412) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p35178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8e3d281d08f3f1ea40e847958f4607423aec79f03a105ce3ca817280131d7400447598eb200223aac75500111d4e3a980088e9f1d3c004474b8e960022184c34906110c161a48304860f0d2418344d58a2e1352239c51908e511d628c84748847146c21144278a36109a1efc36507bd0f8e1b283e287bb0d941ee444f86ce113a296c5150a5914a628a85288a5714542955345840a4d1299fc34f267d4bee29092faa65b086c9965317869e4c5a991c36f26454d5e10192e2a57b1d0495e52f58bb24bd296bc64d25ad4d562bb9250a5770d8c95d43818afe0e02945c34f251510ce291843289c3147c27043f586da0fd2162c35105890b261a882c885970d44165445986de116218ec34f06390c5e1a78316862b0d3c18a4235843208d292ec21b24b911861b7846088b70dbc22d43a586d60e92244c5210911121e2908486890b148424242c386a20b0a163c351058d0a3e10e828e84a7086c12943a786d60e9a1d1c36b07450e7e1b5839e87430dac1d0445f86de117a240c5210901120e29084828a77147429d44e98a3e13a2272c51f09c9138e28f84e289cf147c273534b86d64d2a9a3c2e9268d4d0e2579342a63f0dbc98f52998a424a62952c35125494d4e0a2886d0f1f22a43c747a18f4207429a8c0cd269f03cc9778372909321cc42447db91521f6a9a6c04707a94d2e02385a5074d4d2610e86c30d7a0a3a9a3c3510ce6046c16353458a2a1d04296445d86de11729a1c11d26614d060fb832102ce068a3cec8050f394cbe102932ea67f1b0c18b45318a2a14c299ec5210a3a12ea99dc35102360b0a99cc86d114f22a445353379f723d540cc8f66a66b4cd499b819d033e3d0a99bcf6503323d4a99acf5b1e92066c7db437986c203c4977837888bb193422e533382ee02440da53318a4219e41cb848688bb039c22e532f8a2a1d0429692bf06b54cb61b685ed0ad54cae28e84b504161d1429d4319869e0c62994c1d303ba0552993c1db03d20552992d31b040e07740dc532381ba117a990c5210a3a12fa98fc51f0a42116298ec5a30b3e1caa13ec21704f94c6e1038154a6330dbc06e845ca62f1b0c18c531586de1172989c58d006a16e4988c0591107220c3b4c8670ed14a1e31687c5a50e1f12987c0a504e11d7e2c8863505661534116875f10f50c6e1a7831aa61b0d3c361831aa61705e40dd53098ae216e2983c21500c6092a918d231243e0ed4902525ba4b60f52918c3bb075e48c2982c49f18d94c0e24b8491092a31ca980d301027e04e47f65301a05204dc7fb52ff877615c41bc470f8e321c3c35552fd8e621b7297dc11d090949ce1b285d924e64bd297cc1d303ba055a97bc34f0c7e190c18b52f5842a01bc125437b8aea0dea3a6c5750baa0d8410a80630e99203e433880ea5e7074c0ee815ca5e34a54078478990ce1e22977c8110f171fdc3c552ed8ab2156c36752eb8c2e0d34052826ea5d318ac973c8b71172225a972c73506b14b8e28a873d0a5d4b862bb85d5042a018c928824925bf4a0c3d552dda58e1d0c39552db86d6148c29083a6a5b304fc09c908c8fa301bc124415f91621f420adc15b03aa057a96bc0e708c10aee1a582baa5ab1d8c40452bd868e4af2969c49116294b463fc92cf91821f123cbc8b90f2d4b3608e815ca59718b4964d287105d4b1e35f86bd0ad54b1636085070ded4b0e30b862ca583145410292bd0a5e4afe400887190e621c295ec20506b906fe28f834f0d9a1caa0dec1bd03a606fa956c54d255a17fa111c57304454aee2c9803d07214ae692892b780ae4ad63d6876391661d8a959c3f723594ac63df87aea55f204c40352ad911222c443b52ab8ba617ea954c36106f54a9e2ea85fa86ef0ddc2ff888d90161efe451888c84434424108856d0f7e08823adc80f0eb64a863d992508f7f1ecc3ad880f0b0a4a848d6474d84961efc3a6880706f54a9633e8127058d4a8e3d59250a5430d842b6837a9047208c4588806a53f066c046529d842a15e4110437386c20dca94dc0cd01e54a6633e812709094a5e0fc81d10a5a1e7c4608868a52b1ec43c3c8930f0d135e26b81d110b222e43d05293811a4a4641188b10ed94a3e34b869d0e551a9e349869b8f2221cc456460187a6173434d86a70e5517f6300853f0bf94a362e985fe87030da41e88380a5171b2c18b40d98a8a16da06bc0d901ae07ba3dec11b05c205523afc75f0f79206e433881aa5131c3431688bf250f230444a52859162208a409c74d1025438e2ea85d321c54a0e45887bea503205441252758baa49d293fc11d03dd1f9e3af87e6907b17542e991628eaf1d5c41e527d8b1a0e3a43fc5b90ea31d4443f47d78eae1f5a40ac751102949ee21b84c4a4f3209c451883aa4ef0da41c047b98f7222cc3e95275911217fa939c3e124e320ac3e1526f86d20f3c1c0526d8e6218b2935c8b30f7120ae3ad882aa4d31cdc34747b791621eda3f0c7b711621f82933c7d50f83228c3e0526590de1df644e877ca4c704840928022823f048c08f8022a4c3046408b8022a4bf0294060435b868e0d6a92ec07904a52a265488a8d091e2a2292dc3a5086a0e9a92cc1d503ba06ea92bc2070236057200cc2190032157411a525583ae077c0dd5253875a0eec1db8fcaa4a30844110524f807e010c0f7437586c20dd2926c20506b1) (ReplayFast.packedGroup 6 0x16a41ea53d181624f42a33c11d02ad519602c9463a56a4942a30c03300b24b541ba545f830a1b34272486b8e6621aaa2ec74728a1516e9b9835ca8b3059ca2bc6b30609515628487450c1e0ce437b54538e6613b42975451841214eaa27c74128994fb610193eca89b080c298544b8cda045415e54498216198c23954478af20dcaa22c11f00460a1416354438c2a18aa3ccc89b0f3150ee33282d30d194c162788ca8a6070b4c0848665057932d624b8c94962f32d45928af909262c5a65ad303260a32d2a1ad435162531bea1d8c6ea88306740cf8ff6a877126ca1d543f8c2a1ea2a1ec127091149ce358927298df50f4637849d15e950f6247849115f550ee24c848d163550e6331868e81c3039407081eea86f126c634543589322bcaa19c4f107c550c60bc8333036950be0bd83ed09cd4f9602893e4a81f0454a0747eb8fd61fea9fcd3f906e54dc61029370a85b05e498b530b8a1a0824985542b84024baca14c73f259e1fe41ae53dd8f524f72a13d265017d50963ab844ea7bf4f7c05f48c98a2a124408588c90a61508e019822ca84301440a353bd83f24ef2a0fc83310dd507604e81b4a837227c3155419824e121aa0bc8930f8d505608e848690d714b443586dc8fbf0aec3ef8886a4e71ccc939541386de0db4271541182f206e2a07c66d05754f8e1f7818309cd4ed630a87790efe20bc44f93e290634ed4418540d822a19b4462540b8c2e089445154098f1e1e52a03c0330b1e231aa02c3490fd21d74182810704e60b1a9e2c427084a16349e283e2a807022ca00c77710214ffe125803327fb1d643e153fb904e1d4a9fcc5b927ef1d4440453cf869e4f3a9fac78f0ffa0d729c0c6c127014fce0bd850103754fc61ad81a527df1e6c40053ed814e02fa9f5d3ab06e54ee60b393b8a7d31f1431553e782ea05dc01153b9864a4ee29f2c109028d4f8e21383b10c594f863209318a7bf1df43d153dd912a18aa9edc7110e321bda9ecc77711214f5e1298264a7ab1d1436186f6a7a719d439553d18c3a10929e7c6c70632191e323872aa79b187413753cb8b724f263a887aca78f20044388530a78b20ac3d253c38d960c6a27fc6c109fe1bda951c74b25454f060b3832103494e261939388a77f029405f53bd89e61ccc297539d864e4e729ddc23f25d54ee63598306a76f161493b527f8a4249fa9dac84508e94ece25592cca7630144060476f811a16e43a8876ea75f08149b4535da6ba18aa9d6c617271f1cfc9c753ab8f6a20429d4d2650a614e9e9678778a74b07940aa53a3841614ea9d0c3590f22051a9cfc0b1084d4e760fb84f326d14e6e36684e8a733046c163466b82be153413e866b0c261ea29cbc3d726cf18549b35395814e109c1da862ca72702949c8c35b26e602fa9c7d37726be18aa9c6c79d11794e2e08d82c8a4e749cc29753898e6a0d6a9c3c17b09cd4e1630a8424a70716941d2538187ce139a9bfc57726fb4d5495885fea6db4db4212537b913e18b29bcc3e70c5f061436684e68c5318bc37e8628a6ef07dc9bac73f06b54dce3bf8800a6e31d041ad536f81064db61eb841aa6d721c43e653698e820d6c95f852ea6cf029c2125365913618b29b1c6c109cd4d8630a8385084d4d7e40188a0a6bb4d6429847918f2220029adc52f26b321c444f48c191820302989c61d04e14c3e06092e5918218b2960c75710194a5e35884d4a4fb07940ae52738dbe21ae449886aa49b4d5c93280c091971ea443448c98eba21a2463c7590f4923160e88878918702fc31588c18f02228245fc0a7018105960b2874a91731fc443a48b78a2a4a5a1bbc36106ed1d7e109875e91670ed498948b1868e4b02454c06f24e5228e1a6930e913b0d1c972487386c20dea3e8c5d90fa1219e1b1927c844708441114279842e09e210fc211043d0d761a3835c84df0d341374247842a091a125c2150495092610a824887cb0d941f2485b8402497a297c5150a5d0e2e1b1838a87230d8c1c842bd86960af2116c213045908ae109822a84e30d34138426b869a09aa1f0c36507c10ae61a582b884db0d341364245842a0912140c217050109fe10b827e84f7085c13d4805868e49321acc34706b10d5e1a3835686ab0d1c1aa444d86ce11321c6c36307190e3e1b1838e87270d8c1c9444986ce1122228c36708a1112e1b3844a884b146c212479f900a1e7a401c80510051fc640287f08fbf20143ef47cf900a1f3a3c9c8050f251e06402878083a321cc0e8479b90e61e6a41ac87310692086439885a8eff21cc3bf47f790e620823c8c8730f2100263fb80088f6b1fdc3da47778fee1dda3b5c7f70ed51d66433875890c7219c431485390ce214a3bac8670ee920fe433883e9137227444d4833913a20ca40fc89d103d1f2e44e87ca908b22a44224893917222da42cc8b910b11fae45c87ea8f5323043d4475d91821d7242bc8c110ad210e4608842905f230441747e991821fa20b9c89302e52186449886090a3224c42847f591261fd23f2c8930fc9217e451885e904f228c41347f391461fca3b8c8a30ee1213e459884e8fc722cc3f1454d916215323a5c8b10e9520e645888388e1b231c386488791961c3243dc8c30e1921e6464870c90ef231438647a9917e1c322edc8870bb5153643b854c8f4f21ec2a647a590f215320e8c7a703a1)) (q (ReplayFast.packedGroup 6 0x37346708dbb006a1634a4194cd07225374340868902560b542318ddf179610ec25f4ee9a93202b470483bb075e3ba2a7cd2b5043d53de3209314a9eb1b6469854f38c8215aaa78cbcb05a630aaa77c56104a553b635085cca9d70d3c1a894e98c860a3aa73c0cb019a53966db94a51bb14b5696a8372a9c7018c0328e2f296e3ac2a70c6810b99537e1b992d500ad537640888090ed61d4402c82d32611536ea6d85730ae2371aa6dcec70af237b2a6cc7db0f29535e066819d01e5211e4198846a9ab03543a554d3869e0d4406d828ea9a3042ca1c869b8d360512a67d4790f8a228aa63d4c724a1533601a8058a99704dca3254c9a79216d2a63c7ad0ea2520aa62c035298704dc02c54c1a7d6494267fc3ad077633faa5fc07504a552f6031808aa977156411a53eb876a4faaa5cc7ab044552de1a794b58bda01fc12948678b1a00d410b85d524a21eac3d987ad102615343b4875110ce0e4431d86390c6a01642db85b90c2a512439b884910f152ce2ea854ca9631ed41115499847202b2a46c5d907c136266a28d8903363b8a9e5c5732796088a958c51b01620742713c8150e9d28ce51982d114693876065948c9c231d643d94e0986a237ee2d28047046936be09b948c9a6315dc92892b1251902b6a588e09015a38746d794b31a6237ec3d587b30f5e4a143ba87bf08160fdc7138e110aee5264946943380ca50cc04654b3a962103470454b19b5e52be2bc875b8eb64aa2662c8910f6a4942056c4eb198a02b46d78409081e10441fc8e091c4e34c4708857929324d5403287ab0f661ebc94287750f7e0f8c04685ff02d207dc193938929534fbc0d15303827e0162710c579077251ca70cc0651c2b1ecc3ba808c9c0b15cc1db94729c0316341c54dfd80de17641f14d7180ca0232673c5330979331670a80ad06a235c470e8dfb0f661e240788cc51c0a1bd414d8e01059e0b545f8865919cd33169818e151bf61eac0af87b30f1203cc0788e211c32389ca4c87af0f7e02b4662834f068a0c8419385f90e7e52a470082931bfa09e431c863502120af43ed8b990c2e21daa54ce151bf61ecc3c480f1015a0d3c1a882cf17854c0e70a8dfb0f56057c3d9878901e603c47108e191c4e52643d787bf015a4c0c70283270bfd4c0e056829b052a38046fe82cf04f938666b88e1d0b021bc46734c1986420c9c60c4ce799ce38546fd87b30f1203c407987ab02be02b409b81391c02386414d82930d4a38146fe865d064218c413f4e219b5e35c470e85790aee382420a8e269ae338546738dfb0f661e2407980f1033a04dc6b84dfb843e36ba6b8ce050536380217bc80f255102b617b80ad29510bde6d782f71c4215cc6b892510f661e2470a80f31a6235c40cd8e1d1bf610247044dfb9b5e0bdc710857324a21ecc40783611bf60dec7134dfb815a097c702461385d62b52056d303015a184c12b8dfaa60736bc17b8e210ae635c492887b30f123854698819901e502b66d782f71c4215cc6b892510f661e2470a80f31b5e0bdc71085731ae249443d983250159184e6d782f71c4215cc6b892510f621fd43d5928306524bd40cc819d1c22184c6984d719ae20a7411e82f785ee38546d79303295703cc3c394a78f62087a981cdaf260615dc71385791c120bdca5384151c39529e0cd819d294d4c0e6d782f724a21ecca5580ad8f1238546d78211198a0d3c1a2835101e203cc0f98c45180e2e7c5e789b30cae059c0848c4326061f740e880ad01521d62a55cdaf05ee49443d987891c2a03cca55834f06a2301c5e7832504ee381414a8dfca95b190432e54ab9b5e0bdc92887b30f121eac0af8e1501e203cca558d310332381414d82951c0237f409d827d1c320b4c3508c42a9570d3c60383252953097470254a79c0a098c6984e15819a032c70a8dfd294b0d3c1a894a381ce193414742f79ae20a7c17b54a18a66131217bc2f7052e37f21c0c029070152662ea94991bf52e5e3df85f89713087c335d49301150bde6d78e0505ee095c1308dfb1c4e0bd42bb92510f561ec494187f525ea0cac70886d90c27101470e42f799ce38146d78cc5069e0d141a882f717822e5c3358e2704ca4d54a4c823f0f62184c3fa832b0daa1b5ca4f829d05523802335c34f172e16a42f88c0b0c2e298c45187c50c51184e6d782f9a6aa1ebc3df85770bf50bde6d78e050b5208ec10f8e010f621f9417b86810d420b7409f8e1885ef36bc10f87af0f7e1ec43f287ab05ea37ec17c82f706a2184c335896198a60b4c5eb466b9b5e09645758e2701fe15dca4c85f9064a2d62309cdfb1b5e0844662834504b2389c2bb949917120b7416b86650e6e09dc13a949f12c215343358613112a18b2a4fc61704da52763e7888697130d14098813d17120b4c5d2949d14e92e261a2835117122954a4ec0a525d61f2c3d1549b80c60232a4cc34f0b9e174c129807f1c21525e17a94958baa4c1aa49c7710f5d52461dc8372a91f066c079548d81e24a54111548b876a1634a44c0350721521e0789485a52a4942a41c3ad0b1a4c22a40c477263151fe2cc83a4a8fb04ec078547b8c824c8aa3cc6170c55512624b9448a8ef0d2435987a8a8eb1cfc9c8c201272151ce3ad8372a8e3115c24446478c96191a36fc6b30dbd51be105811d0a7651b63888486a8d7198c249868aa8d3) (q (ReplayFast.packedGroup 6 0x15d46fa810f1b662f0c17a82631b812f0e1a78351178536266db80ad054a0d3c1a88d891ad64a745e78bc305aa2fc414f86571b820c8c5f9529d9ad602b4152834f06a22f3c5648bc3053e03fc6e08321167536266db80cb1b1203c4763c787101a4aa26c4c13719c1150e6c485431b8e34ac14b82951d8e09846b58dc104ae36cc6fa85d525370d3c954881110161e2c3df80f30bfe0c9c603c325180d3bbe1e485cc9dd309846fa4e67826e0eec1bc45439b120d3c1a88dc70c860a3c14b80c51ad615c42ba856d0a8602b4109864305260a546e08ded1a5637d46dd810f1b66399c3c184071ba601bc3a5803319c1399e07880f3027606746ef8e671bc936266c4857905260a5c7368d831d8e087c3d9878901e204dc67c4d898eb6362276ac55b0aa61732763c0c529d53b0616982d5179d3aae2cc85cc9ccf1bc4350865c9c9f15ec2e64d89852e34fc6c48d8280a700cc09b80529b1309847678d8904ba3a426c4d4a51d6e49443d587b30f5e4a0c3c487bf2536067476084051d62362471bc2571c5d36262ea85ff064a4bd2558c2d105aa2ac26a2c34f297d347e5e980ac99ff00cc02c4bd3844a08f25c5d28725fd212e11185e385ee1eca087c34f0bc652fa056cbd31d8e15cc5c58cff015a088c3d9880f1dd2526469f40ad99fe2e2c4258bd31d8e15cc0568e09021e3514a5b8d1f1c9e392471593eb2539347e0878d4507f652dc67f8bd317163b1c2b98211015a3824a5282230f561ecc409880f1dd23aaca8194ff29c63b3c75b8e2f06c616341c887590baa347a6a2ccff17a62e2c76385731d620eec69ad28706e5043e67f8bd31716212c7638573015a3824032810f1a6a393ca608e489a6b0d9467f8bd317163b1c2b98211015a3824a5282230f561ecc409880f1dd23aaca8194ff1d9e3adc2c683910e96174c68fc4450a99043e032836519fe2f4c5c5884b1d8e15cc10880ad1c120d142f882230f561ecc3d688130ed2203c3a88ee91c923aac664950329fe52942c68391071e53343a580570b6e16e475b810f0c2a10840fd80d30e6e0744a0d4cff97a6212c7638573081610341fb840919fe399c69b8e551cba342e2e9806524a21eac3d987af250a1dd43df8eee99ff10241fb840d08162f4c5c58ec7042202b4704834f06a2529411187ab0f664a143ba864329a60a3c062801b002a08d42ac825319fe342c1b280650eb2023401a8d889a172f4c205840d07ee1024a528ec7015a088c3d59285069e0d44321828f0036005411a855904a633fca6987b30eea38dc7808cef1b1d33fe6b38d511a96356c69a85d300de3b525c5cb8b294a3b1c5e982230f564a1467f840d07ee102468f8d451a1633546828d131dc7019476ac4c907c535162e98d049a3f33fc2058d1e99df066ca4d4b8b909633ba433c3b52999212e425840d1716212c5e98ec70ae602b470483f70812494443387ab0f661ebc6a28ed51dc64a143ba8e8b8f7e3a2a777c3e3011a13c4946486797162f4c763857324a2219c66a87af0f7e1ecc3ba87ab250a212c20483f717a63b1c2b98d131a0a3a2e94685d32865219e5e98ec70ae649443d687510f5e1efc3d987690f56204c2c68363109610241fb8b8b068a0ed401a94cd0b720e4409584970d02118c28c88671d163c8477d8e3b251a095436c8e9e9d17212c1e684c097174eac4258bd31d8e15cc0568e0906a23bbc2c68d1f076a00d4a5c925110261ecc3d68391071e1da43a894cd00ae16e42db84970e6e185479594cf079a08dc5c58b9b05a23a2a9d5c40b10974eac5e98ec70ae608440568e09068a33fc92887ab0f661eb44098769101e1d447748cc91d5634fca8194ff06c61634a6694e30722015c2dc81fb02161d2c05c80d101aa1e7c425944899ff2f4c763857324a22f4c7638573015a38243d9880f19fe33e2a85c6890b714eae9d58cf929333b1c0568e091d561634664808317a615cc1a283b5006a49443d587b310264a143b48391071e533402b81fb0216029c20983fd08223b3c7588ec127be174c268806d07c54eae5e98ec70ae649445e98ec70ae602b470487b3101e33fe67f8372a50f4eac1114ec7a9323464943950b2a1a3b1c77488110f6a49445e9550d881a4a1aa85cbd32932536c2bb84191e794a1ea4c92871e7a542ca4c840b29b5542ea4c92871e7a2f4c68c925129321ecc4078ee908163b1aa84c06507c14a1ea4c8d6117a634642bb9483250e3c1c03295090f561ecc3d792850eea203c3df83e3011a17fc2788f3108123b1c774cee906e554269aa8bd2a50f5264a418bd31ac215dca5b8e4124a2018c3d587b30f5e4a0c3ba87bf0492022c2fd85ff0c2e1cc494388a2a90717542e98e41296e3c1a5e9cbd3290610346e35507879a49daa80c58d0b6d2f4ea808d2b1bea520c6e394991bda02b47048dcd2a0e36cc2ea83f71ba6078438f840909ce379403182150ade16341a8823719c236ec01a83b52a121d843b6887d11125334a4d85b9251a0b5416984f117a554261b188130a9a1d2c1c88631088a031423184611bb1541ea4c8ded0ade520c6e394b71ba601942048de504aa37040cf86d92a0b02349ec928caa0733e401a8eaaaa03520c2058dc6a9ff33e41da8eaaa9fb1f0ca7dc7752935520ea4c8ded0ae202b47048cff06e620243a888110ed6201c4098351046e) (ReplayFast.packedGroup 6 0xf72203d549080e27ac794956d2ae34c9c352956f879a4cf2ab6c5852a0f00a4a8349eb8b0a101c4f581e903b6122c2328eed02ae00a41e092769c4b38946b284131e8138967a095571e16101c0f485210e46147c291840f1e6a102c76595391e361324ab58da72ada05447448d1d2ade0ebc776934b1c4a0b2414b8beb054a3992ab7d5391e360dd44038839052e05cc732556d8a46147c63c851d193a27ac38a87231e52123c65086ab059a327c5459543187955ae04181db03c6147c074819b036e13245b855698a22062404655678ac21182aabc5210a3e555c78d85232ace0fd400d845aa94f529c4085567aaae3c6c2b0931eaacb147428f8b79194613bc6545557aaae37c2ab1c51f0a46558603f85ed07e9555e1fd8f412aae0d9c1bd9559aa2a2042aabc3f71d95247e37a851088e31b44288441f88e211bc210841f1189101eaac8f290a3a148425e84071e16247c1e38eec880f0fe4203491f93d6555c78d95611d96558c6b2851d0a42556479484bd0752101c48f840f1e81247e03283670aea174c1b98807101e4a14a7f83e3070e110448f87a4aac310242035557aaae558c6b255578a3e4c7c2b085230a42116c00d83f51e160d942ad801525b63bb4a998da708ba399410b80c50a3a101caab86d10a22062403280ed0f061d2c01a8d1caab3555c28e851f080e1b44288848b0e2a076c0f187232ab21aacab09563053606d2ab1c411080d5586391848b0e2a5564aafc29d0d5555761dc8d1caaaf101caab8f4107f210247858ecb2ab715d4954880b0f7e4a32055c0ab015e1d2aaacc9eb0a3a148425f8f291626123c5875557881e101aa9ac5210a3e54d2aaac5210a3e148c1cf83a10ab2004c1fa5551858e0b241438b21846215aa203cf35080e2b6e28e851f161a2c3c2778aa6880f3cd438e871503b6078c28f95551d4a06ec0dc82972a660c6478d8adb0dee101c78584c916192b6e28f955115ce2b6c1918b20aaab147c1a08b0d2aa3147458784ed16294f3605893cc93d755444f58ecb0812554628f852119263cd4aa88f0b09925522aa8cf350a42147c649851d192a13bc5b795512a9e076c0f183fd068606ea4f5c9eb07f23c2a4f5c4eb0a3e1484649851d192a148c63b89eb07b6325c30a840f08223d046b2837b10221ddca9f873d011207e4aa9d3590a5d5546290851f09da324aaa7c5211935553697780eeaa971284427c84f10115526a9c8f1aaa8f1dc43b2554586861bdaaa1c73f0c2a0804aa0d36506b954fe39e935726b34d64316553d8ee21d4a1abc73f06ad4d969b287feaa7714742918059075210f2a31d46300b5396e28e85211cb6124c24c8c949cb70ea4290851f0a463ca468883bb076a3afc770934b07420e7c70d802d002600542ac855b04260fd42308eff1e2a1024205840d06ca3c947978d590992174c03283e3105a002406680d51b3a0a5c72d55338a42147ca9b4d499aca54cc2b88d4906e554e6320931eaa6f037422d553586de4b5a6a4c8110f6a49446974d339a924d2c699553387763362a98c7450a1a5142a97cb792a5b13b45b8552b8d9a061418d4ad5864e0c9456a55298a7a0dcaa93c6390d6609fa9c1c0472705549619a9316aa474fdc2db5521876e15c4a85551f81c24c52a8ec03d04551f7e115822d0c3619943ef444f8a92113a950c59907451dce3c38772907f1dd495047d9907e1f62a8dc6c109c154660cc8e2caa2f04ac25f55158f6a4d52a89c04b010d5446032808a82a70d9c06980610e95052e0a9814b03dd543e2628671097954362c78033045553fe03294feaa0716341da8035071d53fe2e983e0a9d7163ca1154c18b1a0ed42dc54b9a90a4942a5bd2f126a9529e3c580f0a87b19f4a1e47f3a4a20cb43f987aea6170cec98553f1849a060418a427b81aa09fc9f8925084f309ec2a092510f564a0c0af827884f709ec3eb94a6a9334b049545485a4d61eb213cc27b04f21524003824aa89315e495454338e8214baa0dc73b06b24eae3ea868e821f043c13193aaa7e3057c3d553ab84ba34fa131d4af04c54a7600d82529d4f4e2474cc75d0ff1391e0fb93f09c6f1ed469e4e2da90a03ca0b9c0d502e534f62bc925082e718ec227410f84c6150c0b98e911a7a15e492887b3101e043c4398ea68c274ac443c410f9afa15e472380cb24a21eac67a810f1c5a0d84056821300661d2c03784071d3105ce1318173295e34fa0b9c2630a8652bc0b94197854a0b6a0b9cd831c92332415082611d9e15dc92887ab0f661ec43d7928302be1e243df8e370fea0b3406580ad068a0bd42ea819704fe09e4123824b0dae1b5431a82b104d2099c03588790c2607440f98172a53704e402c4197819602b41a282f50baa091c125827f06560cb413c85f904d2099c03586350c721cfc0cb82b111893626003827e82e70bd43fa832903fa1cd41ae88010ff207443d480d100d61ac40b94613869e03b419386128fab200c45742638a86371c69582631b1236ec3ea829d1ad51f563ea8db69dd31cec34788af10060d726a2c73b06b91f5606587d50a921504774929b1b811f566e080cb1a8a36cc17a827f0fb21f543c487c101e64bd40ce8dd3080a37926a2c10f1a8a37d42e785752535362612e8d2a979315442b0865c97870d3c1a88bc117920c9c59a42639b6e02b41528d2b1b12)))) (q (q (ReplayFast.packedGroup 6 0x1d2c223854c815f02ac6c9840f1b5a174c0558d9309ae148c2908d8d269635d41098037099a15c4954880f06ca1e9435a80af04570eec66f40af8a4614846c6934b1aea084c26685712552203c1b287a5100e4a1403283e110121d442db85230a4236349a58d75099a330c28986250c4e20243a888070f6e16e43308879106a109c05780b10455135e2048d87006e337c2b885230a4236349a58d75042601941b284cd1986144c01983bb06e6201c40495390f6e4a143a587511b2e08b41f1810d01aa16e42db94dd0bae1cdc3ef44cd8a42148c2c7858d1aea4d2c6c644218842329c2778b7689970544990446f8ae2212a234d3a90181110e29085230b1e1634211ce0d26963aba210c51f1941101628e852308790e2629085231c364d2c77040d39c3e4d2c77340ab806e101406980ab1d8a15c495492871bd102ae041841b01560194a9c838909923aec2b892a910221ddc0468189033e13c474e86f32ac90e2628f808303b6078c1c484d716e10e260418421083502aea9c8ef71d6a15c49548807107211bc0558173052e395a055cf052a723bdc78885712552201c1b3851d0a42148c26684cb0a56325463d89f50882110c05584231dfe11a476c858d071215343a5861900c6109441a85da88d314741e38c6507763422211c51d0a4631ec2908c95199a144c2348465084620dc5468d0901761e7a295cf050106076c0f184ed09de183c5bc84d7853e06ea237c0830be2106a069d539006e1c7438a851d0a42147c2c2802924ee0ea420583cd0782034c77b8eff1e0a3b642328c95192613b4277954f2a8a2dba069d53909ae034c78f8f151a1a3b742b780350b1a11bc40b852b072111be413846e8a571d94440953b092e16e2237c7711d15034e032851d0a42144c28f85230992327463c89ef19262a2c64f8203014e185439e846f19963bcc77084270ba611a4233883710663b8c3cf870d1052034c31b942488df0d94289846508de333c79785310ade174c434882f0f5218dc9e244d780ca0d94a9c85211e4a3c5c79d8d171dce15bc2e980350b1a11941c8881d102e206c41383e313d21e9422380088843147428f8c9d09e6183c6514405aa72020c0ed81e31b42364c0db84051b2d107eab884d2880b13242028dad0ade174c771882d0f6a101e9288d6e880b10140cf825f1afd101628f8b70870f13240b9416f85ea4bd2097d49b280221ca033c1ff00ce107a034c68b114e21da01dc03b0a3a148498f8c988077147429092d6806f00dc76585850076369c014927700d20f34794406980d23cd401d8da7006e3b2c2c2802924ee54e478d812f08ca0f04776412faa723c6c01b8ecb0a42147c64984c91e8100ee203803b196a3ca2034c0371ac900ee203812b0a3a148425f8d1d0d4a04dc7444037806e15e46f84037aa723c6c01b80cd01aa369c14b8e64806f04bca538373100e5574aab8eed0a4254e478d83670a3e148c01b8c7913de324c05583890e9600ec035806d26a500ee28f85211926101c0ff8cd311921cf464f4037825e529c1b988072aae3bb4a9c8f1b006e01a4203955d03fe1474290812b097e1a94744848b2a723c6c669851300761324210852b10d23474098875c8077101c0ff8839102654e478d836719a6144c78595631c860854055816f089a151c1c883870c6e00ec26b43878a4213b432b8c9a82df0d9c2208386806f04bc203851d0a4204ac25f86a51d1200dc6d381371a39019e39e87330bed00dea9c8f1b0a46148463b8407021604bca538373100e5574aab8eed03fe122c669851301d2019c01b803502861e343ae8069899a101479a406781d2101c291852118ee042c4eb812f294e0dcc403955d03fe122ca9c8f1b06ce334c289874b02de557c0a1878d0eba01a40339353a6a63c2aaafc5230a4231dc20381ff294e334ca6f80a111921cf463e438f807a164c1c75557a94e0f1caab555d8a3a1484203812b097e1a94a9c8f1b06ce147c2918c9d192a31ec4fa844308820e1c776955ba69608f21c3c51f0a460e241c3874b0a9a01741ed85cf07ea3c2a097d4a706e6101c794812f1b4e32d609c8d1c825f1c8c38a812f0a3a14842038f29196a557c653412f9e52201ca9c8f1b080e334c38a85210a261c8c28f85230922127463b89e919263264355955b193613b479a8405025e0a746d3412f83fe0d9c066812f01561e7c43a9452aab7101c2488521093a195c64c5557880e04ac28e8521097a318463284911e51529e203812b0a3a14841d4955d097a3ca2643c49d190d4c7e2488ca69e830fdc78544d38a3a14842694d6588123b2a3a6c5210a3e116c98f80150ab64b6a269c3cd0979101626981711e16558c20184051c863d043a68d64a6a7558c72152d7893a32d2752c10b03fe124439993530a5938964118872880f4b5c78d955b1e6a555c78584c9080e3b2c71294a702e6399475282971b4d529e3ab880d10e53a962038ecb2ab63cd496b8f1b2aae3c2c2648e250ba60334439880710224a143c58ee307c603bc6b2806f033a390c12d8ea4a5af38942038ecb0a42147c1b792d71cca54cc6d380cb294e21ca949d29307c5556e28e851f2ab614440c484071d9610446b295571e16019471288732aeb2044ab9c7770119556e36884071d96555c785955b1c4955262ff888f101e21ca4f5c5d30992) (ReplayFast.packedGroup 6 0x148420284ef1929110627583912a72019c0ed81e30b52354c05580e9036e03a40f481db02ae343409c8ada880b148428f846519250e46206837b80ce0e241c185a907aa101212dcc6109223192036c0cd290d019e2d48b8b0886019c769837b08862e2c0338ed31b9615cca9c8ebb019a01b46a195191d2a1bcc716851d0a3e06240cd85111d8901b65c5844300ce104c76940679716110c6e58573042254e475d838906c6019c06692510f5601b471983911a860ff475a806f04b50e465c5844307120d8c6e5857300ce01b471995391d7649443d580cd0422018c12dc74b006a33f2036d5391d7649443d787bf0f661dd43c487ab10724a1406695631d6a174c0368d43089e01942ff8ec50da21862036d5391d76033412d8e9501e606742088ec480cf15cc10895391d76331c2d480ab1a860ff475a8cfd044600d41da85d306c600ec28e85130a3e1eac3d987af102615343b487bf2a060e4431b8445088253343ac8c9d00da019a221c4430b0a16a4a83822a999b54bc5b94b8b87120eb42b89473075a15c401d8373102220243b587510b721a04990812b299a3392227c4c9089e3b8a48fc00f24ed135e40d87b2899b102c79d43898712130e290852309ad118696f92f4871316a41c4822b08c254cc691446186ce0e242d480ab123e1184206842288c32e2c66944238a42148c211438988c233341c48cd31b5e130c11b8cb488c3033406584611a46193426644c39c1e334c2b992510f5a1d443d9880f0a3a14846d79487196a04ac68e83a90d4a130a68ec03b0a3a14841b985b91c1a1a041e184c2999b334c1de8d1d199a32d268ec5731b5e000ca654ccd99a604e470e84cd2a6a348c1b382371c1e147429182230f66203c97f8e0d078210f2230c5210a3e031406684611a4514ae066947c899b14842918d1c888703a420f403b8b1a163c2c384cd071214ac2218ccd1c1e08dc01d4ccd8a42148c1e1839e8a5714f4295837310221ed46664cc3819609f2295c58d0b1e0eec66944cd8b1a163c26695391a45133601d858d0b1e14f414e852b099a0334a43813919a500ee2c7858d196a16a466183890d121c8c38a86ab03d2076c01d815d16253476729934b1bfd330e2c7858d196a14f4661953519a6347407493271a4634a426984429a5303347334d238a42148c70b934b1db9347666185a9052e08aa675c51d0a4203a499384be999b49442954ccb8a3a148425e4cc38a56330c266858f0b1a32d429e85870a42148c92887b30ed2332c9a58ceb026e3472665c58f0b1a32d429e92510f5a1d443d887e50f661da43c487ab02be330c99384cd0a8e147429085131996394c065827f04fa0a9c669813701da4c8425e81670d020ea42de82dd00b6532c39f832103ee028c74c835a998707a439182c70b1e163429e85870b5203a4055852b123e33340958cd324a21ecc3b48d1d1c1e348c1dd8cc29a47016401682349a3b1484291839f25b60ea4016805899a714842918d03269633aa666c58f0b1a16a4074852b0156247c28e8521097a0ea429e92510f66203ca948cc3881a110a65ac5210a4639cc9a58e02923f14842918d328a571484291852a86f702ac1bd8413123d328635284ca96e31dac40e49ef8066519248fcd491a850dee055841906f508ae6b780ab1a5200dc48f822b13d315cc69a422b845627a42c28d8693d30ea41158d8713af009c93b491f881a361a419c2150ade52ca1bdcd490816350a055c0ab07f60dea378c19f01190dee1bd86f11add0dee41986f10156558c01b8db507f237a41bd83f71b950dee2ea80630ade0d84a998ddd06f6201c408880b10721ddc3df8297011a17fc6dc84f102e522069fb9308906737e4378c0ab006e1bc44198573110249443d9880f06e60fdc76948818752555477983b51a45212e01992b8906720cc055803710960fdc6c3484b8ae655641158372906702ac378956301061f7e14f82648f1b13c43adc4f319391bc61fd80aa8c33147428f95688baf55d495440af88ca39ca055c0ab015e175c30c80370ade1e3403285d30eb61f7c2048dcb0de233923adc51d0a3e1ecc3d787750eb51f7e01b86190ade49423c6c0370c3215bc6eb92512a663bdc3d9880f0f1a102475a478d86ce0dea3b2c3bb06e51d6e3df808d0bfe1d360c484708de300dc05580af0bae18642e980650ade147428f83bb06e60ddc40886d10eee55a230ccf1100ca0d94a998f1f006e18641488df91cd2084411180d50f561d2c11b8d23006638a230cd5331e3e00dc29085231d1a0a5c6fc8e690422088c06a863b0f561d2c0af827d054a38a49a58ef3006a348a2fbc1b30a3a147c48f45db877653722ebc0ab015e105401b85d70bb615c46e545db815602bc2eb85db10221ddc28e851f0de214440c4808d00ca375a2edc5d7082a4aa46e545d7aa6600dc2b9875b006e15cc1088297082a3ad475d84431c9a0d9431d82230f5615342ec82591c6514ae2c7858d09af36c49a58dd0888f08143a0835d257e4d12203c3ad06e502be0558d93015e10246c380370ae20eb41b9840f1b5a019440587bf0a3a147c20381890a221b4494644079b0e00dc2b883ad07c355d41b940af9b2602ac01b8d8d09ae02bc6c383e1082a36b21f0c5230a424d2c6ba8cdf00661d346cb821300ca0d94266856f0ba60f843d5840687c3)) (q (ReplayFast.packedGroup 6 0x2a8c1688a9e92272464168891293831cbc628499193820b3c4c8558786620a0c9f855858e760d62604cb5718120c946284c138642304a7f0c0dd02092d161918b4499673f846599585164532ce24e8497196556162478b1891530bd445454098e721cec6264f118e763c42567cacf05a22baa4b0d40912c1560e2bb94caab0300d4019915697eb198c3328bf4aafb0814abe557f81961d2aabec1f903fe2a8a45cccd328890c2645c8308a4e749cc7f1551d8a325472abdd57b076e0ef47d7557ba3b20ee47dc51f7a3ee47541dd8fb4aaf3125c6304f359e6a125424f8c989e6b3cd4589557789de318aabac57d299d302e62a8b59064a302a637caf905aa31ca58bcc6f162d55c69179245076a3f7a34ad4b70d29557e57481f316ad1ca62ba94de8e4f1ca438d87270e26557aab5d235075e488aab4c07300e207ba918c00b001a02da23ac663070a48c423a555fa63a08d2a94d2612a52008a992c0ff05d64c924bcc48f022a25e2aaec48f1615555e14195252aab07741634dff9bfe329aaa7c3bb1ea1551600d8104aa7b127461f553b843608744dc8f1f132925e62778169116d246648c82d312f154be41a88009db3167476c4017802e0e8aa94c0f902a951c61709470aa47156c2b08622a4a70424332869a8f2b494c3ca55218fde0c12a8fc3c7091154763319476aa2705e419994dd85060c62a68c219043a0b1299cd3390d2122d6a3b86b3064a22d436e54cf8b2a1732458c62111610a2e14583189ec7429c85883af1ec5531e2d98e8ca97b12142408125074552de1b7836b090152ce10e836f0c9a15aaa53c5cb0d55015e0178056a8fb0a1c1634e8d85a23a32a38c28727311bee89983af22551a5693184868d231a5437d8690a8df0eec900545982f606daa2ac1f9148950de28184e6a7ef121c9fb8480906302c408a8830a71b1ac40b486dd271a068a418c3850cda20c2a1ac17b0a0a139aa17d53d01191a6e34d868ea84f1ce429854258036005405b541f85064a92a0cc12705952dc601a948b16e2015a418c831084d502616a82cf17f95006279832710094fde090845ea783127c08593c0a7e70a0ca9253eb83ba0b2a6b2c1091ac91d3e3b1874ea7cb139c270817f26294f061c2866308e94efe39e8530a463072c2134ef7a4623bda9d9c3bb076a44829d4c58d27954e862488c96a72b035c0944145a81205129c9c593072548ae1da922aa56f088c1da8035256d4e2609382c8a70312a435547f78fee227a9b6d05f1eae0ed48285369875e45b29a9c49b28994d167f49227075e48e25cbcb970f5d4c7e2c9951ca61321c441a85290a6213ac0e0936c913b07dc193889ca60b21643fd52ff87ee1024273483f907e52f296dc83f011d4ac69398fe31fa20eac7e35273a4e6482c1d99220a4e70ebc1dc9232a4a71f6c6b24fe1997a2c9c2488cb69e8332ac62082d117dd3cee8a38f7d077644b279ac49316153ca68e68fad077646ca792c1fd27413c2e7858caa9e3f061418e46a78cca1a9c70d4f1b8066537a788c3590faa1a4a785cb11093a329277bcfe124a63f02779cdff28693bb6332810911893b7639c81ff093a14c2750d1011d423dba3e1c7690f85206e3dd881b25753b2e7658edd1ee60eac7ba4edd87660ee48904ed9885e011c1d14ecb9eee449c1d7912e9d430ebc8814e9d870a11d274cc3b50776482a402d345257e201274ac6a509893a3633286929d174ce42984e89914e2262741d52306e539a60798e67800e023213dc63b04f53996a9c951e9caf125ca6848c983fe23221bbc57506ed363633a8d8c9ca7018c3784e4d89d655aa721c57527d538a627692729c3f185ca674e1d8ae2531a70dc1fb27c9385e10093928af716542bd492583f22492379c2030de5101e2b884069c1f163ca904e0d869a4ac2701c4ef260937fe24e94369bf308049df4df184064da2669c12319a5375e33a94709ba312aca374db9864a5162361c6c328a936d6282942e9b6307dc9c44daf84124fca6d6c5032701369e10593b28fa308543e848058e82201249fcda7127e26ac190895a927f0c8c193893e9b4f26544e1832512811d962b887649b2f018c2ea82489b270d9403295130e9536362b4856724c6008c1cc84869aff19f4a0c4d758b2a165c3954d658cca0aea6a9c52f283e109a6a7d501246535260bd84e48aab15742aa85cc9a671b146994d3583ba07540db4d3382f6114c28284e48af717742bd856a9a53141422f4d238b3a0e8a68ec04103dd334e11782c8998f29ec24d8a389927032c7164b8b83fa0512492c4ef0a59248e49189250ad528be0fb820103fa28ba508ca11092228725b7c615014e20043ff877f106a226c9ca80c09163187c2b546f3814a509c9ab46198e8222c22a6c0a70c2a109a266c6430cb9110e3618283066a0c640ee82c288831854a9f440585de05621c8c1f727810dee16882cf1649019e033837b2a720e442028d591e2a10242d480ab1e4a55ac1fb8efe880b0deca9c84050882102478b4441880a0e441bd85a9088203a405584091abd11062d4838906f6119411580cd081216a4115837b0722101429081db03c6357c0db8b6f03323a846f4844102760a6c7414441a96e1332202c38907220dec2d4844108ca13ac29081db03c6110c5b781b701d202ac20284c907ee353a221c4650a3a) (q (ReplayFast.packedGroup 6 0x49dc00896528bc30db42c085e0acab4c4c320863d03ce12120bfc17f00454fbe177815a88a7114c33a94bca7774b3c9dd46a785a61a9a1acd3ef06b1594e1f4856aa73706149cd56518a2e145464e564f8d8a1b242b5564d895a323ab25c02924ed55160069544ac93165c33a856aac8f146c28a8c7aac8b58d40cd882910c213da42ac7b510a917862f0856aac87205470045d98a36145c03785d907c9590628d85170a3214546588395191158fe12f8e92ac7b0054082563b9026201c1b956358a36145cb1a5315802a4c52b1cc51b0a2e174c1ee4e018a361464700563790a21282b1ac06507bd4b06960844aac67066c27b444b8a2e1464066844aac630f7c942885cab2b0da41be9594ac5f204ca45562d806a0e32b15d28300d6092c0b5874aac5318ec13e56278d120ef42de56258ba60f8a2edc58f0066201c2ed87b72845527625896108f2b02c4a4e4279854a09e2064c0c9018e032c3ca56238c9e1954458562186a219cc39552c383ee185c39f80a52586227c9b2877f03a2063c6fc46a7893e1a9a9d9c0472c45493e9278234a6d30eec9b45161a2c245a41da8f828df758849d986faac4716941d156219ef63dcc1d68f74ac3f19e424353f59f2e3e541d58f928c8b1924322872aa62718fc31e872a9cff02c49894e7b9cfe39ec0f753c78e8208149e34e1b86ba072c3fe878f2841182e10082cf27ea386a302c6050c15516e100945aac3b046c105934705d20a5c0ac530f8402029c39f8615261d586e174938aa8b7516c060542183f65082b0cc73d2899585e39b944d10da21bc453889b0d165856383862cac270b5495e56118ce2121ab07c0272c1b15fc93b56098ab21584b04560b820602640de560988be00541d145a18b421caab03cd750b992e9e30a8617174d58162c19276ac07124c23a56018e8e12dc29d55ff846e0552afec2012b91578604e95e0abf7185c5fd55f984020d6aafbc09d0a16578619e95f6a8d716cc30b95e128d557de07f81bcabeb080439f8b6f06b557ce30b82710f8a2feaaf8c6170c561f141384bfb8e6e2feaa4ec61d27a2577413848458a360d3430e949d04e111d630a87370b6618b444c889f108a11d23bdc8a70ef557bea2d80beab7f16ccadf55ed8236055294ad251252a03b2af5c20114c557a611d815488eb20d423a55e78ab6173200bc55f002d579630a95c8abc7029ca3a55bfab7e18b2af0ce890c59577e9e693d12bbb20d43e655db80ce00da708c57900d930e610880331837384410f4c05819a032c8c245958b2a53b25a9cb53180a0c9461c4b8586462e12604cc1b1811575663a8c27064e2d8aadfce890d1556ee12695d4ab6b179cae555a38af256fa0d8c1b12b75270639c89c0ab2307ecac854098e6e5022a3ec67728f935961698d64a73f18749cf54718cee51c29c4c67d2711375e0908dd69b6b1b246da542d867650b2a4fc34d293d496eace925a9a4756d49df4a11885e348a506d2d72b46329a491c923142224c2491c9231252125c5064923893a123c49155d998ca31a42478c60a7434754ad8911890bf4e846524791987e2d542778c3c828f051c3c8835489eb4aa427a885f1015575e5cc8b9f06422cc2aeac1812b1d574e2498c96aba3309c5b18321181d573e61b93d117494e869d08b1092af269c1908956a6b71cf49ad862aab835704ad955cd85064cfaae5c59f0c4555ee2ce842f0c4547deabd91f6ab9357049ba55c79e8e0eec81255c58cae1312ae1cf4d075a3d52ae0d35f2b3d5236037948ca1ab00cc01a90d486f303341bc55bf8aea15c48a355bd8ae615dc2bc9226ab7700947f055b9898a12ec08e8488aaa71cf4aa94ac785a22b1aadbc5770ade44faaafd071026e4422aaad0a7026e46b2943d26102b9193632695549713018c5c451db9f7647fc88f91db1e6b4a1c3b24acd9e6a2b32554caa92abd56d639e9358a6cb1cfc9b29376aafb0f4c11e557982aa056c08e84ba979b0b4c5e64c1f85a6494a54fca9f183d557eabe955e94c71cec531835c953f0b5454f4bfb8b6618b2566caf32af231a24c8c20503fa24a21bdc37b17f60b54566491392262642779cef31bfe2c3aad9c73f06b956c62bc94729233121c58b491392260b5448c42b98cca0ae2ad7cbf9059e2c8a9e3d3c7257956b61d7904ea6bb1cf49ae553d988654f457255ab85aa0b4448855a9840a569e3a08531257e4dc2ad2c1392115568e64c8491162556862c793caaabb4d7c9ba52d7a5ae5574587555185be5344aa84b2185be5344093938928fa2c82acfc73f0c5556761b5836907a92aa6abe81fd03ee2aa260dcc1b06460c9c5a54c1b98360c845c0559b8d6205a427884d4983f2d041678aac97f70dec5fd4991932224ca5c3cb8706460c9c5a74b87970e0c8460f559996560b3c6004a77948629daacbc1dd03ca02049304a638faa1a42522c03d0459290e5218a45064a298aacad3310ad5564e3c5888493831cec4e04a4386460c9c521559183fa07cc522558f86620c6aac6c2050a61562e0bc83370631182e305856aaaab039c22f539381fe4c6a788c71b0e420cc4530c2832aaa0c6252ac66505a23c4251fc03d272528ce51f8a3305aa0b4c52a4a3f94ea28fc1678a6094b7198c52d4dff82563bcc6ff849f18c92ef62488bbc9777127424b8bbaab13412c1da9056953f) (ReplayFast.packedGroup 6 0x54d40bd89f302f2267c8cf860f140d54d61b4836d0835467e1028323233d54969f693a7279953f60528968900b027440251a1893a12448d08a030ce227b2a79c36b06de042408594e2a343122c24894b713d93a962768618900b504c4f99259037a06ec07480ff041224844da89f9100a267c8d08a0709da3a9416682d5059e280c4bf925385060912752c36b06de3a944f684830916111a8d0c2972a49467e1b4836d233d20160dd820913f207c4a0989f306d20db49298805140e467e20d85f11c51201692981bb041227e44da81bd01fe2484a0989f306da0dbc32b829d1406127416a8805234213248cf5253837608244fc89b50e8206f407f892103e203a41b5836f0646281c32b8a03093a0b549298e5729c725fca1e89eca8b3081ca2c54d98932310aa55c69f0e91525e08e84b1080939b639584dd1cd94eae1b5839729e64eaa2eec5dd0bbe1caaa49c60d0c0e15aaa39c33d037930765ba8c41194a50046564c0b8e861aaa5c2cc0b170a2d341938c1c970b0c845c254278c82117aa0cc7210e261aaa9e9d5bd2b4644b42b7912a8243048424253ab8ce212129cac4cd0541115e1b583970242121422b856aa6fb15c42c78e82a6e715d41b95359812255126c4c2f51b12092a981c11d0ce212c424252c583f213bc2974f2b8406509a790c67d28313c5e1dd888191021d92789d4fd29293c1609f94cc9df700cc9814ecf806a0d9c409874b088a522a74fc5a5046e4a9411a4883910616e2748c429276539b6322845e903358dc40c4e5988520e8a71dc2e10541377e25c815a9b33082c08d82e502b93556339961a99a34dcc05e4b4f821253646b24b4b86424dda5a1c2cf2b810d160dc8417036909e604e81ba807300e472c8279052e366213ccddf00723964a528f1304f23c841a28e9f033a0334a55434580720a5472c42799cda102408740399bbe00e41a282791cda043c20a841704c909e613c8f2103b21c5c29d80391d3e0d1471d82f504e602b41a781e106a2366415081b9033a0b345a18b3516960acc102874105da0d749d58b4e84f3076401c8e9f068a38ec17a80ad03ce07ac0f08279053a39ea1a2c34f296a3bec12c83451e551bc603286f0868b00e474f857729ea494479087b30eea15dc736810f082e35540328ee71d22366201cc25f04ba35546ef8cd1015a0d1479593550f564a0c12a8e3b00c64b84a4a826900713b162e592769d6f15d49284eb19e2e525a748c0650ba64d549be87ab0f664a143ba83e3011a131c192947b04f63c4a736d4af1bbd392629093d28187258459340bd817a070406146938e6e1ff43ff88a7113658543494e2f869604243cf4dc783ba0c626c1c73502d213c472349798e7225e2145c6c70515141e0bd8507258a09840dd4d3f8ce61aaa67cc61719931cf49ac961897871934a1e483fa54a13023d3c0d52c51171e2e085c70ad517e638c83188a974e540f74087a4a2524c04345499936125c58a45438ab215442e642458ce60b1a113d3e7036904d625a815a8073087c3d987750f564a0c6cb83010606099c01c82b3056202342ea8577043e1ebc3df87b30eea4dfc04581f5254e07443988878807317542bb821f0f661dd4046937d043e1eac9418d9704ce17542bb87af0f7e057c3db87b5042620fc95381f50e6204d4116800500723c143d341358a8e164413e8879019e0742087c10f1d220954717825f1d9e175412e8d3f29c6371c9aa87ab2506092c3d787bf0f621f940af80ad25c2099c1348577067e084c664834506a20a5414f829b1c92360c73683010606032c152827d0a9618d43a58039044e065409a9294844f07444008879044e2f649ba85f8844f1cd439782d8821f371c056834f021e38bca5a825904ae3ac47678d3f0ba615dc9aa94e326fa1ecc36887751dce02346c18189064a0a7414b8bc31d8a39b2087cdc7015a0d3c1a8810f05ea3924a5185431d6e538c1b382971b06033461c8cf8821f0d441a7810f1c92528c75b83671b8e150ca7180ad0426087c3d587b32506091412585450a92089c3ac80c529d115266e380ad043e1eac3db942319f1043e087821f1b8d043e6e380ad04f239b43d5854925064c1c14e810e8a931eac0af854904fe032c14e8d82a807525478bd2830f564d52782c63511893b9e0cc808c9d8b0a947244e5f83fa080451e48318c3a20c26f4c5d50bfd345e10a80630e95034e6f48d171d8a10340694d179dce345a069c0d31a2d38fe35095b89abf500c1b940d39abe14842918033006a034a6d0c4652915357e6af94731e0a558c71f80631dce3b14a9c8f1706ce59d4a9a80d51cbe3682a39cd5f06ca01947738ec52cea54d4a394e5f852e397ab3ac2110a3a148c3ac87b3044600dc1e7843ca8e716146af8da1015600a49374ee78af251cc1d485210a460eec1d780372cd23b9aa9ac0cd0196397ca9a8f16a79315cc11193c9298121ae27981f910d54afeb0c92bf2b6559ce0bd82090a0206e2b38c0a527bd59be3388480acdb0a7c14d8158acd70a5495256698b320e7ab33c50327c505fe0c1817eaccb597436d45e1ac9e178427356638b0a1972b30c2572a550fceb27856b07e6139a978c21f01964bc26a4c63f0c823522b2fc1850d9a0c62b2ec8bd10060d6ab2dc5570ad21972b2cc58524ee00442b556578afa1972b29c36d0b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2944b7487786d60dbc47d46138c3a184a42cc09d28e5213e505943d13090aee245884f21ea244c245836b06de213c24181d5057652dc388853b21ea2564495484f89160aec42c88772d16213a4abc7470a7521de4f689570876213e4fc89ed091e213c501485993da216443b49718e821cd45114957938e124c5014937864e360a499c63b12ad249e0ee815892274684490484f909e249c4f6484f89165672253c4a7109e0dd2226c2f11bbd0aee22682bb1225249e24689c6923b0e149cf490d8e7e18b2233c61712dd0aee21d844d10b20aec2848273138e124c2758a03140e142c27e9347129e27cc4bf843702d21ac41a5811511ee28044ec81f50e62029c30a846690b310ec4908495138d113624589ed2cea43d42268971121a2162226c36b091652dc390836d06de120c0f2843303ba1c64274922d0696197c87a9675089a279448e967f124e287c50b8a2d144e495c28a86b110f221c4962492783e60dac1b684330696127450a89df1436288c28b81690c2a1ac477680b112dd24764958933124e24744ed89370e721ac4962892f287e21a24f2c48b21ea24842459675210d1136284844c92e324844acd1a113f1113624590f51242113424e89f8889b122cb3a8a0285770aec22689ec90ef27e42488920889b113443b891389d627e424689c7091628041b4836b12d223dc30b94692a7d21de285894e90b3142c4ac444d889a216424989c70876113442c848f13f1216615d89ec889b0aec4f68877089a26d41938321133e1b0c503444d889a21641b7891308ca0eacad8911692270daca57911290ef13ac8758a03136a0c9c32b8a0690b30da41b5836f23a611948e747dda95257e23d0c8011b61119e28b81d10f4221e442c84668577122c1b5836d06de50f4a5b84832cea43d432f87190e42041c0ee81e509d210cc489922d05761f7443b8933142e27948c7895903e605a47068970a31f122cb3a90f5126646842858a1e90ef122ca5b865f06d60dbca1e967521ea120c4898107245a0aec3ed834b231e0dac245836f090607941b694b70e4210cc0ee871909d2197c4f989d9140e145c358872f10ee419630a8a00921b122c87a90650a1624324f1c61713c548b61b5836f287a25fa8c7c48b06d60dbc24181dd06da52dc38c84e921ea59d4a1e897f140624844f9834b2342145c4fc9531129e23dc0f9816929fa2d3a8c2c6b10e6a1b7287ac36b06de59da3f5c7eb1b7143ae47b89f91be226d2843ca0320cb127c602c43b138d113614f829b052a0da41b790f5210e119483290ef210a45e4602852b0f061e1c41c87b1089a15049285065a1ea421c1d590eb2b624192875c3ab245a43ac295917ba5de0dd2843c36906d6460c878908722f615e495492ef0a5543d61b4836b06de461487a918f245b0eacad851578af252641c34f898ce60b123e9c2a50f4e1f4c9358a4492af035417a827f24ce4bd2415c17906291eee066929488a3146428b8450832f1a040cb455584220194951422d807a164c11682a5052e461a230c76d250a3b8a17bc41d0879014e09b90a680430da41b596131d960084a57920480430bdc151836906d6584c77b8ecb047208ec2b3802106da014c93985551f823f4c7d38f7f0af20a949fa828f05e6096492884611f111556151856700420da41b683af241a46b48a982a5230e0a3c179855525be087a2aac25925ea4592029c2f706960da41b596131dee255c76582390476155434085a906de1eec1d78ebd242a46b48a982a50556461c9aa87ab0f661ec43db87890ed21f9498f8297214e280409b8053019a0b7496180ec8f770da41b596131d9615dc9168fc085ef455c1b583692c263bdc11c836d06de52e493982f7075e483490a9153081e291490e87bb099220ac6fe825922c90bde1b5961306d2455c77b8ecb04723f047bf857905ed52e68ab836906d6584c77b8ecb047215dca5c8fc11efe0bde52282f70f7552e62bb8369075e454ca5c8a44a2af0da41b596131dee3b2c11c8fcb240a15e48ab92330af248b62f19354a2af0dac8ab836f245a0da4902836d2452103c209922f20964aa440387b7250a508c2a28ee29b8f0a0c16282c30e32371ab46c2350479176e2ed8764ad171d1c9d1561392ae271a92bc61712e1263696a805892af10ec4da836b06d20f54b458a1b0b521d04ac6886d10ea229c4019371257a0b342e58239144e3a34b09898d125e4cec92b828312ad5a2e4fc873d2d1656344da568b8e7a0dac1b483d50b5221bc44d862d0c2a185c21a8964948b164c522567d8a0659f2b44c0a52d0f080c05f446788ce1352b40c11d2d015a1625e950f09115a0e101935aab3b172cace49db86d60dbc28a85190a36277c48e89db095659dab40c36b06de12ac24148fb91ce50f447d567facfe287c39e8a26acff1cdc39c8a1aacfb0db41b7951aacf718549ae5679929e13cc4fc5677823a120ab3ac671296d54d62809534ac6f0dac1b79629823a12bc241560184165802b0dc671095252dab0ac3250dbd56f604e841aaa6b05eca09519f876a481a402c94f233e27e440295352bee2482a9ac1fb11ed201647b880502c205e44cf834902f627cc28b809d037a077c50095a32a6a17c4a7e95bd29e603fc49055bd83a2227cacf89b4a33f467c4da55a386d60db43088615086627628cfc805013a) (ReplayFast.packedGroup 6 0x69417682bb004200640d2868106d20dac7d08fa31ede38743508faa88cf0dbc15d8021034a12cc48089b5057600840d284b9096624ac0fe8a0108ce006447d95b30ff24b3c2e582ed047a0894138896e8b5712dc2d545638e7e182a1b7c36f136915761da91aa86df006415d93c686db3e8c1d68faa831f00641b58143875e0eec8dc401d896e587200cca01136a0aec39f8613040a4efc437889b003a1e7400c862c803b184c15d89b5040a4efc437889b0efa569c18f873f0b5a0b340d2856306d60db400c862d0c52184430b8a1b0be210cc04f80bf010600744ae8673268e099492e830f14c100764da8613040a0aec9df886f11361cfc00c862d14361df41b5836d0c2210cc04f80bf03ca06941b785ad2606185c4b588692b4e14541a382cd022a1d749c9818f127100663f181430b6216a400e81a50d020da41b580190df60a8c2ae47e38b521cbe166823c8c270aec01081a50b5a12dc4fc45ad803a24822d5c5092d15159e219843c8abb494402782da8287271c0d28143097256720a1c01d11be26d415d801d028624ac497961910de226c3be8869259e1cf410195a7063e243ca3c92eb1bf217c4234c23f088b020c1324143834a12cc4f2401d936a00740d282bb0042172c2598143059a07f422281a5057627e4ad386570646281a222c2bb11d6268c3a0853110d24b3c4af89a7281608f2221c6170b550d7e0538468803b0dac0958969003a0694221836f287a0aec01082cd088a0cec25e89b5044a10dc3ce835f11ed11160f481dd06d604ac0d2844306de50f40a18563057600842b3855d0d3e195c25e853328261b3cb1084370c450d7e42d93a71145013e3f187ac803b0074471805112c5007630984430e5e014400e81430ac6094c4828617054621dc46688eb009e04f41af836906d60dbc427824104721bec4da873f043e1eac3a5887b0c5a567c1da83bb0b5a20cc222920290f70694450880326ea0c8c32b890a909f08e41b4836b26d24582402c3bb22d91cbe3098225026204f41b5836f088650f40a189df133223c44e4851913a6029415d861704e21f3443881d12c3205c40b389cf139654d44a34613834a0b3415d80210d4208f2221c9b50286277c167897512f6239c4ae844310b607f40d282bb0ef21df4437944f1312586c4c1851902161d740b88167130a54d449e4475a4ca216a0a1c9b5059e25fc47b8475136a0b340d282831f12089433995570576050c4b889f9289a21a49678e7f12d1050e0a189688b5f1d1c25994a6828706941418f89044a494c08381fd057639fc3e4878f0042244c25980e9028601444e345ab844a09c223ac2cd034a0dac1b6925303ca11d44ec4529868e05a475344759e2210ca221c95d014a239a19dc673059106960d2894f109e0694294833b0a1e20120d2c1a5133e0dbc1b6939b136a280c22182d508ea0aec4f984ef088d11d623a89f8888714a430985292cfa110c23a8a03057627cc4a7892513f1110e294967d08ea280c43492cf109e16bc2d589f311ee253c49089f929fa25e44bf833505c2110cae68225047e09ac4b445af8b5e1cbc490484f834a267a397d63713d9184e287896c8b5f11d450182bb11ee28044e389f90b5e25a223ac4752d0210ec1b5836f287a248450a89c688eb11d421b89d888eb280c15d843b1402271c23a89ec8b5f16cc67c4529834a280c1b6836f0b5e267c503939b0e5e27cc28b86b10b5614a44ec861311f914a6503836f06da06944cf939b13e61ac4501872f0a5216ac1b7836d034a267c9cd89f30a2e16bc501843b140223544e345298b56281c1b7836d034a267c9cd89f30d62145c501872f0b5e0aec4fc84ed0a5221a483287a88b570d344b445298e7214a20d2c1a5109e0dac1b785ab2bee50f44908a15180906960d2894e909f280c427872f0d660d242d789f90a2a184a3ced06513c62592309c2bb12d223dc50096190c2e232a2d5d5f70876285a0d2c5ab140e06241a48a0306d60db41b786b30e5e0694275967909e227cc2d788f71402504c270843703ba077c38c89d929fa568c244851b10f227b421d883526c2271a0d2c1a503ee26d20d2c613116e276c4ec85af14061cbc4b483250d66059c1a482bb06d20db430e888710f221ec3ce8871112606942969615010600844fc85f1143f14cc20d48b78b5e280c3978167069225a447b8a01014a185c45b81cd1169184e2d78a030e5e1acc0b3834903e653cc4b4861313b222dc05288f6916f0aec45b88fd886e27e2309c51b0c25213e50385abacfa16aa3a7c74f00b116ae1a48a030b5627cc28b86bb109e10ec2d789c711fa280250bc2bb0982008250aca0311ee28044bf86a78e6e16cc353496d86d20db430795bc91fb1cdc46ac6150b664a22427c9d9086e16aa35cc1fd2b6516be501836b06de287a2d5ca012cfe1b441a48a0305760d7c50b88d5142a213c28a896d11fa185c101961919f221a49ae85ab0b5e1ea435b86b92559285e4fc967f142e23da50fc6630cca538a50dc61711c5285e35d85170692280c15d961910d2286c3318a1694370aecb0c88690a2e280c1b5836f13da50f44bf8665142f1ea430b8968909f0dac1b786630cca213a505cfc31f9a0eb47f2497b92f6014447349e585760082492c7391249277e1a4834d12bd256639b946a92270cc414182a091f7)) (q (ReplayFast.packedGroup 6 0x159627f801101a254c410e821b267e259c47489a111fe24a44c382d50aca0b7ca1582f522f923a643688dd11930b5424e93c690db259c30b82190f730da439792bc85ff1b8c27f821d0436034499f89bb132a23b448b89bf0f72157c17f89768dc7195c068455f893a3b74169883310d90bfe4dd8967014a145430b834d043a08647908565120a26dcb0c89bf1192198c17f88688aaf268447f892928560bd46b244ff8022087437143058b5200440688967043a155c2af823b0542195c07f85cd060a240447788e90aca3c2c27f8617057523a64b388e914c60b5449488dd19f224b2477c967137623b44de953d19f123a64b38a1d120e33e451244ffab56242c4c7430587a654c2008c94d11ea26c400889fc85031d1427f401183ea004400fd3750502259a008c011064226c2008c21d0436034499f801f04320044474897305be0c12474c1f511d1236630b88d891d3259c10e821b01a24cfc4ca89a50c2e195c4d482d111b30da4ad948cfa676245a421d37125a209c23dcc7410e7a26f2309c99502ce2502222c6172b910c16150933b02090af630b873d27d24baa068c967060a0b3406889c31452242430b873f04021112068c3051362034410081fd05d62372068c9b10e6a0c14166821d04360d7406886ad0e061acc18b89a506d223a2068c30505d60342140c61706d103464d88735060a0b341ae87f912ce034414082bd0c2e0b34222c36906b90af616f898a8503259c10e82191206239430b8f2111f6241447c88e92a3a241a068c9b10e6a0c14166835d01a21ff4453880112ce0a0415e890311ba042470688f305da241c309883311de127421c88fe857b0d741b48967014a0d74400834d125a04240e88e0d0a2a278450c945b087201444e8428192ce0d343858617120624b4052810903a103463fe87db13620c141668967043a086c0e28161062a03443838617134a2364191816b02da0b7c4c582bd04d2437c61c8f8081a3087410d8161062a07240e387f9259e26c439a83050476259c1a6827104de1ea42c88445108619b43318667050203443dc83011f22508ca42821e8f7325cc48289a881a308747b890ed28461ee4068428186460b7c4b940d186020344140484391f20da450744458ff24b3c0e3896704de01ac138821d0436058418a8445119e23a4191816b060243b461c8f90888b087410c8f210ff24b3c0e3896704e20d3439a81c90f52164410d8161062a0da44c589a5125a1994159832321da3e448c0805127950da63ff889b10021dfc4b3821b2b3e11146fc431d8d5a1ac4359953a860b259c1a6821d003e086c00882a1060a23f44e188ed137a265405286170e620c7418b831511f6210c4dc947b0d5a05844bb89410a2e0da4a0689b7020a4c0cb2d48fd860a087415089671236248449586170e7e087410d893f062a058418b86ad05420c74a3d88fb12ce0d3400f8011020a596c47e9303124624bc0fb83271212284c052940c925f259c1a688e112a20294100940c925725541938a28924b1fe49678801069a029410088a3056e0742491c5190a2e2822490c0e9043a086442180ff11d2269448a965b04023e244b982cf021256cc3fe878f0282014411e85cb132d246e182891b1086267248dc305140a243c3fd8893129a213c4ce831d13e1243e39a95f91b622382485c2cf05a224c2182c21d054203a44b3821b060a270c51489090c2e1cfc100890b2bf220043cd890f12b6059c0d0808304ca17c4ae4490f92ce0c144848a2913861cfc10e82a1121657e43fc92cf25d6090430b80a504e21ff43c7820111b603a410c80ff126a596c7c4899302120b3c8bb90ff028209d461c490b938608044b380a505e60d3410e8219127e03fc49a965b1f12264c08482cf285656cc17a82fb100239140e843059362087415080e90e6a0c8c4858305117a200cafc835b11c207f407f88dc860b087415080e912160c8c39a86b304361b6c2f88265013a020c4b383230e6a385c4704243860a090c183490b86461cd4359821b03ee36c40b388010ff61e6c44981a1088a1b6a47ec21d13260a8407f88fc920b087410c82e71f1124064c889bb03fe245a47ec977064e24ea47dc21d0432086c18b83150e324faa3afc5f104c911162f884448487090c3af45658ad208742ab85650432157c79088fb05c20b8c49148fb843a086479085690aae15942af933b1f12248a17fc2ff0f5123de08e949c91e31cf430a92e527d923ae44d82190c2a239e31688e38b5208f246fc30305620acc46248d5814e516a0c7c2010e7e063a466c2012b6522de10095e490f70c8cafc4877917a200c6d8484f89e24612421c21d04360cdc41546e381fe0bac150431d830a0c7219ac21d04360cd499f46e1893a20ca213c6e30df21b821c2c385105e210c21387071d3911d623a944e90671994453868e8fc711dc9c1479d840a185415d4613893e531a2d8c6990d3e1caa2d6cc7516c613c46384467aa9a0dca1b7c4f30c310dae0fc81f703ea29ca18ec21d04361b3418e436983ee07d447642bb8e7e55020d2c1a51f5e0ed48ec41a5875e0eb47dc418f96de56ca010c05128b500661b789f9057600840d284b70b5a0bb43508019034a1a041b4836b047a0894233818f0df646c49e491aa88cf26d42338a010032246c4b188f103fa185ca1488a28b5b) (q (ReplayFast.packedGroup 6 0x9c2330c56f251a53ec447459187b61cf430b92eb2a4a1f349678871112a4b14a3c862d0ade541227dc48b0706259c30b834d043a086470f862b27ba227c32f846b1c1a041c15bc2b70596121c4c0446d8406259c052873d0a2a185c1a693ed27be1de49da846d259e1ea413882b70b750af627f89fd007a26b49b3827712ce1cf430b82bd0f9a227c97594790c5a15bc2c842bd92ce26b410180a50efe02fc060873d10e214bcb0c8515069a4d9c2a680650766198423681d1032213ec42e92852c4a37f415e4661814a185c3308895259e4bac1388dfd25024aea330c61728f218b4b129281291516466fe928524e900f647a89fd04ee1cf44b3861700220c7c05282030b2200f4315935d1c52227c44a877f106a4b3c060896712d226b201ec9ad12ce029401e84f31276185c9de8869259e09c401987e904061cf443885f50a2a004418f834d1aa60d8c18e887912d6059c121403d92ce185c052873d135a1adc9bd8967014a185c10186b70f9a09c497585f30bea1cf428a803d106e1e0406080bf006623443b7403d92ce029430b86b70f9a09c497585f30bea1cf428a834d041e4d9c2a6836500de00f433083b50ede4fb4379877909da1b4c3d493c50cd2199c2dd466192ce1f34975936700de0d942a680a50c2e09c42c785f30bea080c39e8515069a083c1af893b076213b43698dfd278a21e4412866110fd1dbe3f78011063e259c1a6820f1e26526c359876d10f258ac12146b78be6080c438877f106a514c05f936700ca4a4a15ac5f50c2e080c052873d0a2a0d3440087f910e21dfc96796190a5e030405f92eb04e21b4c1de80630b1e0ad43d4459192ce27f430b8277014a1cf428a8011063e0d349ce95fd28ea4ebcad49371108617d436988010ff21ffc3d4877f259e226c2c8885b25d621b41de8063056b1a0c3b7427792ce27f430b8011063e0d34107827709fe02943f682b513ba235c4dd8a210a361cfcafe9475040257e4afa85f310021fe43bf8835259e216c9b3854d25d609c4496803300ca236c04688c703a10ad627f89fd04ee004418f82b50d6e2522463d62b0ed91fb613b8011118e1fb41a18948918f00441a189528fdb13fc4fe827700220c7c4b286b7928257d421d894489ff09dc47082b5867a004213bc8f500220cfc4fe896d031209dc4ca89c3135a184c28d87310d6607d44b380a50c2e0d3427f891705d623ac46787ed0f461c3415a8db889ff146c4b380a50c2e0d3435b897709fe04244df87a305da23aa35bc51b12ce02941a6821d04323c8416f89b711d6042c3d14277802227f418f8967014a185c107821926ca1cfcafe94752bf216a42b7808510021fe43bf92cf0fd2216c9758271006617542c7823d05da0b7c17586b71222234c4cd897d1b7209d413b88c69223259c05286170e7e004418f95f90ff24b3c13888010efe216c01992eb106a51d404295fd03ea083c28d95f526ce15341b2891102ce058c9fe94949223259c0528011063e57e43fc92cf04e220041a681d111b62454492891091b7042408585ba8d6f07d44b380a5041e26ac4f388db255a28ac4c9893502ce146c35b84fe92db0cc4008496b80220cc44ca4925924a51da4b4d3d1273e4f3473f83b31bfa20b4412876b102a533424892ba9197259c1a6821d04323c8448289b7137e123c33188cb1e5525961a1801092c713cc9d789bc92bf011468e45c58b8a16fc2b5495d830a1b3419894dc92a30614366945f08ba0c624a7c207265206d205ac0b50045253612789478cb615aa49fc097012223a249ec169252e4c1444e493b8406493249cc00301e124c60248022925f084460d492d818202fc01a806500b2551c04648c183f6014440dc8c117f516f61a181bc8b77206c52245a18b7a14f42dd459d8b3a168200cc0192925181600c86048b8f00642e3492b803259622f0c0190bc10fce00c83f292470064b274921803259220bfc01902fd089e00c8226923700649f3490d8032588a485c019250d241e00c959692070064aa8490180322c8245cc019117123f600c952891630064458457b803215ea47dc019288923e600c92dc91e70064963411f8032047a477c01924c123a600c926280470064011456b803215aa472c7070d15233e10e8219119e25da46ec21d04320b8499d414783fa051a46cc20106b921ee39a887a909f0c9c427486d8c2e24323dcc0471d3d114e2ad84528e5f1484b2a46e3840a4afa2cac57d0b291b863a0958c8acb12d46cc45578d8250da283c2051cbd107eab6841e89ff0d2c776436989e24e32182c3b516e10bfe2bb8cc481a31904732401f8e763a32008c8f5136227f4100801f0022087410d80d1267e259c1a68219060a0da44ca88ed137a029430b84ff0dc60bfc48b89bf04121d140fd87370a0e26e428b81710d763bb42b2897686d30c144b382190aae13fc3718931120e28940fd861706d21cbcad945578aae122c182873b043a086427f86e10f7223740fe82d52b661ff4453883311ca3c84a1c88f88f731b8410c872f040223644b346e189fe1cec10c8903125a080416a835d0ffa20cc4c5856585be08f22abc01101a254c41828967043227f430b84ff12021b8c17f8557120e1ee450e45578e7e1b8c27f801101a254c410e821b267e159448595b30ffa1f6c2ab886d0dc223722abc55712cd) (ReplayFast.packedGroup 6 0xdc01d83bb2795023e0788067011e11c4650822a88e31aa435a84cb1b0d023e2ed80f100ce1984047806b081e034a047c06b01a6023c2048d42811f01ac069808f08123b4a047c51d0a424d543d987890eea11c40c4808f011a001c076812b00a212fc34086a9006e00ec9e5447180d6034c204806b01a6147428f847126aa1ebc3df85771bd24dfc71985d32ac63ad2330c06b01a652bc2048cfc8bb701ac20880d28713372c2b883bb06f254e46ee40f181e210846f1806b01a60e242bc840f06e65564797438980d60e2406945138f5a1d44a8044219a2201ac0698381006e0eec1c4c4091d7d0e06351866683db18ec13f40f180ce0bb433040af80d6034c1d984090841019e0f681e90e2a147429081db03c61c8c679838101d2055403383a9199639ec58b83b30d56144c739406783b607a41c080e902aa33cc6df81ed0a42078c0338ccb1cf619a4a9c84c315ea39dc28980ae80cf076c0f4838101d233cc0f681e301e219a473d83cd1ce213ec0748067006d03c61c487670f0e54e473b80cd01e10e2667f94cd19690e066df8cf303da07a428e852103b6078c1c48e7b0bb612ec1c086b71ce1130e01b95db0986088a1c0cd7b00d6034c1c08417015634ea35bc3a92b61176e34086a100d6034c01b80ab007634ec9e58417077639c21c4cdbf03d21c5428e852103b61c8c245815d141a1aac3518e710cce56c20abc5c30ad5019e0ed81e902aa019c01d95390a3a14842b881570d6e12f425f83a90711055e2b881db03d2055401d85a90a3a14841dd81570bb612fc34088808bb707b40f481db03c6176c73d46b799e634346888e0f2b2614aa333c3a90a26199c2108ee08d6b147429086a907a212ea210c3a9084200dc2898d0307723aba351c06b0812034a210c3b70841130e95a8cfe87131a049fc4157806e0ef42458389007607a428e852103b608ac0ab929b25ae220a232cddd08ca130a34dc0cb01e1113e9428839089d199e3338d11075e3afa333c3b3075633f22c8c2f504f5148eab383f48a271484291966888433afc1de8cfc883f45ec07943d988ca4aea13cc5210a460f2cb3440c987b22d9a035c06b01921a941759320819310845e995da80d7108420f859100d607b40f4851d0a42076c0f1815d141a3afc73d86131a2101ae2c882790842576c10980370076107c28982cd1cb6199c75f8ccf1a220d843b2857100665184403880929be1edc3a881fb29d654342db81090cca029439b869b0d1e032445688a50e960744967806b25d5199e2c886618a3a1484310c2eb1419164632b85908843164432b823b083e07a428e852103b613540ae8a0d1d7e52bc6f1427984f21474210441f883e199c01b441f83d2107c0ed862102ae19840f681e30d4634446ce8137047639ea351c51d0a42283435186691af604fc66f4669827204ec679466783d2107c0ed862102ae1984a9c85a904560fdc2068667027234346848e4d19b1199ea9c8f151dfe39346ac466184f22b6a310c59109d61c7438a829f08161bda309c0370bb6576a2c8c2792aca09e428e851f0b2254b45b945918a3a147c3c644ff80621d3a27dc1e903b61a840aa93208927124c64a44d58d4213461e9933c84f30cf427581db03c609e2267c76925350e260198035071111b6285945c88d702740de43db8c42187c15e43d9968a2d421afcad515420c8c551431d853659aa15ec6590ca215aa15bcab7093a2eda15ac2b51612123c58042b58922321a13bc28f052a54aa01ec011056a00f419f8908807b0ad401e8011067a0cfc15b895b1452004418f937712ce185c008831f086e28846f895a92bfa10d413b42b780220cfc4e142b5807a10d401e8011063e10dc15a88ff11da4ebc279833d11c10ad615e8201056e0ad215ec2bd1432004418f833d12c6255215ec967014a1cc415e88710efe030418e93bd0a5e14c44b386170da2004418f833d1282243c13b95fc863b259c30b8011063e08644e6833d00a2254c4dd892926ca0bac47142bd80220c7c40093751376004418f880126ea259c05286170f9a09c497587ef0e6214544b380a5069a004419e833112820c744ca8613119636e446f8976856f080c0fd89bb2bee245a15ac20303ea254a13bc9670ffe226c43688010efe216c1de89d509e60ad2121c73d0c59083e052893a820f13c449e403d80220c7c4b3834d13fa185c13b85150e7a00f427f80a50406083c08395fd28ea56a49b8884310021fe43ff877f259e226c42d92eb10da00cc2ea856f0b1e0ef42ff8889111e222c94187b70ed21dd43a8949529d60164a4d85b902ce237c5a7420f8406029439e85150c2e20dc41787cf0f0221a444a92eb04e2030405f961928f218b401985d50ade0ef42ff8889111e4a0c3db87690eea5254a7580592936059c717410793fa00f427f89ad04ee080c4b3873d0a2a185c9b3854d057a041c9ad935d099e134427d410792ce16441ec83db06ca0294107810726ae24ec2208869006a15bc2c688570bfe4ab444486b52c563b3c26a410792ce164410184ef099e134408393ed08da1df443793be820f0d941018967014a1cf428a861700220c7c1a6810719f24efc1af856f10d200d496787e90f523c4c1218270820f0e0c39e851512ce185c1a6821d0432122c330862d2512227c44a865f08d638349678107056e)))) (q (q (ReplayFast.packedGroup 6 0x266e474848493330c84608499780f6094a28ec51d180500ee24c803a932b47ec88d93c923c5264e59c8327179526463388c0a931f079c244493d927a034a4c5c71b0ded262607d81030045248638c8920930f040407c8022930b2e5c92841e9815a07a24c1cfaf233604dc84b417f82fe138a08fc1dd0102047a232c91b08c90c4618880e3051d21162c0865c85970d4408f8023015e038c16540b1816221124c0c4f316bd25fea64822292fb04240a3494981ae0412496c283129119ae1c0865c8b5b19e449643a78b5a19acabb8b66808b011408e83a692f7153c2ad865c92e725cc485497986be2aba4bbc97715f62b141688ae092ef53c416782d517bd24de57e8ae1154a24dc57b49158cee0b1a487c915121d115e6c684571bad25d655d8bbb177d25ce012815a92e315f4374842292df04dc708496d8cfa13ea4b5c6c70d96171a490c5ef124125a638c896892331c940f38919007125a62f7867692cb1b3478f49638cde08d24b0d2a52705257e01b83a492b74f9422c49558cee034a4a2c9452b860eecad649539fc648841dd924892930b849cc4945a07a411c1da8f4a928329c451c82cf14b124f672486790ad524ee5728c3b092230fa469c8d318ad24d65248a71151a5004549492d872e169a494ca7115220b4452c4925ab123d42467cbd5119e313a0ffc1ff1469245e365856a91a323447b4813b1fc524569808f4302763d42488d0cd215a0eec7b4490fa6023d1a484cc4116220b3c5f748ff9522127454648f991f242ac7b383af216923e647c83bb075a3d7a47ccf5d076a428233bc67b0cee15aa47ac665159517a62f480d291db3ddc89f83bb224d23ae1de83b11e9921ae81c886b2061233e1698ae89197233c09f88ca91c72e541678abc91c34d1474c8fc7075a3f42402d16111c220147c248e1875a0ebc7c6459d8b3a46a2441c149029e02ba0d2c1a51106473a46fd0572a9e410a46dd5c72059235e46891c891a72f641698aee91a304fc09b90c6919f3d6c09d8fb4919704dc84d48c79f3e56948d1459d8b3a47fa45cc7210bdd06e60ef81d7037119fe25c867e9117118c25f446782725244233881100061dac94d4883a3ca0eec7d8487f840e49fa435c3bb1e910a36146856a90b715c47414857a23a0eec7b8483781b6008a3f7c7ef202615bc80847ef8ae615dc82f47ed87e202023c6c8e909111e1e0bf84e48f0b248c27047738f121dd4734412981be04a23b7c19b00ca1d9e70a821e8187258456780c2867730dc1678be885930cec16485970b991d8e032929e8e9f517ca5a472b91d2120a391c67129790c2e185830d04c91c762f483f48e2b1b642fe46b580ca066c046877301e91aa649184e68d4703340cd844f0f0603ca033c06500cd19ae27984ed16c106060c0866982fa008a333cfb5075e4782330c49b278d191e0eb93a48c8b0d4408d80ae8c270ba433984b90b96302a300c0b30879136ea95864c89b30f0c3f1447d88fa136426d80d3006e28422fbc7450a1214ea2eec4292695176e1e387e28b63010c01f80ae8b3b427c7dd91e70a561d8c3d68223223d152e0ad8aa68a5700d41da94c28a4337ec17392a48a3f01ec057451d8d660c9443544fb85be22e226ac4d509f604fc09c906689f73dbc09d8f5889ab557c7bb44d3abce197201bc03712bd134601b859c899700dc2d844c3806e1772238c0371cd9119601b854a829700dc0a54423806e581a210c0372ad10e2601b8644870300dc9894359806e493a1a2c0372c4109e601b8d74845700dc32340e1806e03820f7c037279d07a601b931c83c700dc47c41db806e4a3a078c0370c01035e01b80d681a700dc39540af806e07ba055c1f706420d649a0406ba1ee0a9486b40678cd64d5201dc48d193100de033803b006e1a8cad88cfc8077019c01d82cd0a3a14841d4806b091603c425d93270d4203a405585db19b101ae1d4806700760b340f487150a3a14840ed872302ba344458b83810d55019e01b80670d4601ac21095b11d7d01ae03580d3082200ec05786a301d2135430980ab1a8502be033803b059a01ac06981e903b605540788409015d03c628e8521075212f421040af806e56c4033803700760b3475f8d8709f604dc261406780ce122c057803700760b340f481db02ba01ac06995390a3a14840f1851f141a195c28895b101e20cf41a240f19d7603c46c387670f0e14aa033c48b015e00dc01d813f098615f4ad8806729f203c677d8f050845019e01d82cd03d2076c245815d00d6034c28f851d0a42283432b851102063b1201bc03b059a01ac069871d03d2147429081db03c6339401b815d1bc604fc0338d6f0bee28346e28657052e0c64047cae5162a0c8c56c406799ca00dc6f180af007604fc16681e903b6057429095391bba14ac3c287631df61194585403799ca00ec16681e903b6023c03380e9026e05542698389006d019e0478d6f00ce00de3508036811f1474391808f006e09e40788d6f2a660f4cadc40f180760b34675408f80760b340f4851d0a42076c0338155097d019e672803b0b5201ac06980e9015634bc20b86131b9500ee078803b011e372cab780670d4a03c2047c0f100ce1a9401d8ce501e2019c04784d1006d023e2658d6f06e214742909517071100ee07880670cc2023c01d8f35006d00ee26886810d52) (ReplayFast.packedGroup 6 0x1bae37286eb084531560ef8432987b185454141f983f214c2232c10308c9307639b862a9573123c24e8ab8981b303488c4c01987a31aa5fec091012e008a5fac6e50dd6194c60049cba7064a646fd4999a63254dc2ad86a883af077c0eb81b4819303244cc89cb05e60c9406449f389e613c465c8c4b191222dc54a49df8b66585a43cc61710f1188e4e087330e7a330205ac62301a502ce05980b4931f4e8460695b113e51f660cc90748ac7199477443a785da08ec207858104be096413082cd053a0b7c17581bd074e158c8fb860f0cba4bdc4e345638752103c0de8581002217c4245860f295a25ec1fd87850ac50e9e008840f037a0e9c2f8843b13bd1cbe5fa8bfd0cda32da1d3c40f0b02263c30794ad12f619743a4860707f61e143978ef3074d1cbe1ea84352af6278439787d8931f160426284bf078e183ca56865d0e9210d431e898f13c130060f4860497ff124c2424a67835a06a4057462383d2188a52cca3914e22a3c52c89ad14a529265388a490642299a549ca7115260c9c5244b2b810223a2556caed16560c9c5564b97a75a2eca54ecb7516aa292445b8b688ac7277c4ed9335153a15741b6856300a213c45864a9da66a321c4f683bb21922a6e0cc905a8ac732b46578b150ac61a4c35c4935955224d460e8c3926ba1b8c30b8b9e8ac72a6c62b8b2b198230042b18a9c953716cc5ff8c5516522e5c54d4c81988a32b464088b71525328647481870046122402080ae993712cc25483a0990f3edc8eb83bb23f524ce7ee8f991f6e3e2c4998fd498eb46248b392171266483a4ccc999185931be88d95b123ad30f62768c628e331c4438c4c39987e2dcc1938ca898374a645064c1982f6138a2b3c3fb0acd1c6638c8721127900ee01d95d898270d34b384c0da276439489a893321ed107e1ba88110f16107c7f5900b29ae403a20fc37510221ddc6068199083e30460038ee6981b418c729907297bf27b4ad8837510221ddc5ef906f1fd61bc483944938e321c84392893c807700ec24944db89b6528a605d11b20d2066c8024bdf833206748074a6994d20c845274317850624b438c8316911b22342fd494f97be253a511c92309d116de019858f0b6d13462688013002a288a602cc3f17da0b446534aa19b6a34cc2b54a1b8e723a2c39c868a83df07bc50d8aa097e32fc46024c07806e02bc03c8022980b0cf45f04bf181fe2f7a5f4c67727152f8607f894e97bf025c0488bdd91de4c6a28fc0790a3d2a860f78aa097b30bfc2fe4a8b8ce24e0246fc8df15163d541db8f4a95170ee41de90468abb2d5461e84f118890db65248a8b09e22a4a0a1c55d02860db25cbc73b0c152de65f882cf188526ae4d58fa716f246b25cacc2d15fa0b3c5f04b878e6a59925a4c30f16912de61d791b496e331bc6134b3794fe0b5451b4a9f953e2cdc55182d316b52d9e6348af305aa308a2aed1b10aba3e82446c88d06e5047e0f2811e96c346bcad8910a8b6f4c442db4121851e528c0904b4f849e563a50dc24f0ad526ae50d89ab1f41199e33391d492630204483893095bf466cad890fe81af02dc06b497998120d7c24e89e686bf0d7c4bc8aef06422b7a4f3cb8713cd013e16e804f24a12d262f586ce968b0ef47de4b438b0a52b2590d5470de12c5e2cc843295b7086c51382bc95ab07640f3815c95a7075c93e4acf87320122565c2790ad52b167bb83b5225d2a869e1856a80a71354ad880531f8128b62428a0c9457002cb1e42c58cee0b12514c5991d95289e2f385eb03b5289606f828e9447061c01b4a218052583250ed4432592153250dc3b907563e8a50cc61726b9285e809819920ed28567ff819920c1284e5b98c3f06423052507d5b306ba2826a048cbc93cf279c606832518ad2816368937e938f28144e38c071889134626883a492cb259412a965e874f0e9c4df4a07984631ac1938b5e940b30644e349fd93fa2d4a501c4ad2c21280689d863b21ed0e3e409838e93fb0c9c60949f9a1c224cc89149f3a30e4854906893322c927c665492d3193527b64f29045033a3fc24f3cb8716b527960cf81992151134697684d0937b07744de49698e4225a24d2cbc3097d037e06f89a493c71d1c69f471d8dce1b0438e841a93c3548c1c045e98bca17a212dc25b15e5195632a81e293bf319c5798ba917b626b461149dd83ae10ca4aac35112a9135e26b92ba93b72cec5aa8aa716ea26b459849d9a0aa0664861430d861a2756a77828e93a719cc47d499782f2265a4e8d4b52cbe55824e7c57325b5272e1938c029393093401149c796922de41918b54938707640da49bfa43a56c489e47d18fa249c46fe49bd83aa06d2233c3b908cd26ee1d98f048a5307dc29449ad83fa26b2113c011044d24062bb8de884ef190c13b464b8cfa2402188c64b062126e62a9845e936f00f401141e9844a07a23eec1f50fb926d69d596108aab0d942aa45298a2e14a24d8c34b169d26b630b8b42842b0854b1548fba9a223ea3ecca0d00710a360be828c82e705cc3ec87a6922b245410c82c293570ecc8d549a9a21256c48d648cf85aa0b44569437b86f6233a4d3c2cf17d90c6e5ee8af9059e309a146c011051a0c6a4d2c0e3015d124e2498ca6934703e40ac49a185120c524cfcca9182a0c8c61f499da9b2308a146c24f051a0c624cac9951f6d)) (q (ReplayFast.packedGroup 6 0x5dc3688657053a03fc1638a0d1bc60dec0618a332c3221a496792eb11c7238c5588b9e9bc747248848d31237d1d0e51e8ae9157650ac59145bd8a1e0274307834300221d0c2e1857d0ca609942b58251047216f492a925901f6040c481c90300452efe76e849d26712a5e05f96871551270e011822f051d141e283835c923332f46278a9728562efa3a1c9190e86183c1a1857d00221704479850f0ded24662be8343013a246492a92590b7a17342cc859b0b2e55d4307817701fe0a5cae2829d04ca50b424394b50092378a48cc57d0b9a1664aba8543002205dc56589c301fe571448c464f8c9e171a4e1c1e113852b2e37686e707022b2a72cc73b0d1926162bb89849c9b0d0c2354e498cae1302722c4372ac11436059888282ef183c1a1850d2a6214e404e81bb02ee4c2c3a286f70d7e4f5a70cce1924a10bfe17f89009c67526c9ec8de8980330046324e2f820600aa32ac225015a086432a4e29847e08941354e1d82161254a104e1b814a185c4604847908e247224fc1fb00a2127c39d82d51c36516a1c2c0a7117e0e143bc4e1584be0042125c5d504951fae3f58db09c1f55744364e0d90da4d7c9b8478d8ce21e32131c263021d37f68d694af221137c60cd876693171c4c4c54de3887a377e2198ddda8fe2e5a6ebc5990792396217bc2f729fd372e35083d309a5371628781bc9b7f0e6c2434d9d87723672353cc43179e310453886a715c936761d58fce8abf1ce42af4c07aa1a3f0223dcccb08f6301a6cccf9904f63f726bfcac51afe3dea6c6c4c52a3e12fa6c3d39f2bba4f326c1caa5064e2b824eccd83288227626c1d09b206a066c8fa47f78b662fec3fb83be9aff0ecc8994b49a2860ed4898422b84562d240694d7b80ca018c8b84d7588aa4bb26b7c25104c9268e11d815a822f045c4d14d5987720edc7bd40558066015263acc7523ad354e4e8841a9a87153cb254d3f80ca58925e1cbc325492fce6228bf305a232ba69dcc2317b60b446344cdf847a332e10c8047004532162c2964a97eb089405695ed26520d62274c6cd09d12f7e5b195a916a113a6a2f83f909d12f36249848895bf4a2c56f4055a5aa0152291cf8325ea3efa26fcf73077a44aa03ec0e500fa137c2914ba5a396424c0cd902c8aa7156c2a985cd2d192e5e9c1823c969f472c7d483b5236d2c568b991f5232644f42c892408d2716cc3494adfa5ee15aa562cac5077a0ec47ba4ac7815e037c03d41ff8a0e07fa554c507155207ec5394a5b8cca296a554c50703fe2ba2399c7330a6123d633188f494b30fb42b54a2f85a61ff20ffc20303fd02de03880b6945b29c49e38a8c943b1cdc50e49f3945e2a8a4edcac715c5263e9798ad3010124c63da821e9057145428c851b190904a612f81288cd32cacb08463d83d208d2314c673023d0a3600d828d04a50d4ea51823129650c5618a93f10cd104a6528812886232cac2414129881604a4130825906a6183c303840f0621107e21d8a0c862316041d4803d0cba1334a56897b0c7a4bdc150841f19be08f42d483110c5226a456f8931138d0c4656992f3062118a62f88a33018620ac31488a1100624c454f89c703ea4dd449ac43b2a7924c692c843b145920ae1d483fb131d107e162864b19a608e492d43538b9604a401e823d07aa169432880188623040407c83fb079224c2094c3cd0251035eaa280d7020904a6415840f04c20964abe8225015a04a41868c870b022fd432e4129aafa089405683d3078e122c2f883a9007a1a0425684b309721a7c34c820d0986195c15e858703d229dc11983fb086a0d4c150845d062204a427180af016e017420f8ccd17be27ca20fcccb132a24d420f9128926b1d9cad889ec86a72aa49f08297174a29645e689db172e24d461c835309e62d3c58a4b9795be56a45cb95ae974b26544998c752b623c5c8a1482b881e00f413081bd04b20a5c41585812afa089418680ad174a19746438bf5886a27825d2c225015a1604256869f0d3219449f084c30ad607a41fd8c190d9d2e3621a8bac969f07ec9e38909059e387cb3d8b8c95174c6415046318c621162535c90505790cee5d2833a861b08645fa407b80f60c324e9c2e313a525c633c8a6a8c471494311494d8e8e2a2a41bc6cb169d20ce10e883685a70b4c41944578aa6115a490c72112411bbe377897089a715f42694335866a25324dac4ad136917862c085e092fb0b3c4be4d33807a2fc2697caff18f6232463f4bcd985e3104b3d8c3e92070f2402446778cee240a5d2c2d51799238e4718ba4965707740f28b2a9a3b34340cf819d1fd9344648d81ba9a1b422c8d2819b2045342695284be9a07142c0de42278412089a67ec09b0055047e08f82c699e7310c9e38ca699d756c48014903823e240a249c711092533961e4843296ef080ca2a4b3b96762ddc1688b5499bf08e49a6823499b3046c667c6771205332e826905b201e4f247a94c8184724e2253bc5c3046208f2535c3970901294620583a6948729dc5218a6b0642294254ecb2915560c9c57549f3953a27cc6404cb78416519a65ac3c1079a35fa534ca6914e91cae06e872a990f14dc3a44c579bca066c6b54c0780f6301a5dec20903692eee1d68f94957b3f247eb83ad1f7d2ae601282eb020925d64ba8bbb15722af25ddc97517762ef2020c041016d) (q (ReplayFast.packedGroup 6 0x1dbc6c781d90de236a412f8d7c870f043c2c2803913ae079c11187b30eea15cc1a783871cba34dc0cd949b1c3238aca5a8e54870f088c3d58839021e0f641fb810f0b0a00e44eb8d5b24ee003c38f81e11a96139ca1383871aa10f6606582230f661e242b980ad006615543b7948f1e01079e056810f007232140dd8213069e368c7308d610196087c3d587b30f121dd43928f310336526c0768d931c8252d478341d987b234920ddc23b08de11cc2bb81e703b21c943b093550f561ecc3d792850f121dd43df871702aa1dbc2b083d9033606ec74043d99b3e283c6c741bb8aee0f64056819b0332344c78081bb006604dca6594ff255657d45724561811a38640038e751b1e1584682476f87ee043a3b0c46f08e60f6401c810f1a721d845108d248ec30f6466a8577026e521c06580cd1a6e52946a847258812043a38bc0391442043a239c46f07b2043c2bf803908e6359cb2583f7081236a4786876f1e6d11ce205810e88df02b4670803307b234ac087857f0072084cb2583f7081235ac62b8dd329ce0d94032942e87b3043c2bf803913ad0cee19d89db16110a962bb89ee8533222ca45403985321c9408783c103ce0f342438039079e1c5c21d8a0d05da1aaa14cc10f079a0bac56a42639a1a56444f941bb9e0237940338d5a821f06ec08794af19c107ae34493ca8377098c08781bb29b60a940f583d9015a0eec01983610426095412f8f351bea36cc39480630eca26341f0881116a603ac14c8d6a854b043c0dd82a508e60e9c6dd846f1d0911ce16683d98376347a152c1bb07b234640878f3d1cee3a8c1a782631bda020c1328e2126fe52d401c86d91e0e0a9479843d9837602b4112823d021e098c041834f04ca52d414e857106a20eec3b295b1102237046b58dd30eee0194773435199c233d466d8d0503323862152c53307c507aea578dec837708ec73d810f015a0d446dd8ce11dfe06ec01c8ad508e60ee43b0897710261edc1e48dcd148a0f6415294e483773bfc73d823b1b76098c7748e7307a606ec2998e731dd239ec131823b1b763bfc0dd81eb087a0fe42be8b1683773b546e080ad03ce0d3c0ec81e106a206ec6f2819f153e57a4a698db7054a2ce459f8b3514822cb45a082f525d61f14afd4eff9dfe172c73d8ce1047636ec7748dc1021e0d3c3508657007204fc1dc8ad715c20c8c57e4eff84761a8456a4efb819603b2774c29f1dd13bb632094809dd339ec11d810f015a35ac6708dbb006604dc12f8df50aea26341d483b9075e00e472f8dcc9dc318b497392fc9dbb1b9c37681e89da709e43554ecf88ee53da763d0b7033641425b6cb6d213e3ff40cf90ca9d8b066c7f34ebb877a4a6a733ce6701dd092e17a806f04952db65b6819d033241725b6d03b033647f25a9c0850096002254dca9b033a066c81c4a9b953647ea5a3cb5316da0c8c5a346a3a3e61a8c8f74e8b883610d4ab04dbf83ee35126cbc5d32179211e42393c09a17185c1384cd9867e09922dcc58d076216e25bbc56b11e6130c37b419580c615d41b085d5032a062c1bb86e506e6357c398880701724a0c6cb86170c5a227c0e880c70062345a2c8c5770b212aa617586468ac304dc07644578ac2115a482c9051d750d9e1b38e8a941f15dc68549a191ba33620ffc6791b7d05f60be89a081c72aa429281fe80f7038c03d488d840a2dda232c0ff08c91c7695e8a0e823f534408f46e58aea22320f7c01103dd15a6372871c88af15a422b4d1180223442366c1850d9a563a75fd0032b62409275dc67309f5258e3a386ab13c6258a68ec2df122517261eb938682af17240ab4d0d83e607d40fb8a34927b3474686902b03324242304c60911e624f275ac65924ed31ce63987390e76309a639cc730e8230aa757c70f283217ba2c7c0330aea1d941dd858f100e4df4a6f898d1e2e1edc31381fb183e53aa74cc3bb0ae23a62753c19f0ecd3a7ea58882c9caf0ed472b4e9d8d1204fc4594e99a9be00046af4e57806a519492892b92792144c0fd87ab0e6e395cb1748c3827e5192343c6871185389e01a8e27291538262c080470b4a0e9423c8e0904321a7c261856b0c861482746c8e917993a2e10b94d4962f533c58b85cc8247048c1614e83877215d44c64e7ba95e043a739c40d1ce539dea418f3c9ce7020c1314be9a976094a2a3c3bd0a8e1504a85432b8e621cfc19546eb8ad614361188be8866f032c0ce80f39d8e03ca0acc5810dd503de10380ff01ee0bc40ac8207007a0cdca189333012e23ba07bc179069e00f428680f7040e05e419b941c8a1b12e425b843c81ef03dc07e850c9ce3037c51289c3057e108250aca1521a11d3611f826487c74d543d987750f564a142e9806507c64dfc04684c70e991c6638c84809cdb0bcca5a4e698006012c94a4e658f724e0a72fc599109315f4a7640f5833a03d2239c3b91df5054e42481d102a611ca289c57304460ed428947c18ae60ed401a94648ee30ed4a8042e38b4a011c3dc83c7074909161718244864b018c3e087710f7e525404683251bd1396e2be86a11596595a668ccd1119939361e384c49bc74dac9754ab1802224fc4de43438a1e393404e860f0a1e0a5ca168343156209946e2d4b508352ac6307809d06863714014809d0a1e0a5c2c2927707ee55b41e0834304ca08fc9ed9259090e) (ReplayFast.packedGroup 6 0x58ca585c5170a2a341cb228d14961304e407a4adba55e38022ebc19f0bad294e529963495ab146c28c8035075e0e3255bc51b29fe54544164a539c6e20b223ec4ab25f65054105874708fa58024cbc129049e09924b3c49b091a2c2a021c043045e27ba466cfa12b623dba0dac25504ae265c0da4787919a54bc2a64761840257ba399c33d2665172677b85c9076e36722e4c5c907660ec47e245c9968a4822276c0ff06ab0bac0ad41919c8a0992099c037074102b607f815a815702ac3b081910b522ed45298b9f015a2adc09980ab0b962ea4028930f175a1cfc1678b8f08e62e6443d880110e24d4c5844191815602b455b8133173e0b3c5c7865717722ed433982cd14a611cc5cc832303222ecc2d78b131751064605580ad156e04cc5cf82cf171e195c5dc8bb508e62e64359873f14a621ec3fd889306461b74275880110e20b343398cd303f6259c279873328a62cc42458bb110b21c3c9f1898882672e7c52980ad156e07ec3c3835510021dfc09981911752014445f8ada832310ec099c0ad156e2ecc0998ad5175d04ce0568ab714a62ecc3308ba903f61e1c1aa8801106a1dfc43887f9015612b437093af171a13ac28a834714a602b455b81fb0156029c9f688bf02661d742e5865705da06445dc870f166213b45da8bb10b924d9a56ac491278d1e1e59688010efe1ff43c78a53015a2adc0fd8bb5166a2ecc3c38ad5175201440608cd10396020c0a080e903322cc4104943095ab2b5459acbb50e7e2cb43ff889b100221c452980ad156e07ec055935709d6195c5dc832328a61b645cc8bb128864de45d64b2d815a2adc35c8bb48673171c38740ad976a02b45d983392bee2cc219cc0ab173e0ce45d4876114a60c9c589d5f515b710dc5d640ad81562e7c05695a915b603dc598939d0ec102b65cf80ab06722ea42468baf023a122c32b8bb9273a2cc407f80ac95b72e640558b9f06461d8632b8bb886732e7c05582f112ce195c5f88bb915b62cc20c7c40d07a902ae0c78bb301560ce455b8b9f0ec2186427595e08ec3259c1668bf08673294c5da8b9f02562edc16a833881572e7c5da8a530ec202ac0958339831e2ecc15b86e2831f10ec0c740ab956e2ed43b0818f176e1cdc1758b9f166202ac19c8adb17710ce619c8b13176612d409a92f3052e4c5a589ca53119a200441a88710dc64d5c962848b09d62ec4979862f1b5a2c4a055cb9f14a62334400883510e22cc45cc8adb177202ac5d986e326ae4b1424584eb17624bcc6d6936316274e5c5d640ab826a02ac9954adba73a2b5621d8bb2815703a427580aa8ec32cc40c78b9f176e0b3416a82d1156e2e3c2b28a7717664e745dc83352bae56a4245848f02b62ebc14b92a4866b0cfca388335062d063e5db8a5317522b6c5d680a7031e2adc3b08bb4831f063c5db8ba91766126456a418f95b62edc5d48bad176a063cb0182cd1b4e2eba56dcbb717522b6c24c8b09886e2eca56dcba9176e10dc5d98ad5976a16ccb0b8a528f0f2e7c5cc95d7064605dc5dc4455804611543c34acb8bd6132a564c2cf17b5269e4d38b0e8dd3103430785090e8a0cfc37b86c30b0a10ec93b800d0dd12b1e76392368dd31afc37493d694834f6c2d38a4094cf43341de90c694c3088c86e47d99ed23b147ab418f973e2ed45d6818f14a5182680887d9223900e601c8608948b00e47694a4180722dda512c0391449252601c8948944f00e473841598072056228fc0390a3d288601c8aca93e700e472d471980721c6223dc03908f508ae01c822a93df00e456340d78072035a232c03908c902d601c80b493c300e453349db80723282268c03909a1272601c8ada92bf00e451340df8072037a2f4c0390bd1251e01c89e08cd700e433546ef80721bba48bc03912bd220e01c888290ff00e443f447d807211f22d8c0390b6100de01c8036899700e426544c38072130a238c03908e1052e01c814a884700e42114421807210821c0c03907010d6601c8358921b00e493f40d180720342070c03901c1078e01c81e283b700e40ed40d38072034a057c039015d09e612d8b0f092a3252078c595007214dc36082790afa03c2445c039034e26240d580368eb73334701875b194521e601a898c871300e4a9183888f8b4abca44476f83f64ec23b0c61511811c96486843c8e3f04dc0f0471784e63592333c653128d158610587bc892f3474ac3898688e70bb419881d888df12dc32e440581960664076421b843627221ecc2f50aee1b643f943879bf64a649a541e78cce079c1d983ab1f5d079e8e783b91f61078683481e1212e079c84f840d07ee10247f79099141e4272146c0110ad6094c363828c86a312a421e434fa916219c24b94c083cf102c84b81e1a95e41a20ecc0110ce6371c53082310cb2194448b41bb869a21e2087c10f1d822b241688ae4821f2de458940ad840e101201cc0390376347a01cc29303b236dc0878039081637d201cce731a56043c01c8c8519c235aca7381bb1bda161405682130e3e07842b7840907ee49dc6e984e7001e0d9403285d3284e501c31d8dd883b307640878039190a16140dd834f13ae346466a857324a21ecc3ba81e719da52d412a835083cf043c01c8c8519b6018c773829b19e90766149810f0812043c2c2803913ae079c11187b30eea32141c38d251b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a6a0ffc797103213740c8840f0c5e20ac01e8641053e073c1b883a3263210d407e851507c903f606e86410a0a05ec07e841b0b020a7c2f0925924aa0e6c0ff482b8746591a40cc4dd0322073c1b885030c1e106a07ec87f01fa02ca3cbc191074613749cd85150f2e546c60c829f07cb30241f2479789ba06449cd83a30a2a14145b984f989ba140c27583a301d21c140e481c30dfe145427c81a30f2e1e6c3fd88bb0dba32fc9bb8c5089f3137428285030746145460444dd8746594223ed27908a110e628f826487df19c423e43a38a36145c21b83a309fa31e21d1c29f086e146c28b8c790322073c1b8841b086e146c3178daf07ca0e8c3078b4687cb073c0ac8e9b14a6370a1d1c60f13f9064621c843708720fec14e829f03220a046d783e507de369c5158dd7129a25ec21d83a287df0fec21c829f032236bc1f283f907de374451543ef87f20fec21c83ef053a0a7c14b851b0502597c1f292a515fe30bc4e38be3059e39aa1f7c29f0022146c28b85191ba2261c1f78c828873146c28a8c7b07ce59421f9c5170a32145441583e719610f9628d851918ed073e0ac81cf07ca10e41fb840b09ba0ea464283f31b2236ac55b8d6c87e710241f984f90a03379c5898dd487e70fcc79c44f98a2e145455b82231e061ecc0cd886309ed13767848f3f156e37ba21cc3e507ee073c1d483e5190a056421c84dd081213e47878b6d166913e620583e489bb10e41f281cf02b216141d48c850812137411c8d911e063a6c709819d1032217443288130eee28fca4d8ed71c7216644e485cc88730f942c281cf075232140ac85170a2a10e4204823909ba36447818dd51c26066c9aa87ab0f66204c41c877510c628fc225949b09f23b5c77a8e390da216644e494ac89bb2adc6b68b131bcd10e6642825f168a36ac1f9cb131e1d0f960e783a902b20fcc76183e51d9215f411c8e0b09ba3accb1a882d104a1ddc40a8a3f1d5a16642e68dc9139210e471885011da1137676184dd139a097c76849cd939a00f441449cd8472382c2cc8ead147e129440e48298afa0ea42e6869d0d2e17a415e44dd9d260fec768881910ca12963da8b7687cb129476883e50f622dda1f2c75707ca3acc26e81cf19f616a41d483b51d5a3a4401b8eb90896361414e823c87cb056425283e51da112961f98ec3094a0562280ce532c7d13760e78ebd077a33ea1f9c3f3105110e655b8eb287e705641fc8eb307cb2adc6e441cf96f210d4280815907ca10e45bc83f309ba3614384851b0a2e070c0e786ff0a2a32245418505037a516418f8b05186657e4400877f018204e409b8ebd28365932280c43b16f113766c2843b0a36145421a8b6b03321c1437f819b0a3614547618e930dea324436e88bd100636c461943f396f210ec5d441b78a0205ec10481b683ff0fcc458855903fe10cc5e684c509ba132a21cc3e50a36145c28c85150b0a2c2c5a084eb07ee10e45c68c7118be31b44e68d4902f60fcc45881b7073627725c6c4eb1a6a06f41e083cd171a2ea621a882a971b16145c64439961634d428d85170a3208240db817b173e0f041e6843928a251b46414b9f8a36145c21b8c5c971b120cb08834129592d061f2840916812d7638c966f17912d06585818902b20fdc7818b35ac6a2cc69488d70961705641fb840916162d04598819b1e0658d4412881517322cd47724b318a361454598843b086a2daa5a0cb0b07ee3644b1a8825102a2e646c58b3587822de2585ccdd08120fdc5854b318a3614545ae843716c50f961f28b789053103c76844a5905258d441687770de258fa1f2c15907ca2aa41e38b311d7a33ec28c8515053a39bc6e48689027e088c42a84a495530f0464243e587ca3ab464283f7079e3b5c7759635105a1ed41118dce9033145c28a819f0db213e21f2c81915b620743da8aa907ca3b4256dcb9919f52aa640c8b7687cb0f94414c3fb1d650f9640b8827103a1ed428d851700ca0f9429f8b34903332141fb83cf0c76207440b87b5104e58d45a08f088c7738045cc8d1a82b305646938ba91a82102c6428d6907ee0ea41e083cf1a9a351c6b18b8d2c71114631d80d508a113d61db857106e505660748b9f1aba20644148d6307a615f46e586a10da205646b484f51a820fdc37484c5087a2aa458b44f58a2e14542ba84f4905320a46a38bad15b635025d6c51b19ae102c1fb95031ad2353440b88272c7120a666b8819078e20a46a083f7081635346968d691d3e58e2414c3bb16f1206628c85151aae20a46a088191ac615c41db8373101a2144250813919ad20666ab8bad0792335c40c8d46975b355c4148d4101d2146428a8cd7077204e46328c61196e2bca5d4d4af1a5920a628c85150b0a335c40c81391a8e0f041fb8d4d08162de46b483bd2c72358c414859910a253842514adb875a101e56d84068bbf177c0ed4b9f881235041fc8d4d081e2e3c6b448198a32145409c83b310322e6628d85192c592cb603b807516592e3e7129638971b590c4124b798a361454632843718b12dde9aa8dc896a710dc63c4a3f8a36146451f4b1380ca146c28b963116252d162048f3880fb3bc428d84291a420ee462c403788ee10a41d0882b00fa14e401b4b418446375259fc81310fa16e259ad2511b912cc61e083c91d912cb671885d98bb23aca589c5170a2a) (ReplayFast.packedGroup 6 0x8c5548b2d1b9224c44164023802e06ac0ac81af002e074c0ac8025041600f40e68073004603740a38c85080205d2039c159155205640a3864126320e641ce843c80e301d40d3803d002e0094245807102b22aa40a38641263203740e78023073a591a038c01700e201dc039890d052e4f841ba8417165a3ae423e8e4a86eb146c28b85190a2a138c64184371961069e00b935902b2069c0d7caa9002e00947f081479d720a5c7258451028e20ea0d3c159002e06bc008888a82eb138cb20415981fa005c057c40d1d5901d624580fd002e05643208175004a4c6405781a7039e108403a811d08fe3a5c0d78fe0839f005c01281a70c824c6414e92cd036300f401281a703623f8429d888b0e221a5203ac0170c824c6407e851b00ee01d414b842108fe394471a88a91dad069e10582091fc102be00b947b034e0a5c05781d303560a7cb2f80170a2a07341fe841326c6302474d8ea919ee370c1dc8374839b104400b41a7802e00f406e80250166591a057c0170c824c64012848b015e069c7f0829d259902be00b8641263200f401280af121a4d64474417582ea10ec0ba84352c8d05d666e83b902ea073428d8c5901fa362c1b884291b220e9c6d59373104658e20e6cda519ba122c28c851502b635e409f868915ea2be44a68afa82eb33741dc803d01fa362c245851b0a2e15f42cc83c9134608ec6bc813f15ee2bc4491842f03b606da0acc1591b2a33740e683b91b4a05d409f823b1af107360ac8cdd1b2a0edc0ba81c3027e35e20e1c765100e20e422882931aed06de2be85991ddd0566a5781588323146428a954b288d05d628c851502ea12820acc5190a2a376c67183b902ea128409f815882eb145c28c884d10a220e440684490a820dca0acc29d1b79051e41381ce81fb03f40ac81751d7a073c4128815028d05d600b83fd00fa03f40ba8817104e06441d58f2d2c723bf20c8c813100e064440b88270a36145cb1d853f07b906469b98f0e82eb005c1fe80fd0a36145c28c8ad51a1e0eac1c6838b000214f41b98807250a0f7c683412f8af615f472785df0ad503f60ba81cd03220ebc09781ff075203f46748a3f102e209cb1c8d0681fb1a842be80fc832301f40ac8ed1039e1294416412f839a005c097826102b20642097c159025e06dc0e1412f839a07fc1d68f092c7220b441287b5102a04ba0bac15902ea07341d7807d1a4106460c88ed0872707fc77a839306ea376a1c9c01704c23c721bad6391046511a0ffc3fd002d07360ac81cd19f62e640dbc81d0f6a37240db9250839f005c20983fd1da258e475941cd880e07344098807288e37bc1e98b78839b2b5451f863b047233a20e1c51b1d92540c67d41b78aee05d603e8ed082b3103400b414795b60ecc67d412f95aa01f46908eb719c503f62cd85cc80fb104c00bc17507f203f40e781ff00fa366c00b83b919b9005e00b81c3173e051a00bc0fd00fa05d40e783fb1b5621cc4038813002e07346c5401781fa01f40978da50afa070c0ff81750852005cb34859908a62962097c1cf01fa01f40ff8d9b03860edc5bc407d8386051c0ff80fd039e0564385851b086e01f40db8b7916d230bc1ba8c7c80fb051c21b81c300fa07fc0ba81cf02b21c2c28d85171c8a31746188c8b025e0dd60cc819b26ca0edc791412f839e0564439880d10c2145c28a84f7025e38f2010c2cf0041070e21d814680fb07fc0ba81cf0a2e14541fd8f391e5a070c27b8861101a0dd41d5807c83ff05d40ac81cf0a2e14541cd81ff0726066c27b885d10c220e4406844b10e60dd41d483fb02ea3bc401b8f1c8727122c0ba80fd039e362c1e38e9107f635cc6d58cdd0b1e397c6d241ff839e05d407e839307f636ac43981ff100d0e4e0ac81cf0a36145c28c8515033613dc42e886510c2204c3bb880d255214f41c9800101190e6e6f381cf0af249442f181ce83ff204c0e6cad519b905d60ac8175039a58d4942880701fa073ca2485011ad907360ba80fd039e056428b85151e0636440cd84f710c22034a248dd482eb051c27e81470a36145c5a941478a2e145464e81590e0a1bfc28a817509d60fe42078503028e32a40e681990dba22f44018db1187d051e0a3851516e5073607e81cf1b222e3c6d541c9899659ba0e1c0fd038605620bac17507ce591a0e1cdab03363ce20bac147039e0dc438286ff0a2a106c31785f10c1e30240ba81c3197e313443b86da83871c2c9c7870b0e0a1bfc28a8c5125d21b6a0bac70b0a2a292c5be95fd16ad051e07e8147081e070a0a3c5170a2a051c2828c9c828f591c01e843501fa073c1b885170a2a34d420d842907ce0fcc1f48c71028e121c249857d0b91051e28b96470a2a0f9c65c843518e20fcc214842d085603f469a870b0e121bfc245814702ea0724adf8cba839319c434f84710911051e24585172c8e145454a843518e203f40de831f039a1bfc43f8b1d18960144305814717ee0b345e141c384be06f20c8c3ad1e7d03f626e83a3032203a40e783710e0a07240e186ff0a2a1e5c3209319103220ac21a803d01fa07fc20d84eb07360c7c1f286dd117622f43cd880303460d6c5ab43e583921bfc28a8b8115321f74628439b89ba0e6c14b965e873713743cb8191039e0dc40ff841b1056190498c83a3086a00f407e88190a2a13e46048159166a)) (q (ReplayFast.packedGroup 6 0x54c4569438842b08842ed83c1236a00d41b185df239239e404182572212456c11192b70f8217543d581fb10260854a81948b014e042c0ba4595875226a2289c221075226a411083c1236a144c88442218bbe47242ec914d044217841da83bb0b2a46d48d691bf2766275c20e902929fe3a7c88445e18bbe07fc4d445df8816176e8d683bb135117662d48bd28b2b0eec95941ff88120fdc20681fe8b1f15dc8d9457b9352114c26a81392b623e8229fc57f24dd007e6558c41059a3d0416a8b1108e2007c65285650b9a08e499d8283182e09ccafb8b750fd615ea00fcf411956310416a8b1102360b3454782010e76007c64b941f0cfa4e2460b80ab044a029429f457b8cb632b200fcf411956310416a8b1102360b3454782010e7602ac052801f125a4e2c60b82250a7f4e4c5ba832102ce57e442187f90e06056200fccab1e82310416682d5162211c401e87110e42007c2a18022803f32ac2478c4105aa2c447a0811b059a4e4c5ba853f003e0c7cad4453f8506305c19095a8803f310465582d516220b3415085cb19562a3c62082010b52007c2b29399254a329432f8c97091e286a00fcc410b9632ac39d8a8f0b522fbc7a0853f0916007c457880311b114fe2e58cab17de19947a08c410e762a3c10085a925e614fc60b80ff16ea0c84ac287fd114e1a3229fc03d052e0c6436386cb02ad14f61fb83d48a3712a42364519a7a202aa28bc3892631145639d87351981143609b813923891406a7c805889f3118c9f044df9332138a26ec9210901133e3ba87890336399a24eca73146a127453a434b86960d1c1a48bc0894b23d4568866d1635128e2bb8e1888ff521c3d98003099d114e229847f08124232250c7cf00f9114e22984a11fda419c848840b212a283c1fb908e89431034229447f86e2114a23ec4af0cfd11c601e854f0ab21432229d067295e4232228cb3f1b41112e34b85e90045112637386ed01a5048e1178122870b042c0fd8051070910be4b5870e885b074c493442b8e8a4e8a20bc12904c9101e1fb843287e718f411e43e5acde19049fb43b984b626fa05bc03f016d0ede1f283b9076e3fa21f2d227077a3f1a1efcd5909bd0f76475904f07663d521d5cf6307560ee41d990a0879704e497843c9812e00aa1d5cf5d07563d7a1d6c3ed0f09010e01f8042874f00941178127254a108441943a39ea23f4c7bb8fe3141e3f7a1cec20b0c890e6e32589a109810e4e35085950a863b544f9438b9f5e3f0c0ce8f5c86eb14e410641ffa21247148e49029141e46fa0e8c83d26fd073e2458c1a839b0a5c0de41bba4ca586200bc0170375065600b819482a7005c0a941c3802e304a0d7c0171189051600b81448357005c4d841a7802e4a22034c01700d1065e00b88b48323005ca3b417f802e527a0bac01727bd056600b94048297005c3d14147802e074207ec0170eb9039600b879e815f005c386407d802e221a03bc0170f5101d60bb84c4806f31944c08c6a804715f41c0856a802f00dc2be80170b32008c03a86a107961732011c02300ee52bc6f04077806e005c039c3cb1cbd005e07e8dcf01fa00dc0118edf00fa3bc435080171db619040ff96571dae1b44698401781fa005c2068ead2892201c41c844b08a2362c14b8e50806f03f400b8037015e03f401b8eeb00e60eec4f48dce806f01cc01180e5029600dc0728147078e073403b81751e663c640bf81591e1105fe0398e8712de36948ab82971cc505d603b80e51e6a01ca0acce91047901de0e683c7006e039403980170a36145c28c8def1bb60eec03b8d6d004a31644e28c6118c60e74214817e806f051c011803702ea378201bc147004600dc0ba8e7c806f03940398023006e3b3c79a8f26806f0394039802301ba039c69e95b10f620eec3f28f271b4a398c2ed8037026e065c71140e5828e01d40ac80e51d7205d62ed823c81cb01d40ac8ec900e637242b981471cde01b46c2817501b6392c072845082eb01d40ac8d85002e00947648dc9028e088c3d59285165a337a036c13700d9051e0a380750d4a05647648dc9053a361401b8eb908960396a588840806f07341e3864108ee3b3c01b8459002a03949b1897b0749056600b802707864eda0a3c0730046051c0a5cf271e6a37820a3c51b0a321a941e3829d028e36940ac8f1908ee3b3c63b84c101ca10c40a541599bde112c3ab880d2891051e14e86a500e60eec0a3815900ee070a0acc07307760e4a0a3c3c70a36146423b8c5b086e12ea039c073295e338a039c0fd002e34040398cfa80eb008c75e858500e901de960876480eb008c07e80171dbe01c475e402380ea008c0a383b90a32145409c84a110a220341b9857500ee005c1308df6828f338c03bc14700ee008c03a85190a2a15e40ba8d1b02b233c409d81b70d02494442a84a282b305640bac02300ea0ee409c819082b3051c11d8d1a828f008c0a3813900ea13d467188110f6a15c4928414780ea146428a83b72a9613d203bc0fd1a0203f40118075077204e40c88dce80eb03f400b80af00ea33ec03a8017028e3b242cc8dc9036e09844e4803d1da238c49aa87ab00ee4a1441485d8828f01d46e483bd044601de01181390a3214543d98853094101d60398016804703f400b8075004636146c580738b0a01c61e089d6804701d400b815900e2) (q (ReplayFast.packedGroup 6 0x8fc381861b062e0cc460b87eb02ce09040ac81470cfa033c64b81131bf2345c3aa88890fae09f42a085fb170d0c5e6569471007a0c5c60b87eb04e638ec00c8987012a09921c8c0a528e20b94100803d067e0cd43028c170642059cafc88010ff21e6c967823d044a09ac138823f0e0609940ac808327b613ac1c846af97a639fa32ac7eb182d160e2c188170cc1160e166811b2726160c5ba4613803a35541188673007a195430987248cc30b344848b1105aa32ac339842508e62dd460b81670642110c2fbc2010d6621ec0ac87f88b5736c43fc81f7068e1fac0b382a701f9160e2399347182e09cc3f584438cae32b2212cc41067a00f4166842510322422212c33d151e02ac0528425182e080401e82cd10322c441a182d5195a32ac39a844310f61acc33988010ff2334c43892cf02b2025c0b88c9f1b5e32949a986e718cd109619e842488870c7c193832316ea305c212c42501fe03dc68e8f40884b0b344848b1103b20b54655416394e231042d48163187e110c1e78435185e1854053844111e2090c2758083113e20d421283d70252106a221c5ab15ca058c61f8c410b5208ec2218b5501fe056c2458582888708ec2d58ae502c610f462085a90156062461f80a50c2e110ca9f848b0f2213cc9798dad188916ae0b18c23188230fc2d4866082c731042d4843b086e308c6178615014e058c57286af070a1dbc61d87790efe12a4417889f0a9a49b41c18c452c2207542fb41638416215462285f70b5612ac0b18c4290ab029c30a85a924da227c41a823b26c2369c61d46618936160e67c80aa8aff1be4381862c883332943308c66882b10642c184150afd0e7e23b839e90a72e6c9e38baa90a32b843f58ad68aff592c0de43c58afe0f14755484d8c2e02aa23ac4750155210e9798916906722c42b3481d85e60cb21d7c3af17763e6a1d7c3af07764642097c1290c1e385409785c112f504be7278651025d1ce6342858b279511fe2bb813908fe4d5204bc0970122274a364c1f709de50ca357cc431846230457240858a1e301404280aa8a1f043c494803d059a2fc43578b3b0a1e3d02357cc43021e24a401e82cd17e22cec7a086af17e64ef4437889b059a02ac052861708861a2493646af92523d046218739059a0cfc05586af014a185c2218083133a1a2420b86c90c591abe49480ab014a0b347a0873d0d5d206e01e809b012a23f2287d39d17e60cfc287808301561cfc05286af8db65a22287c73f040202ac05286ed03021b6c4379689033e14ba1a0c3410a1e4c920b1d603187502167a0810f12520294afb8b3b03ea021405f877f113e1df43ff8779105e185c1058163087617dc21b8d3b095657ec64c891d18fd058e08795f716762fcc21d8db124da34ec2d98c42810b185c49480a5069a07d41668083010a20ec5f9884108761cc44d98c43135e2f3c69d85b30cca2fec40d8833034e22540b381630d5e4b3c40e4841864e1bb241dc6e90a1220e6361860f1b8a3362419c617125202941a68c43179e2fecaf9889f0556051a364d3bb112911a6967846904dd10e621084388d8b30ac1938b6486731b1436483389057059c35981ae89232f145608491178d1a363468b589053232c463445786fe115caca455b941a07fa1cfc39f0742156c98a48238b32393a257c4af08b91b2e1998dc72a2608c43658a6a821b08ec64040e181c204321ced2f315a60e7240ec8a327fe09ba40cc0ff129d171601e85570d52139c4bd855905de171438745f98a0a193415041818c2e1f2c44d92eb0d8e567a091c33105063474ac38123004a06042fc88fa902f0294055480d831e10f2395c01b0e551f763218a2489bf00f426f93430d511ea6214841a8f472c741678bf68f3f2c341678bea8f2f0f348634335866a24b21c2c49507091e1607f844c8ebb049456746eb82320552301c66f1489145646e86ea88af19d422b44718e7e1452172c2e508e1087610e8a2681af28ac06b40398c0600e23abc3631c4d11ee10e89c28433086423d44e9830a13a2375c2e50dd51d2e2be8a208e1b122c6bf43dd87ba2492385c01115bd0c56008831487bf0f7c47642c385060b0a384c4cb0cb919ee3e492ea866b19ec19a47058272114a37fc0a5088733e4b0c85a9088621a2376c0a504021cfcafc8e0f0ff216a4221d2cf088608f236dc6170ef21dfc967889f0db6342a373c5cb082e38a411e46db844a239a363c23f0ebd1a961ad93750a291a365c182d5155519fe1ad93751411197e3988e1e8c8b25847c4463b8ca61812203d3830b9107ce320895a828b00f4203843c821b0e2422f40e1a84a0382075c0330ae20d84109806507c2357c3b2898d03e602e440387b70e9653ac08680eb02c605122f1c7352cba46122f0d1ff207247b48fd8a0f2239047e4b4811e8bbf10f41f58432880f02cc20345db8d124ea22ecc6a107a221242cc859712f61ba4adc45959dba25ea0a5c14b0f9609ba289c1d503ca49644a44221898a3bcc0ff4215911a0dac5ab400783323b9c003929483ff3e9c1108215238e07fcb078dfc83ff16540ff826104430884884840b235a34f43d9877504be468c12c915b2052394c20791c4844307fc6fe42159cf2177c8e482210a26189c2ed83c1236a08548149109006a084411192b727921f043d580b90176204ca4586630216) (ReplayFast.packedGroup 6 0x8401c8a8d187e007c5b98db10ff6224c3fc92cf019e1b344278c9c8043024c0108a8d187e007c199812901ee1fe496780cf013103de09586b908e6269a067c23f25d602aa04cc09d04c9024e00f80ab161e30fc39f80f716e62a341988657195230e46d88e170ffe020c0c04021803e30fc39f8a8d18ca02ac05282ed08e62fb40108b0f01ee2dcc42080398cae32a200fcc4101262dd401c82cd003e033c04c8c970cae32b43d08657195a4c0c21f867101262dd443888212b36327c0fc809316ea4ef465240cf8072007c54785831211026601c801f151e02646528741019e200443881070222319a083c48d2899026601c801f068e2a3c0498b7503ea00745f7811502d6194404c81471002033e01c801f01262dd46d88442813300e400f82cd01262dd401e816102ce305c41b85c7019d00e65478039192e044c655810b100221c404c8817020d0266652848f0131041e0898cab02161ff43ed88010072325c0838347151e024c5ba81f502b2574c633856517de0454a07814704e6059c0b48c1712ca327a0acc11319561cec08587fd114e00e4a1c8c968227041c01c8c9705e2044463380cf0b82044c652820b2c0212dc42184091355044e24693c682230bc41204107820e32ac17681071956195c049810719562c4401c8c9716ea2a3c656889d0ffa1e3c70e824118cd041e588834701262dd408587fd10021f6c0888159022632b201cc34701262dd401c8b11020e32ac08587fd10021f6c0e28111022507160838cab02161ff43ed880100722c441a38cad02b20446547809316ea07d408882df038905665888a8f01262dd40fa8111067e05640e2cbef021205ac0a341078072110c33886d1038a329408382ed0b5d041e1768b11151e319c02886d1038a3294254874701262dd444e87fb11261cd4338803d129a19442e3884f193e0ce4069861f11aa31f201cc09316ea00e417893030ce210fc32b8cad038a041c6528c9f03f316bc1f741c5995a024c1b78b7480732a3c0498b7503ea32ac39d810b100221c441a803903a6082c65281c5193e0dbc0fc852f195a126427586c118ce08a427341c584e2329201cccab021620040498b75038a329401c836f195900e6655873b10e232940498b7503f2126401c8c6684e321c404986c916e90716255811d05d60572085c0931b7e2dd2049c09318822a3c0e28c6700a2042c652849b08e9042e62081c518ce2a3c0288271195a1cd413a82ed04fa325c24a810b05861b2c60b83230b063c92161c1c518ce12546208a8f04e232b439a860b17dd09f628d8275988207146338a8f093e32aa138c1c518ce05dc32b8ca51956126462093c72b520b34287831f02b107160e28093962203fc175833d01262f82120c5cb019d07160e2843b194907166208a8f086a31f405385250256198446493c71956217c17681c4807331041a08b7519561cec54780ab014a183c00f8619278e1d8495e84eb09de122c24780831002327c64b88350072106c114c43518fa0f5c28c4039a686047401e837f06fa2a844918b7527c611542798457073232b41f6803881331b8465240398a064d0c2ab81dd03a6121c3888721007259b49ed40938126026401e8bdc838b310421285cb095a26444a68ca50cb232b4256803d1d4a327c0e2837f03fb040c1e441c58b9614146da89b511d20bb438793e282b33104055834d151e080405281fd1622195c65582d51a8a20041a18b75038a05640a341fd85ca310417086d1007a0cd431d8c170cae007c40c8b75064246a45ec90fe838b05840b393f3182d056665582d503fa072c0e2810b192e4e24a0f867d044a02ac60b83212b0a1fe496781590e0609c20b5c817151d044e3fe87db10020c9c5478201068e04440898bef102e051c0858c97283e19f42fb8c1682271fe410083470212205c07e411182ce05a460b8c9f06622574b2f871717dd033e54780ab014a0d344ff86810cae31046568201019e044c39a8c1706ba0c8c13e816b10021fe45f78b110fd208a419e8b750fd6059c9dc827304ea051c1208111022a0ac44978c97219e1ee447b4229a34e43fc11185730f5a1d442da858b0b120642089c0cf151e080432b8cad0e6a0d74400877f0d0202ac052847306622fbc18b8b75064e469c87f82c3044615cc58887ad02261d448a482290b690c5e2398bef0662033c5478201007a195c656873506ba1fe496787fd0fb61e3c05580a501ee2c4418b8c670d5e31f41c88c9717a6512a1c8c395140624fc37343178752387420c894d192d0b0e8d390ff04461eb43a8876f0b4105ae1008657195a1cd41ae87fd0f1e1fe43408347064609f45f7810901fa05ac0b38b75067a469c87f82230ae61eb47168751171605041de85a084fb1acc19182010e6a0d743fc867302b2334c0b3816d16ea0cf404b90ff0ece408a067ca8f0156029410082cd084a007c5ba8657195a0c9c0678db112121fe43398473182e1acc0b38158819f2a3c05580a5059a007c0678bef0b56305c11e81139b621fe496780ab17de08946fd826b11ee08fc64b86cd022a14a464f40cf951e0a8c6aa8613019e02aa00fc42516ea0b34655801f1e820b54168873b1622046c54780ab072232b4067933b058609cc32a40cf995a36c43fc92cf10021dfc19380a505ca08041a389fb13fe0894117826b04e2)))) (q (q (ReplayFast.packedGroup 6 0x8e01e869d0b82008c2e780490476076c356831f0b9604bc340815704c60384391966903664ac476589ab05f24dfc2bb873125fa597402741b395fa2bdc2f18ae0834f012423641a180920084236869d0d2e170400882bd0bd2257c32b85cb025e055c02482652c1e10444ab81d303424f0c1af41a1810600440ab80490afa074c29a86a9126e079c21b809b012a59a4b04899a8303029446c876108d21fe20b6c61f19c9058607b870503fd055e11d804902b6055c0b6829701fe058412b8c85007a08ec02485c1025e06840c081db067251ec981825d074a210c0168411041615f401e869703c61a74225812b00921d6c63a8933034e3a0c7109144834f491c6068577162906860d0818182da055c0b0803d07b606020d0c16d02ae05842e0823b009200f4569869d089610cc0c0c43d082258020b6c1570afa058401e823b0092150ca6784d315a61d2c215843d07fa2c5a0b0c57d02ae05842cc812f009208ec2e6816d02b5058611d804902b6055c0c081610cae55d20b0c1570302068414b81608343150c35f81da82c30604097804904762b4c9798157007a193c3a586ef085605820c0c1570301061e4af82bc8303012411d815b09a61704097816d93921f7a0b0d3170bbe4f5a0accf971fb61f4c7e5415782b2040407c803d0476012411c8ad302ae02540c04157807a0584024823b15a6194c0ab8239025e056408080f902da0994128818191de240a0b6c29f02b105ae33280f082c3056414f823b0afa05642e5804925e603fc0b084eb0cba52b431f84e508761d6a0b0c1590b96058411c812f075204ac0b5823b009205642e592f30b8603fc21d857d295a00f428883f9144505ae7db915123fa0a9488d41618476012497980ff0afa197414589c682b308ec024815a81e339643ea8d44812752b45ae4069960a042c592404987a61a8426986a11daa15f401e839302b210dc09786ef0a860e6c0348085009101a69ea828f284a024a024c23b025e056435086ef007a0e4c9ea86d10092150c07885d900e620eca5f83fd00d246f48838d31238501a603491592202466c8d9859122f101a6a578ea118d101260ac86a1109201244bd8069012a20ea034c6a100e615f401e8159109225ec3a284370846150c07885d91d1a026c2b4404982b201a421b804880eb1b6c05f4069807a0e4c42486a100ea2162024c1590d423b54245857d0b520124034846f04c6058453182d5160e2bc455a8959160101a60ac803d07261a8476a8543025e15f42d486ef0e8a4f5421186ad00d239220b0cc2114de2e7461a8e1b15c501a62458515069601a45428c3517ce0b44af5406982c21cdc42680688093056401e83930d423b54097857d009205b40b5846f0dde4f520b5c1590d42122c2be85a904c614dc21186ad02d625dc06188e314661cdc30a834d1c3612940d3416b8d22298c455816b1136042a0b6c8490b361a842a1803d0afa0a0c16f82c480932124350804905ca13020b5cc4918522e8c4238aea8093056442485970afa1a84a67848b0b5201240b586f90e021ab434580d311561d1444d857f170905ae1a5816b0e6e18540858069114219943318803178a2f445a58b3c82d71cbc0b58c4918522e8c4188bd682d71cec0c0806914c618741688b9280930d2c0ac88490b3615f43508ed500e6122c2d4816b08de082c3a282eb08461ab40b68c410302012441d4181840207dc526404981060bac01e85a9012a026c40d88ef0092027c0b68c410e764e4452a8a5e82db1cdc30a80690cca198c52d8bd10dda2e420b5c6a109810586332866317c9042e30a810a82b321242cb80f100e638fa0a0c0a7022b1854965938481e31a842be94ad00e60f4c11d94cf0dde03c4326947b054103c61e980f1087a0f9c62a8dac8227220c07c818680eb03fc03a897a8223185c085c7370c59041e01e897281ef041c20483f71f5203dc7d241079f4252bc7b740f7881a102c7a38fad141e3dba067c6410bd2171a051c5790b1d024e29c80de80732b9456c8321154d008632b80930312008460a801f187e1cfc5468ca9133e1acc43d87fb112600e40e3817102da1b7427b88652ae651d201cc093013a008460a8ca9133e30fc546887b0ff21fa4a2b8273019e1ff43c78093003e028c07480f7067a2c3c92c8245134e00e4176902281ef3054359887b0ff21fa4183823f0ff6224c39f84eb03661d7c36f40a3987e2a3443d87fb11261acc00f80a328e5033e61f8a8d00423054654887b0ff2024c00f873f040e03fc067949717da3254336884d0321033e08d82e927250286282846a812730fc00f8021182a2a345b98b4b0ff21fa4400879b02ce284c10089f513ee195c65486b3277236e404981a101962e1c2f980a08127008460a8c3f151a195c65486b3142608045c3808301262dcc0108c15187e007c5a587f90fd2195c65486c72771028e27592fc812730fc5468021142630545b9801f16961fe43f4865719524ee4400879b1b721acc3fd8893106a059c39f820113ea27dc176829f109e2e1c36e8c9d0bea17cc04983e7019e068406580a18e7e51d470b80a101464ff412440cf83361bb43e892e120dd024e00f873f068e2a344fa89f7012502661f3843c812731ec30a95e3014e4d9403b80630c6a4f1201cc12b04020d1c5f689a7021203f405c81408043) (ReplayFast.packedGroup 6 0x363424240818c0202020b5c5d308c254420b1d04b245248bc507912e82b319c41f241579396120494c84830cf207741ac415395e62b246114141801a278a08acac50e1a44fa087c149029e147c02188fc81e300bca3a40d581aa07b2051c1391df5024e976870880d70b1c48a824527b62f22034c9b924ed01561309025220209648ac825f23360154111800d236101563d987751ca6103c8d7405382a6227a01cc3c3073d008e2748510801b08ec0ab8023047205049c4810f007201a411d80f71c4205042318039001a0f3c09783a9004606dc11c823b0146452c8d584d724a100e60a080530022008c0db80490afa024c329803901e201540a0800d025e014c024857d12e24cb413240398476008c11c81412712118c01c800d079e04bc02981570b5201aca3d40f1847615f4011823902824e242318039001a0f3c097805302ae16a4078947b295a01ae140811500d503c600683cf025e08ec2be8023047205049c4806900a600440db8157009216a438c848303ca05b4240801101264f6c275843b022a54f4785861901e101560a08055007204bc0298011004606dc0ab80490afa009412b83fd1fc213720a0c069001a055c011841e80d700341e7812f0752008c0db823904764404867910f22064aec957887280ab16f4034800d00a6004401181b70afa055c0248093083d00e6034800d079e04bc1d48053004606dc11c805500723dc486a9111223e078494d857525a90156034800d079e04bc1d48023036e08e411d85a901ee114c09c9101219e443c881857506e6015400f8163100e550c1c740398476012426a81570476014c011857d272a0d0c11c810f1b8e00e2034c00d079e04bc1d48023036e08e411d804903fe0504ac08069224e44bc8a0857500d613544c6406ba1ae0a5c87b806b0fa616ec27c913a80d3008c11c81b7009200341d4812f079e08ec0ff81412b0201a43d587b30f6e1da402c813702b2429c902822d22a5056635b800c82833f04ad88f7680d334f49aa9220801b012411d806903fe008c0ab8b67004615f40298543009208ec03481ff025e17342c381b7047202141518dc70282103429f800d27ad050676592b126aa1eac3db94af1f82508c8a9406980d2008c097857d0b9a165c76a8053036e055c02484d3159a0a049fb410b90a22bf2034c02302ae3bca029c0230366061c011823902ae08ec02485a9025e0f3c029938900d204540ff40698476008c11c805327120f3c097818702ae16a4071811500d210d40788c4d17f205ac65e40f181c6042c0788c3d057503c608582bb2a861c1c0788c8e821730cc5748c4f17aa50240858e89287501a62d481570046061c09783cf047608e40299389022a0c7c0a093af093a01a421a844102b105060ab8023030e3c2c2d481570046061c09783cf047608e40299389022a038c0a0849d0f3a0aec38380f1086a2a1a0a0c25d0a4e13ac11d81570b52008c0c3812f079e08e40299389022a10d420d83d7028234bc0accae3177e30da08ac37b018628cc39e84350676110405388f109d64dbc08a406995d6030c6298bbf1899014e21a85a902ae008c18f8187038a076c1e783a90476012418f80e300d2056414f805280d3038c0348899113e2284453887110064efc33f8c47189e198ca04868a80d3038c03486150216348c316873f189d01a60348c33186e585c5374069ab52323c16a806883b754f4659873f086a038c9ba87ff113618b430a82b5160a0b5464741c5830e0c7c0118157047601242d481ff2a7a32cc1ab87ff113621b44ba41b38dde134a0c3c33f0876061a0d3c1470f9a342a0c3c02309a505665918b2719662c643318a1a819f1b04b334023803e0564097829f019e099414b857d0b821c2c32b80230b52027405589c72b22383c0b141598d3a1a5c2e0803d057a17a42e78657019e008c11c823b0092061c0d3945d12ae074c41b815902c3271c41441598b9608e42be823b0092255c0ea82c9007a17040e986a900465174ac8812f02c2234426a93550f5e1efc3d987750aee055c18f829504ba243c21b841b0bfe5834398800b001e4a84a13815903660da43cf8162836735c4a4d9080834f012409785cb02c208ec26a86570b821a7420481a70822099414a833109fa14d421b80e10e4613440ac83ab2b62429c09f8f5c82b304ec09b81591efd061e0118049025e172c0b088d1047613549aa87ab250a1a7434b85c1007a0af42f48657087a10741ed81db0672061c208851103430cf4132418790b21d6c0c390bb291a420a0c3c13b0a1a3f7a0b0c23b00920582067c03d0b82061a011c01f004614940ab80cf01c616a40ab8a310c2e172c6638d22819f008c0978157047616a4055873d0c2e029412186db112a5a24967808325d608fc132831f1c1a2b92011c1570342008c18f823b16462ba451e86ed1575008e12e81a70b821a5c34e8157047601242be85a9086e00f4011895703a607140d983390d52033c27241b3863e06cc5758aef15462b9c57187310d6213c430a8ee08367098c0d941c5807a04bc34b869d0c9e1ba42f4841a83670c7c0d9801f0e6a0d6c3ff889b1c1e49b430a8ab483672ca47078abe8047069c21b831f0b96055c2d484eb0dea102429a84fd0046184413181b315ca07145949365155d071639a85e306b62c7c51d8b6f1605)) (q (ReplayFast.packedGroup 6 0x110c10a4089811246c20aec20b0696057222fc2310031116e0718a510be207fc06188e314320dea21fc19f25c502ce059843e88b356a453844578012444222ac671068d113e1bf8cfc85170a2c41b8332889b2ac4244444b82b601141ea40e5869a0294072444591fe28e2221c2011495107e4c5841e8303185c0c04441ab62438c1bb403d807a19da087c03d021d10fe01e8832885f00f4395442b807a199a091c03d0245047e01e811e87b700f41ed4425807a10ba1d6c03d0759108e01e8bfc883f00f45204419807a20621fac03d16b90fce01e898887e300f44c343ef807a2f321f2c03d0cd10f4e01e878c87a300f459543cf807a25b21e1c03d0c510ebe01e8cce862300f418840b3807a02ca1d5c03d08c90e9601e8bfe873f00f44ed4399807a124a1cac03d15410e4e01e8954872300f44b442cb807a0b2a15ec03d0579006601e8018871f00f4aca436f807a248a1b4c03d12350d4601e890a869700f44834347807a1a521a0c03d09f50cee01e88f2867300f44774335807a23a2199c03d0ad50c5e6628900860f431c82c819b248d0bbe18f966101910ba62a48cae83670d240d942e583fe283421d8acc85ab1d3c72242d18bd210dc1fa42c785923ebc163840b1f750b1e1648faf07ee3ecc1638f4905a23edc5078f7085a30b242048fae832f066c0cb42c9a95e3dc2163cf71081a52bc7d742c58d1216e2161c5a906e247dcad88f710b520dc48fb812b2b6215bc4c6803321a216a4095837123ee56c49b988110ed6533487f856f131a00b43f393a122261a242d2823505460b6a15dc3af2316460c1da8f92856b15cc2b7911e84074434ad891b083f3080c0fd81f9184e57dc570428f801a25320e0c28f025229442f886171c3e57c45368a37038211144d695c114ae2cdc0ec865714ca0c8c540428f82521cfc3988737185a195c61540638816103c40289450df607dc0318ea68217003411e40ef8c6618dc03b40cd82162a92044d4af2219012e2c2939480730a8c6fd40098012102c88f4011801a09e2004c4090072445c0088c8503c2033400491191ee204e42c2911b13ae401460580ef07ee1e0c22791148073004401c8c8503c100e6008804b0c8200e42c289d7200a03a400491191ee213ac0cd81bd051e2d7c49583bd0b3209e2025c011011207840258027276d02260088c848097401488984092236002488c8f7107660044074819b037a2d7a01cc409223500462048f71079e09e400491190ade0f048898e9d21fe0a747b89113006a0d8c88d840d200a0df41e78009223200440f081bd18160a3c09c853d12962a9c88a92f90ba60aec88b86410ad617149a18458801300242069004801355b4205911f07ee44542e9806506ca102488d83cd1ee2020c0f081bd181600e415a91170eda1e0c0668ee3011203bc41680510096250c0044039a23e44548028065058653fcb128039083a131c13c83d12c1a003c22f845b06a23b52161c2c5200a44540328825104e205416180cb21da117423184772226522c0248278858b00cc01a90d109b2444a161d11506ca1d4c109821721a243b426c845d2226118ca45823904f100e62e9806506ca15bca7f9625083a131c01c864d222643b401a858d042e032c3ac87570f4a118c31842b58ba601941b292851dc653fcb129117083a131c01c864d222643b401a82172afd0a3e60581bd03c2122c09c828f04ca29442a5428f83c204e488d90050bda1ad488a419580c615d40ca83e084f30a3c13c83f70812020c15a91a714a2178213cc27920710ad615a828e8577019406693fb1dc50ad620591ff056a068c0f08fb9026e44742c2840926aa275c8fd87b3099e40e215ac2b5025247fa15acfb90782479401a83a903460784ac1911c84fb287c21e41a3a23a09e40d1840b04f909e613c840d23b10aae09c81e0851f476413cd4af2239068e81c80e9223a47fc13c81a284fb52bc8ec4279a95e0fdc8ec41a3a6aa1ebc3df87b30eea1eac942857723da283c03285d32a2235c4a7f92ab0bfe58940fa81690c2a068c3cc926c84b709e44b3825a84eb1b942a2885a84e316cc19382dc82970d340a54249845e090601e8496845b1cd4100835b100220d43bf8615116e22fc2a693650bea22ca114c0a500fa06bc3e782ab114507e60fa820116a107de50581edaad60eec8cf41e782fa35d20f1c57312fd077652893b3104608f20edc7b92695063e25f855a82ab294411e414d990a0a8208cc119001a43ea08cc40b21de104c80083fb21e601942b8840f21f2097c2eb90ec808b32140228207052e16140a7814d03a61024b0086810cae0a7c1e083cf07ee1c3c26f83190eb60552022c2f10232113408c84b9005201140c7803d259a242c29e83eb2ab5063e08c8045005212e401e85bf12160fc415e40458232172c0148119097200f421a81db057a00f40ae890b008a063c128898e83b7046425c8785053e194432b870f03b61024b00868126864f943ad92f306320f040aac9c713290466642815b096207740aa81191bb907760ed84092c0210f41fb8647268e10cc389871b009207149db41db852e4fbc0ed84092c0200f425884b9087a0fdc14993b70b0a190c00588b11bbd076e0f282ef02a9071600583f2836f104431741b382ce051a0c3cc27179630ac2af8ae0807700ec25d81fe82db) (q (ReplayFast.packedGroup 6 0x9921d2d1e923f2283c81a43a1858e0ef413c439f949e2ccc67c8b7e870b00f4140434ba092102482e4349a9d20a8207eca7115ca30ec1c28c2e818f02e407e812d018e13fa19cc40907a90cd6528874d05fb378cb0c42b79e1654f4a1582b685f75024a9e8c4d17420b4c33d42e5807a104413242cb8e9219aa157c3cd08350aa62d9801e854f026c4bd42818f5210f2102c3b712a507569038fc30a56488a0e8c09b2b8905de2f295ca807f00fc11a4169a5323934a1e4167814e4f12072c00d0e1d02ce05282050c2e1b846648a19016621a42b792cf1c664baa00bd2e310d24b3c43888750c2e4d6caa9873d0de6083c97588a31e260bec17e80e5002e0494098868505b61f84a7541138d66059c1a48113055e0aa40a3952082271acc1a4807d02261fc41538db882434504ad89220822707d441540df891e53da04dc509013502f60b481c2816f1afc32d82a10c964d2204dc6e90c1e0cfc14081b10e8a262c05e8415024214e437b86bf27b61b0c21b843b02ee099404a809b05d60ce402480b70dd657fc1d085a7085502de08980b7021502f619f81210a72122c30793db0e8a0a04361843708761ba432b81770da2098c26081b103aa020c1fe809501360cd417280e109120e7c1c180410216005416580df059a074400f82cd04c6195c35395b310021a4c3bf80bd1521074600f8ba703a257045368c2b143a30820e8c44103a21212172d3b301c212220eac6e91071048619f860f05021ba409081b19c8a095c20d41218e8a0cfc30786f70d7e10ac19f86570a9e1d1429d81d502ee4e8c131860f0dee1af435f93db0d8610dc21d86e90da20ebc66c800d012a0ff4042801f0156185c0908237083e0e0c0d88c5918461e1c53d41b1803e1a9c1a595c1295e0742090c6570a9e1d141728121074a06c415042e589820b92272c01f015629ec271c6ed18451376114837322021f048d544d78dda02aa114c81110161ed43df82291bd24734111910e845329848ae41258c2e02941a681250451134646988cf2b3112961cd808480af342c4518056893f533495b81fb2752540ca459501014e198c934877b017d127611a810a89370f6cada4499881217221a8c15b02020d4224bc4252b751256005801306a1124e16f9388891f161448f427ba25a463413d921a891b00cc75d41ab814a07ec0d54485a1de44944fc845686770cec2f7833289070824a0844818aea552223bc43524f50fb63ae862087270dbc1f6839288eb4f943ad43b1876255c21d9cb491ef10ec61d883b324690de622b911706f20782239cae3273e2aca237d22b1fb102f610080bd017e37e402880a7156911ae1c0966287630ef41d88fcc836f0ff40db43b39fca0ecc9224469aa0221f444288130f6a522c95d92511ed50e5e14b82451a110e569f0947b1fc20e54282839727c61152232c275221d03b60cc87890eea3044076446185d600340958279234a0784150911b0c86088c3d5928508c24edc08582c7004e1f0481b91e30b4a4ecc495841d2ca6173ca8491ea88c3003413c82230f661da48eb8e051c2247d48f880e71d9e478c29582c6815b07cc05680e28733409446d8cea868f0e641a3445b84ba0b1a225d4ff1f7d110e41b82bc885f170433786aa882b12ac9d144038b960bc422541cb8f021e4c3b781cb28410ee600580131456082c1a843ad94e629744be8a3c83031cfc0c04207840e57dcabc43a790ae115a145c33105150dae528826482470b7c091435382523822173c09d157107e610081f8855b003c21741e78aa2079a08cc11921f90a3600d828c83d30e9c9c441d985ce07620f3c5590759077e53d8c650dc6308a0ddcacb0579069e30085de82ab1034205840907ee415c89f9249248a283c91d4125869a0ab415781a6807b0034094840b037609840aa82250c1a181c092848b007a29442f8864b03ce31cc00f808500aa3afc10188cd1d32387c42941bb84be0554112860d0c0e04940dd860f007a12c40f4801f006e192c20781df038231bc5ca8b2f064e2e6a0f4c03d03cf098412f81550c1a181c12c864b1bf6018c0d241df94a2103c5b04125801a04a401e81df024e04940f28155046a16942cf856683bf04a401e81df2c3e121c33a801883bf077c0f385a5008e294400c947d0aa5079e0ef882302a9077e006865102aa169400c41bb807a0964130812904be181c20a81fd037600340aa81e703be58442d282bc83bf00f412c826104be04a420a81fd03ce00340aa81bb14a22f840ef8e092d09079e1e8840324b1077e094825f04c200340aa860703760af42cf869f03d2382432882590c1e00f40f38d2924aa159a0ddc25f04c229440948be1098a3bcc3068607007a192c22d40b383765a1a01ec00d0252294411e93830c1a181c12f826104b2103c1fd840b016607f46999255007a12f412d85672832116a059c3b9025210f4205840f14a208f49c1860d04be096430781df0eb607dc1b5835325ee05f405943b98252102c2078a51047a4e0c306825f0c1e077c9ca846b0d021d6c4ca81f7140d0dae6008511019231ba1a9cc010206040428884bd0771085689492232752481a0f9c36b0429077e2078a5104b204a412f86070c1a54ac006823d27060fec1a981df03e613820efc1df0e36159a1a9c4e709c619241a98a8a869728a41ef4215911a) (ReplayFast.packedGroup 6 0x42c34084b3051e11740c28a0704ef0b1c0f082792792473c8ce896f23bd061634f86990136069447c853303ee06744e3822505e606fc196836d16ea1b6432f416d810a050a01fc295001a087c3d887f50f661da43d588130032042c6fd8643007a083401f86d10cae571425f83a908c6061413b93db02da0bcc19695b103aa06741c590a1291642aa0b6d4a3144a07940b642779dba0b940218234830b0b1c13c948b07a500fe1068295001a087c3d987690032042c6fd80ab04ee13144bd83a9007e08d41ac87dd00860614172875b2b62075213bc2952956122c08586810d320c34230848f037e14443ad95b1042906fe1448277093606fa230c2c704f24f241e9d5b1239d0c3614a86992956122c1d481a5097a10f42478cfd07b606fc0d3864d07a500660858643061a056c15f823105060a5400c8cfd083e025413294b50a3e106c29a820c861b0c34230810b2652191c11884790855075685481d5235d11e667e841f04a202543f64461852a042c18685610f7a07c41188285050633f420f803d02560034085821f0f564a1411280ab012a099411f94b504a2106c15e84eb0a2209c426380ed2b62118421a83c704521f34438852f18120b1c13c87c1239d1186ad880c908c2476c69f903081db04ac006821f0f6601b476781a5128a03b447c4461819256c48e8430d82160afc18682570056107c1ba851e861b11e414a810b057e190c67e841f08c2026c1868cd9093308342104461908a11841324413970a279c2098a42891f2e1452186ff181111e6085823108f2122624d81ba88f30a540858231057a0b0434f84c3057e099467e841f08c30dd42104431a2b246cca019024885b007c57084d7147110961e280f71f8204ec7ae441f85820d02209c0a5017e1cdc36d4407a98a48221e2d2d92aa90efe50790bc875742ac34490a6873f3fc4856940320fd0e664a3865c872348843449226870b12dc4b141ef8192045e4f38a43170a386c1af401d84161d1c25b801d0cb210b408b80e528320d2430181ee86a3007c271894081fb007c4a086ed01f9065e39c819686974f2c503827886671a6426585e90d9d0c661c8834086132f24a5683ee85c30b8408d865b052e0a7c035420f8c2e0294b41820f0de64d5c2f98869259e342c1378033260e1f0c02c42ff886a2742178c2f1084a4bcc14b8318849f1acc97e41d385da1d1c21786510cb20ccc00c83310516093c13281d30822255a0e6c1cd2b150b9e104850b2c16344216ac233136d0ab61568104855304fc3824291887a10cc569825a85030fc40ad4219808a003a0d6c03d14fa007c18d8c2703022eaa040c533053a020411e8411082e06a40d685b107e6094403c851f043203fc1a184bf024e25ec11a4219835206b42d884ad075629dc15e4081835206b408180fb01fe0a74208823d0b620fcca508533087a0fe4673808107b608640d34271938211c43118c4e845309ac9e6826d014a185c5424207945a060417e8c3e84070abc3a78e8a83bf45acad890e883bb4f4c10195b11cae46aa0d8c08503bd060e9e980f7045213741b991b082e3021407b4151878e0a02099c64504690376aa2802513a608d2044c6fb07be0ea40a88089016712c45cb408987be053c0a4815101fe1bec1d480b3047a10f49c180471db210c423c888307e210840c1838508921442036c00f07520034008815b0542081c11e80dd091601b437d83a708f23b6404484490e9214440df8c0913ce290c4ef8b84811308f404480dc820f066459894fe80db0ea46d3800f001a10f420e803d27a608f492887ab250a52bc036891111f2429474890a313d60bdc85484111fe101b6095800f1b4e003401e93d3295e01b40ad848b026602260838088826700f49e992510f564a143d983a909d610441fc813301da476c17b91d082674f4c92887af0f7e1ec43f2839910d60d2c820903f0f76174c95582710bfd01b685591b1243201b47e2410782160ea4042822f058250f401e828119fa025447d4089883e022206ec3a90976101a059c0b301ba0bac1d48533086e082c04d8da725e604cc269849881bb03741328011086e003c20d81b113a252d41488da712a1037604a80dd082205c206ec011086e0374173820b1b4e041c29b851681670ea400884370136003c12c841303ba134c03180b282e3004404d800f075205c426980b282e3082c00783a9016e095c04a82eb06a2369c0248b970df607dc47088050db20bfa05bc41b05aa0992059c3a9034a47dc0a884ab172d0046006820b0f7a026c4bd82eb047a1bac11a400f876e003c04d858505d64e52007c3a9276e003c00583b707ee102c2068409264a1614008800d06e204ac21e81f306aa122c25d82eb029a08f43239329272a09cc32186d1131636b405b84330dee0e0c2d2872d06660cec2e7823f046a0a2c15180b3078a0efc0b8881f073e22ac47287f68167107c0598b6d0ade17fc44887e705520b6a059c1f302e216cc0598b5a82e32df45bd8b4d0a6205c435d830881672e0c5998b7f016629a220fc2a919e50f165b686091536365c9bf4011881610341db83a9002210241fb82eb078a00240f0823d02b60a842d284d90b0a190c26683330da211842e7937f0d4640ea008c009058e10241fb8415076a004220ad1e723ba40cc50791e2876f0ea4642410f821e))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc1b5823f1b0e53fc85c907b21760ef438a86d9033e07c442542079fea53d47fc41f1a8560cba0ebc58505d60bb41e681d59d2a026c29b84370731074e00690c907ee0efa0e7c3c11cc9071e7ab87d929363e3a0b6c3a32792058c9194161a3ea0fdc1d240ed92720162069c01f01da54f40c084448153007c054942b14f62a4454985b304f102a63538c2281174f3413786170c360be4a84923c80f70294054808a80db0aac16340198512086a00ac2930032102c14b8015038e07fc00c80f7001a08f414a815b0552161403680d300f61034132407b815628e4052822504e608fc03d826b02da1f24967855904661f6c3fc8161061e18f439688d915da0ae456140d38032003411e80d3004e025420f40d38032161413280d3272901b600c82950b0a005407b81c703fe0aa40ad800d047a08940e781d3081a0a2424b826500da08fc119842f12c61cb405681cc839f006400681c70e1e506414a8585002a03dc0ff82a902b608f411282bf02820d141d780ad0e5a073411f826508023aba0e6c0ab1472029413592cf0ff20d7457241c7852e0a5400c840d04ca08fc00a80f7043e1ec43fa87ab1026003411e80ab0b0a006c9ca86d101a637ec03d816d0ab2165449e816105e60cb413c9023233a1674a8184a32bbd058694e834881a71b4400c8585043e1ecc3ba800d047a0a0c16082bf075e52d42e785e7089224f49bf902f1ae2470200dc2650936071a00ac29502c2005414b8019001a08f40ad801b01a6103414480190b0a003411e8265061609340b68233136e0a9c51980c301560dec37f844f1de5034e0e98018803700642c2801b01364e5200dc019001a08f415f8585075e0b04117828502b6089400d80270846126420f401b8b9e056c05582650bce17ac12880d311f61cb43a486d1068611241bf800d1de627649bf81550d1a416470f89ce802b0a5c0b080151a3a021200ac29500321034132800d047a07341a4801b002a2fa20e6c29500321034132858502c24e541a1809b03e61b44006823d01560b0415f83af0b9e179c22483cd081a122c262800f003e4dfc5b68a1916c5058600c800d047a0a540e7870f0cb20a5c32181611a3a0a24add840d04ca0c2c03685870b4608cc4b189b703aa10240e641d5801a08f46fd837f001a1c3ca0c86570d0210241fb92ff0eb64fdc1d88291279605520b0c019001a0a5c11e829503a60a14117816108461024a3941d38692006c00a840d17d209920b0c1cf052e0a5432b86810546087c3d887e502c20b6a0e7c2950032003411e840d04ca126c14b81c6828b00a40a241c784ca132c0dd830f0bd608c49eb801b0691015e30b8056837f007c53f86ed185506de00f8c0f0dfe29920c3c61705b21cfc35287f9259e342c451826d038e293c5c48e46830b00f425b80e6830707440644179a2a6301c90f4169a15641e4a758f5c80330a4c00c40ed840e007a062c187003e31cca15850714fe28e45178a56810f28cc1bd86ff0185006614b8295001a087c3d98769021600641e48087018a05a4142822f01da108c113803c82d337ec2e4808501ee56c41e294cd235503b614a801908320f240858189050a08bc20f8423044e01740de80ed0bf2073a076d3d3043e1ecc40787672086237c1b940c5810e003400c80c508da00f2062c019052a042c1e480ed0cb210641a1818927a602446fd85c907aa0d24062801512c503b61448179092e0b5422140c5852a528c1a483f52b62031412d8425252a429a048c2c10121021e3218019068603b44228019068603b40b4809d052a042c6fd800d27a6122c00c8419043e1ec43fa87ab102608940c480ab04ca06f40eb89bd047e01ec4f784eb0b2a2f245de81f1046a131425f8271005a004c1d4846305ca4f5c1798329030609ac9e680a501520e3404392b91e99060e3e692cf10e21fe4296837b0e3905a614a801908320f240858643050a08bc1b48423177a06f425f8d2902d103b600c829501da00f41308d0281db00640858343013a03b20b8d0ab080e3f12076c2950d321a7c13281bd093614141154091857e0d041d780911add039e01e809b108901b603d828b13a9006614b8018807f10846b74019801a00640858dfb007e17241ea806d0136039c4bd8085046a03dcad8802d078a1402073c64312c6002c009801503a611ea036c15b00da195c042822080db056c635806d2b621092036cd83085900fe085803f00da026c10584b712f62fd2036c295001a00640858dfb007e4ca409580ed0cae01b407395b1052a042c32b865b02da16542ac86d1043e1ec43fa817105e64c34196825713d905c614a810b1bf61b4401e83490036094c042818282db08d414580150691039e10f87b30ed20b1ca6683d280db4ca414a83a900da10f40738dad284d03b614a800d007a4f4c00c810b1bf600fc0958643015605b44bd8235001600b4009801508f603b4a32817081db01b4a1381b701d905b614a94ab2652122c08586810d3212e432c84b108ba09dc24781bf051614443ad858703ee0d2a01fc295001a087c3d987690032042c6fd8643015600fc04d818512f64e5442282350ada00b4172816d2b62042c6fd816d0136211429981d50876026c0428c6b0db246ca172c21f058e078413c81a50b3a1404a6589831c8646720c2c09b052a003410f87b10fea) (ReplayFast.packedGroup 6 0x1c00a810b043e1ebc3df82a1063e097412a80ab1cca25140a18805171204dc95386ed009d05a603e8133009204961d48577000e0054085821f0f5e1efc3d887e50f661dd43d59283044a0a8418f825d067a095419f80ab1cca050c4a282bb100a01ec5c49495293633bc953830306020c5caf981f5030e1cc409241338752001c00a80490216399447c407d80fa10241e683f70326195c63586810aee05e43408007002a4edc005840d0092042c0b093a9279605a42c3813283270f340ba4179803e1cc400380150216087c3d98769044a0a8418f833d066202ac02b87cd0f8e4b3c3bf88930ff205e409b94632bf2013a0bcc01f06ae29b45a88c0303f2029405f819b049d05d60038015276e002c2c282a1067e19745e4839b0aa501f600380150216073c00380150542042c10f807d02ea1a7c1d493b704aa1a041fb800b0f621f940bc813705b60a8c31e871b000e0054085821f0f621f9434082db0546012424582a1063e15dc02795a90f5e1efc11a80ab0b0e064c25b8a390dda4a9c95581e322dd064e00a800705420c7c21e84330c8e28e437695ae82f3001c10f804902ea102420685770f662d3c0bc8007002a1dcc649901c82f32e940cd83b5204d05d600a800700920fdc204840d021605841da816f839e05a67f990b3141e42ba0b0c1d31ff5051e003848b028e00844a684b701fb10dc07e4147803e001c09cc6ff08b101f61d4833f00ef4edc0058585190e2f24235839b0e4d001ea578a51000e01dc11d93d324a21eac03e825d04ae45ac5288015231a476c941816f07fa484a03ec29d00f9028e736832c80fb001c52880771f8e08ec9e992510f6608dc8aa803320921e2400a918d215a032c2aa9213231a42b4065948f07f2489203bc29d295e001c051807705360b1c20883fd1f8653d47df4077a95e08ec0b080070aee005403b813900fa462c065948680fb0bac0b08077027228e49aa87b30ed215dc75d802f006200cc73482eb1a1a05840518083000e08dc703829b229e06340ba4077800e051c05193550f564a0c03b8257002a462c13c916902de0ff49084077859a0bb4175800726aa1eac3db815f0f5e1efc0518161028e08dc03b82570822001c05193550f564a0c00a807d2312459c0b783fd241d01f62bb86d929ea0c5c1fe916280ef15dc00a914f1d1e45fca75950d01960acc12b915f254e0c5c13486272a4e01f403b8803114a0d5c3478a752b42072c5764161800e051c0f08015047642ac6c0908501464d543d887f50f56057c3db928305d608dc0b4907905620acca868257082241fc85483d90baa0bd46c4826904ce1b646868193130a0cac31c81ae828f0974051c00726aa1ecc40785770536028c16392a90aee00547ae8f93028e3d2a051c1791c4205e414d823b000e0bac0b08139147208dc9aa87b30ed21e2400a81bd03aa09e4051918a83ab04e42bb83bd1d760a947348199229d06f6823848d202d058614d823b000e4d543d9880f0f564a143db82cd046e05820bcd4af000e05e47e080071e963d7414d82c70332128c0ea8fbe82f3005414d823b000e4d543d9880f0f564a143db8813059a08dc0b081bd03ae475490f918702f2066475884a322ca4834aef89d12a0610a490241d7859a001c9aa87ab0f6e4a143d9880f053608ec11b816103ae09e40cc84a3242207561fc81d483af001c9aa87ab10260bac17681d50a6652841f184bf078e118ca4583f92401075614d800703aa0bac176801523ae46244f28eb10946459c907847713a1075614d800705d60bb4528801509d6099423b8d52837b001c9aa87ab0f660a6c11d87ad0ea21ec43fa8769102615dc17582ed2062410c823836b037a528482289ed0db253d41968e6d207d06f60039043059a0ea41e3849f207905862bb801503c242147f890ab1d62058472b907f1b0e4284a7f90a3085227420b0d50d0eca41e207ac0151f3a3f640b78f8e80bf1b64480928d22dd001e206829d000e003402f8a511fd20a6c7aa933709463f5c1ff800d14a23fa499b8f5526aa1ec43fa87b30eea15dc16382ed01e9017e14e8015000e294402f8f9d1eae0a6c2b982c71ed2051e065951880bf102414e805f0536001c11187b10fea1ecc3ba8573058e0bb499a80f581ea0bcc1768a51011a01749eb85cf140a2f2207ac015065a1b4436c8b431b31017e204829b000e088c3d787bf0ae60b1c7a986d9251a0fdc7a740078536294402f821f0f661dd40038409001a417c13c924b0de20fdc91f400788120a74006829b00be09e410f87af0aee1ecc3c481d701ea0c943ba814703a604e400341478aee09e4922917513b2283c36c87f31cda48ea07ad05720b60a745848ffa814704e4202405f8812017c14d8a5103ae0a7411187b30ed21e242b9801516da028c1fb8e1925b648f485f8e691d75028e82c902101463ff2045c58503a9017e14e840903e2075c14d823705d629440de826304461ecc3ba87ab250a1ebc2b983f701ea05847738007064a0194030805f027204b477c814701561f340454161801a05841d0847e81eb088c3d987690f12081c10d83bd027203d467f901884374154a7a9052840f4054246816083e3102414d81d707ee078411187ab0f6e08dc10381f12a1a41f4507907a83e307841038573059a395c11187af0f7e1ec43fa87ab250a)) (q (ReplayFast.packedGroup 6 0x2bc5b08685042902c602f95b1000e005403e810b00ea027412b841101560124112807126aa1ecc3b4801f1cca185c02b92cf112a0ff441e937f0da21cc49368a070147001c085822526aa1eac409919b23ae044c39c86d3016101d602f95b101460f1c02f95b1014601f413280ab000e0124085822500e24d543d5881300ea02ac00a84350876274415783e30f2a04ca03ad3550f5a1d443d987690aee001c81e9047256e1dc4a668627014a07ec03a40a380fa099402f80050156005400380490216089403893550f621fd43d987690f564a140af8813003e399402b87cd259e1dfc44a80a302221074a7f811301aa04ce90895032401035620e80ab0c2e0054a5a83e705e651ec195862d2a06460c06a9202822709e4a8191ce8223274413e40a3a07a411c95b80a503f202fa02fc015000e01f4024810b00e24d543d787bf0aee0ea473281a50146104412b83fd03da1b6402f8d31076a51ba051c007002a01f4085822504ca08fc05593550f661dd41d48e6500e201244a2807b04d61f34438848b0f5e1efc088807d04ca01c400a80070092042c00283a91cca06949aa87b10fea044c0c4808103da106c36c80a282270054003804902160ea473281a50156122c089827d083610dc288965f091d044e1fc89d107ce07b421b875a82231b4404d8657068617f40f995f3277e329a078c3d501b310d40ed40c78752001c00a823d1cca172203ec29f000901c6038804d000e003411e8225000a00a49aa87af0f7e15dc00a80ab053e05342c281cf081a0fdc21d843504ca08fcada82290f9a4b3c41a889500fa195c022870f072a072406392ab10be48ea063c61710da49b41218c5080fb02ac16586d10bfa4dfc088886d0ba6573a01cc03905b501c603893550f5a1d442bb807d01b20be203ec007001a02ac11e822500fa00140268071002a0a7c21a840d04ca08fc11487cb2b6a10ec1fb85850812073c31380c726fe1b44165868127524f2c20a858b0daa05fa063c6250c4e0d349aa87ab102615142e985d127961e5405795030d0648a203ecc85000901c61db8004809b55b4002c04d000a01f406380712b62003491340c7801a0812038c007002a087c3d9804d000a01c403e85a9040a15cc0ad8a390f5a1d443d887e5101e0a8418f8765024246cc0f586892c4e1624afe82dc80fb001c026800500e2005410f87b30f12003403e91990d36433203ec007009a0014038801502161f04006821f0f661da43c4840d081201f402c81cf0002414485b8df1246d01f653383bd232a0c1c77d40718552235a002c007021608e4003804d00e2044c10f87b3018e15dc407837300fa03c400240c7800e042c11c8007009a01c4089807d018e03c6006840d081203c410f87b3026600541e584cf232d04ce006815481e3005482b83cb203d01f62d4807d018e01c42d4807d043e1ecc4078765000901f6003804d00e2044c206807d01e1044e154813703fd03c610f87b30ed21e24076407d800e013400a810b077a0ed420483f7039e058a038c04d00fa01c40268007021608e48628e21215501c60038453043e1ecc3b4800d0b0a43144dd90b500e210240b0407d809a001c2d484530aee056c00a821f0f5a1d443d887e50f66203c3ba87ab02be0a8418f876500fa10948539085075628e41de85472c4e230c9e5804f05b6189c3128001000600bc2a282012722023413f811326fd01f60038015054209740998577000e0054085807d01e2114c10f87ad0ea21ecc3ba87ab250a0a8418f840907ee430c85d82a90d12589ca7f85d32a2235c4027822d26fd04ce2bb8007021601f407884eb141e0fdc0038453002a042c10f87b30ed242e44dd816e81e3001c229815b002a087c3d6875105420c7c7fb890f0d12589c4618a3901e2013a03ec3a9077a0ed4206840921623fdc8618e91141e42e2026c0070216087c3d9880f00fa01341b88049288e1d941d48f2911c224443f1896f2485013603e8007002a0124085821f0f661da402690ad244e46cc29582e32415013603e8007002a0124085821f0f661dd43b487ab25060894150831f081a013420483cd07ee050c0998193003e1a0432b93cb18d609542a285890b161cc43158895112e4b3c0c8889300ae091c213901b1af637c20a1d05f24961d8c91f413387ee10240038015081a01f4024810b076a073c2b9846f26da2b1c70c404d800e0054206807d0092122c085821f0f661dd43d590891ffa43342b98797276e10241fb800b219642fca888e1900ca062402681930d02195c9d48037216e10dc64d404d876a013485b836709b2430203ec07d06e2012410f87b3101e511c063c3a9000e00540858e6511f2050c092407d809201f40998169000b15dc00380150216087c3d687510f5e1efc3d887e505420c7c108825d04aa0cfc0558179026e532ca318001000a00b473480c70d02013c37692a70b4245a2063c1f5026e0d344bd823505460b5c2388e172bf2062c06387f882f302ac2bb8007002a042c10f87af0f7e1ecc3ba822505420c7c81291790862456403d8cef06064a9c18b8d0b282e4bf20b4c07d0266001c024845321561ce46c08015210a15dc003810b043e1ebc3df87b30eea0894150825d04aa02ac1cf8ff120fe0c0c03d92a71a16189c31284a0826701f4024813302d2050e34083a90aee) (q (ReplayFast.packedGroup 6 0x87c3d9880f000203dc12f82590c0e18341638063288e3ef47e2803527521a042524005800e08f40008015001600bc10f87ab0f664a1440780050752076c20e8429288e3f1c2258f4a800b002c0038005047900be003823d002a073c005c00b005e087c2e487b3101e511c01ac5c9000e000407b8fc11f7a176c7e2402f805e00a40058007047a089400080f7002a02ac1fb8409074632141be843b086a02b414f8265047e08a43e6877f24be00d4289806b128100d602292f301f2137c54494272c5100be003823d043e1ebc3df87b30eea002c0ad801505420894000833d067e095413180ab006a0fdc20483a3038e15dc0178039087610dc6358731009a01ec68586db0f9a030441a8067270a29e2026c007000203dc7aa85db1e9900e6000800707ee087c3d787bf002a0a8412a87b30eea10240e38577005e002c1d18035067a056c131833f0b0a0c7c07b803906fe047c042870f07ca19444ad84e113e224ec23a93af0bc61e8a01cc007043e1eac942801505420c7c0ad800101ee31ac21e842d0be61074487813b2a123d8201ac21f0f661dd4005800107ba10241fb83b1038e283c7b08cef1f0d002e01a8007047a002c10f87ad0ea21ecc3ba93d3044a000407b80ab069a00e4ad88fc71e963ef47e2807b2a021ce431286271a161f2c14f80af01460b1a01cc035001600541d48039086e0a7c08882648073002c4708945075200d410f87b10fea1eac9428001087a0bdc55e83f907d20fac0fb829f058e4f5c0cf86d9103900d600580390a66106c1eb84370876005400382a1063e08f411280ab0f2a00d400f8a790dda308201ac007015600541508331001600e429b8437047a14cc20d81770702026c01a804d0cb20ccc11883928073002c00a80070542087c3d687510f661dd43b493d3000203dc01c83a92b6205c47e38f4b1f7a5404313800700020cf412a80ab03e63e0c03d8b890db6030201cc00b087a00ac003821f0f661da400080f7015600e434083db034e241402695b102e24ea47de404d800e0054150831f0002051c07b4039800e02ac00a82a1067e0cc419e800b063e087c3d987690916000407b8271006a56c400f8c6b02e22f7c0db8f4b1eba185c0cb403591c2049447c400b806a10dc29b85390136001c11e85852a0e087c3d787bf0f621f943d987750f564a140af83cd276e002c00a82a107ee1024000833d066209540ba89472462071c34084a9096e03442bb802f04c6013415e80390b0e167c04993cb098e3d5469f8fd6809b02ac30b8577069a005400382a1063e08f400080f70b9e15640f385ff046a1cc415182d90dda0d6c1b687f91eca3e647ee80ef198500e60008007047a005415080ab063e03dc15e8231028d00d61e680ab087a001c11e85852a0e087c3d787bf0f661dd400a82a1063e0fdc204848b044a000419e825502ea07cc1ed8433013e07943238245038e15dc0178d0b0f9a21c43bf93bf01820eb2018c585098a2d0c25d8bc9023a0fba017d2a725563e1a000c001025e00041308007047a000400a81291cca0004017840b0b92007c1fd800704b208f4112803d002a097c1508031038202aa018c10102b900be003823d000200f404d858104b200bc1a980470b4a2f2412f8417073608d2017c001081600f410f87b30eea00bc21b803d000e007c29b823d044a097c0558947030a0702017c259128a2014207949b03da066c0cf88f9053e0692002c0151cc900060068001081a015c0028007047a4f4c92887b10fca00bc01882052b6204848d98391027e00e2018c007047a4f4c00a825d23b63bb412b8e65075256c40ef918d05ea09ea017c001081a4f4c92887ad0ea21ecc3b487ab1026020c02b800711c256c48d9922724164adc3b894cd2a064ea409e8615014e1a1a001c235012a0c62000c04d006a003402b8007002a4f4c10292512b6204843d587b30f5a46cc8c69049244e04fc461868902be1da43ba875100b60004001802f006216849e5804f0a8e02ec046827f0366162444f959e806b012401a804d00ae00140038015047a4f4c02385a524a21eac0af829f1dda476c02995b12366463490d827b0f4e0bd41e38a11054645ac0dd808480a70054003823d0752399201ac48b009a012402b800704224f4c47092512b621eac3d987ad23663b34824920b244e204c3b48751006a4adc0298770809b0014642829f009a003420b80ab047e0f041d48007047a087c3d687510f661dd43b487ab1026089402b853d067210ec21a8229259e2254058807b00e203542b980c702da168409f86172b3e013a063d4092be2031a06ad249137648e2063c5730d12353a038c007043e1eb43a887b30ed21eac4098057239a15cc03840b1a0be41643f7834f20a101c68e691bb069e07fa029d4cd2a064ea4a4580bb01721ce4098861500a6307202fc6530cb60cea02bc07100be0054003800d021603c402b407d8b4a01d63dc925a80af01c403e805f002a001c00680c72b6202ac1a6810b044a4d543d987690aee0014074801f1cca185c02b81dd0f9601d405180b1243e26ec90440b18c4e1ce405740a38ba21b549bf407584f24e8474e91ce80bf001c03e810b00ea095c208805f01560d34024822500e24d543d987692b6202c41fe83c7107a4dfc17c87310c2e015c96787cb112a49b405186d50db2) (ReplayFast.packedGroup 6 0x194414a829f0002001c26a80e5047a073c029c33900021a040339145228615bc02940678eb6113c1fb93e308aa4f92002c005053e001c11e8225063e0cf412e80ab079a019c031c263091610ec21a827100c5019e003823d044a04d413881f3091610d4031c0631cfe18743e692cf26121fe41ad8c3e80c70184ad48b6b191a32444208a82800b001c14a823d01e2095412e833d053e001c0ad82950b0a10ec0028085089e0fdc08f4005841a1d240ff844f000901866198a6f0dfe30d202fc08500b7000407b910310f2440202cc02900af10d406b4053867200047bc9143116644c2028c0011eb20ef4838404180023df48a383bd228100e600083b28067283404d82e8800f001c176803305d65284028403380020ea417680330312001c1e693d305260a7401c912d023241dc065934e80730b3400382ed05be0bac14e8293078e0f341d48041046e122c02884eb0a6612fc2318411000202ac07193d304ca08fc02b805900a63d147ff9009007211a42dd830528561bcc17d8c4e80b300047bd90d922664dcc2c987c480af000405580e31ee6434c89590ef20d6448480382130072032c0968469060a02e43ab862500c2052a028c2ed00660a7442c404185da0cf4019c00100be001c02b840d27a6014417582df046e0b342088293053a00cc79d83a70df601640e88001081a104412b80ab022e05f476783fd090a438c1dd84810db23de2019c40d27a6020c13180ab0092010401982788083095c041826303064cfc3668041126d00ce0008457058e43441b980331e36201c02d898c80bf097402bc05105d60b7c00382cd05260a6ca50808b0002015c02f405980020164895405f89160994055823f022210dc06240578df605441328437022101460008051081a4f4c14d83a900ae447c8968293053a104408c9077228a032c0ce934e80af000400383c700a210349e98083053610ec1d482eb04c608dc24582cd05260a7402b841100b2017c1648f591eda0cdc7bc405f800243541b9898d0e5209d440388090c4e204c3a8805b00be44c4878833720d9017ea81948b2982029ca1c877b152d016e00087b706c2078487690d1025a085c065950d038605940794059800241d413c90fb066e450a02bc001000e103414e82931ee644848358001081a43bc06590d3042644ac12b90e1097e118c1fe875700de448a028c00100a20a6c21d83a905d60b7c11b800709160b34149829d00ae451c8098f7d1be6436c89680eb22720bfc132405780020f1c9e983a904c6122c02c805b00be015c7a29009097e118cb1d948a80af098c9b980571015017e0008361058e0784876900521aa032c1b988071a2e014a02dc0011ee6434c8779121200e115c83590d50426032c1b1819904ca0004a178065086a2744891405980020ea46f590111ef641d4304912b032a0f848738065086a274489b4057864a014e055937304ea204430b86270eee01ec13787c90f9a4b3c43887f90a621c7448c874305a62f52028c3cd000d01360008279056a0de2003c29d000d00e605587430b6e0bf451c402f9b062a742d98aac802b28e4594942b15dd001e003802f013a000427680ab069a0bb411b82cd034251cc11f80150072435c89f8f77201a10241fc83df224e03ac89a403989d60bb41668dff1e1654f419c942b0c3210d41c18d871505005604d8014805f001c17682cd013a13b451c80ab067a0684a39823f09d6340c3a182b7088e0bf4575401584122f240da4007859a0bac131823705da0b7c0558039002a097412b802f000e0134027c001081a0ff420883df009d0136000825d000e02ac20683df00920144020c08318d60bbc1938a6d1796309408480bc805f000401790d722823ddc88c90e52b6e00cc02085d50da217fc4478769081a0f7c02c402f805e010404d8ef28083000404181ef0d9a24dc20683de805f00041d0802f21a1005601c82eb01560b7c1768237059a0a6c132823f002a01340208051813637fa026c001000e44fc7bb9071201a06640248051149e16cc5264049803e291c0c08b50808302a405540158002099411f80ab05be0bb41668a3900162854020801501361d0c7798335278e2baa020c00122320e84017403985d608dc14d803904ae10ec024800705da10ec04a844f075210341fe8411086a2034020804f009a262c31085ad00bd013e0009141227a449c36c8440809b0bb44bc817d07da26da024c2ed04c60b340558a39014a020c21a880d017e0e0c3bc877d105e1ffc38e847280730a6c17580ab05da0b3420b823f0876034a01ac37d07820d1c506402f8002115ca3082c6802b00041a68a3900162ab454e8609142e189c30b942b25d62bbc56187cb0daa1994057400b94722a8ca158aaa800f00040369118800b10d41be83c107ee283418883d107120384998838f090e0dbc45c4001800a0984000800b000e0ea4ad88fc70aee49443d787bf075256c4000800507fa10447df8fc3251a1b6422d40078016001c00a802f001a08f47328007000203dc9e985c924a256c43d68fc51f823ef43a882c4805f001c00a810b1cca002c02493d324a21ecc40787ab25060014000802f058e0ff412b801501ea00d4a238f930a460bd47c14035802a0aec402824b157900be12e800480171034002c00d000a04a4003823d002a399400380050816)))) (q (q (ReplayFast.packedGroup 6 0xfe00f8033184e1bfc5364035867e001c10586eb0ac225ec24e403383e6007c635803726ea4cbc3fd8c0f1126093a003ca510476001a002c0990a0a106a001c00d007e04a40028003006612b49f08035013a020413283cd040500d60948007000601b4019c03f0252001c11e80ab000a02d400180e5052e016407d8103013a562c13294b5047e00cc1ea85a51996094415e40338206001c14b86590876039411e8225000a195c3408009072a10d4a1a81db0452056419c87cd0a2620d40358067011e01f449d80352b6e01fc038805700c602b4019804300c2085c1b285d300ca13240b5861d02cd01f6167807d00e2015c0198043099205ca03ec9f106461242033c08d00ea15bc0334059807e04a40038297087608f405a8a2b041a016403e83d4807f04a40028007054208f4001803f00360274048404d809a020a048c03f0252000c003806d8966014e24580ab0cae0086036801f00421bfc549403f800604a400280070cb20a8411e803f00a60f541e480911bf5014e01f8129000e000c0028659054208f4029837f0121014e0948007047a00fc04e94731bf60ce200ac0e300ea005436b81cc807f02d409480070006001421d82a1047a083402983d5269a16946fd82bd057e0a1401f80b999fa26da029c129000e000c002843b014a03941508643047a195c05a800906be07646fd8052816b000c05a84b90252001c201810b1bf60a5c9a340b5800612e4094800702b502260dc820909060872001c1290005000600080888163000408a400980020022057c00107bd02b60008a008153000475040a780020e9a052c00109a9028e00086fa813f0004881409380024402046c0012219022e000910a810f00048014083800243fa03fc001227d01e6000910680eb00048874071800243da031c0012019015e00091348087000489e403580024502019c001227500b600091188033000488d400b8002115a001c007000a00b400580030032122c11e80ab079a0f1c0fe809d006a020492c8033045e34441048396806b122c15094730a66021c05089a48033006424580ab0876021c14b8d08803300d412b823d079a02ac1508063005608941ba805700860062031c25700560a84245823d0136196c04384bf083e094432540578916018c21d848e806b105c01a8375004a015a01ac417047a122c05582a1006a026c32d820d097e021c32582bf007e113c20f4035847a122c11280350155013616381e1026e013201ac08304c600cc0918413006a017638f82c6806710ec04340038016001c11e802d000a000c12b803300ba0f54042934d0b4a01c41f9807900fe496c20d812713c101c671783430542089c04882c10e921544abd80a10455017600082570686012c0048189047e08f411280ab078201c41178cb507e64f8402e807f087628348a09135227640342e9808d0eda0ce49428ee3227901c60618a3309a24bac39887cd1c3e21c436c935708760dea019c0070006002c0168005006601c4003823d07aa16949a6829700e901c611e8033010a095c150802b057e107c28f843b041900ce11e8033005201c404d820d00ad01c611e80330052021453b8585020a2f24146403380020024131823f044a02ac26a82a11472029413587cd10e21dfc05f804b0136083401982bf0a3e0dfc20f403384c6030c54f843f06f5000e0058007047a00b4002841700660f54042934d0b4a027400081230106001c11e82250156098c01a84d5004a0ff403784130cb6000a037c001058e04fc88c403584c628e405280bf0ef24b3c4518d0b0dfa1a345758add0642385a019c00500dd002e000802d0752001c07b910d221e002c1e6910126e60f1c4039103102610ec14c400b8002001c886910f0ade03dc11e80ab005a00141d481ff00e208fc12b9003001606240199101269a119c1f0845300ba0fca019c3c1000203dc0ff910d220610eca9e818f1e16118ca158304801700040038005005a01c412b9003047e07fc88690ff01ee02ac1d4800b006644042328e99285624d2019c02903fe0f0401a86d1055a00ca01ac001005207fc87f843b12f2265c12680348017000426a84530332002a038c417013a000488790dd0baa105c0ff90ff047a0ea403783d5220237ec09183770da210ec4bc406f881a105a016c00700e208f4002806f011605240a783cd005a10841f8822f010900b69e9814f029208f420c812b0752105c28f83f1005a08cc2d8822f013e028c329865b08564cb423e85e70125028e05584b5091652ac5e4848f086a251c189847d0169027e00082c7131a115a049c449055d022e055800700e2001420c84b5091601bc09583a9054212bc02680851a3a007c52486ff142501ee00081a308ae0b0c88f4071800e01c41ea815b000e08f414b80d880e31034003800502b610ec11e806f082e161420484352b6a0b2c170808480df00040038005083204ac1d4806f21fe4f4c03883c700b501c611e815b07aa4d346fd828128e209044e380cf086a4c8c1c3406f8002001c00290ff081a0004003910d0256400c00080f707820fdc2049103220a442c5908866800b0cfc0024067800203dc88681ff220611448834005800a019c259848b000e0c7c055806d804204e400f4067800a001c14a829f047a097412a806707aa00ac6fd85210bba0f0a033c43b067a) (ReplayFast.packedGroup 6 0x7c104808103fa02746d78d1100260b440e0841a801700440038001000a007414b823d0d02002404d80031456005c12b80dd004a161c18a80c9058e002c4408278802f005c0088001000a001c055801d047a089414793e10012007c0e080b6803b0a7c008c007001e1944085800d000a0a3c150845d0012026c001801104c2013400b8a0703fa022200bc5330009003e0028007001202ac12e800e802b020c04586d900e900460038005001202ac007c003013631ac00f853328e629ec611884116bd0026007800d000a026c0558001000e000c0088015002e053400480b1047a00b40238283022e027417340198136012a00bc003000e00440104015801a050401640118022003c0068007047a001404d800300ed0046007800d000e08f42068003081600440a68c850035004619e831f000a003c0038003051e14cc055800101be0044006823d270603f40154011801a08f414793830072026c1188a6b03ce00c2007c00f001a02ba007c007001e02a40398014801f0004001800f0982004408680848023000c0038001047a028c23b93b2801f00140038003051e003411e9383014500160068003000e000405580170022003c01d80050032095c779803d009d0066003823d044a000c00080ab002e0044007801f0c2e001401e8265047e09b43e688711de631cc07181ff0a622dc200bc0010006001c00880ab063e008c00780348023001400080070006004400b800d029a08f426280b1005a16949d98287083a003401e8003098a01040048ef300fe1034642965300a2018c08380568023001c001800d0022003e0008005001d005e00680030002001426280ae802b03dc04683bb012500160018007000202ac0028019003a00ec32b8c6b002e003475a8029004e029400a8d82802f00340018007000202ac0028019003a00ec00b809d0cae281a00bc03f000e08f411280050006007400f80190cae31ac39880ab0c2e0394000803d04ca08fc13687cd10e200cc00a82972b1652d4071803d0006106c275852f035900560c48019007a099411f8007047a08940028003000202ac00e803b003e195c07180a528e628dc57c801509d6005a019c01f0cae31ac39880e3006600dc297403f800e001411e8003000202ac00c801d0076195c01e867319a6076411880c9057a025c0d08e2f04a2274a01dc08300de008a00ec019000a003432b8001000e000c11e80b1014e007401689cb050a0a5c0ec9427014a02841af4019863e001400080ab000e000c00c8023006b0a7c05240198032001c002800d005b08f46fd80b08047007c51b86ed15c10066001800700020014010833d0cae0c7412d801880430034008c295003900160068003000e0004055848b007a195c008802d004208f46fd802301f6040c04e808104ca144c24d9685028a0014a3d4033863657540414023805a001c11e8dfb0006000401180112a1e12f401e86570542006c12b84db009a1134503402d8002000c00384bd254a0a5c00380010006008c00884bd254a543c669849303b200f432b848b0036025c06480328047003401e8007000608f400880231bf6028c206814d087a006c1ed80db0289008e00880a7000e08f401e8657091602ac0ec8231045e123c04b848904c90046003833d00a5003e00184c4800300340088001001e01140038003015e02cc05140198156001c001831f066200fa008c00d0006000432b8c6b003e003c07f812b000e02ac11e8011006e0a7c016848b09624f8400c80c92baa0bcc1078a47064e29b200cc037007e008c00c402d800603fc32b823d002200f417880c900f5004610584b7092a0e12000c00d0086003c080812b000e000c11e80010022053c016803d097600d401d92a503d2043a01dc03d047a37ec042808d00ea15bc02c805e806b010c00780010022000c01684bb007a122c05580ff0256001c01a8049283e00fa016c00f008600040088149029e001c11e81010256000c2559383005a51c4117845f08720fc2016c0070006021401a808d2c0a01542b8805e800308640004011800e08f402180ab001e040407c8003002200f401680490076046c11783f10cb60ebc128809519b1016632d964a807700f4979823d025637ec042808d00ea00ec2b7843d2cee016c6d68068809308f407f812b000600d412480c8805b09e4041802d0d1206fa01acc850069004607f809b073a0ee400885531089010e14f800e80630db400f86ed0ab900ae04680f7076a027a00ec23d1cca02c2008c20b02564bcc11e839d06b2350c01a400f800e00c4006800f003a0d542458657015634cc010400f801e001c01882a10c860034001815b047a122c07380110086196c25d8049050a08bc1cd802b012a02e2015c265005609441e74049847a000c6fd80a30362007a021c011000e00c4150864302b6039c2458d33001e0034055812b000600d4489848f014e00fa01ad3d3047a37ec051805e801f001c018858500120a84321800d0156000c0ad8d33047a003c24580e7081a089400f8265272a185c11f809b04da07cc63987cd10e200d404289130a62574201ac0ab000e000c229808703320122018c0ab000e0cf419f8035006100ce6358bdf00661474613403582b6122c25b802080630d542458035067e0cc419e831f0156001c001800d052a042c73280310146)) (q (ReplayFast.packedGroup 4 0xc642800e8003000c004800501360004003800b0026005c00e801503fe007c1048acd052e25ec952810b06b2055c0bd947a803f020c0018a06803b005c0058005000e1d1c0a0842f003a517410481a906b2042a00ec01700160014003800d02160ee44b1401780160024003800d002a024c0ff8453011a13d4408878b0ed6029407680f6802b001c0058009000a0004001801d0282054a009c29f04be002c00480070026024c229807526e615d4408878b014a03dc49c898c8027008418f800b00060014004852501560004003868102820d4404981ff0af6129a005c0030012001404d8c6b0002001c00580130022008c041801f0982134c0858017010202746fd801524b21604184401f81d2122c00f8c6b0e62098c3628d83002e307c4c94023801600860048001003b000c5b34017852e20fa009c00b09160024002800700220a8400682730026024c046808308a615c400b81892ce619349a88078802f001c2298003000a026c0048c6b0156000413180c90d8a00bc4898017064e063453681ab1795005e5a885631671004e003800b00060044006823d054209cc0048005013600040428913002608240fe8733083d004e064805d01990046003800900060c7c272400b801a00740028011000e02ac0048001047a1a6400582250e8e) (q (ReplayFast.packedGroup 1 0x1c0008009001600446428018801700343a3814101ca071475a40098002000c6428001000e0024001814d081a001404d804b0216102c00d40098002) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35178 : (runProg 6 (evenMask 217) (s35178,get4 s35178 0) p35178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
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
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h2 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35178 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R Z6904 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4664 u42 42) u106 106) u120 120),Z7733,(R u15 Z766 15)⟩,⟨(R u102 Z1957 102),Z5652,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6246,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3795,Z7074,Z244⟩,⟨Z1261,(R Z4867 u72 72),Z1261,Z1261⟩,⟨Z2236,(R (R Z5822 u42 42) u106 106),Z2236,Z2236⟩,⟨Z3071,Z6478,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z499 90),(R Z4036 u72 72),(R Z7228 u82 82),(R u90 Z499 90)⟩,⟨Z1464,Z5030,Z1464,Z1464⟩,⟨Z2378,(R Z5995 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3237 63),Z6614,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4446,Z7585,(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),Z5189,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6129,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3399,(R Z6782 u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,Z6969,(R u65 Z32 65)⟩,⟨(R (R (R Z887 u2 2) u20 20) u22 22),Z4718,Z7761,(R (R (R Z887 u2 2) u20 20) u22 22)⟩,⟨Z1990,(R Z5709 u96 96),Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6282,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3832,Z7128,(R u15 Z302 15)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4909,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2264 u42 42),(R (R Z5845 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u122 Z3111 122),Z6520,(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4096 u42 42) u106 106),(R Z7248 u82 82),(R u79 Z551 79)⟩,⟨Z1503,Z5050,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6023 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6674,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,Z4498,Z7637,Z692⟩,⟨Z1813,(R (R Z5460 u87 87) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2634 113),Z6156,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R Z6819 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,Z6995,(R u65 Z127 65)⟩,⟨Z1037,(R Z4755 u72 72),Z7833,Z1037⟩,⟨Z2095,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z2095,Z2095⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6338,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3881,Z7161,(R (R Z378 u24 24) u40 40)⟩,⟨Z1382,Z4979,Z1382,Z1382⟩,⟨(R Z2292 u106 106),(R Z5872 u120 120),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3153 127),Z6554,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,(R Z4146 u96 96),(R Z7285 u82 82),Z586⟩,⟨(R u90 Z1545 90),Z5125,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2511 49),Z6063,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),Z6704,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4548 u96 96),Z7665,(R u15 Z728 15)⟩,⟨(R u104 Z1845 104),(R Z5587 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2682 84),(R Z6190 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3521,(R Z6843 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3746,(R Z7037 u82 82),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4836 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2135,(R (R Z5768 u42 42) u106 106),Z2135,Z2135⟩,⟨(R u63 Z3019 63),Z6438,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3978 u72 72),(R Z7192 u82 82),(R u65 Z447 65)⟩,⟨(R u90 Z1423 90),(R Z5002 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2342,(R (R Z5962 u68 68) u82 82),Z2342,Z2342⟩,⟨(R Z3202 u58 58),Z6584,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z618,(R (R Z4327 u87 87) u96 96),Z7444,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5152,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z6090,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,(R Z6740 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),(R Z4638 u120 120),Z7700,(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),Z5616,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2732 113),(R Z6215 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3581,(R Z6875 u68 68),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3633,(R Z6908 u82 82),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z788 79),Z4674,Z7738,(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5659 u96 96),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2796 102),Z6254,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z269 u2 2) u38 38),Z3810,Z7105,(R (R Z269 u2 2) u38 38)⟩,⟨(R u90 Z1267 90),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2241,Z5828,Z2241,Z2241⟩,⟨Z3091,Z6484,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z518 15),(R Z4046 u72 72),(R Z7233 u82 82),(R u15 Z518 15)⟩,⟨Z1473,Z5034,Z1473,Z1473⟩,⟨(R u102 Z2388 102),(R Z6000 u68 68),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3242 63),Z6619,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,Z4456,Z7593,Z671⟩,⟨Z1783,(R (R Z5432 u87 87) u96 96),Z1783,Z1783⟩,⟨(R u49 Z2595 49),Z6134,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z6788 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,Z6977,(R u65 Z70 65)⟩,⟨Z935,(R Z4726 u120 120),Z7771,Z935⟩,⟨(R u104 Z2004 104),(R (R Z5714 u96 96) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6288,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3861,Z7133,(R u15 Z314 15)⟩,⟨Z1345,Z4917,Z1345,Z1345⟩,⟨Z2274,(R (R Z5849 u42 42) u106 106),Z2274,Z2274⟩,⟨Z3117,Z6527,Z3117,Z3117⟩⟩,⟨⟨Z562,Z4106,(R Z7253 u82 82),Z562⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5055 u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2475 u40 40),Z6032,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3261 127),Z6680,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,Z4506,Z7641,Z704⟩,⟨Z1818,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1818,Z1818⟩,⟨Z2647,Z6162,Z2647,Z2647⟩,⟨Z3467,(R Z6825 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3722,Z6999,(R Z139 u68 68)⟩,⟨(R Z1046 u22 22),(R (R (R Z4761 u42 42) u72 72) u106 106),Z7846,(R Z1046 u22 22)⟩,⟨(R Z2104 u42 42),(R (R Z5740 u96 96) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),Z6410,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,Z7167,(R u1 Z411 1)⟩,⟨Z1392,(R (R Z4984 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2300,Z5915,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z6559,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z595,Z4158,Z7332,Z595⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5131 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6068,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6720 u68 68),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z734 15),Z4568,Z7680,(R u15 Z734 15)⟩,⟨(R u104 Z1850 104),Z5597,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u84 Z2689 84),(R Z6195 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3539,(R Z6848 u68 68),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3758,(R Z7042 u82 82),(R u1 Z207 1)⟩,⟨Z1142,(R Z4847 u72 72),Z1142,Z1142⟩,⟨Z2193,(R (R Z5772 u42 42) u106 106),Z2193,Z2193⟩,⟨(R u63 Z3031 63),Z6444,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,(R Z4002 u72 72),(R Z7200 u82 82),Z459⟩,⟨Z1430,(R Z5008 u96 96),Z1430,Z1430⟩,⟨Z2347,(R Z5967 u68 68),Z2347,Z2347⟩,⟨(R u122 Z3210 122),Z6590,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4344 u42 42) u87 87) u106 106),Z7450,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5165 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6095,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z6746 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4649 u42 42) u106 106),Z7707,(R u79 Z753 79)⟩,⟨(R u102 Z1900 102),Z5630,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2743 113),(R Z6220 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R Z6881 u68 68),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z6914 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4686,Z7745,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5671,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2806,Z6262,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),Z3817,Z7114,(R u86 Z281 86)⟩,⟨(R u90 Z1317 90),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2249,Z5834,Z2249,Z2249⟩,⟨(R Z3095 u58 58),Z6494,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z529 15),Z4070,(R Z7238 u82 82),(R u15 Z529 15)⟩,⟨Z1492,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1492,Z1492⟩,⟨(R Z2397 u106 106),(R Z6012 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),Z6624,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z680,Z4464,Z7602,Z680⟩,⟨Z1789,(R Z5437 u87 87),Z1789,Z1789⟩,⟨(R u49 Z2609 49),Z6139,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,(R Z6807 u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3683,Z6982,(R u1 Z90 1)⟩,⟨(R u84 Z952 84),(R (R Z4736 u72 72) u87 87),Z7788,(R u84 Z952 84)⟩,⟨(R u104 Z2010 104),(R Z5727 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2912,Z6311,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z3866,Z7140,(R u15 Z320 15)⟩,⟨Z1355,(R Z4953 u87 87),Z1355,Z1355⟩,⟨Z2278,Z5853,Z2278,Z2278⟩,⟨(R u63 Z3127 63),Z6538,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z573,Z4114,(R Z7261 u82 82),Z573⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2479 u40 40),Z6038,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),Z6690,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,(R (R (R Z4526 u42 42) u96 96) u106 106),Z7649,Z715⟩,⟨Z1826,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1826,Z1826⟩,⟨Z2659,(R Z6172 u82 82),Z2659,Z2659⟩,⟨Z3493,(R Z6830 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3729,Z7007,Z159⟩,⟨(R u86 Z1059 86),(R Z4767 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2109,(R Z5749 u96 96),Z2109,Z2109⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6415,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3931 u96 96),(R Z7177 u82 82),(R u1 Z423 1)⟩,⟨Z1401,Z4989,Z1401,Z1401⟩,⟨Z2304,Z5935,Z2304,Z2304⟩,⟨Z3177,Z6563,Z3177,Z3177⟩⟩,⟨⟨Z607,Z4166,Z7349,Z607⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5138 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6078,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z6726 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R Z4578 u120 120),Z7689,(R u15 Z741 15)⟩,⟨Z1858,(R Z5602 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2705 49),(R Z6200 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3553,(R Z6854 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3762,(R Z7048 u82 82),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2204,Z5779,Z2204,Z2204⟩,⟨(R u127 Z3050 127),Z6456,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R Z4012 u72 72),(R Z7218 u82 82),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,⟨(R u84 Z1440 84),Z5013,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2358,(R Z5983 u68 68),Z2358,Z2358⟩,⟨(R u122 Z3220 122),Z6595,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4364 u87 87),Z7466,(R u15 Z634 15)⟩,⟨Z1712,(R (R Z5173 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6106,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R (R Z6753 u68 68) u82 82),Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z4654 u42 42) u106 106),Z7719,Z758⟩,⟨(R u102 Z1907 102),(R (R Z5636 u42 42) u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2753,(R Z6224 u82 82),Z2753,Z2753⟩,⟨Z3596,Z6891,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,Z6928,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4710 u120 120),Z7756,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1969 102),(R (R Z5692 u42 42) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2820 63),Z6274,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3828,Z7120,(R u102 Z291 102)⟩,⟨(R u90 Z1326 90),(R Z4900 u72 72),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2259,(R (R Z5841 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u122 Z3100 122),Z6502,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4080 u96 96),(R Z7243 u82 82),(R u79 Z543 79)⟩,⟨Z1496,(R Z5044 u120 120),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6018 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z6663,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4476,Z7630,Z688⟩,⟨Z1800,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2623 113),Z6150,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,(R Z6814 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,Z6989,(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4744 u42 42) u72 72) u106 106),Z7794,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2061 104),(R Z5731 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2930 49),Z6319,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z354,Z3875,Z7147,Z354⟩,⟨Z1363,(R Z4960 u87 87),Z1363,Z1363⟩,⟨Z2288,(R Z5863 u120 120),Z2288,Z2288⟩,⟨(R u63 Z3139 63),Z6547,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z580,(R Z4132 u87 87),(R Z7270 u82 82),Z580⟩,⟨(R u86 Z1535 86),Z5117,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u104 Z2498 104),Z6054,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3270 63),Z6695,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,(R Z4534 u96 96),Z7657,Z720⟩,⟨Z1833,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1833,Z1833⟩,⟨(R Z2671 u20 20),(R Z6184 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3500,(R Z6836 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z3735,Z7029,(R (R Z165 u2 2) u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2130 u106 106),(R (R Z5761 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6430,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3963 u120 120),(R Z7185 u82 82),(R u65 Z437 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4995 u42 42) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2327,(R Z5956 u68 68),Z2327,Z2327⟩,⟨Z3197,Z6572,Z3197,Z3197⟩⟩,⟨⟨Z614,Z4184,Z7424,Z614⟩,⟨Z1629,(R (R Z5145 u96 96) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z6084,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R (R Z6731 u68 68) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4624 u42 42) u106 106),Z7694,(R u79 Z745 79)⟩,⟨Z1885,(R Z5607 u96 96),Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6210 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,(R Z6861 u68 68),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3773,Z7058,(R u65 Z232 65)⟩,⟨(R Z1256 u26 26),(R Z4860 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2223,(R (R Z5818 u42 42) u106 106),Z2223,Z2223⟩,⟨(R u127 Z3061 127),Z6473,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4026 u72 72),(R Z7223 u82 82),(R u90 Z488 90)⟩,⟨Z1454,Z5017,Z1454,Z1454⟩,⟨(R Z2372 u38 38),(R Z5990 u68 68),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3232 63),Z6609,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4428 u96 96),Z7568,(R u79 Z647 79)⟩,⟨(R (R Z1736 u2 2) u42 42),(R (R Z5177 u42 42) u106 106),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨(R u49 Z2551 49),Z6123,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R (R Z6760 u68 68) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4660 u42 42) u106 106),Z7725,(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5647 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2775 u22 22),(R Z6228 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3614,Z6897,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z6905 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R (R Z4668 u42 42) u106 106),Z7735,(R u15 Z767 15)⟩,⟨(R u102 Z1958 102),(R Z5653 u96 96),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2787 102),Z6248,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z247,Z3799,Z7078,Z247⟩,⟨(R u90 Z1262 90),(R Z4879 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2237,Z5823,Z2237,Z2237⟩,⟨Z3079,Z6480,Z3079,Z3079⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4038 u72 72) u120 120),(R Z7229 u82 82),(R u90 Z502 90)⟩,⟨Z1465,Z5031,Z1465,Z1465⟩,⟨(R u102 Z2382 102),(R Z5996 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),Z6615,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4448,Z7588,(R u79 Z659 79)⟩,⟨Z1765,(R Z5190 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z6130,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R Z6783 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z6971,(R u65 Z34 65)⟩,⟨(R (R (R Z888 u2 2) u20 20) u26 26),Z4720,Z7763,(R (R (R Z888 u2 2) u20 20) u26 26)⟩,⟨(R Z1999 u40 40),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6283,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,Z7129,(R u15 Z305 15)⟩,⟨Z1341,(R Z4910 u96 96),Z1341,Z1341⟩,⟨(R Z2265 u42 42),(R (R Z5846 u42 42) u106 106),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u122 Z3112 122),Z6522,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4098,(R Z7249 u82 82),(R u79 Z555 79)⟩,⟨Z1504,(R Z5051 u120 120),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6024 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z6675,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z4500,Z7638,Z694⟩,⟨Z1814,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1814,Z1814⟩,⟨(R u113 Z2635 113),Z6158,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z6820 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,Z6996,(R u65 Z128 65)⟩,⟨Z1038,(R Z4756 u72 72),Z7840,Z1038⟩,⟨Z2096,(R (R (R Z5736 u42 42) u96 96) u106 106),Z2096,Z2096⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6340,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3882,Z7163,(R (R Z379 u24 24) u40 40)⟩,⟨Z1388,(R Z4980 u96 96),Z1388,Z1388⟩,⟨Z2293,Z5882,Z2293,Z2293⟩,⟨(R u127 Z3154 127),Z6555,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z587,Z4149,(R Z7287 u82 82),Z587⟩,⟨(R u86 Z1546 86),(R Z5127 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2512 49),Z6064,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3291 127),(R Z6713 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4550 u96 96),Z7676,(R u15 Z730 15)⟩,⟨Z1846,(R (R Z5591 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u84 Z2683 84),(R Z6191 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3524,(R Z6844 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3747,(R Z7038 u82 82),(R u1 Z200 1)⟩,⟨(R u86 Z1122 86),(R (R Z4838 u72 72) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2189,(R (R Z5769 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6439,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3992 u72 72) u87 87),(R Z7194 u82 82),(R u65 Z449 65)⟩,⟨(R u90 Z1424 90),(R Z5004 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2343,(R (R Z5963 u68 68) u82 82),Z2343,Z2343⟩,⟨(R Z3203 u58 58),Z6586,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4332 u87 87),Z7445,(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5153,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6091,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,(R Z6743 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),(R Z4640 u120 120),Z7701,(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R (R Z5625 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6216 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3582,(R Z6876 u68 68),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z6911 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),Z4676,Z7739,(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5660 u96 96) u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u86 Z2797 86),Z6255,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),Z3811,Z7107,(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨(R u90 Z1268 90),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2242,(R Z5829 u120 120),Z2242,Z2242⟩,⟨(R Z3092 u58 58),Z6486,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4048 u72 72),(R Z7234 u82 82),(R u15 Z519 15)⟩,⟨Z1479,(R (R Z5036 u42 42) u106 106),Z1479,Z1479⟩,⟨(R u102 Z2389 102),(R Z6006 u68 68),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3244 63),Z6620,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z676,(R Z4458 u120 120),Z7594,Z676⟩,⟨Z1786,(R Z5433 u87 87),Z1786,Z1786⟩,⟨(R u49 Z2596 49),Z6135,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R Z6789 u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3668,Z6978,(R (R Z87 u68 68) u82 82)⟩,⟨(R Z940 u20 20),Z4730,Z7774,(R Z940 u20 20)⟩,⟨(R u104 Z2006 104),(R Z5715 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6298,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3862,Z7134,(R u15 Z315 15)⟩,⟨Z1349,(R Z4918 u120 120),Z1349,Z1349⟩,⟨Z2275,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2275,Z2275⟩,⟨Z3122,Z6534,Z3122,Z3122⟩⟩,⟨⟨Z565,Z4108,(R Z7254 u82 82),Z565⟩,⟨(R (R Z1522 u22 22) u26 26),Z5056,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2476 u40 40),(R Z6034 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3263 127),Z6682,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,Z4510,Z7643,Z708⟩,⟨Z1820,(R Z5469 u87 87),Z1820,Z1820⟩,⟨Z2652,Z6163,Z2652,Z2652⟩,⟨Z3488,(R Z6826 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z146,Z3724,Z7004,Z146⟩,⟨(R Z1048 u22 22),(R Z4764 u72 72),Z7849,(R Z1048 u22 22)⟩,⟨(R Z2105 u42 42),(R Z5743 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2956 113),Z6411,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,Z7168,(R u1 Z414 1)⟩,⟨Z1393,Z4985,Z1393,Z1393⟩,⟨Z2301,Z5918,Z2301,Z2301⟩,⟨(R u127 Z3165 127),Z6560,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z601,(R (R Z4161 u42 42) u106 106),Z7333,Z601⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5134,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2521 49),Z6070,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3317,(R Z6721 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),Z4572,Z7682,(R u15 Z735 15)⟩,⟨Z1852,(R Z5598 u96 96),Z1852,Z1852⟩,⟨(R u84 Z2693 84),(R Z6196 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3540,(R Z6851 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3759,(R Z7043 u82 82),(R u1 Z211 1)⟩,⟨(R Z1150 u24 24),(R Z4848 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2197,(R (R Z5773 u42 42) u106 106),Z2197,Z2197⟩,⟨(R u63 Z3036 63),Z6451,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z460,(R Z4004 u72 72),(R Z7215 u82 82),Z460⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5009 u96 96) u120 120),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2348,(R Z5968 u68 68),Z2348,Z2348⟩,⟨(R u122 Z3214 122),Z6591,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4348 u87 87),Z7451,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6102 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R (R Z6748 u68 68) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4651 u42 42) u106 106),Z7708,(R u79 Z754 79)⟩,⟨(R u102 Z1901 102),(R (R Z5633 u42 42) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),(R Z6221 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R Z6884 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z6915 u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4690,Z7746,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5686,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2811 63),Z6263,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3823,Z7115,(R u102 Z282 102)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2250,(R (R Z5838 u42 42) u106 106),Z2250,Z2250⟩,⟨Z3096,Z6495,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z530 15),Z4072,(R Z7239 u82 82),(R u15 Z530 15)⟩,⟨Z1493,(R (R Z5040 u42 42) u106 106),Z1493,Z1493⟩,⟨Z2401,(R Z6014 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3250 127),Z6654,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z681,Z4466,Z7623,Z681⟩,⟨Z1791,(R (R Z5440 u87 87) u120 120),Z1791,Z1791⟩,⟨(R u49 Z2610 49),Z6140,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,(R Z6808 u68 68),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,Z6983,(R u1 Z91 1)⟩,⟨(R u84 Z953 84),(R Z4738 u72 72),Z7789,(R u84 Z953 84)⟩,⟨Z2029,(R Z5728 u96 96),Z2029,Z2029⟩,⟨(R u49 Z2926 49),Z6312,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,Z7141,(R u79 Z341 79)⟩,⟨Z1356,(R (R Z4955 u87 87) u96 96),Z1356,Z1356⟩,⟨Z2285,(R Z5857 u120 120),Z2285,Z2285⟩,⟨(R u63 Z3128 63),Z6539,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z574,Z4116,(R Z7262 u82 82),Z574⟩,⟨(R u90 Z1532 90),(R Z5100 u87 87),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u104 Z2491 104),Z6040,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3267 63),Z6691,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z716,(R (R (R Z4527 u42 42) u96 96) u106 106),Z7650,Z716⟩,⟨Z1827,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1827,Z1827⟩,⟨Z2664,(R Z6174 u82 82),Z2664,Z2664⟩,⟨Z3495,(R Z6831 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z3730,Z7011,(R (R Z162 u2 2) u20 20)⟩,⟨(R Z1075 u87 87),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2121,(R (R Z5750 u96 96) u120 120),Z2121,Z2121⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6416,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u1 Z424 1),Z3943,(R Z7178 u82 82),(R u1 Z424 1)⟩,⟨Z1404,Z4990,Z1404,Z1404⟩,⟨Z2313,Z5942,Z2313,Z2313⟩,⟨Z3185,Z6564,Z3185,Z3185⟩⟩,⟨⟨Z610,Z4174,Z7357,Z610⟩,⟨Z1619,(R Z5140 u96 96),Z1619,Z1619⟩,⟨(R u113 Z2527 113),Z6080,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R Z6727 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),(R Z4580 u120 120),Z7691,(R u79 Z742 79)⟩,⟨(R u104 Z1861 104),(R Z5603 u96 96),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2706 49),(R Z6202 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,(R Z6858 u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3763,(R Z7049 u82 82),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z4855 u72 72) u96 96),Z1235,Z1235⟩,⟨Z2212,Z5784,Z2212,Z2212⟩,⟨(R u127 Z3051 127),Z6460,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),(R Z4018 u72 72),(R Z7219 u82 82),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,⟨Z1447,(R (R Z5014 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2364,(R Z5984 u68 68),Z2364,Z2364⟩,⟨(R u122 Z3221 122),Z6596,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z643,Z4422,Z7479,Z643⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5174 u42 42) u106 106),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2545 49),Z6107,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3376,(R (R Z6754 u68 68) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4656 u42 42) u106 106),Z7721,(R u15 Z759 15)⟩,⟨Z1911,(R (R Z5637 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2755,(R Z6225 u82 82),Z2755,Z2755⟩,⟨Z3601,Z6892,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,Z6944,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4712 u120 120),Z7757,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1975 102),Z5704,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2821 63),Z6276,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3829,Z7123,(R u102 (R u86 Z292 86) 102)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z4902 u72 72) u120 120),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2260,(R (R Z5842 u42 42) u106 106),Z2260,Z2260⟩,⟨Z3105,Z6503,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z544 79),Z4084,(R Z7244 u82 82),(R u79 Z544 79)⟩,⟨Z1497,Z5045,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6019 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z6664,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z4482,Z7633,Z689⟩,⟨Z1808,(R (R Z5454 u87 87) u96 96),Z1808,Z1808⟩,⟨(R u113 Z2624 113),Z6151,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R Z6815 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,Z6990,(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4746 u72 72),Z7809,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u49 Z2932 49),Z6330,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z364,Z3878,Z7148,Z364⟩,⟨Z1364,(R Z4962 u87 87),Z1364,Z1364⟩,⟨(R Z2289 u106 106),Z5864,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3140 63),Z6548,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z581,Z4138,(R Z7278 u82 82),Z581⟩,⟨Z1536,(R (R Z5120 u42 42) u106 106),Z1536,Z1536⟩,⟨Z2503,Z6056,Z2503,Z2503⟩,⟨(R u63 Z3271 63),Z6696,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z721,(R Z4538 u96 96),Z7658,Z721⟩,⟨Z1834,(R Z5495 u87 87),Z1834,Z1834⟩,⟨(R Z2672 u20 20),(R Z6186 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3505,(R Z6837 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u20 20),Z3739,Z7031,(R (R Z167 u2 2) u20 20)⟩,⟨(R u86 Z1110 86),(R Z4832 u72 72),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2131 u106 106),Z5762,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6432,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z3971,(R Z7186 u82 82),(R u65 Z440 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z4997,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2328,(R Z5958 u68 68),Z2328,Z2328⟩,⟨(R Z3199 u58 58),Z6579,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z615 u68 68),Z4186,Z7429,(R Z615 u68 68)⟩,⟨(R Z1630 u24 24),(R Z5146 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),Z6086,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z6737 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),Z4628,Z7695,(R u79 Z746 79)⟩,⟨Z1886,(R (R Z5610 u42 42) u106 106),Z1886,Z1886⟩,⟨Z2724,(R Z6211 u82 82),Z2724,Z2724⟩,⟨Z3575,(R Z6869 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3774,Z7060,(R u65 Z237 65)⟩,⟨(R Z1257 u26 26),(R (R (R Z4861 u42 42) u72 72) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2224,(R (R Z5819 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z6474,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4028 u72 72),(R Z7224 u82 82),(R u90 Z491 90)⟩,⟨Z1455,Z5019,Z1455,Z1455⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5991 u68 68),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),Z6610,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4432,Z7569,(R u79 Z648 79)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u42 42),(R Z5184 u120 120),(R (R (R Z1737 u2 2) u38 38) u42 42),(R (R (R Z1737 u2 2) u38 38) u42 42)⟩,⟨(R u113 Z2568 113),Z6124,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3394,(R (R Z6761 u68 68) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4661 u42 42) u106 106) u120 120),Z7727,(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5648,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6234,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3615,Z6898,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R Z6906 u82 82),(R u1 Z11 1)⟩,⟨(R u15 Z768 15),(R (R Z4670 u42 42) u106 106),Z7736,(R u15 Z768 15)⟩,⟨(R u102 Z1959 102),(R Z5655 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u86 Z2788 86),Z6250,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z249,Z3800,Z7097,Z249⟩,⟨(R u90 Z1264 90),(R (R Z4880 u72 72) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2238,Z5824,Z2238,Z2238⟩,⟨Z3080,Z6482,Z3080,Z3080⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4040 u72 72) u120 120),(R Z7230 u82 82),(R Z507 u106 106)⟩,⟨Z1470,Z5032,Z1470,Z1470⟩,⟨(R u102 Z2383 102),(R Z5998 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),Z6616,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4452,Z7591,(R u79 Z660 79)⟩,⟨Z1770,(R Z5191 u120 120),Z1770,Z1770⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6131,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3413,(R Z6784 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,Z6972,(R u65 Z66 65)⟩,⟨Z917,(R Z4722 u120 120),Z7764,Z917⟩,⟨(R Z2001 u40 40),(R Z5712 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,Z6284,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z3858,Z7131,(R u15 Z308 15)⟩,⟨Z1343,Z4911,Z1343,Z1343⟩,⟨Z2267,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2267,Z2267⟩,⟨(R u122 Z3113 122),Z6524,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4100,(R Z7251 u82 82),(R u79 Z556 79)⟩,⟨Z1510,Z5052,Z1510,Z1510⟩,⟨Z2454,Z6030,Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z6676,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R Z4502 u120 120),Z7639,Z695⟩,⟨Z1815,(R (R Z5462 u87 87) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2636 113),Z6159,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z6821 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z6997,(R u65 Z129 65)⟩,⟨(R Z1044 u22 22),(R (R Z4757 u72 72) u96 96),Z7843,(R Z1044 u22 22)⟩,⟨Z2099,(R (R (R Z5737 u42 42) u96 96) u106 106),Z2099,Z2099⟩,⟨(R u113 Z2952 113),Z6403,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z3883,Z7164,Z406⟩,⟨Z1389,Z4981,Z1389,Z1389⟩,⟨(R Z2294 u106 106),Z5891,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 Z3162 127),Z6556,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z588,Z4150,(R Z7288 u82 82),Z588⟩,⟨Z1553,Z5128,Z1553,Z1553⟩,⟨(R u49 Z2514 49),Z6066,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4562 u42 42) u106 106),Z7678,(R u15 Z731 15)⟩,⟨Z1847,Z5592,Z1847,Z1847⟩,⟨Z2687,(R Z6192 u82 82),Z2687,Z2687⟩,⟨Z3536,(R Z6845 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3749,(R Z7040 u82 82),(R u1 Z201 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4839 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2191,(R (R Z5770 u42 42) u106 106),Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6440,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3998 u72 72),(R Z7197 u82 82),(R u65 Z450 65)⟩,⟨(R u84 Z1428 84),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2344,(R (R Z5964 u68 68) u82 82),Z2344,Z2344⟩,⟨(R u122 Z3208 122),Z6587,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4340 u87 87),Z7448,(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5155,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6092,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3353,(R Z6744 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),Z4644,Z7702,(R u79 Z751 79)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R Z6218 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,(R Z6878 u68 68),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z6912 u82 82),(R u65 Z20 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z4678,Z7743,(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5661 u96 96),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6256,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),Z3813,Z7108,(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1280,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1280,Z1280⟩,⟨Z2247,(R Z5832 u120 120),Z2247,Z2247⟩,⟨(R Z3093 u58 58),Z6488,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z524 15),Z4052,(R Z7235 u82 82),(R u15 Z524 15)⟩,⟨Z1490,(R (R Z5037 u42 42) u106 106),Z1490,Z1490⟩,⟨Z2390,(R Z6008 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z6622,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z677,(R Z4460 u120 120),Z7595,Z677⟩,⟨Z1787,(R Z5435 u87 87),Z1787,Z1787⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z6790 u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3670,Z6979,Z88⟩,⟨(R Z941 u20 20),Z4732,Z7782,(R Z941 u20 20)⟩,⟨(R u104 Z2007 104),(R Z5716 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6306,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3863,Z7135,(R u15 Z317 15)⟩,⟨Z1350,Z4919,Z1350,Z1350⟩,⟨Z2276,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2276,Z2276⟩,⟨Z3124,Z6535,Z3124,Z3124⟩⟩,⟨⟨Z567,(R Z4110 u120 120),(R Z7255 u82 82),Z567⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5089 u87 87),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2477,(R Z6035 u82 82),Z2477,Z2477⟩,⟨Z3264,Z6683,Z3264,Z3264⟩⟩,⟨⟨Z710,(R Z4522 u96 96),Z7647,Z710⟩,⟨Z1821,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1821,Z1821⟩,⟨Z2653,Z6164,Z2653,Z2653⟩,⟨Z3489,(R Z6827 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z148,Z3725,Z7005,Z148⟩,⟨(R u86 Z1057 86),(R (R Z4765 u72 72) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2107 u42 42),(R (R Z5747 u96 96) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2958 113),Z6412,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3894 u72 72),Z7170,(R u1 Z415 1)⟩,⟨Z1394,Z4987,Z1394,Z1394⟩,⟨Z2302,Z5922,Z2302,Z2302⟩,⟨(R u127 Z3166 127),Z6561,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z603,(R (R Z4162 u42 42) u106 106),Z7338,Z603⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5135 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6071,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z6722 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z737 15),Z4574,Z7685,(R u15 Z737 15)⟩,⟨(R u104 Z1855 104),(R Z5600 u96 96),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2694 u120 120),(R Z6198 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3542,(R Z6852 u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3760,(R Z7044 u82 82),(R u1 Z212 1)⟩,⟨(R Z1151 u24 24),(R (R Z4849 u72 72) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2198,Z5775,Z2198,Z2198⟩,⟨(R u63 Z3037 63),Z6454,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z480 u2 2) u26 26),(R (R Z4006 u72 72) u96 96),(R Z7216 u82 82),(R (R Z480 u2 2) u26 26)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5010 u96 96),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2351,(R Z5970 u68 68),Z2351,Z2351⟩,⟨(R u122 Z3215 122),Z6592,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4352 u87 87),Z7458,(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5171,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z6103 u82 82),Z2541,Z2541⟩,⟨Z3372,(R (R Z6751 u68 68) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4652 u42 42) u106 106),Z7709,(R u79 Z755 79)⟩,⟨(R u102 Z1905 102),(R (R Z5634 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),(R Z6222 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3594,Z6889,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z6921,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4696,Z7754,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1967 102),(R (R Z5689 u42 42) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2814 63),Z6270,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3826,Z7116,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z4894 u72 72),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2251,(R (R Z5839 u42 42) u106 106),Z2251,Z2251⟩,⟨(R Z3097 u58 58),Z6496,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4074,(R Z7240 u82 82),(R u15 Z531 15)⟩,⟨Z1494,(R (R Z5041 u42 42) u106 106),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6015 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),Z6656,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z682,(R Z4470 u96 96),Z7625,Z682⟩,⟨Z1796,(R Z5441 u87 87),Z1796,Z1796⟩,⟨(R u113 Z2621 113),Z6147,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3446,(R Z6809 u68 68),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,Z6987,(R u1 Z92 1)⟩,⟨(R Z969 u87 87),(R (R Z4740 u72 72) u96 96),Z7791,(R Z969 u87 87)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5729 u96 96) u120 120),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2927 49),Z6315,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,Z7142,(R u79 Z344 79)⟩,⟨Z1357,(R Z4958 u87 87),Z1357,Z1357⟩,⟨Z2286,Z5858,Z2286,Z2286⟩,⟨(R u63 Z3136 63),Z6540,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z577,Z4118,(R Z7267 u82 82),Z577⟩,⟨(R u90 Z1533 90),Z5115,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u104 Z2495 104),Z6042,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3268 63),Z6692,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z718,(R (R (R Z4528 u42 42) u96 96) u106 106),Z7655,Z718⟩,⟨Z1828,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1828,Z1828⟩,⟨(R Z2669 u20 20),(R Z6176 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3496,(R Z6834 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3732,Z7027,(R Z163 u2 2)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4827 u72 72) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2122,(R (R Z5751 u96 96) u120 120),Z2122,Z2122⟩,⟨(R u122 Z3002 122),Z6418,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u1 Z426 1),Z3954,(R Z7179 u82 82),(R u1 Z426 1)⟩,⟨Z1413,(R Z4991 u96 96),Z1413,Z1413⟩,⟨Z2318,(R Z5954 u68 68),Z2318,Z2318⟩,⟨Z3186,Z6570,Z3186,Z3186⟩⟩,⟨⟨(R Z612 u68 68),(R Z4178 u120 120),Z7360,(R Z612 u68 68)⟩,⟨(R Z1627 u24 24),(R (R (R Z5141 u42 42) u96 96) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),Z6082,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R Z6728 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),Z4586,Z7692,(R u79 Z743 79)⟩,⟨(R Z1868 u68 68),(R Z5604 u96 96),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2707 49),(R Z6203 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,(R Z6859 u68 68),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3764,(R Z7050 u82 82),(R u65 Z226 65)⟩,⟨Z1247,(R (R Z4857 u72 72) u96 96),Z1247,Z1247⟩,⟨Z2214,Z5785,Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z6462,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),(R (R (R Z4022 u42 42) u72 72) u106 106),(R Z7221 u82 82),(R (R (R Z485 u2 2) u26 26) u42 42)⟩,⟨Z1452,Z5015,Z1452,Z1452⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5986 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u122 Z3222 122),Z6607,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4424,Z7480,(R u79 Z645 79)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z5175 u42 42) u106 106) u120 120),(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z1734 u2 2) u38 38) u42 42)⟩,⟨(R u49 Z2547 49),Z6108,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R (R Z6755 u68 68) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4657 u42 42) u106 106),Z7723,(R u15 Z760 15)⟩,⟨Z1923,(R Z5640 u120 120),Z1923,Z1923⟩,⟨Z2764,(R Z6226 u82 82),Z2764,Z2764⟩,⟨Z3602,Z6893,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,Z6959,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4714,Z7759,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5706 u120 120),Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6278,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3830,Z7124,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z4903 u72 72),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2261,(R (R Z5843 u42 42) u106 106),Z2261,Z2261⟩,⟨(R u122 Z3108 122),Z6512,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z545 79),Z4092,(R Z7245 u82 82),(R u79 Z545 79)⟩,⟨Z1499,Z5047,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6020 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),Z6667,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,(R (R Z4486 u42 42) u106 106),Z7634,Z690⟩,⟨Z1809,(R (R Z5456 u87 87) u96 96),Z1809,Z1809⟩,⟨(R u113 Z2632 113),Z6152,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z6816 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z6992,(R u1 Z104 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4747 u72 72),Z7810,(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R (R Z5733 u42 42) u96 96) u106 106),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6335,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3879,Z7149,(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R Z4964 u87 87),Z1366,Z1366⟩,⟨(R Z2290 u106 106),(R Z5869 u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 Z3151 127),Z6551,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z582,Z4140,(R Z7283 u82 82),Z582⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5121,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2509 49),Z6058,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),Z6702,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z722,(R (R Z4542 u96 96) u120 120),Z7661,Z722⟩,⟨Z1838,(R Z5497 u87 87),Z1838,Z1838⟩,⟨(R Z2673 u20 20),(R Z6187 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3506,(R Z6839 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z194,Z3742,Z7032,Z194⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4834 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2133 u106 106),Z5763,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6434,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3974 u72 72),(R Z7190 u82 82),(R u65 Z441 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4999 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2338,(R Z5959 u68 68),Z2338,Z2338⟩,⟨(R Z3200 u58 58),Z6580,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z616 u68 68),(R Z4320 u87 87),Z7431,(R Z616 u68 68)⟩,⟨(R Z1631 u24 24),Z5149,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),Z6087,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R Z6738 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),Z4634,Z7697,(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),Z5613,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2727 113),(R Z6212 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,(R Z6870 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3793,Z7064,(R u65 Z238 65)⟩,⟨(R Z1259 u26 26),(R Z4864 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2229,(R (R (R Z5820 u42 42) u106 106) u120 120),Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6475,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z496,(R Z4032 u72 72),(R Z7225 u82 82),Z496⟩,⟨Z1456,Z5020,Z1456,Z1456⟩,⟨(R u102 Z2376 102),(R Z5992 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3234 63),Z6611,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4438,Z7573,(R u79 Z656 79)⟩,⟨(R u102 Z1750 102),(R Z5187 u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6126,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3395,(R (R Z6762 u68 68) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4662 u42 42) u106 106) u120 120),Z7728,(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5650 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6242,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3616,Z6899,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z6907 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R (R Z4672 u42 42) u106 106),Z7737,(R u79 Z785 79)⟩,⟨(R u102 Z1960 102),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6253,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),Z3808,Z7098,(R (R Z268 u2 2) u22 22)⟩,⟨(R u90 Z1265 90),(R Z4881 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2240,Z5826,Z2240,Z2240⟩,⟨Z3089,Z6483,Z3089,Z3089⟩⟩,⟨⟨Z512,(R Z4042 u72 72),(R Z7232 u82 82),Z512⟩,⟨Z1471,(R Z5033 u120 120),Z1471,Z1471⟩,⟨Z2384,(R Z5999 u68 68),Z2384,Z2384⟩,⟨(R u63 Z3241 63),Z6618,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,Z4454,Z7592,Z669⟩,⟨Z1782,Z5192,Z1782,Z1782⟩,⟨Z2594,Z6132,Z2594,Z2594⟩,⟨Z3417,(R Z6785 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,Z6973,(R u65 Z68 65)⟩,⟨Z934,(R Z4724 u120 120),Z7766,Z934⟩,⟨(R Z2002 u40 40),(R Z5713 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,Z6286,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z309 15),Z3860,Z7132,(R u15 Z309 15)⟩,⟨Z1344,(R (R Z4914 u42 42) u106 106),Z1344,Z1344⟩,⟨(R Z2268 u42 42),(R (R Z5848 u42 42) u106 106),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3114,Z6526,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z557 79),Z4104,(R Z7252 u82 82),(R u79 Z557 79)⟩,⟨Z1516,(R Z5054 u120 120),Z1516,Z1516⟩,⟨Z2466,Z6031,Z2466,Z2466⟩,⟨(R u127 Z3260 127),Z6679,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R Z4504 u120 120),Z7640,Z702⟩,⟨Z1817,(R Z5465 u87 87),Z1817,Z1817⟩,⟨Z2645,Z6160,Z2645,Z2645⟩,⟨Z3465,(R Z6824 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,Z6998,(R u65 Z130 65)⟩,⟨(R Z1045 u22 22),(R Z4758 u72 72),Z7844,(R Z1045 u22 22)⟩,⟨Z2102,(R Z5739 u96 96),Z2102,Z2102⟩,⟨(R u113 Z2953 113),Z6406,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,Z7165,(R u1 Z408 1)⟩,⟨Z1390,Z4983,Z1390,Z1390⟩,⟨Z2295,Z5914,Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z6558,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z590,Z4152,(R Z7290 u82 82),Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5130,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z6067,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z6719 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4564 u42 42) u106 106),Z7679,(R u15 Z732 15)⟩,⟨(R u104 Z1849 104),Z5594,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u84 Z2688 84),(R Z6194 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3538,(R Z6846 u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3756,(R Z7041 u82 82),(R u1 Z206 1)⟩,⟨Z1141,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1141,Z1141⟩,⟨Z2192,(R (R (R Z5771 u42 42) u106 106) u120 120),Z2192,Z2192⟩,⟨(R u63 Z3030 63),Z6442,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4000 u72 72),(R Z7199 u82 82),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),(R Z5007 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2345,(R Z5966 u68 68),Z2345,Z2345⟩,⟨(R u122 Z3209 122),Z6588,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4342 u42 42) u87 87) u106 106),Z7449,(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6094,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3355,(R Z6745 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z752 79),Z4646,Z7703,(R u79 Z752 79)⟩,⟨(R u102 Z1899 102),(R Z5629 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),(R Z6219 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3587,(R Z6879 u68 68),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z6913 u82 82),(R u65 Z21 65)⟩,⟨Z811,(R Z4682 u120 120),Z7744,Z811⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5668,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6260,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R (R Z273 u2 2) u22 22) u38 38),Z3816,Z7110,(R (R (R Z273 u2 2) u22 22) u38 38)⟩,⟨Z1287,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z1287,Z1287⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨(R Z3094 u58 58),Z6493,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4064 u87 87),(R Z7236 u82 82),(R u15 Z525 15)⟩,⟨Z1491,(R (R Z5038 u42 42) u106 106),Z1491,Z1491⟩,⟨(R u102 Z2394 102),(R Z6011 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),Z6623,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z679,Z4462,Z7599,Z679⟩,⟨Z1788,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1788,Z1788⟩,⟨(R u49 Z2598 49),Z6138,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R Z6791 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,Z6980,(R u1 Z89 1)⟩,⟨(R u84 Z951 84),(R Z4733 u72 72),Z7787,(R u84 Z951 84)⟩,⟨(R u104 Z2009 104),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6310,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3864,Z7137,(R u15 Z318 15)⟩,⟨Z1351,Z4920,Z1351,Z1351⟩,⟨Z2277,(R (R Z5852 u42 42) u106 106),Z2277,Z2277⟩,⟨(R u63 Z3126 63),Z6536,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z569,(R Z4112 u120 120),(R Z7260 u82 82),Z569⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5092 u87 87),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2478 u40 40),(R Z6036 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),Z6684,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z714,(R (R (R Z4525 u42 42) u96 96) u106 106),Z7648,Z714⟩,⟨Z1822,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1822,Z1822⟩,⟨Z2658,(R Z6170 u82 82),Z2658,Z2658⟩,⟨Z3491,(R Z6829 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z150,Z3726,Z7006,Z150⟩,⟨(R u86 Z1058 86),(R Z4766 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2108 u42 42),(R Z5748 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u122 Z2992 122),Z6414,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3895 u72 72),(R Z7176 u82 82),(R u1 Z420 1)⟩,⟨Z1400,(R Z4988 u120 120),Z1400,Z1400⟩,⟨Z2303,Z5934,Z2303,Z2303⟩,⟨Z3175,Z6562,Z3175,Z3175⟩⟩,⟨⟨Z604,(R (R Z4164 u42 42) u106 106),Z7343,Z604⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5136,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6072,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R Z6723 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z739 15),Z4576,Z7688,(R u15 Z739 15)⟩,⟨(R u104 Z1856 104),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2700,(R Z6199 u82 82),Z2700,Z2700⟩,⟨Z3543,(R Z6853 u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3761,(R Z7045 u82 82),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z4851 u72 72) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2203,Z5777,Z2203,Z2203⟩,⟨(R u127 Z3049 127),Z6455,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R Z4010 u72 72),(R Z7217 u82 82),(R (R Z481 u2 2) u42 42)⟩,⟨(R u90 Z1436 90),(R Z5011 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2352,(R Z5978 u68 68),Z2352,Z2352⟩,⟨(R u122 Z3216 122),Z6594,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4356 u87 87),Z7465,(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5172 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6104 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3373,(R (R Z6752 u68 68) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4653 u42 42) u106 106),Z7710,(R u79 Z757 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2750,(R Z6223 u82 82),Z2750,Z2750⟩,⟨Z3595,Z6890,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,Z6922,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4704,Z7755,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1968 102),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),Z6272,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3827,Z7118,(R u86 Z290 86)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z4899 u72 72),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2252,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2252,Z2252⟩,⟨(R u122 Z3099 122),Z6499,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4078 u96 96),(R Z7242 u82 82),(R u79 Z539 79)⟩,⟨Z1495,Z5043,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6016 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z6660,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z683,Z4474,Z7627,Z683⟩,⟨Z1799,(R (R Z5443 u87 87) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2622 113),Z6148,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z6813 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,Z6988,(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4741 u72 72),Z7792,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5730 u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2929 49),Z6318,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3874,Z7143,(R (R Z349 u72 72) u87 87)⟩,⟨Z1361,(R (R (R Z4959 u42 42) u87 87) u106 106),Z1361,Z1361⟩,⟨Z2287,(R Z5860 u120 120),Z2287,Z2287⟩,⟨(R u63 Z3137 63),Z6546,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,Z4120,(R Z7269 u82 82),Z579⟩,⟨(R u86 Z1534 86),(R Z5116 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u104 Z2497 104),Z6050,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3269 63),Z6694,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R Z4530 u96 96),Z7656,Z719⟩,⟨Z1832,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1832,Z1832⟩,⟨(R Z2670 u20 20),(R Z6182 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3498,(R Z6835 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z3733,Z7028,(R (R Z164 u2 2) u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4828 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2125,(R Z5752 u96 96),Z2125,Z2125⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6420,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u65 Z434 65),Z3959,(R Z7183 u82 82),(R u65 Z434 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z4992,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2319,(R Z5955 u68 68),Z2319,Z2319⟩,⟨Z3192,Z6571,Z3192,Z3192⟩⟩,⟨⟨(R Z613 u68 68),(R Z4180 u120 120),Z7365,(R Z613 u68 68)⟩,⟨(R Z1628 u24 24),(R Z5144 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),Z6083,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z6729 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4621 u42 42) u106 106),Z7693,(R u79 Z744 79)⟩,⟨Z1871,(R (R Z5605 u96 96) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2717 49),(R Z6204 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3559,(R Z6860 u68 68),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,(R Z7051 u82 82),(R u65 Z227 65)⟩,⟨Z1248,(R (R Z4858 u72 72) u96 96),Z1248,Z1248⟩,⟨Z2217,(R (R Z5817 u42 42) u106 106),Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z6472,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z486,(R (R (R Z4024 u42 42) u72 72) u106 106),(R Z7222 u82 82),Z486⟩,⟨Z1453,Z5016,Z1453,Z1453⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5987 u68 68),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3227,Z6608,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z646 79),(R Z4426 u96 96),Z7567,(R u79 Z646 79)⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z5176 u42 42) u106 106),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u49 Z2548 49),Z6119,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R (R Z6759 u68 68) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4659 u42 42) u106 106),Z7724,(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5643,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2774 u38 38),(R Z6227 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3613,Z6896,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,Z6968,(R u65 Z31 65)⟩,⟨(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26),Z4716,Z7760,(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26)⟩,⟨Z1989,Z5707,Z1989,Z1989⟩,⟨(R u127 Z2846 127),Z6280,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3831,Z7126,Z300⟩,⟨(R u122 (R u90 Z1333 90) 122),Z4908,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2262,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2262,Z2262⟩,⟨(R u122 Z3109 122),Z6514,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4093 u42 42) u106 106),(R Z7246 u82 82),(R u79 Z550 79)⟩,⟨Z1500,(R Z5048 u120 120),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6022 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z6668,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,(R (R Z4488 u42 42) u106 106),Z7635,Z691⟩,⟨Z1812,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2633 113),Z6154,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z6818 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,Z6993,(R u65 Z126 65)⟩,⟨Z1023,(R Z4749 u72 72),Z7815,Z1023⟩,⟨Z2083,(R (R (R Z5734 u42 42) u96 96) u106 106),Z2083,Z2083⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6336,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3880,Z7150,(R (R Z377 u24 24) u40 40)⟩,⟨Z1381,(R Z4965 u87 87),Z1381,Z1381⟩,⟨(R Z2291 u106 106),(R Z5870 u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3152 127),Z6552,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z585,Z4142,(R Z7284 u82 82),Z585⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5124 u120 120),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2510 49),Z6062,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),Z6703,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z723,(R Z4546 u96 96),Z7662,Z723⟩,⟨(R Z1839 u40 40),(R Z5504 u87 87),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2681,(R Z6188 u82 82),Z2681,Z2681⟩,⟨Z3517,(R Z6840 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3745,Z7034,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4835 u72 72) u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2134 u106 106),Z5764,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6436,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R Z3976 u72 72),(R Z7191 u82 82),(R u65 Z446 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5001,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2339,(R Z5960 u68 68),Z2339,Z2339⟩,⟨Z3201,Z6583,Z3201,Z3201⟩⟩,⟨⟨(R Z617 u68 68),(R Z4324 u87 87),Z7434,(R Z617 u68 68)⟩,⟨Z1659,(R (R Z5150 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z6088,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R Z6739 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z748 79),Z4636,Z7699,(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),Z5615,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6214 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3579,(R Z6874 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3794,Z7072,(R u65 Z239 65)⟩,⟨(R Z1260 u26 26),(R Z4866 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2230,(R (R Z5821 u42 42) u106 106),Z2230,Z2230⟩,⟨Z3068,Z6476,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z497 90),(R Z4034 u72 72),(R Z7227 u82 82),(R u90 Z497 90)⟩,⟨Z1457,(R (R Z5029 u42 42) u106 106),Z1457,Z1457⟩,⟨Z2377,(R Z5994 u68 68),Z2377,Z2377⟩,⟨(R u63 Z3235 63),Z6612,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4444 u42 42) u106 106),Z7578,(R u79 Z657 79)⟩,⟨(R u102 Z1751 102),Z5188,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2570 113),Z6128,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z6774 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4663 u42 42) u106 106) u120 120),Z7730,(R u15 Z765 15)⟩,⟨(R u102 Z1955 102),(R Z5651 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6244,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3617,(R Z6901 u82 82),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35178 ok35178)
