import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s31840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 7674728330355460833316) (lf 57349)) (node (lf 270363) (lf 107214866595898) (lf 270363) (lf 270363)) (node (lf 12953559201) (lf 9298275998224501112872) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315))) (node (node (lf 22541666230281) (lf 3178821) (lf 7748515319844572790844) (lf 22541666230281)) (node (lf 96218610196615) (lf 6420169578360718196752) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162573) (lf 8043645209526441345082) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 1062958376529264710) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 3252619) (lf 114908697059469) (lf 114908697059469)) (node (lf 3154436111) (lf 7084333434206809341976) (lf 3154436111) (lf 3154436111)) (node (lf 14832804037) (lf 122608163479612) (lf 14832804037) (lf 14832804037)) (node (lf 16980549875) (lf 9002857859474782650376) (lf 16980549875) (lf 16980549875))) (node (node (lf 1253401) (lf 878294296783290396) (lf 1253401) (lf 1253401)) (node (lf 1499289) (lf 864776895597117468) (lf 1499289) (lf 1499289)) (node (lf 68725987057741) (lf 860280997248581652) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732084797) (lf 6272631656766815633428) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1597575) (lf 3424537) (lf 9003074047650059616292) (lf 1597575)) (node (lf 1564823) (lf 981891934036115520) (lf 1564823) (lf 1564823)) (node (lf 11953868503918561476612) (lf 864786791067549742) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778560549) (lf 860290894866645042) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3408207) (lf 8117513251714218213436) (lf 1138699)) (node (lf 7046766629) (lf 95667175669776) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644899552838074382) (lf 123158187999296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960527) (lf 990907379560972370) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 1369129474180055056) (lf 8043645190834743672856) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 12618104422856248573974) (lf 860280996443275272) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 7305649320498383061004) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 783718705078321192) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 95668786282536) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 990896931314827284) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 9002776801278559600660) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 8707800042780114944038) (lf 4630814725)) (node (lf 12953329821) (lf 116561319460940) (lf 12953329821) (lf 12953329821)) (node (lf 117661100425350) (lf 1008901980485681198) (lf 117661100425350) (lf 117661100425350)) (node (lf 6912794663) (lf 1004410481660166204) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3539287) (lf 9002947964452679057476) (lf 42333143965709)) (node (lf 3959775243) (lf 864770298527350800) (lf 3959775243) (lf 3959775243)) (node (lf 102158438020455122562727954) (lf 639052) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153052362330144976) (lf 1099005867393450088) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 15944596496389) (lf 783715955024183312) (lf 15944596496389) (lf 15944596496389)) (node (lf 2007219) (lf 8265123213309972791320) (lf 2007219) (lf 2007219)) (node (lf 136354475983000) (lf 1098983321566609416) (lf 136354475983000) (lf 136354475983000)) (node (lf 1693423836756607080) (lf 8560054939110678544396) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 33537051025429) (lf 864786796906020910) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362575931) (lf 837761894768394280) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 882810541331480612) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 8707773011286746021908) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 8707773023381373927466) (lf 4764803079)) (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 128656485138570) (lf 9298140893534214635566) (lf 128656485138570) (lf 128656485138570)) (node (lf 1621361843598311464) (lf 1004417079266902084) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 5301723143) (lf 3260771) (lf 9003002010946742485066) (lf 5301723143)) (node (lf 4093992973) (lf 7084252369413516525592) (lf 4093992973) (lf 4093992973)) (node (lf 51132995624981) (lf 981901273039798348) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 8707601867903835865096) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 1135014318145765392) (lf 1677910035) (lf 1677910035)) (node (lf 16443023509) (lf 6862972507520915324956) (lf 16443023509) (lf 16443023509)) (node (lf 9224371956933029609626) (lf 1004411577950584844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332411) (lf 8117450174931155845132) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 1116999921649516590) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 11274928168) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 1098983323445657636) (lf 827459) (lf 827459)) (node (lf 8658034753) (lf 8117333094534983532580) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 548869) (lf 3178761) (lf 9002893903664964468772) (lf 548869)) (node (lf 516119) (lf 1008913531397734458) (lf 516119) (lf 516119)) (node (lf 565315) (lf 7822239238048180518958) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1004410480452206634) (lf 1597603) (lf 1597603))) (node (node (lf 9740061028098481635332) (lf 3293509) (lf 9002893916859104002108) (lf 9740061028098481635332)) (node (lf 8486322024707362447522) (lf 6715371526736136437776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59929625468941) (lf 1135009369000869946) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 1004417079669555274) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817677) (lf 3449251) (lf 114909770817677) (lf 114909770817677)) (node (lf 131403384971431) (lf 7822203197156533583896) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295802005) (lf 122609640030271) (lf 14295802005) (lf 14295802005)) (node (lf 139104664461525) (lf 8707800026287440527368) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1261025489527685140) (lf 878304192388087836) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711606425) (lf 9298023790048298139676) (lf 16711606425) (lf 16711606425)) (node (lf 51132995575837) (lf 846758098034458644) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727329235005) (lf 8117306064141126238228) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597587) (lf 3391773) (lf 8117333095634495160358) (lf 1597587)) (node (lf 1318945) (lf 1135014321366990912) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 8043645202929371578414) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 1004413779524010034) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033517067) (lf 3211601) (lf 8560280145480326545468) (lf 5033517067)) (node (lf 92919941079177) (lf 8043564121643404345360) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412305) (lf 963875879145537600) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958123) (lf 1062972121699680338) (lf 1958123) (lf 1958123))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 10201186328) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16577650887) (lf 882810539452432392) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 8117306059743079727116) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 13087604776) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 7895990182247599030312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9298167940976811344028) (lf 1062954525352886292) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345131228) (lf 7453331363877431509012) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 7231970447087142141994) (lf 13221568645)) (node (lf 15100813465) (lf 138551552344140) (lf 15100813465) (lf 15100813465)) (node (lf 50033081294923) (lf 981880382318821422) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 945860937725395004) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 3490139) (lf 8707908145663846449220) (lf 86321394720907)) (node (lf 837765199679471754) (lf 9150449830861283524624) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361361107) (lf 16912449612) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753462165712) (lf 6051162634893771505672) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10182981044251920580612) (lf 837748700024881168) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12013838485) (lf 6715371533333206204444) (lf 12013838485) (lf 12013838485)) (node (lf 51133398278171) (lf 860277698176778252) (lf 51133398278171) (lf 51133398278171)) (node (lf 2040055) (lf 7305757406889440149516) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521685) (lf 95668450983982) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389107771) (lf 9150422822457658785832) (lf 8389107771) (lf 8389107771)) (node (lf 12986944728738600452128) (lf 909832139095752740) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056383) (lf 9002956945263654748180) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 9003001993354556440618) (lf 9597689991)) (node (lf 15369314469) (lf 1135026965952036954) (lf 15369314469) (lf 15369314469)) (node (lf 59928820162635) (lf 7822257256844736544822) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712016101) (lf 1004423676336767044) (lf 16712016101) (lf 16712016101))) (node (node (lf 11745239183) (lf 3211625) (lf 9003074072938827055186) (lf 11745239183)) (node (lf 303117) (lf 8264843990133075312664) (lf 303117) (lf 303117)) (node (lf 64327672045637) (lf 1117012562409111628) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 6936741458422261956616) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659603) (lf 878304192119652376) (lf 5838659603) (lf 5838659603)) (node (lf 65424633258023) (lf 783712102304301084) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817037) (lf 945860934504169484) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599027) (lf 7674755338759085572108) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638221) (lf 13087719478) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 92364211847208) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876579) (lf 1004400584578973734) (lf 876579) (lf 876579)) (node (lf 17249050849) (lf 6936777502612443775012) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1106053) (lf 3457291) (lf 8707773020082839044132) (lf 1106053)) (node (lf 1319055) (lf 12886237248) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 7084387489496965791790) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 945860936517435434) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454789) (lf 3342663) (lf 8707755018878469062716) (lf 92918464454789)) (node (lf 1384489) (lf 756683907336044560) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 9298113878533520130106) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 1062960575552520266) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936828446616682632) (lf 3219847) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071961176664260750) (lf 9150368770466037219352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206549) (lf 127556167467103) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 6936642381429482881036) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268893321) (lf 107212853313564) (lf 10268893321) (lf 10268893321)) (node (lf 1384601) (lf 138548935098396) (lf 1384601) (lf 1384601)) (node (lf 123709890978005) (lf 1004410478975811604) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672121417788) (lf 6936723450620822208532) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 7231970444888118886438) (lf 1409359877)) (node (lf 6509830173) (lf 14228676692) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276495052932) (lf 11677564974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 990896933328093234) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3227987) (lf 9003074060844199149628) (lf 11476770955)) (node (lf 128104447402121) (lf 6863008529720864587792) (lf 128104447402121) (lf 128104447402121)) (node (lf 15034097808) (lf 981890277923471424) (lf 15034097808) (lf 15034097808)) (node (lf 16040911023) (lf 1044957723861254236) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 117660831105059) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 954846689524023320) (lf 12550824083) (lf 12550824083)) (node (lf 15101255893) (lf 1004413776705437704) (lf 15101255893) (lf 15101255893)) (node (lf 9150697582724241866934) (lf 6272640659568023879692) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 981891932425502760) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 6863008542915004121128) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 860278799299035172) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 8707709960891962720276) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 8117414162626811232298) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 123158389325902) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 58829979639883) (lf 8043735274921919152174) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 1044940129527726140) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174300680324) (lf 3375457) (lf 7748569370736682729546) (lf 79174300680324)) (node (lf 8633913991695749628042) (lf 116557896908816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056162730178) (lf 16912449614) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 6051198663690790535176) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670547) (lf 107212048007184) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548437) (lf 756690504405811228) (lf 1548437) (lf 1548437)) (node (lf 104576584825607806998102042) (lf 860280996711710732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018089) (lf 8117414146134136815628) (lf 17249018089) (lf 17249018089))) (node (node (lf 51131384569877) (lf 954858784151855150) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 864783492666884136) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305041) (lf 945860936114782244) (lf 15101305041) (lf 15101305041)) (node (lf 1958111) (lf 7674593222366639472676) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 8560172053591711318066) (lf 11208351879)) (node (lf 30239321546759) (lf 6198790635077291409424) (lf 30239321546759) (lf 30239321546759)) (node (lf 42336231399437) (lf 8265006136212335362102) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1062972120760156228) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 3441003) (lf 9346855575561) (lf 9346855575561)) (node (lf 892941) (lf 7084306412609045069848) (lf 892941) (lf 892941)) (node (lf 14832804051) (lf 1008923970718318670) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867123) (lf 8707628889501600137224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282175639) (lf 107212584894488) (lf 12282175639) (lf 12282175639)) (node (lf 12282388647) (lf 9297942725255005323292) (lf 12282388647) (lf 12282388647)) (node (lf 68725718605909) (lf 1044957718492545036) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 9002920912068589207564) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730837) (lf 963877534855512118) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 1008898681950814248) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1004411579695415334) (lf 1990885) (lf 1990885)) (node (lf 2105569) (lf 7305757420083579682852) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 9002947946860493013028) (lf 1597573)) (node (lf 1269903) (lf 107215269249088) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 7822257252446690033710) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1044957720505810986) (lf 7315693637) (lf 7315693637))) (node (node (lf 756683911430455428) (lf 3293515) (lf 8707773033276978577468) (lf 756683911430455428)) (node (lf 2751782921) (lf 9297915697060171284496) (lf 2751782921) (lf 2751782921)) (node (lf 43435743043599) (lf 12885540928) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484331) (lf 1004418179583852624) (lf 16980484331) (lf 16980484331))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 385041) (lf 7822257240352062128152) (lf 385041) (lf 385041)) (node (lf 65426781003847) (lf 1004384089891045384) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 6272631652368769122316) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780617) (lf 981891931620196380) (lf 10805780617) (lf 10805780617)) (node (lf 16711688361) (lf 9298140883638609985564) (lf 16711688361) (lf 16711688361)) (node (lf 121510733455517) (lf 1004413777510744084) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180221) (lf 7231889370199221420052) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 9002857875967457067046) (lf 2483134469)) (node (lf 6509830161) (lf 16644595832) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 136351119769646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 1062972119552196658) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3359063) (lf 8117477227315245695044) (lf 13624500363)) (node (lf 15637749897) (lf 7084387473004291375120) (lf 15637749897) (lf 15637749897)) (node (lf 63228026216531) (lf 8043744292016778559552) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248919785) (lf 1099000919389798492) (lf 17248919785) (lf 17248919785))) (node (node (lf 7748434236364146507923) (lf 756683904920084496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 1134990677303214104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983060) (lf 1004423672310235144) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515496) (lf 7231889365801174908940) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698373275) (lf 819750800632234030) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 9150404808059149271080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 860285396368900132) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 8117450179329202356244) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1105927) (lf 3195187) (lf 8560172049193664806954) (lf 1105927)) (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 8043744282121173909550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500754985) (lf 1099000917242314812) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 3490145) (lf 8117513259410799607882) (lf 1171471)) (node (lf 892971) (lf 79170072313872) (lf 892971) (lf 892971)) (node (lf 8929206034056095482002) (lf 138553498501216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 6936714436824497684488) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 981891930814890000) (lf 10537312389) (lf 10537312389)) (node (lf 2007189) (lf 8264898035527627112476) (lf 2007189) (lf 2007189)) (node (lf 120410684874907) (lf 1004406080392364044) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 7305793435686459179020) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 1008901984982138926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 8265006128515753967656) (lf 139101174472891) (lf 139101174472891)) (node (lf 9445746397716005126304) (lf 1044940127917113380) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067577) (lf 7231889378995314442276) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 9003074055346641010738) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 83572547584016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140421) (lf 105565599039546) (lf 51132727140421) (lf 51132727140421)) (node (lf 8255266891) (lf 945864786217418822) (lf 8255266891) (lf 8255266891))) (node (node (lf 5435957261) (lf 3178869) (lf 5435957261) (lf 5435957261)) (node (lf 11068532865973654683660) (lf 9150341748868272947224) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 121510330785989) (lf 105012756471820) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724918087124272316500) (lf 7305757404690416893960) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159239) (lf 981891931351760920) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 7822257242551085383708) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1099000914021089292) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 9002947933666353479692) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939732) (lf 864793393975787578) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 8265123222106065813544) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1004423674323501094) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 8560136017098110894116) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 8117450188125295378468) (lf 90117)) (node (lf 270359) (lf 954870335869190202) (lf 270359) (lf 270359)) (node (lf 17248559293) (lf 6863008546213539004462) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 860285396771553322) (lf 1925283) (lf 1925283))) (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 8117450201319434911804) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 7084252365015470014480) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625468997) (lf 8265006138411358617658) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 1062972120894373958) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 3375481) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026049777679) (lf 95667712540696) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482325) (lf 122608700391487) (lf 16443482325) (lf 16443482325)) (node (lf 16443662549) (lf 8560172030501967134728) (lf 16443662549) (lf 16443662549))) (node (node (lf 13745439023113) (lf 783715955829489692) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039991) (lf 7822284264148849655836) (lf 2039991) (lf 2039991)) (node (lf 53332555702301) (lf 1004396185324437524) (lf 53332555702301) (lf 53332555702301)) (node (lf 70926889558109) (lf 6936714443421567451156) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1204363) (lf 3490073) (lf 6567806593440074252326) (lf 1204363)) (node (lf 1564815) (lf 1008911880586788928) (lf 1564815) (lf 1564815)) (node (lf 11953940561512599404548) (lf 864786791201767470) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906709733) (lf 882810542271004722) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033271307) (lf 3457359) (lf 8560235109484052758588) (lf 5033271307)) (node (lf 57727112224777) (lf 783705505100316688) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 136352327729216) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 1004423677276291154) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422773267) (lf 3408255) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 860285394489851912) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 7453223273088327909388) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 837761900606865448) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 783718699239850024) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 1004423673115541524) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 8707664924895688933396) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9003001991155533185062) (lf 9463472261)) (node (lf 15100813469) (lf 117660831105100) (lf 15100813469) (lf 15100813469)) (node (lf 126457193447558) (lf 1116988373153185838) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927463) (lf 891817742196850748) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167521805) (lf 3359067) (lf 9002956971651933814852) (lf 5167521805)) (node (lf 7181131819) (lf 7822284257551779889168) (lf 7181131819) (lf 7181131819)) (node (lf 120410953392339) (lf 14362001484) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753462198504) (lf 1099008064269221996) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 46731190542357) (lf 878297594512916496) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685041829) (lf 9298140881439586730008) (lf 12685041829) (lf 12685041829)) (node (lf 136354475966616) (lf 1099000913752653832) (lf 136354475966616) (lf 136354475966616)) (node (lf 136905775554793) (lf 8707628891700623392780) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237069845) (lf 878307492130979886) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 7822257249148155150376) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555735073) (lf 1004410480049553444) (lf 53332555735073) (lf 53332555735073)) (node (lf 2056439) (lf 9002920916466635718676) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 9002920928561263624234) (lf 2617368583)) (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 1053962173196812426) (lf 9150593962542034059310) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621361843598295080) (lf 945863686705791044) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 5301985295) (lf 3309923) (lf 9003074068540780544074) (lf 5301985295)) (node (lf 7315365931) (lf 702645109854011416) (lf 7315365931) (lf 7315365931)) (node (lf 64327135158341) (lf 1008922871206674508) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 6272640657369000624136) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 878287699444989976) (lf 3691192343) (lf 3691192343)) (node (lf 1098981675118133396) (lf 7084333436405832597532) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9224371956382669815962) (lf 909832137485139980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266907) (lf 8707745985290935238668) (lf 8255266907) (lf 8255266907))) (node (node (lf 103914386186381) (lf 1135002774548742190) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980123837) (lf 123156577386536) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 1099000915631702052) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 8560054952304818077732) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 7674737337554715590692) (lf 155655)) (node (lf 86441664369572614215221262) (lf 1116999922454822970) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 891817740988891178) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432583) (lf 3342661) (lf 7453376421863937851452) (lf 84122371432583)) (node (lf 8486285992611741450374) (lf 6862945479326081286160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 8043735281518988918842) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250187) (lf 1004418179181199434) (lf 16846250187) (lf 16846250187))) (node (node (lf 114909770817673) (lf 3506553) (lf 114909770817673) (lf 114909770817673)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416725) (lf 115461539487826) (lf 16443416725) (lf 16443416725)) (node (lf 16980549861) (lf 9003001974662858768392) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261021641035644936) (lf 864780749122306076) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581225) (lf 10469605404) (lf 1581225) (lf 1581225)) (node (lf 68725718556701) (lf 860290892853379092) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 8707601874500905631764) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 8707628905994274553894) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 622627) (lf 2214830105) (lf 2214830105)) (node (lf 125358554259650) (lf 8265006131814288850990) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443613413) (lf 936853737799548978) (lf 16443613413) (lf 16443613413))) (node (node (lf 80396297311661228071944203) (lf 3244369) (lf 8707854098070271393852) (lf 80396297311661228071944203)) (node (lf 128104447402149) (lf 8264925050528321617936) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395921) (lf 981890277923455040) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958119) (lf 1098993770618060882) (lf 1958119) (lf 1958119))) (node (node (lf 10403094675) (lf 107212852977692) (lf 10403094675) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 123155503644696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430036119) (lf 1004410478170505224) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 8560027917512914272268) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 107213658619944) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 8264925063722461151272) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 1062972117538930708) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131196) (lf 7748479269057321205780) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 7305757423382114566186) (lf 10000375941)) (node (lf 12953329809) (lf 116561319460942) (lf 12953329809) (lf 12953329809)) (node (lf 58829174317131) (lf 1008901980485697582) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911047) (lf 1004418178241675324) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3539291) (lf 9003056050843736145988) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 9298023783451228373008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133604958691475) (lf 14227767374) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753327947984) (lf 6272523563778688778248) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10182981046450943836164) (lf 864780748316999696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443138213) (lf 6862945485923151052828) (lf 16443138213) (lf 16443138213)) (node (lf 67626206978123) (lf 1004392886252634124) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283625) (lf 7453331359479384997900) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129505521677) (lf 107214061273134) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 9297996775047603634216) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 1004413778584485924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 9003001981259928535060) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 8707908131370195288106) (lf 10134560903)) (node (lf 1026913085091496068) (lf 1117015865977405536) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 105565330604086) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638241449) (lf 1044942878508122180) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745222795) (lf 3260777) (lf 9003074078436385194076) (lf 11745222795)) (node (lf 892965) (lf 9297861658262689251352) (lf 892965) (lf 892965)) (node (lf 51132995510293) (lf 1135026961187029068) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 7231889363602151653384) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 13087473688) (lf 5838921751) (lf 5838921751)) (node (lf 11437512784544503578662) (lf 8043564128240474112028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 68725987057755) (lf 1004418175020449804) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 7748542315054057996300) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682637) (lf 107214598144054) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 1008898681950797864) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 860290894061338662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 7231925407792333471780) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 8117504231320823922724) (lf 1138821)) (node (lf 1564833) (lf 12885450816) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 102266258800686) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 990896932791222314) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001391241) (lf 3162443) (lf 7748542341442337062972) (lf 92919001391241)) (node (lf 2751782949) (lf 756683907470262288) (lf 2751782949) (lf 2751782949)) (node (lf 61028331806791) (lf 9298140900131284402234) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 1062972121162809418) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155233932) (lf 3375485) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1071961176664227982) (lf 9297942723055982067736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 860264503768612872) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 10268876937) (lf 107212853329948) (lf 10268876937) (lf 10268876937)) (node (lf 2039977) (lf 981870486714155036) (lf 2039977) (lf 2039977)) (node (lf 139103322218715) (lf 891817739512496148) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792886373586534460) (lf 7231871355800711905300) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 7305757421183091310630) (lf 2483101701)) (node (lf 2214797329) (lf 14362894422) (lf 2214797329) (lf 2214797329)) (node (lf 1026937276495052932) (lf 116559910174766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 1004423675128807474) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3277139) (lf 9002902928456405270596) (lf 13624254603)) (node (lf 11342749833) (lf 7084369458605781860368) (lf 11342749833) (lf 11342749833)) (node (lf 1728595) (lf 1008911876090347584) (lf 1728595) (lf 1728595)) (node (lf 16040960233) (lf 1062970471157170268) (lf 16040960233) (lf 16040960233))) (node (node (lf 14161207443) (lf 878285499884830736) (lf 14161207443) (lf 14161207443)) (node (lf 16308986035) (lf 981868287690899480) (lf 16308986035) (lf 16308986035)) (node (lf 14430150809) (lf 945860934235734024) (lf 14430150809) (lf 14430150809)) (node (lf 2039929) (lf 6936723446222775697420) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1008913530189774888) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 100066832859176) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 1004393987374891044) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 9002857866071852417044) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 8560136020396645777450) (lf 13221666949)) (node (lf 303139) (lf 138551552344142) (lf 303139) (lf 303139)) (node (lf 58829174300683) (lf 8265096203806836424750) (lf 58829174300683) (lf 58829174300683)) (node (lf 15503777959) (lf 1044957721713770556) (lf 15503777959) (lf 15503777959))) (node (node (lf 85771571798154) (lf 3408225) (lf 8117504252211544850506) (lf 85771571798154)) (node (lf 352293) (lf 123154966773776) (lf 352293) (lf 352293)) (node (lf 8043744303020015894674) (lf 119861129461846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 6936642379230459625480) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537345173) (lf 107212048023568) (lf 10537345173) (lf 10537345173)) (node (lf 2007229) (lf 756690504540028956) (lf 2007229) (lf 2007229)) (node (lf 121510733439179) (lf 860285394758287372) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 8560136003903971360780) (lf 2105593) (lf 2105593))) (node (node (lf 51131384569869) (lf 954870335063883822) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107741) (lf 7822284270745919422504) (lf 8389107741) (lf 8389107741)) (node (lf 17248821469) (lf 1004418176631062564) (lf 17248821469) (lf 17248821469)) (node (lf 1958079) (lf 8560036937906308562980) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8707746006181656166450) (lf 13355835527)) (node (lf 56628540153895) (lf 6420151563962208682000) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625469003) (lf 9298023804341949300790) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 1098986074036666436) (lf 7315742795) (lf 7315742795))) (node (node (lf 18143082815497) (lf 3244397) (lf 18143082815497) (lf 18143082815497)) (node (lf 4093943821) (lf 92369177608216) (lf 4093943821) (lf 4093943821)) (node (lf 14295916741) (lf 1008926169741606990) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867109) (lf 6936777487219280986120) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429659287) (lf 954870333587488792) (lf 14429659287) (lf 14429659287)) (node (lf 16577388723) (lf 7084369465202851627036) (lf 16577388723) (lf 16577388723)) (node (lf 51133398294557) (lf 1062954524816015372) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 7748569336651822268428) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730829) (lf 981891933365026870) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 1116985074618318888) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1004413778718703654) (lf 1876163) (lf 1876163)) (node (lf 2105537) (lf 7453331372673524531236) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 8707809048879858073636) (lf 1138823)) (node (lf 1564827) (lf 954870336271843392) (lf 1564827) (lf 1564827)) (node (lf 55531042086981) (lf 8264979110216524578862) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 1062954526829281322) (lf 7315693605) (lf 7315693605))) (node (node (lf 756688309476966532) (lf 3375437) (lf 9002920938456868274236) (lf 756688309476966532)) (node (lf 7046766631) (lf 6715398548333900709904) (lf 7046766631) (lf 7046766631)) (node (lf 61028197523471) (lf 116561118134336) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484325) (lf 1004423677142073424) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (node (lf 532521) (lf 105563317338136) (lf 532521) (lf 532521)) (node (lf 47834326425623) (lf 860277697908342792) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 6567779557548658819084) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253513) (lf 1008913529384468508) (lf 1253513) (lf 1253513)) (node (lf 16711688345) (lf 6715398561528040243240) (lf 16711688345) (lf 16711688345)) (node (lf 139103053766813) (lf 1004417076045676564) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 7453250299084138692628) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 7748515307749944885286) (lf 4630618117)) (node (lf 6510092321) (lf 16913031292) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 138550143057966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 1098983324385181746) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 8707773037675025088580) (lf 7453250302387237781643)) (node (lf 1044928033423917192) (lf 837748700763078672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 50033618214931) (lf 8265123235300205346880) (lf 50033618214931) (lf 50033618214931)) (node (lf 15906709713) (lf 1062977068226936936) (lf 15906709713) (lf 15906709713))) (node (node (lf 1220629) (lf 756694357259911184) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 7896161310237346398232) (lf 1548467) (lf 1548467)) (node (lf 123159665344664) (lf 1044957718224109576) (lf 123159665344664) (lf 123159665344664)) (node (lf 1693423836756623476) (lf 7305676342096147333132) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 8043618171440365453450) (lf 878301994572759086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 9297978760649094119464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 1004400584444756004) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 9002893894868871446548) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 8707746001783609655338) (lf 1006706695)) (node (lf 1351843) (lf 1117009268907638868) (lf 1351843) (lf 1351843)) (node (lf 99740291233316286277107722) (lf 8265105211006091182126) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1621361843598311524) (lf 891820491177246788) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5301739535) (lf 3514795) (lf 8707809069770579001418) (lf 5301739535)) (node (lf 4093992997) (lf 9150593946049359642640) (lf 4093992997) (lf 4093992997)) (node (lf 1744981) (lf 116553870327884) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 7674584199774221926408) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295474325) (lf 1008913528579162128) (lf 14295474325) (lf 14295474325)) (node (lf 12684927125) (lf 9150341751067296202780) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615723) (lf 7453367388276404027404) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 1008901980485607470) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 9150449844055423057960) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 1044957720103157796) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 7305676355290286866468) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 7305793462074738245692) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 8043465042451602014224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 864793388137316410) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 1004418178912763974) (lf 7181262891) (lf 7181262891))) (node (node (lf 2214731785) (lf 3195253) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 9297915701458217795608) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 122605479125012) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 7674692286165279014920) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642887) (lf 1008913529116033048) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 9297996768450533867548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767885) (lf 860277698713649172) (lf 53332555767885) (lf 53332555767885)) (node (lf 9298289549712696230074) (lf 8707854071681992327180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939724) (lf 878307492936286266) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 9298140890235679752232) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 1044957720237375526) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 8707709969688055742500) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 8560172045895129923620) (lf 155653)) (node (lf 270351) (lf 963877535123947578) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 100067235512366) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990851) (lf 860290894329774122) (lf 1990851) (lf 1990851))) (node (node (lf 9739988966106397196292) (lf 3227973) (lf 8560172059089269456956) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 85771570872336) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458639373) (lf 9298023806540972556346) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 1098987173548294214) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417976457) (lf 3408249) (lf 88520417976457) (lf 88520417976457)) (node (lf 91277957943849737030778894) (lf 783709903146827800) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832803989) (lf 122608834625599) (lf 14832803989) (lf 14832803989)) (node (lf 16980582645) (lf 8117477194329896861704) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143619751945) (lf 878297595318222876) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953510057) (lf 8043645193033766928412) (lf 12953510057) (lf 12953510057)) (node (lf 68725987057693) (lf 860285395295158292) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 7231862348601457147924) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335435) (lf 3522841) (lf 6936741474914936373286) (lf 1335435)) (node (lf 1826959) (lf 1008913531800387648) (lf 1826959) (lf 1826959)) (node (lf 11953940565910645915652) (lf 7822284274044454305838) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 1004410480989077554) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3490127) (lf 8707809062073997606972) (lf 2885804043)) (node (lf 7046766601) (lf 783705505234534416) (lf 7046766601) (lf 7046766601)) (node (lf 53331750412365) (lf 138551351017536) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 1044950575089516626) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570256915) (lf 3441023) (lf 5570256915) (lf 5570256915)) (node (lf 32439284424723) (lf 9298023787849274884120) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650899) (lf 860290892048072712) (lf 16577650899) (lf 16577650899)) (node (lf 16712130743) (lf 7674584201973245181964) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644179) (lf 878304193193394216) (lf 3959644179) (lf 3959644179)) (node (lf 67624059232307) (lf 783718699374067752) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135030266232520916) (lf 1044940126843371540) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664395965) (lf 7231970434992514236436) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 6936777505910978658346) (lf 10000343173)) (node (lf 10805780625) (lf 119859854393420) (lf 10805780625) (lf 10805780625)) (node (lf 1035945575395639430) (lf 1135002771931103278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1004411581171810364) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167620109) (lf 3391835) (lf 8707854102468317904964) (lf 5167620109)) (node (lf 102816082649227) (lf 8043645186436697161744) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092925651) (lf 14630469708) (lf 133605092925651) (lf 133605092925651)) (node (lf 130857723298000) (lf 1099008066416705644) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10182728842672787832836) (lf 878301992559493136) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685041813) (lf 9298167903037351002136) (lf 12685041813) (lf 12685041813)) (node (lf 1794139) (lf 860268902083624972) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 9002776796880513089548) (lf 16712130793) (lf 16712130793))) (node (node (lf 51129237069837) (lf 11678277678) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 8043618178033072422952) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313249) (lf 891817740586237988) (lf 70925010313249) (lf 70925010313249)) (node (lf 2056431) (lf 8117513229723985657876) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 8707800044979138199594) (lf 4764917767)) (node (lf 10773348921001831055364) (lf 1008926176385433690) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921925) (lf 9298167915131978907694) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016103) (lf 1004418178778546244) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731956875) (lf 3342691) (lf 9003074071839315427408) (lf 9731956875)) (node (lf 7315218445) (lf 702645109988229144) (lf 7315218445) (lf 7315218445)) (node (lf 46734814781461) (lf 1135023662652096588) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 6936723444023752441864) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 783715955561054232) (lf 5838675991) (lf 5838675991)) (node (lf 1499191) (lf 95667980976156) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1004413776973873164) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 9002893890470824935436) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506572230797) (lf 1135014320159031342) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 136350717116456) (lf 139101174472861) (lf 139101174472861)) (node (lf 942183) (lf 860280998456541222) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 8707628904894762926116) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 8707755005684329529380) (lf 155659)) (node (lf 1319067) (lf 1135014320964337722) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 9150404811357684154414) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1004411579963850794) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3162439) (lf 7674737350748855124028) (lf 92918464454791)) (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 8265096210403906191418) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 1004423676739420234) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 3539321) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855780147877691534) (lf 8043564126041450856472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 120959097626716) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 6051198665889813790732) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261025489527685128) (lf 878307490923020316) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1581209) (lf 119857237147676) (lf 1581209) (lf 1581209)) (node (lf 68725718491165) (lf 1004406080929234964) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419772) (lf 9002749779680795328532) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1089541) (lf 3490077) (lf 9002776811174164250662) (lf 1089541)) (node (lf 2214830097) (lf 1597516) (lf 2214830097) (lf 2214830097)) (node (lf 116561454579844) (lf 9150449847353957941294) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906676933) (lf 1004417078058942514) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3342673) (lf 8707908141265799938108) (lf 9597722763)) (node (lf 11342766217) (lf 9150368766067990708240) (lf 11342766217) (lf 11342766217)) (node (lf 1513254010252525584) (lf 1008911876090331200) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1958063) (lf 1099000918718709842) (lf 1958063) (lf 1958063))) (node (node (lf 12013707411) (lf 107214597963811) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 136349643374616) (lf 12550856883) (lf 12550856883)) (node (lf 16577650839) (lf 891817738707189768) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 8707601870102859120652) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 107213658636328) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 9150368779262130241576) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135028616763703452) (lf 1098983322371915796) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345000124) (lf 8117414150532183326740) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 7453331375972059414570) (lf 11074117765)) (node (lf 15100813457) (lf 117660831105102) (lf 15100813457) (lf 15100813457)) (node (lf 58829979623499) (lf 1116988373153202222) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911015) (lf 990896933999181884) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 3277149) (lf 9003074065242245660740) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 9664299024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361377491) (lf 14362001486) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 6936606350433440595976) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046451145187332) (lf 878307490117713936) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16443138197) (lf 7084306414808068325404) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357961242) (lf 860278797688422412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114409) (lf 7674692288364302270476) (lf 16712114409) (lf 16712114409))) (node (node (lf 33537050976269) (lf 95668451000366) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575901) (lf 105564391079976) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095471648) (lf 936853736860024868) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 6272640672762163413028) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 8560136024794692288562) (lf 11208302727)) (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 7822284278442500816950) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016041) (lf 1044957722250641476) (lf 16712016041) (lf 16712016041))) (node (node (lf 11745222791) (lf 3309929) (lf 9003074085033454960744) (lf 11745222791)) (node (lf 499725) (lf 6420223625954293252120) (lf 499725) (lf 499725)) (node (lf 64327672045589) (lf 1135030259721961548) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 7453250292487068925960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 89620398833688) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544503578646) (lf 8264925057125391384604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555816989) (lf 1004423672578670604) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 8117477196528920117260) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 107214598160438) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 1116985074618302504) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1004406082137194534) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 8707664933691781955620) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 8560226089090658467876) (lf 1204357)) (node (lf 1826977) (lf 13087801408) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 837765193303277614) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1004423674591936554) (lf 7047258149) (lf 7047258149))) (node (node (lf 6198790635083801870468) (lf 3244363) (lf 8117477222917199183932) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 8264898028930557345808) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806735) (lf 9298167921729048674362) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389501005) (lf 1098989372571549770) (lf 8389501005) (lf 8389501005))) (node (node (lf 936836693155233928) (lf 3391869) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 385065) (lf 7822239225953552613400) (lf 385065) (lf 385065)) (node (lf 9003002017000365523092) (lf 1004379691844468744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147507) (lf 8707529812508821061644) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268876937) (lf 954870333855924252) (lf 10268876937) (lf 10268876937)) (node (lf 2039961) (lf 1134992876326453276) (lf 2039961) (lf 2039961)) (node (lf 123709890977949) (lf 1004411578487455764) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245805) (lf 7748380189865518874644) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 8560136018197622521894) (lf 4630585349)) (node (lf 4362346521) (lf 14631329882) (lf 4362346521) (lf 4362346521)) (node (lf 47834057990151) (lf 119858445107246) (lf 47834057990151) (lf 47834057990151)) (node (lf 9003074085041038983332) (lf 1044940128856637490) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 3293523) (lf 7674755369545411149892) (lf 11476787339)) (node (lf 15637749925) (lf 100065222246416) (lf 15637749925) (lf 15637749925)) (node (lf 50033618231379) (lf 1135012667535769664) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040960209) (lf 1062972122370768988) (lf 16040960209) (lf 16040960209))) (node (node (lf 14161240211) (lf 734172510832263184) (lf 14161240211) (lf 14161240211)) (node (lf 133603213631667) (lf 1134990677303197720) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101255833) (lf 1004418174752014344) (lf 15101255833) (lf 15101255833)) (node (lf 66528440393833) (lf 8560036924712169029644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627467) (lf 1134999476013858856) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 819747496258879528) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 860280998322323492) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 7453367392674450538516) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 8707709972986590625834) (lf 13221798021)) (node (lf 319523) (lf 963886881576763476) (lf 319523) (lf 319523)) (node (lf 58829979607051) (lf 9150539919346505515054) (lf 58829979607051) (lf 58829979607051)) (node (lf 9076870068535266164902) (lf 1062954528037240892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 85771370446980) (lf 3440993) (lf 8707800062571324244042) (lf 85771370446980)) (node (lf 499755) (lf 136349106503696) (lf 499755) (lf 499755)) (node (lf 8929188018558074372242) (lf 123159932829786) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896979) (lf 6125057697579801018376) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108525703317) (lf 954870333050617872) (lf 117108525703317) (lf 117108525703317)) (node (lf 1351829) (lf 7822176177757792567324) (lf 1351829) (lf 1351829)) (node (lf 138003542139083) (lf 1004400582834143244) (lf 138003542139083) (lf 138003542139083)) (node (lf 2040041) (lf 8707709956493916209164) (lf 2040041) (lf 2040041))) (node (node (lf 85835946946058649289785356) (lf 963877534318641198) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559227) (lf 7896071247040891846696) (lf 12953559227) (lf 12953559227)) (node (lf 15101304993) (lf 990896932388569124) (lf 15101304993) (lf 15101304993)) (node (lf 9445859000902036996286) (lf 8707610890496253411364) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 8707809056576439468082) (lf 11208417415)) (node (lf 30239724199943) (lf 6862873421732043227152) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688525) (lf 12214435894) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 1099000917779185732) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 7315365925) (lf 756688305382555672) (lf 7315365925) (lf 7315365925)) (node (lf 16443416787) (lf 9298140914424935563348) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867093) (lf 8560090965708674318344) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 963859940656201752) (lf 12282159251) (lf 12282159251)) (node (lf 12282290327) (lf 7084387479601361141788) (lf 12282290327) (lf 12282290327)) (node (lf 68725718605901) (lf 1062972117002059788) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 8117504218126684389388) (lf 16846250203) (lf 16846250203))) (node (node (lf 6936696433977169445004) (lf 1008913531129298998) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 1134999473396236328) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1004417077253636134) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 7674692301558441803812) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 8707854084876131860516) (lf 1204359)) (node (lf 1826971) (lf 963875879145463872) (lf 1826971) (lf 1826971)) (node (lf 46734412128261) (lf 9150422825756193669166) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 1062972119015325738) (lf 7852564549) (lf 7852564549))) (node (node (lf 756688309946753158) (lf 3391821) (lf 8560226102284798001212) (lf 756688309946753158)) (node (lf 57727112241161) (lf 6862972500923845558288) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 117660629778496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554371817700) (lf 1044957723055947856) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 335889) (lf 864774696439644184) (lf 335889) (lf 335889)) (node (lf 12618104422856248672326) (lf 1004392885984198664) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 6936714439023520940044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1116999920441557020) (lf 1269787) (lf 1269787)) (node (lf 16711491737) (lf 6862972514117985091624) (lf 16711491737) (lf 16711491737)) (node (lf 139103322218709) (lf 945860935041040404) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653533) (lf 8117333085738890510356) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 8707773021182350671910) (lf 2483200005)) (node (lf 10805813401) (lf 13086867532) (lf 10805813401) (lf 10805813401)) (node (lf 127008023044231) (lf 954858784151928878) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 1099000916571226162) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3424599) (lf 9002920942854914785348) (lf 1155085)) (node (lf 1400875) (lf 105562780467216) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 9298140903429819285568) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248919761) (lf 1062977070374420584) (lf 17248919761) (lf 17248919761))) (node (node (lf 15944596496403) (lf 756683906732064784) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466533) (lf 8043735262827291246616) (lf 1466533) (lf 1466533)) (node (lf 1117015867253227672) (lf 1062954524547579912) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1693419988264583272) (lf 7453250294686092181516) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1286173) (lf 837765199141748782) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 7084387486198430908456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 860290893927120932) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 7748542319452104507412) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1543577607) (lf 3309875) (lf 9002893906963499352106) (lf 1543577607)) (node (lf 1368227) (lf 1135023667417153620) (lf 1368227) (lf 1368227)) (node (lf 128657491845314) (lf 8265123225404600696878) (lf 128657491845314) (lf 128657491845314)) (node (lf 1621353597059760168) (lf 1004411581708681284) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 3154239499) (lf 3539297) (lf 9002956974950468698186) (lf 3154239499)) (node (lf 2885984269) (lf 6198808653873847435288) (lf 2885984269) (lf 2885984269)) (node (lf 51132995625029) (lf 119852807864396) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 8117306057544056471560) (lf 16846332147) (lf 16846332147))) (node (node (lf 7822122132367603810436) (lf 1116999919636250640) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16443220133) (lf 9297915703657241051164) (lf 16443220133) (lf 16443220133)) (node (lf 8191345281055680184474) (lf 1004410478438940684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 7674728317161321299980) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 1008913530592428078) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 9298023796645367906344) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 1062954526426628132) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 7453250307880231714852) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122313) (lf 3522881) (lf 7453367414664683094076) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 8264825971336519286800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 864793388271534138) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 990900782491205702) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957257) (lf 3277173) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 6715398552731947221016) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 122606687084582) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250566740) (lf 8560136001704948105224) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429905047) (lf 1135014318682636312) (lf 14429905047) (lf 14429905047)) (node (lf 1581239) (lf 105563585773596) (lf 1581239) (lf 1581239)) (node (lf 68725987057749) (lf 1004392886789505044) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 9003001976861882023948) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 13087752250) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1062954526560845862) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 9002857874867945439268) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 8707745998485074772004) (lf 286725)) (node (lf 221207) (lf 981891933633462330) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 819750794793762862) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 882810541734133802) (lf 1990819) (lf 1990819))) (node (node (lf 9740061023700435124228) (lf 3260741) (lf 8707746011679214305340) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 6420223621556246741008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551661581) (lf 12482871354) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1099000917913403462) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 3424633) (lf 114908697043081) (lf 114908697043081)) (node (lf 96218744414351) (lf 783709903281045528) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416773) (lf 122609103093823) (lf 16443416773) (lf 16443416773)) (node (lf 16712114389) (lf 8560226073697495678984) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330320810210796666888) (lf 878301993364799516) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711688375) (lf 8265006121918684200988) (lf 16711688375) (lf 16711688375)) (node (lf 68725718556749) (lf 1004400583371014164) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727329366077) (lf 7674584206371291693076) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597579) (lf 3375389) (lf 7231889380094826070054) (lf 1597579)) (node (lf 8191210140627507527822) (lf 1135012670153392192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 97926681115943859833552900) (lf 7896071250339426730030) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1004411580500721714) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033287691) (lf 3539279) (lf 9002956967253887303740) (lf 5033287691)) (node (lf 11342766245) (lf 7822203192758487072784) (lf 11342766245) (lf 11342766245)) (node (lf 44535523155985) (lf 105558351380544) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449731119) (lf 1044957723190165586) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570453523) (lf 3506559) (lf 5570453523) (lf 5570453523)) (node (lf 63225878470707) (lf 10201169944) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134423) (lf 1004406080123928584) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 7748371178268217606156) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644171) (lf 864783498371137576) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550665754) (lf 7822203205952626606120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 1044957719029415956) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104127525053) (lf 7305757411287486660628) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 8560090984400371990570) (lf 11074084997)) (node (lf 12953329817) (lf 123158389325900) (lf 12953329817) (lf 12953329817)) (node (lf 1663051) (lf 954858784151945262) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1004413780195098684) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 9003002007648207601732) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 8265006115321614434320) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211795902611) (lf 15033172044) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753462198480) (lf 5460866824533992112136) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 83418980732527781374738436) (lf 837748699420712976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443220147) (lf 6420223628153316507676) (lf 16443220147) (lf 16443220147)) (node (lf 51133398278219) (lf 1004384090159480844) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130793) (lf 7231970430594467725324) (lf 16712130793) (lf 16712130793))) (node (node (lf 33537319477269) (lf 13087653934) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124061) (lf 8264979106917989695528) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695248) (lf 1004411579561197604) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056415) (lf 8707809040083765051412) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 8707854088174666743850) (lf 4765048839)) (node (lf 11342749829) (lf 1117012567442522202) (lf 11342749829) (lf 11342749829)) (node (lf 51132727140427) (lf 7084387493895012302902) (lf 51132727140427) (lf 51132727140427)) (node (lf 15638257833) (lf 990899682979577924) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956871) (lf 3178857) (lf 9003002015344788996178) (lf 9731956871)) (node (lf 499749) (lf 8043483061248158040088) (lf 499749) (lf 499749)) (node (lf 64327135158293) (lf 1008926169741606988) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 8560036922513145774088) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 878297595049787416) (lf 3691175955) (lf 3691175955)) (node (lf 30239992635415) (lf 783712102170083356) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817045) (lf 1004417075508805644) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 9002902897670079692812) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521223348365) (lf 878304194132918326) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 138549740404776) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 1004396186532397094) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 9002776810074652622884) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 8117477209723059650596) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 12885426211) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 9297978763947629002798) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 909832139498405930) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432581) (lf 3293511) (lf 8560181066288524214332) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 92368640737296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 9150539925943575281722) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 1044957722653294666) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1071961176664260774) (lf 8264925054926368129048) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 127558314950719) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 6272559594774731063308) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893321) (lf 13087506460) (lf 10268893321) (lf 10268893321)) (node (lf 2040001) (lf 123155772080156) (lf 2040001) (lf 2040001)) (node (lf 105180088500219139439820828) (lf 882810540257738772) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792889672658288700) (lf 6272640663966070390804) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3522845) (lf 6936777503711955402790) (lf 872488965)) (node (lf 4362346525) (lf 1597518) (lf 4362346525) (lf 4362346525)) (node (lf 125357547602052) (lf 9298023799943902789678) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676901) (lf 945860937054306354) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403029131) (lf 3162451) (lf 9003056046445689634876) (lf 10403029131)) (node (lf 15637749927) (lf 9297942718657935556624) (lf 15637749927) (lf 15637749927)) (node (lf 15101206673) (lf 1135012667535753280) (lf 15101206673) (lf 15101206673)) (node (lf 16040943791) (lf 1044956072647655516) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 1597475) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 138548666662936) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 1004411577682149384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 9002749775282748817420) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 954870334661230632) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 9297942731852075089960) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232471708) (lf 1099000914557960212) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513899808129212) (lf 8560136008302017871892) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 7674692304856976687146) (lf 13221601413)) (node (lf 15101075617) (lf 119859854393422) (lf 15101075617) (lf 15101075617)) (node (lf 58829040082955) (lf 1135002771931119662) (lf 58829040082955) (lf 58829040082955)) (node (lf 16577781959) (lf 1004423675799896124) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 3318163) (lf 9003002008747719229510) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 9664315408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605092909203) (lf 15033172046) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986913395) (lf 8707493781512778776584) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312403) (lf 13087408144) (lf 10537312403) (lf 10537312403)) (node (lf 1548453) (lf 92369446043676) (lf 1548453) (lf 1548453)) (node (lf 104576584825608357357895706) (lf 1004393985764278284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2040053) (lf 7748479264659274694668) (lf 2040053) (lf 2040053))) (node (node (lf 51129237020685) (lf 107214061289518) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140541) (lf 864783492532666408) (lf 8389140541) (lf 8389140541)) (node (lf 12987084341976450596896) (lf 1004417077119418404) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023615) (lf 6936723459416915230756) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 8707709977384637136946) (lf 13355786375)) (node (lf 30239724216359) (lf 1135043458626453624) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 8043645207327418089526) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129425576) (lf 1062957277017636932) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 892989) (lf 6862945483724127797272) (lf 892989) (lf 892989)) (node (lf 64327135043605) (lf 1135043453861691468) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 8117333079141820743688) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 107212584878104) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544503480342) (lf 9150368772665060474908) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398294605) (lf 1044940126306500620) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598971) (lf 8707773006888699510796) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572181645) (lf 954870335600754742) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 1134999473396219944) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1004410480183771174) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 7231970443788607258660) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 8707800041680603316260) (lf 1335429)) (node (lf 1269911) (lf 107215269232704) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 837765193437495342) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1044940128319766570) (lf 7852630117) (lf 7852630117))) (node (node (lf 684626317392527492) (lf 3260747) (lf 8560199080687033729084) (lf 684626317392527492)) (node (lf 57727112241189) (lf 9150341744470226436112) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556295) (lf 12885524544) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590604) (lf 1099000918181838922) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 936836693155217544) (lf 3416479) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 532527) (lf 7084387477402337886232) (lf 532527) (lf 532527)) (node (lf 1761367) (lf 860268901815189512) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 6125057699778824273932) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253525) (lf 963877533110681628) (lf 1253525) (lf 1253525)) (node (lf 12953395353) (lf 963856087936253980) (lf 12953395353) (lf 12953395353)) (node (lf 139103053766869) (lf 909832138022010900) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180253) (lf 6936741465019331723284) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 8707709970787567370278) (lf 1409392645)) (node (lf 6509830169) (lf 15033983072) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 123156980039726) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 1044957721042681906) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3342675) (lf 7748542345840383574084) (lf 11476885643)) (node (lf 128104447385737) (lf 8264961079325340647440) (lf 128104447385737) (lf 128104447385737)) (node (lf 63228026200147) (lf 9298113881832055013440) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040927441) (lf 1098999268176199772) (lf 16040927441) (lf 16040927441))) (node (node (lf 14161436819) (lf 878287698908119056) (lf 14161436819) (lf 14161436819)) (node (lf 133603213598867) (lf 954846689524039704) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101239449) (lf 990896930509520904) (lf 15101239449) (lf 15101239449)) (node (lf 70926621122665) (lf 6936741460621285212172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111115) (lf 1135014319756378152) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8264961092519480180776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 1004396186398179364) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 7748515297854340235284) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7231862348606289805445) (lf 3162419) (lf 9002857878166480322602) (lf 7231862348606289805445)) (node (lf 352291) (lf 981901280086278228) (lf 352291) (lf 352291)) (node (lf 99739700883462732043010058) (lf 9298113871936450363438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 1098983325056270396) (lf 1908841) (lf 1908841))) (node (node (lf 85771571798148) (lf 3473761) (lf 9002947967751213940810) (lf 85771571798148)) (node (lf 352269) (lf 138548129792016) (lf 352269) (lf 352269)) (node (lf 8929206032956583854226) (lf 138553095848026) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 6272631650169745866760) (lf 8255332403) (lf 8255332403))) (node (node (lf 14295441557) (lf 963877532305375248) (lf 14295441557) (lf 14295441557)) (node (lf 2007205) (lf 7895963154052764991516) (lf 2007205) (lf 2007205)) (node (lf 138003542139035) (lf 860290892316508172) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 9002857861673805905932) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 981891932828155950) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 8043645199630836695080) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101206689) (lf 1004423674189283364) (lf 15101206689) (lf 15101206689)) (node (lf 2105473) (lf 6936741473815424745508) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 9003001997752602951730) (lf 13355901063)) (node (lf 56628540203047) (lf 7084234350616960499728) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710733) (lf 123157516910646) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960523) (lf 1004413780866187334) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (node (lf 7315169293) (lf 8264898033328603856920) (lf 7315169293) (lf 7315169293)) (node (lf 14295916693) (lf 8265123247394833252438) (lf 14295916693) (lf 14295916693)) (node (lf 112434676557187077582389332) (lf 7231970428395444469768) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 14429642899) (lf 14429642899)) (node (lf 16577388711) (lf 102265050841116) (lf 16577388711) (lf 16577388711)) (node (lf 51133398229021) (lf 1098983321835044876) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 8707800028486463782924) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117288054694580748428) (lf 1135014320695902262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 9298113868637915480104) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1004418176765280294) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 7748479277853414228004) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 8707908128071660404772) (lf 1335431)) (node (lf 1237135) (lf 981890282822516800) (lf 1237135) (lf 1237135)) (node (lf 11953940565911115702338) (lf 105564793733166) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564517) (lf 1098983323848310826) (lf 7852564517) (lf 7852564517))) (node (node (lf 756688309946753156) (lf 3359055) (lf 8707800054874742849596) (lf 756688309946753156)) (node (lf 2751766537) (lf 7084333429808762830864) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929432590) (lf 119859653066816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1099000918584492112) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (node (lf 532497) (lf 864774696573861912) (lf 532497) (lf 532497)) (node (lf 12618104422856248672278) (lf 1004393985495842824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 7231862344203410636812) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 1135014318951071772) (lf 1946378259) (lf 1946378259)) (node (lf 1116998272919339160) (lf 7084333443002902364200) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 123709890928797) (lf 1004418175557320724) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653501) (lf 8707628896098669903892) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 8560226090190170095654) (lf 4630683653)) (node (lf 10805813393) (lf 116553870311459) (lf 10805813393) (lf 10805813393)) (node (lf 126458200121538) (lf 981880382318805038) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047274535) (lf 882810542942093372) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946296333) (lf 3490135) (lf 8707800059272789360708) (lf 1946296333)) (node (lf 3959808043) (lf 864770298393133072) (lf 3959808043) (lf 3959808043)) (node (lf 102158438002440724053245970) (lf 9298167925027583557696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248886993) (lf 1099005865245966440) (lf 17248886993) (lf 17248886993))) (node (node (lf 46730922074131) (lf 878294295977984016) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466517) (lf 9298113859841822457880) (lf 1466517) (lf 1466517)) (node (lf 136353804877976) (lf 1062972116733624328) (lf 136353804877976) (lf 136353804877976)) (node (lf 1693423836756623464) (lf 8117333081340843999244) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 15944730714125) (lf 878304193596047406) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 102265856147496) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1004406082002976804) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 8117477200926966628372) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 7674755355251759988778) (lf 2617319431)) (node (lf 1400995) (lf 981902379597906006) (lf 1400995) (lf 1400995)) (node (lf 119860392116362) (lf 9150566940944269787182) (lf 119860392116362) (lf 119860392116362)) (node (lf 13282196222757368004648) (lf 1004413780731969604) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5301723147) (lf 3162467) (lf 8707854105766852788298) (lf 5301723147)) (node (lf 7315218469) (lf 6420169582758764707864) (lf 7315218469) (lf 7315218469)) (node (lf 64327672045651) (lf 963886874261880908) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 8560027915313891016712) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 1134996725959720976) (lf 1237015) (lf 1237015)) (node (lf 16443220117) (lf 6715398554930970476572) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675162) (lf 891817738975625228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 7748515293456293724172) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 1116988376039227438) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 11274911784) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 1062972118612672548) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 7674611236765148987428) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 7674728343549600366652) (lf 13745036271623)) (node (lf 100617059377319) (lf 6198808649475800924176) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132727140365) (lf 7822284280641524072506) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040960235) (lf 1004423676470984774) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 3309941) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449468971) (lf 6862972505321892069400) (lf 7449468971) (lf 7449468971)) (node (lf 134704470319253) (lf 105014769737770) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 8707709954294892953608) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026202252887867526) (lf 756694358065217564) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499305) (lf 864776895462899740) (lf 1499305) (lf 1499305)) (node (lf 53332555767837) (lf 1004393986301149204) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084829) (lf 9003074034455920082956) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8117414157133615890572) (lf 107214866579514) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806492703664705601568) (lf 9298167911833444024360) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 1062972118746890278) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 7453367401470543560740) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p31840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97c168444588261112221c413088510fe209843e8883104c2204461882a1182231c41508c5135e20b84d68ac716f42b1455f8b7a157a2aec5bd0ab915862de8560a1f7105487d45d98b7617628f7c41323dd4706317917089a3105c26851a184be4682304c6092381461612091849133013c44c46cb84ba1b2a289c0530a25484608a80710515483e0c4882191aa1936484882086230a1c146864d0621483611287d4906720cc105520b807e1092904c14b231e1092903c11f2389481643388bf91b622fa432c90910c9480e35686c2a403091408a51ff8df247f621291fb911223fa8fcc11d238947de1208404a3eb091c20251f3903223fa219c62d086547c634c869b0c153b3e0db8ece86171f541858226a3df01e43298444a3db03b4075802a884b102421251eb803217cc06b51e98bf60084145503b8b661f8c2e54f958eda166c3d64f939f263e54277903a9f27139c2718f92a3cf0fec0749122a3cb096c02391b523c717b406b51e184b619248bb80110519477e11783c3117706840ec42038fbe16dc8ec84b511862314490891711a222ec2e582030a3d4776311866ea3b71f7c2bf91cd046223740ec882f90fe20ba8ecc1a90ece12d42a651d78ede0eda2e7c5b30b9d10c60248430a3ab16fc2dd8538a3a7192433751d18d561aa430551cf91aa241e4848906a39b16cc118857f0b95472e23784871ee14636319918ca3933f2c86384e521cd471e3dd87c30f514716204803f0292463c21250a79b5e3ab42728e749f673ecc85384e52111470e20a868f0c1547062fd802105190ee61fb83b8a37f011c0368094a37b015421951bb825e135a8dcd1b3236946de2df85bb0a7946d6036828c89a316f42df84d0a367194432687d48653096419444d5882e04bc26a51b18ede0ee28acc7e722b146be20b84d4a35b23b4406c8cf101946ae0228195013546a6209864708853d9e7b38f7109223de2859d0b3217a124486051a784ba192414443bb87ee0eea8d2c3f70ede0eea8d1c1af03f5468634780b9059d0c4e1fd83129e873d0c79b82d91ea93d0e17782d51e8543f617690fca33f184c32f519b8d621abc3054421881210828ccd19923363d842378f7aa33746648cd846d1ec546763098424a33711cc8cccf6f1eda120c7ad519788fe11f423590b8a32b11d423890c4a32718642134889919e222240cc8cf103146462048485039e44d48aa918f9116206e439881aa31b015406b518b8c4619248b251898fea093c202518781d2044a8c2c3e523071fac20251818fba0ffa8bfc24b08091f968b287e50fa9215e20985bf088909ae126826a822f243c42b4111822e0844088517da2fa187c30d90cca2fb401c30b9008a2f704dc26c436d87e20db2042c035084602148bcc80b110545de31480d6a2eb00d421151738c5245c602680d6a2df02cc22f516d836206b422f516b8b7e05d48b4c02b0356089a8b3c8d31053245c41451658ed61da430550d5849609ae074811481af096c13540d381a6004c06b428b84ba0a2a85fc0b308c13da67b490bf22ca42d27b4cf6908e211bc7bb4f69a1aa121c7b4516588ee11bc7ae51638166118a8b0c7710992157a8afc87b11b3236c46c515d809604a401543a78ece06a41d3515b87ee1ddc8acc6a90fa9455e2de83f70ef21f52217c053085d07fe074824b021907f60fe820d03fd4556277811d0295454e30a8264a2a31904033843aa29f021c41f880b9222202a8a6c6ad0d8d452e0309149830202228a3c76f0fa945163f387a8a28722e4490881ca2831e9c1f4513f8be617b4221513d8f0a13b437d513b819a07840f3822691e7240447951398f0e1bea449c893121e220289bc027002610ba89ac61d007e13bc21351338d721acc3ea513189ce047c0a5512f8462082c2e5883112422342896c14b2257210440bc8f5102d1d0e3a1874b0fa944a60b28719031a1cfc893c82311b6242a892c6850c16009c16751238d5a0c4a890c3f102c61c6c1b7873f10c224844814ecf8eda157a3a8c75105d60ba476747519d920bc4770409f8162033204ec09f002202723a2c7450ea21f5288bc415222d1b2e32482af06ea01d414646c58d8a1ef436551178d1e02e4230412b8eee0eda094c12b0252089a423d117108d447e1fd8310a23b0b8c7f0511b82ea089a447c8cf111d223648788928ff31fe44464007800e000431f827aa233223488bc90f11cd144e2088512916705cc1134801900222ca004c009000223a631e84388ffb1ff4474485b9002216a88ac4110a1210b242cc4110c6610ba424c84912222162889c9111091144e318851291331044313842e8a27144c218430d87f60c32402c80511313e167c283511fdd4446284910f882210c2886c90f108d05ee208842e82f318fc32f417582ee05ec015416f82f205d4015416d82de05b4015440587ea1012885c76d0362157a884c6c70c461b221ebc3d704821012883c86b1242244a882c08d012200aa881c2eb05d20b4c7a1510184ba0c1c16450ffa0420bc479750fd85e20b5c82a50fb835a06c423150f9882a104487c9099090e41f287cc47708e2421a87bc25d0bf20cd414750f58f821ee40d783b8a1e71f043df90f180e201d41134ed1809e10ca763d0f11d8e00bc0198f0c9d8f43c476880391d8d43c60188037007a3b22877c23b07fd) (ReplayFast.packedGroup 6 0x4b3a96ac3e323054b4e1be831125a3004400d80d4a59f480c157866ea59b19ac36252cb87ee06bc11352c98b2a1762963c7b90ee61ddc884860aa55305ac95452c581624b0e34282cca5830b3405a80b1022546961ef91a4a57f12942558acea54706843b3856d07524a8c0ed52bd81da0a1418952bb80860332035c5b302ca01ac2e752b9902219340c352b780be09f295ac68d059d4ace3ae8790905720ac0ef48d7893a228e45188d682a306ac0a881f6a56315f411b92afa42a462c3c751918fb64642956d1ed0625157620b84150ab94aae0d781f8a5531c741b648a79062229a953c7f50bb14a9648e81daa54720b4437524783421d7c92381daa543193440850139eea0ba4809529f8346153293ad27508b5499e1219266a53b013c219527d87ee49f294dd18b24294a6610c8114a52f012421652959052076a949c0d9100d4a460a181d6a51f495c212523b8fd248ea8bfc7f322fd4a360d581ad22094a2e065916aa51304ec0c45269834249a2943c1ab035a00aa942c1b3044d49a61e59268a307092c8c15283918a22828d2c1af23494a0639387d4a4ff1124353849ca4fb1dcc1dc86e58dca1f5293dc24124f31fcc20252778cbe1ff441f5275900a20da939c1a10786076a938c5850fb61732937c7eb23e949b63e283baa4d70684934c75f0751499e3f885d8a4cb1a1416548b38b7e22ca931c7f30d91498615f83a8a4bf238445e85209043173c410818ca4bb013c21646af861a0c4c35782cea4b7076c41488d30b9149661329257908a222a92ac7670892153a90dc3ff2436063224fc0e3093d494e3bc8562a4a3158c2b084c30b5d493e122810ca49b012c06743378ee606cc19b83bc905720ac3268188a497230c4135249905220ca923c791123b20bc48e524583521d9c1d452438352153a145c06d051549063ed85810d2a46468c885cca47f1924145523d8336027291dc2430b42176291cc1b10ac148de3ae854ea46b21cc48d5233847a05540fb523190f623642e7522f81d2447a916d16703b548ae0d181daa45303a48dc5227a2be1732912c1a103b5488e05980d4a443076c90fd1670b99487641681daa437208c43d521980d202628ecc1a30eba12d42a651b98d5a447a8cec801110d46563ae854ca32723d447251918f22462e47a88d2a30323d43c85175911220da035c80711a101a6034806b044d45664018836a2ab082c47151538c3a47fa89ec8f10bd544ee3ed8585242944be356830ea24b23d43c950ef8c9a0632185c3fb061524a6025913a924f16cc897431184ba0c42101c7190405249612e91b8810b102404245cb8fbe172a491c25f2249248630b913c923f187c89c49178b6a476248ac4772329244601a919c8ed71dac8ac490f84ba462a484c3ed23012406204919291fb10248ba48f7807e4642474c7f30d8d236e20588e8919f094c8a948c9807e45522e6c5b30b9910de20584368877102c21d436f87e20dba13ec25504f909ee12a827a84f3095413c4459881a11621b5c3f106d50c161f9830484cb094c132432b84b20caa43fc3ed21dd0ffe1f683fe88471024211441f8812107a213c409084d12fe20784be8873102c21c44bd881e12f22a7c5b50a9d12762dc849c906321fc418487d90fe21f2438c87f10e121a643f8868904b21fc412420b91b6082a416c8db1059229646d88a490e7236c464482391b6208a007c873001d21164398844902721cc409480f90e6203a42fc87310bd200e4678802916b233c45a40ab91ee02aa451c8f7114522f648488bc91eb245c48a48c5922e231244ec917113921b648b886c909b245c42648df9242237a403c921100d230e49088c29173248445c489f9242227a435c92110d52186490886091e323d447e48cd91ea2332455c9011155225648088949153244445448539222214a41dc90f10751fde48787f6915f243c45747b792521eda472c9230f6d238e49387b691c324943db48df923e1eda33ec8f10cf917ae47085ea9077237c2f5483991ca17aa41bc8e30bd5082e41c820a906b20dc10548319076082a408c8350415201e418820a81572044055400f900e003a401c803001d1ffe3ff800e8ff71fec00747f78fee003a90bc0530a1e443a1d4c3ef075115462da85508a9b16d42a6451d8b6e147228fc5b70a3d14862db8520894316e4250449f8b72127a22bc40d08ad116e206845a8983103c26052158b66172a2e3c5b30b8d17262d985c8886710442194ecf8b7a3b3a81dc23b2075479615491e4a3c30aac8f051d787ee475a218c411086146fe15491bea36b09748da4ed188223b428dec4112379470e12f91c2a3630fdc8d851bb882e46ea8c3c24b230d45b620a916ca2df10548b7517b8dd645ea8b1c41522c544d62049134a27f01bc89f43a787de0e9a85fc415217d45462059150885f104421751618b7a4582891c3fb2245484e027817aa223189c888412b87ee04aa885c59b221544560299114861f0fec18742c984be0b22166c25f05990b2e12f82ca8ab716f42ad442d882210b2215c4110855117e20a845e88bb105422e437b87f20dea1dec3f707790ede1fb83b6876b0fdc1da428d84ba0a32144c25d05110a3e12e828e859f097c1675101816a440226cc41709b1134e20b84d2850f0974143452f8b7e14ba1ebc3f707ad0ce6130833885a3)) (q (ReplayFast.packedGroup 6 0x17e40c09376a6f3370495f8dd923f24cec6e28dd90c7a4da468d80610876145c0cb853e889723b4444937d1af6112c6ea83591bc213a4212841f007611b46a48dc926af1a0c85f444b9bb223b4444937d1af6239c22583591bc1112e99d8dc50c7a1024225891126f1112e3fc840909c6374409b812f1b720964369883b0896108c47e802d0076346c6a48195237707bc0ae444ba67637141fc83fb26ae0a3c2fc84d52376145c2a98437089637229abc67100b2006c21c844b26ad4df601f842509ca13bc2758dd11bc2375436f937b8c564d363d08710a3f34cec6e291f905224d349bcd3691a354dde1fb83f9238a046408e83391b7147e626d934126ea36e40c0815723f235ea9a6c63d09b610249a6537587f20fd41cf52bfa67637146ec83f907f61ccc1ca93690726346c1438289268200d4008801b003a17dc2fc8db9257e136c38384251bc2221c36988f10df14afe1fb83fb05a236d412c80610c7a10249ba88810ff210ec28b8461235e37246e8867b257d4dd6204891111fa4dd43a78de0a6eb13a427184ef1baa37446bd84d702ba154c0f78dc908e235229b9c06d051e4dc62fb869ca6df13bc8fc536b80824dac132536d80c202229b5c83f0ffa4c7a9b4c2ad26214d9e9478264a6830fdc1fc83fb050e0a2400e9340a6cb13949475363807e3a042124ebb80823aea9b0c88908494d7e05882d0a6bb0b4c70d4d2da6760fe41fd86370c7a0a3c0368d2ca6b7210c4448422a6b31f4c3e086c2a6af11846e453559d02108a9a9c033269f3a44467534d92223a067408882a67f00cc75dc8cf0c7a3a4641f8e818ffa197269ec8bf11c531d601988ce8ceb353499d8c750c1a18cc31386310c5a0fec1fc85ed05120a44147806d07ee17bc00d82d10be2007419c8d3d002210b474886751b8a3a0416f8e0a9d23376475d82df1c2d19d61fb83fb05a219d46da8e1f1c3614242808033269a360470988cf262e248233ac63d0816095c7488de11bba4d342848675107635ec9a7933e9d2300cc748935185be3b0a748c2570c7a102c9a688cf107a20ec33d867508c23a429a7c8f912414d3636986d109e638ba69ecd3d1a360b7c690534b8cea20ea9a4c01102f54d0e40c814aa67b19ec22c4d63802a443a63ad3431ac60fdc1f5821304360fe41fd83f5085e484c2158501267a07dc64b8c87186231d46628b8b198205ac0d4822f1ade219c96953478a8e2e4a9a1d34308554d162488ad8a687358c6a6933b04421f3c279852f19854d062fc83389ac735342158d6302f5383e30a9277119d35be2dc80e30415358e99d83f707f20fec0088013002a00b4029804900aa013c143828f052217dc2fc86370c920b4419c8d631ade382c16e8dc49adf0fdc1fd82d11ade35ec16e8d809adf0fdc1fd82d11ade346c16e8d209adf0fdc1fd82d1267a118c6b7847501464cfc129806108160fdc1fc83391c1e1fe43fb843b023e047428b84d91c5d4cfe2808dd49ac70fdc1fd82d108c2358a95fc6d91075383e40480c3010d35be70782dd1b91358e6b78d451abe354c6b18d131a9235442058259023a018405488cf1006210a667d2bf199e129c569533d8f92086c27985010abd4cee1fc83fb2673194c03c828ea66f1a0c8b153358c4e485a999c55322c511160378444a6631e9c997c1f307d14cb60f983f707ea4ca63d283e89bd706f49944de58c624cb26d8c501086535366f58db11bca37ac6d8932524ca3532993c04f264d4cb62868ed0826f0fdc1fc81370dd60ce2995c62726294ca63be83e89bcb0b4c6f2511180a64442993c62302f54c961fb83fb264537f602a8633221d37ae1a78deb1bfa499416a8de4a4cb0fdc1fd92649bfb37ac1778dfca64702c416453218c7a018421d512b807a05248958264a63f18f48cf531d8a46135298dc64708894c6636c8127097d4c5e47888409a9b37f417b8d4ca62b01240bd53138da61be2902d2050a414c461fc83fb00da0a1a987c3ef0ebe237a986c86110e9133e2fc8443099d4c2e12f825d061d133e267852ea61312d4224856f21b11ba63f6866d0d851b9637486e48f231d7c3c853078ba212c2982c0c1045a076a981c7f1049a12bc2ec5301900217aa97fc71902ca148246bc23901b6235c2e752fda2f21082957c1b90ef2157a0d6c7db255d06ae07280e70055022e0d681ab011e022c01552a7849e4a9a97dc5690892129486952d38e3a05ac1b752cf87a60afc93541ff84960fd407481ff259e447c18687bd080a0f841c592d2a5f316140ed52f782ca1c6428f52f59ff60a7c77f52cf871e4b3a979c6210849491e1e5924699d315ac67452cf83fe02c496752f18b9e21a6976886911b94576058825f22b94bbe11881a30ada48b69169214a54708c495141ff871607fa976c1630e360dba975c75d253d4ba60be852e95d715ac57552e78eba4642972c23703194b8e38c873aa5c3058c96b4135a332245485c848721bd04ce09a8133044d4b7e3af9240a5bb130c2a04b998b02160c2b48b98a5b7012404d4bc185e240720ffc7f303fd1ac65f78bc124d62d420ffc24b01d207fc358840507aa0e341be92db062601b48da85f7059e004c04d52db81d20c2435792d98026006c04d52d78fbe208611b88208d63447c18686b107160df48da52cf81d21fcc8bf912307aa0b3c2fb85ef0d0a) (ReplayFast.packedGroup 6 0x3732699cdc90efa00fc14483fb102e20040a584c1037a15e46ea85ab0ba2373417e84651861345e204828904aa221c2f591350c6e18fc237860b1bb2188c6ee4d11807e138c47f8819123f052c0de80d4868b04dc6e884e30da217fc2f8935b1b6a247c6ee83451a221bec47c88af098215148b18dc90a8e375434e87a705aa36f2688c5ff0be21df434e43459cd635ec1a28dbd0bfe4d6c16a8db4923f17fc9ad8db5123e39ac688491f8bfe4d6c6da891f1a2335ec1a282e31b79247e2ff81371ba2138c368891f11fe1bec3be8d10923f1b4448f4d1187ee0fd43c3878519f336f49978dd4923f139445a8889098244d42a2846f22c637222f0c0a70bc2187430b8dc11cde0d0c9328e3f0d9f0b5470345e1814e04dc1fb83f90d9e186448f86e106720d2c1a681191ba217846bd491f9bc23b0c1a192651cae0b5470f45e189ca00fc30986190c1a177c2f0828904aa0fdc1fc86e1067200741a3834b1b7a37646a48ddd1cc636d448f8815115e12fc26085170a8a4cdc6e480a90fee019c98d8dc4923f052c0e893831ba91b3e6e0834b1ce5029e05386210c3e186c6ad8e731cde0d1c7318e78814f247c19f8e0b1a2e1b3c9b28e0b067e247c68b86cf1a8a04dc6b48cf900824dcc05346cf826e0a249c486cf1d4a34cc1498d110082029a699c3411d7d1b3e3aa86ce9a5b4dcc13246cf8d9e13942778e7d1a17008c00a80d08d9f0d04367833b1a991b3e020813706460a241fb83eb07f24d9c2f286cd0da21b3c19c8d0b002a046400e833b1c924e1414882b904ca34cc41e884300be443440c827d04f605240a5816306da0c040c281c11a594e16020828907f20fd41cf81810292205c04c88411a660a541325367808204dc14483f907ea4d9c1cf818106760a4c1fb83f504ca4e1442188411c922064478814d0df60f2c1e88bbca6cf01041489366a7134c941698d80a70f008c06a537f8f4e1a729bec2e71aad345e705833f123e4dcc0208d1726fe4df42779366a70b099441e88af023e029c36885b7097d4df61a080ef026e0a247558d4109ca4df29bfd37f1a2d4e0e3d0874d0a061c429bfc041026e0d049c08d111d4a3afc053c0a704c9345e6d2937f1a2e4e0615c83f907ea066c3aa839ea6ff04dc6ce83411b5a138c077828926fb017c6af537385260a22705ce0b1ab5029e36884e7023e103c144825507d620f44218841115e206447884bf098244c40a486f90df61c640b2875d0af2068c11587d90e7e44a4485805f10e6082c3fb80a70a9d44e627386d12271382e9928e0aa6bf0a4c132535b87ee0fec9af491f867e247c09b935b1b3a4a3c27183411b594a3e0208289052e4a3c467535b923e01041448297119e210c444935b26d313bc2125365868235da9adc04105120a5c467813726ca0d04755491f9ab60a2414b891f119e00f46c79325068a39e248fcd5b108223c49ad8e6f123e0d04739535b9c16398e1fb83fb0d0a4d7a48fc1371cc61b4419d833f1c7e363c273891ea69b151c22d5341810e46b432e533b80da4afa93bc733073d478e08f81489a9b0b9c72b42dda6b60992144cd4d05ba0a228d3c1ed01a93a162e881f89cfb0fdc1fc813706721b847554e6b823a047c6dc81371ba1396e39986f89abf00d42129179010d34de020936685bb0fe41fd82af234d0a266a6828905b934a627a91ae8ceb06048e2444b911e20da144c2a707f20fec143801107f20fec8f1828885bb19d416e844b0c2a184c6e0444b9cd618846ec42dd8cea35349ac844b05ba34a2696c865102134a693282d31c2d0b766a6867508964d646968d4d0cea1ccc1fc83fb26d20e4c144863705ba34a4151927718e90b7602082dd04ca20fc3fe919e9a5b353433a844b26b234dc72d840900820b741328843107e203444487fd1a5a244426d84ef09d2197499d83f907f618dc31e8289051e364c73e83910022016400e815d010e03d40f78d5e9a5b4d6422582dd1a5a344e020934e85bb0fe41fd829105460a1c14493110022006c2f685f707ee0fec1688d2105b6349416e869d1a260f9c06a4e5b8cea4994705c2d31c0d34de6a6867508964d641fc83fb1a6e136c7058041084a222c422826505220a8c14493110bda17dc6a0870d0d39382e33a8d4d1ce618ac3868e0b05220a8c9888d289c17353499d86751cb618f474883f907f6099401993731a5134de6a6867508964d6469b8e0b11de21141328041007a39cc6c7926506be39e670382db1c7d34de1fc83fb07ea0a44151828926224d046a085ed0bf234a46918359073e1c4468b81810f42047469b84eb2389382e6a686752676382c9bc8e5a9c870b6c7034e0b9a9a19d42259359267601041328843111210949bc8e8524ca382c73c8d9306be0b6c7214e798c5613942758e791cfa1b7c9a653798c7a19729bac3f707f204b419c52bf808a065404b51f982ca4b8c68dd1270311112e9ac8dc11bb24afc8fc844b1a361fe4440937d1af64de40cb9374a6f34cec6e293778c7a4dfa68dd3591b824afc6ec91f908964cec6e2863d26f235ec68d8dd509d64dfc9bb4d1ba6b2370495f8dd923f2112c99d8dc50c7a0fe41fd8d1b1bc218ac3d087110bf20a249bfc2910cb9346e9bc8d7b1b824afc6ec91f92676371431e84ef26d2346c030843b0a2e4ddc1c8853ea6ef0fe41fd828926ea))) (q (q (ReplayFast.packedGroup 6 0x32460518475269922d645a885c991f12fc005843a98eb12cc2b28c74991b07348984c8b8eda156a63ac55b0a8e11d46704c698d0a1a725bdc68308c12de6347846293a30e4c2a149218a861c8c3f687d4923f16940d885ae916f06c42b147238a861c8c29d483587420b3a3fdc2a318e91d3615188ce8e1718f403084388aa744e40e688ff103244c2227c371051909d688987fa84e722dc0e3c81b0291070638587aa81bb1cbc97440aba33a109a053c063014e02ac06e81c106c64df422786210082136c0e38d8b1a5a047441e8843115e2064444814b084e136c27a85031c9209cc72641c7808218846968843103220f4422844f038e1c3408b840909b60fec1fa811d0296074428184f51d421b64195832907460f2c1e18e1304ea30ba227c621008236147108d2d1086206422781d10aa51786478832b11920f2c37d45538a0638c2227c4db0296047c27a8e2e84e715dc1a241c180c602ac26d80a704e6354c6a281c10e9909ce03180dd0c42010405584db014e0a24139938907d6154c718844f1c6a4e04691829504ca210c444842708f21aec715455386a64c940e082d31c3d0296052873a838304740e0828887d70fdc1fa933084e70bac992935c81bb02ac26d8063014e388c6ad8d8f01ba047414483531ce6070636982930aa503766c7803d1c7e0704696861b01ba39ba0e0ce3f1c46363c08e803d09b6210c40c814b03a2399c2818362815702ac13981c11b1d0b7e30f86d304ca0ca408b883c8383018c0e08d5b05be0d4c73942dfa64a381c2768e6703e613b473383f707ea0fa43d382df1cdd07066ad81c1014e388c6ad83eb264a381c08e83f707f630641a983271ce6187c1fd89d107ee306401e82890aa60b0c160827083834c940e08e068aa700f430f85e104c90fae99283eb1c0d09ce0558063014e154c6a2891f0e9a029c6a9811d0c42010441a828884e30954138827322b1247e277874d86a635da2a9c3f707ea247c2a98d8509d613bc71889211c75154e48f8b7916f6154c27584e909ba36946d68d9d0c4a1b7c3a687110f460b7c6d44553923e2de45bd8c8b09ca13bc2a98eb71d5e3a8431286df0e9a31a4388455389de139408e8b790c420104204828904aa4dcc132883d06a63afc75593811a82017c3fb80a91d2a154c8b74c8b851236849968dad0526138c6ce8289191e18dc3208d930a4610fa5bdc289052e18fc5bd8c8d1b42322c647c6210082102414482550da6138c1328d9d107a20ec338867b2666365a646c4e919170d4c6d64b7b89d613bc5bd81f306a63ada5bdc3f707ea0fa45bd87a518d31e8c16f8eb296f70fd41fb83e91d6e1e9c9a84b79a64a0fdc1fa8d8109d613bc7098e1f124307cc994491fa64a0b4c6c093251c060474310804105120d4c70f88358da64d7c2f0c3f707ea210c420881911e2052c6f586fa889f188494743eb87ee0fe41fd8c69057e30221a2c1270db21302055c0630156355c1a293251c090d161a282df1ca90da66b788e2868b398c1698e048157018c055834484eb0a2412a83f707f609dc13a88390fee19c405082d0868b0b6c17a8d5124ca35ca055c063014e02ac1a24367a64a381a1a2c0dd05ea39ba06ece631c8502ae1b180ab05b64c9470140ab8dde02ac06e81c785b64c946c041c185fa0a2206ec2db09d6139417a93251c363844709862b0dbe1e843a787108157188402082890bc20d149af811d08120a2412a83eb07f20fec1fa883d10862064444814b084e071c0e081d106d20f0c6368c2506ce0c9c13b827510761fdc338844f01ba4d6c0558cff10690da608b828904aa0fdc1f583f907f60fd46348c1918fe0cac1b3836904ea09bc1e886d90dae1fdc5e18c9101ba0e4c64787e10e76249c4858c8d10e6082c2a68d0d0b26322a1a2c28907ee0fec1a245e185120fdc1fd93251b020d161d1891e814b21f44864063814e37046a48063014904de6498c950ada2dea052cdb9026e35ec1a283591bc2178430e8dbd014a049c6e88dbd074613dc14483f707f6247e17e8c18814b0e8c369832b022e23e405245e18096136c27184e91ba2375409781972375029637d877d0f1237540f780a4826f36f46dc8213043604ec1b18137037a07e43a78503264a36d41718ddd0f42178242fc32b10be20e22f0c03f023a398c3158db50e220e8c36686df0656374442e84e5268504de6de813709d637549928db507460b8c05287a11bb904de6de83f707ea4c946da83a3014a1c345bc83cd18fd02961fb83f5014a2dec1e78b74814b0fdc1fa83cd07a63212031c0a71b8236e409b83f707ea0d441a98d7b1bc2047401f86d3014a23fc40c814b037a018c1f440a58c3a00fc1fb83f50df61df41f481bd2411018e6f086d30c3a00fc3be91fd0df5003e12a80a500c6003a09bc35106a635ec2778de0814f029c19e81370682378209bc0a7067a352409b8345a64a36d209bc0a7026e0cf46e886d10bc235246e084e3068a4dd46bd83f707f20ce400a8119004600fc01482611a2e24846ee93370a8a130445b881b123d24860538137067a374436885e11a923704271834526ea35ec1fb83f90672005408c80231a221bec3be83f52272248467c4d179ba2138c3688d110df60af4204828904aa1f243e9821b1b92158c33d8d33110e17ac68b91350c7e1a442328dd90d76) (ReplayFast.packedGroup 6 0x34cc71b8da7002a046436685f11d8213f475884ed221e39b430e91c489fb16ec2de929d1b9216942d38e6d0efa06f430e86fb23e623220a6c0511ae23af42dd85bd11ee3b0436884fd1d624a742d285a71cda1df40de81ef0c3a138c6d3803f1682053227ec8f71d823af46cb8e8f0b7a151c26f85110c5a13f247bcebd1aa623dc7584d538b7616f46a948f79d7a18ac6cb8e8f0a8e144427084dd1af2369a288c0511ae2365c74785bd242613f6670846d1cd9014675e8d971d1e16f402884fd1d6211d42888e6d11ee34cc753854709ba338247bc8f709ea3a9a47bc4fd0a163ac46cb8e8f0a8e051405e821d246616f46d387af839e2e32288c50709fa18ac6cb8e8f1d6211d405e85bf042a08742de910f0a2600546d381f709a6073c9a38ea689fb1e842818d8483e31e842dd85bd0a221692028cebd1d8213f475887af11ee17847538dd51cda138c6cb8e8f00a2376c30f803903e237026eac62d242d3706238842683e3187c2f08ea70da216ec2de888711e21bec179877d03e2394a028c5e11d4e1b446cb8e8f028a16ec2de8051086639b4238803b0c3a138c213888711e21bec3be81530b5123de28287af9ba2369c6e088f70f5d374605e8dcd8b76085410e85bd0b4e35140fa4dc98b7e16f426d84ef09ce39b47538433002a134a6e2c4f123c63a9a6e0cd971d1e11c47368c758c5a140421548f78b7616f40de81cd0b561e9c72944fd91ee00dc01d8da709fa39b247bcec1028a23dc27e8c751d4e055c2f04c75828a055c6cb8e8f1d8239b42748c7489fb365c76084fd1d4e142426f8e8f18eb1f1c63a44fd89fa178247bcda711ee39b46e082e91bb523de27681cf1b2e3a3c23a88f7226a38dc4458da910363a9c08f81469b8305141c8918c9b7316fc2de845f08ba008c2ff84d8838f071c4454d858b7616f42d24b798b7a2d0e05c8b78966b353475e4b318efa16aa28cc51b0a32126424b915495cb178475347af89b6141428084f10a06369c7368ea71d8200fc89a811f1b0905162de81450b761ebc3be85ab037a169426d85bf0a0a140427885031b4e39b47538ec1007e187408f86d1028e206447f8ae39cb6150242cc05510b11ebe0a287af1d7a2cc45718b3915c92b8e59887af028a1f1c3df8b3515c6140c3d54ae3828a2cc459a87a50a0a2b8c6d34b318f5e051466187c70f7e16ec2de85a70b4a2d0c5998b31096a3a9c26886df168b0f9c3d54b438b7616f42d285a71d7a1f1c3df8b391cda2cfc74784771ae207cc6f287aa967f16f422f845d002617bc8874b399ad611bc74740e181be03843fb4ae7920e1cfa3d7c7af028a16f45738b430f423b0488a85051cda178459e84e31d4d2b9e6a68e8f0f5e05142828cc30bc22cfc25a8ea68f5f16f46a68e8f0f5e2d0c59c844916691ebe6d38d4d1d1e05142de87a10f4e3b043d78ae7253a39b42778b3d167f2cc42248b3695cf3b040a284db0a0213c47368ea7007e187408f86d116892b8e26d8ec1028a2b8c572c5011cd92b8e2df85bd007e187489a888b110e206c47881490df6046408f86cd09b23a9a3d7ce531b4e085410e85bd1ae207d40e68ae315ce11245724145828a3ac42dd85bd0f5e2bac10a821d167e0d640fc4b3f86a605160a28da71d823ac42dd85bd0f5e2bac0ad83510bc2394c753878909be2cfa0a2cec11d6216ec2de87af15d606f410a821d027613b40fc833b069e0f8471b8ddb023a1b4c01e861f028a205440b8819022e210447f832904ca1be41b2829124ed36b62dd85bf0e6615026d4c5bf0b7a35ea6d2c485084d36862dd85bf0a811ebe75887c70f7e1ebc6d28da10f5936963be833b0f460d441a78e371d82369c6ed811d0da613b430f803d168b05245a0d1f30df51ebe3e387bf0f5e0d4c3d44aeb95d62d145a0858516852d162b68579168936862dd85bf0e1a1c1429e4d9d87ce1eb26cbc5bd22de445c6a68d711c320b9475e4d85a31e051a661cd850b7e330a6c9cd8f0d8536166c285bf199936166c28e8f0b7e16f42248cd29b1f089410a862d262a484c0864d8b8fa21efc3614d858b7a117422f8d6b0bde004c0bd8e6c9af3144c7364d6b8b7a45bc6a68d71090e3af26acc4ef09ca3b046998ea69aab110421f80110bda05ea097c12f09b1354e3d085a48bc316fc2de8d5482f335c46a98d590c2605e402085e11a9505e60bc8d709ad3136c27784e51af235ac699c6df09a105e66b48d531ab2184c2dd85bf042a08742de85e11a960994421883f11121ff4211842502f2136c3998d4d0a7a34cc0cb8d6d1b0307d42d34d699aa6356430985e11ad1355609784d28bc30d541ab833d1a8e35e46aa803f09de1b4c08e84251102222c4438117103617826bdc41722f5354e6a9834f1ad30a846a541f183e216a26a9cd690c2636046bd8d529b0335a430984231af7222c422834f04ca352a6bbc8831ae71ff49bc4d619ac247bc6a74d69808200fc6a5835b1a8d354e6a68d331ada351426d8505084a00fc6a34d4d8b7a3526341845c9a8b16ec2de87a70b493506037844082f3184c2df931f1ac247bc0bc8d4e9a6711b42428d649a5b1f6c3c94d298dae1d7c1954d238b021cec8e792149a2f16cc2be86f50b96473c39d4d1187ba46c2575cae715d62ba2686c7e7228d33fe0998d2899f30a9432e4c9580ce09ea649c649089d)) (q (ReplayFast.packedGroup 6 0x137c2a386d10c2210346488897100a23c440088370dee12f426086390c7618f43bf878302d2497a66fc61119be0d247124cdf89be1b441a288af11f21be20c9c0450326336e1568b3180da026a51fc5bf1c0247bc743412f8b7e16f409740398072014e6ac8ea280733a3442b8039000a3ae402985091cd211c430884db084e221c47886d11cb61c1e2dd85bf0867065c2a0405380761424734403980a600ec01780391cd234e46eb86330861014e75c85e11d461b4400286111d1a028c51f8d8100a639a427184710b7e16f466f8ce119b6109c25d84510e0e2202029c053086528fe051840d1d72001475a84770bc23a8c30885bf0b7a44545988e691a72138c47e8cdf19c228fc69d88808a9b065c2a64d8184a609646eb83491c6535c62df863f0c7a35ae6fc91ef1cfd215e42b85de9a7712ec3fb8d291cfe01845988d389a5301642df84408e0f223420684590fee20ec02c84350e0d2cc62dd85bf032a14ea42bc50b10ae0bb46c6485786ba0ba46be43458a8e0d12383c63710ae39fa028c7a318d100160288b31000a16ec2df81810e0e150259cc5bd22dd2b962de8cdc95c737942dd8215043a16f42898d8089fb1e942d241cf80ce190421c40518b7616fc2de8ec100a2073c7368d6b0c3a2ce47478ebd08da11c47588d7115c62b942d385a5037a07bc3be8da7007e2d04753841722f6134471b86cd09f92d063688b4122612b8e0e78e6d00a235ac747846d1d623b0430e8005030216ec2df84db09e23a9c3688ae3039e39b46948d3b1d8200d426d861d23f934a60e78e6d00a235ac74784651d3a16ec2388d711023041c25841cf839e33cc74e41cf80a2073c6b8846b090220420e7c0510b7a45bc747846719ee3ac2028c0511cda073c67b8eb1166213cc75385bd22de3a3c687c5470f5d33de027850108663782679c7d10f7e16ec6c984b08f5f16f466241cf80a239b43d78e8f167e14047588d71042a08742848da703ee073c5c547af9ae2014473680050302085410e85bd19e63ac42a684f30a123a9c6d381f70a8e1eba679c0511cda00140c085bb0b7e140429d44f98b7e16f427c84d309a200742fc8856966300140c0854d8b7616fc29d40519d82014426d8ae480a3014401f80411b4e0d546ed40519d821874213888711e2153436886f9000a3b042a68051027612cc20c81810e6646dc5988514966b473c39f4b318b761b4430e8427110e23c4445881b120316f4458d1310df61e160de8b3080a33b042a686d100a21874213888711e200140c08da711621ccc37d8785112a3ac2458cec10a9a1b44028861d084e221c47886f70f0a369c3be8eb10b7616f428285a48f0b151c3c28811966a3a3a2a6c0511d821874213888711e2220408b888b000a343c2df85b10b7a3a9c20b917b1c6e003c6ac8da6801f1b4c40d861d0812232408e86fb0df208ac0d18d2906560ca42bc854d0796058c46388cb10ca21c441892ed001e49aa028cec10c3a109c44388f11116206c44081170812001468785bf0b7a0144753841722f638dc12c86d311623ac46ac8da71192047437c822b03860ca407085850df503862dd85bf0b6216f467b8cf302d64bdc07088bd102122c6760888711e2222c40d861d11621df427885bf0b7a105c8bd8e370b7617842d48da7037a2322458cec10b7e16f420b917b1c6e1b4c37d48958a0a46da0a3c165046e1f6c907921480a33b0430e84270da2221c4788005030216ec2df8ae2800b365c74780510ce63754736846f028e3ac46f58ea70a8e137400188951d821b44260800d000a116c4498900912b37ac75381471d62365c74785471baa39b426e805100060d1471b8dc5069a369a001c46f0ce622c44008895110e116c00189009b8b375473681471d6237ac75384dd1b2e3a3c028846f007e047c6e24deb828e3ac40288d971d1e3754736846f0b7e16f420b917b1c6e35646d3803f09d604746e2c1c71201356627b85e0828f3564445881b1baa39b46f58da7007e051c26d8dc49bd714140a34dd980de215a6acc14709b601446ea8e6d1b2e3a3c2378901007e14146d34cc380be1fda572c4ef09c62b946d3414780a2365c7478dd51cda11bc3498cc30f8e1efc2dd85bd0b4a169c0de8dd91ae207bc0f98da70f5600fc6ac8d3312023384753888b0976206c0a34dd985e201426eac0510d2635046ea8dd91bc20bc46b84de18f8e1efc2dd85bd0b4a169c0f987aa9bb337546e48ea71a823b0402886931b2e3a3c3e387bf0b7a3ac43d484df19eb151c3c28cf49bab37247538d411d82365c74780510d261f1c3df85bd0a023ac43d484730a8e1e146754dc989e616f42df8d7989a613442f88d629a83141c2efc74f23a909ce4838810829b16fc6a04051829a014413985071cd909ce028814d09b6365c74784f50a16140c7538da71d62047c01f846d0a8e35e421385df04e613026bcc14d00a213d4753850b1b4e00fc08f84db038d05162a38cc480a305340288eb10a0a0144758814d09e23b046d380511d620514736861d029a136c9038ea691ef17b49b841458a020532028c0511ae23af40a28e6d0a2318b490941458aca05346cb8e8f028a106423681571cda3b0426d85bf0b7a369c28a803f226a105c8bd888b1c6e206c08e8148829b01446b88ebd0b7e16f40a68ea7082e45ec2f084d309a2) (ReplayFast.packedGroup 6 0x36bc6a3804d1b461f1c10a821d03f2363406a80b11b060eec19e8d870f8e1efc2dd8215043a16f41df8789074607e43d6813681e313d4699400d801a3534078818b001a2de41728d82838b13ec699418b81e20ba4006835516f20b946db40f1801a00146d580f10c260d2473840f1800a00346d582e91bbe36e47548b791c3a062c2de845d0ce20d24738803b01e2220421284e3038903c612b80f08693142459f418b8b7e18fc31e818a81e3103c41d86d90da238e41a68ec4801b0034078827d8a0a1532102c7a70b55074e3e882250d0a0b2c49182830625073e093832a839712440e741c586c23b120cac63f00be0a7413d418b9d0647bc6ff41698d0a0b3a087c63f0c7a03ce6d991ef1b8d03c60068d9901e203cc6c8803b000a184c2388423110a23cc05e85bb0b7a05a42d28dcd0efa043c6d5416981e6364401d80050c2611c421188830ffa04842788d9f0cb6364401d861308e2108c44087f90146103409085bd0e66059c68c80610e1610ec6628a2b0975059e2dd85bf03361502079ccf301e505162808dcc824b16ec2de850d09fa2b8a079cd9b08d6124466040f19b2a03c46c880f31b5618b4091c5bf26921102079c2f710b235f2078c00d1b3203c42df8d9523de35fc12a840d000a048405e85bb042a08742de8613007611c40928423111237446d58673024620dc3be86cd0b5213440fa8d9f096e03ca092c0051b2a3664238803b0c2616fc8f78d7f0242136c21388830ffa0a6c32e4123910a23cc2388613021f19cc34b40f39b3200142df8d9523de35fc12a812108e200ec30984271112103441b888511e6220c3fe86970cb61bc41a98dae81e3365410a821d017a03c40fa80f31b220014087814d1a31043e238803b0c2616fc6ca91ef1afe048414e935481e716fc8f78d7f04aa028c2068005024216ec2de84f91b3e14042d28d450f4a36ac6d7860f0ce611dc368927481e300142df8d9523de35fc05181210b7616f40a68d19005e043c6c8847101e6184c2118daf1102140c44685a908b61e84078410f8b7616f428085a681e7184414e802f26a9003605e80050b7e085410e85b110ae00346d18d9919f607dc6d7840d014611d4308810f1b2200ec2748da51102222c441910d111a203c40987fd0242049422d85e90cee19e40918d9523de05346bf8d1900be03cc14e87f7233e022413e81670e6a1cdc4128188824736bc6d18d9109d2184401d8da51102223423a80a3017a085410e81f7024a116c33c86770bd2179c22b840d0b7e16f424c814519a613a4308803b1b4a220421a81230fed05166d78da31b2213a423a85bd09661454670412382d213a4308803b1b4a221c46688f119f616fc2d885bd1b3e105c8bd8d870246051438c86f8828b147c46088bd106223840e585c50b1d049609084e90c2200ec6d2888711e222043fc840d19f616fc2d885bd0a8e152c6cf841722f6361c12c86d326261cd439b883b0cee114447188bf024a147428f8065087104962dd85bf19e215b45cb41218b7e18fc31e8d7f23de3652087c4750b7a37240a28d9e81ef16fc6aa40f18ce636aa02ec4f31af1003600680398a121532006c03910ae00146ac84330812184c01d8485001a01747458e9709ba1b442138881018e20ec12982591b960d2471440c78b7e18fc31e8df323de39da02ec4850076001430984091ab216fc2d880a301e23424756805d09d22444440888b11061fe4446880f0ffa116c22c854b054a031c73d91ef1bee18fc32e40c78c7a018424b80c7087503c6242803b09ba3244449842680bb00143098d590b7616fc7568d3509d206540a684271cf6220c3fe854103261ccc6fb829b263d003601c88570866121401d80050c2610246ac85e3001a3a2c75680a30cee19e427484271102221c478805d1a6a053473d80f100ce064c6fb40f19ab2053473d87f91d16028c75685e90bce178c3fb843b11b605a4228818a80bb356407a805c818f197c04487350e6e34f497b405d890a13a4078803b0c26109c445881301e6220c3fe8d090b62031c0e981c51c960d6c6e982a3100a357c39a873700ba4552078c61300b603c46af82a306aa374a006c5e70072215c21984850076001430985b109ba109c440888b115e204c25e8d071d2e20046988205098200340058121024a2b9435080f701e6043c0788d5f05460d546e5410f914e1272079c4850076072c07980c681ef02f41128215094603dc0878acc840b121401d861309ba109c44187fd11021fe42f185bf040a1c2c73b91ef1be6128614e865c840b341c24285b1191e1a842a48763090a00ec30984dd084e221c478888b1026220445787f90bce15ac37b87350e6e237c47188d1114a081425085c30a362cca102c20501be225c2e745c3914a082c2e1849c9003215c25e8e97007210cc00285e71001323e2dd8cc6904b20943db4b338bce178c64744bb897610d43fb4897890a00ec2b688969003121401d861309ba109c44388f11001225e25480c6900b184c151865e831716ec2de807d032a1be439a8ce716664b5c0c58491103a22e429048018df206546d644bd90ae00e421984851a1d10ce2dd85bf1cbe12f439984328f0716fc31f863d0eff37bc8f78e5c897b39d46ac8e6509be1b4400286111a0616c466f8dc304a612f42f186f911f61ff4150865e897b)))) (q (q (q (ReplayFast.packedGroup 6 0x16fc0e191ef0a1a10242a484db008a13ec488888711e2222c44086570cb203cc09b8031001e13c46fc405d8a1a152426d804509f6195c32c80f3026e103c09680e100b904b632c80f3069612cc0e184130a1a10242a484db008a13ec488888711e2222c40d86570cb203cc09b8031027616ec2de8a3f0a2a04b445841c38a1a10242a484db008a13ec488888711e2222c44086570cb203cc09b840f006219d40078e7f09e213fc070805d0cb20cf407940e18812244444088af022e47140c184fc801f28fc40d81170a1a102426d840f0276163c2df85b10b7a159428a8417096645ec096805d04b223248ff91c50df60ca40e181c9001e161407046758cb20d5c07945498cae196407981370cea37f42a4850c8ceb19640798dfd0a1a102402284fb1222220c3fe80390b7616fc33a853d0e660a948cf46758cae19640798137081e19d237bc7330a7103ce2df80f28cef1ccc8db4659808a13ec01986150a96011427d82a30c2a00e4748463b8976048231bc5070a1917f639985e1830215022e2c6710ce60d246f9450d8b7e1dfa27ec6d9065212fc969871d2409103e08f811d081e13fc375805c89f316ec2584045829a011427c83571b8d13e60a685c5029a01141ae8dc70072195c1af8121007a144a207c5bf0b7a046408f84d909fd04be0f6924c808b13f42fd8a3f025a0534022412d8b7e16f436886d309fe45ec02e40458a1a371c1298df100da28fc30884fd0bfa17ec2fc85f70072195c31b863b001a048427c8045025e0d2427f8e77081e20ec33d8e0d016200ac08c812d0bc2017231dc50d1b8e28fc01e8df10c220a84132884111e2043c0b38e5d0e6613bc37c4637907a37c430882a104ca01040878e5c8a1b37c427e85ed0552011c06b44fd8a1a13f402e45e589ca37022f0cb791cee1034058811704b220ec1958671106917161738e448a1b37646f8841f0a1a17146e34521855a01b40cd809a8a1b143408e83651be20ab403685bf0b7a185401e82a104ca0b7c41e8843147e045c40c85e10d9a1b6427f8d3309b2136c00a81490302026a289c61505424d3a286cdf10cae064c09044fd9bb2144a02ec5bf0a1900e631e863f0c6e195c290878309fa37c408784fb00ba00e4090410f8336012466d405d8c7a18fc32c8a3f0a421e0c2c7863b0c72176c2f285bf0b6216f40188677021e152c41e8843108222bc40c88f10dee017427f46f7823e139c25f814909821be437d81650e6e1d7492f46778c7a18fc32c8a3f0c6e14843c184fd1be21bdc27f84e70ced1bde15385bb0b7e16f427984d3003a1a5e1468381070614f233bc63f0c7a14843c1863709fa170c32c8a3f0bb619e433b85011ae119e60e88789168119de2908dfd0f0519662908d410f05152e15182648a4318f431f854b0a42136c2a4c4ef09ca28fc69984fe8a43152c31e863f0c76176c2f285bf0a9228fc3a7865923de053427d8521068237a232cc54b007e176c31e863f0a9228fc3a784251102045c31d85e50c6e37c42f0841f09f614841a08e268a4300fc2128881115e045c2dd85bf023a4714194818103060dbc29e886709ea22fc27f8521097d17861b283711c4e047419445c59be2066c1598047166115262a5803f0a92043c31e863f0c7618e42ed85e50c6e16fc8ff87370b8a10fc6f845c5807e109444388f10df647fc2c785bf0b6247bc2e288e110ca178419e8e268bc300fc2128881022e047419492ed238917162df91ef0f02170e1a78e448b1f16fc68291ef19f915262ed85e50a91152e31e863f0bb6179432b81370242043c6ac84bb008213fc51f84e30a9347fc212865924b1147698b82648a371f1c3df85bb0b7a0d440ad87ad15d5144e6f882ad00da113a286ce2723de37a227fc5bf1bee47bc73d44fd8b7e10fa27dc5bf1a5e47bc68f44f98b7e358225bc3132589107e15691b4869b443440441f1867e0482087c5bf021d031e0908137001a00142de84b7018e374c6a593370a2607c46e58dc31bae184c23684dd083e22044578345069a36ea25ec0b1059912ee3a784ba82f3203c44840c78242031c315851305ce0b4c72080511c11031e25e87330242003400285bd02f24cdc15080410c2a0994421883f11121ff4211865f018e07c42368d70897b048425dc5bb0b7e142c29c44b789fe17820e9c1791ab9048609b800d000a351c6be81d31b5612dc30a84bb1b22010409085bd266e3664211842508da136c6a98da28977141c94e44b7801a351c0e98dab000a04dc25b8d911afa01046d785bd266e366430a85bf0242108c212846d09b6138c6d18d9f1a8a105c8bd83628243220c3fe8120896f33cc24b44998c2a1262090c61502421266150865c892f1f443df86c8869316f48b141d3826e0bac6be413786ae10d41a4804d026e00143e3821d093236ac31791c1069e0cf41c882b307260ee468c81d31b6236420e9cd8704b216f48b78d99081a36bc24b861102421f1c2dd85bf0f9a14f426d84f112221bb444081d3107619ec6c144998d26362a24bc5bf0b7a1b443698d9f1af6361a22dc1ef0b7616f428285a6886b04dc1a481ef0b7616f421a85a688af089410a8114886b141409b44338f5616aa1a4c00d06aa351a0c5c2570c1e4d2a09bc00d042a08741aa8d47009a04dc1ae81f91b1a035405882d51b0504de1a7800d06aa) (ReplayFast.packedGroup 6 0x2406243846f1e4523ce2388f5491b702c406848578e36218442b48d78036025a466c20d04320432460d0cd21c611c47bf48bf806a22c602f8195069a021a453c107114b010c0684897847e07d244ac06f0885001e31f865d11ce23b48868889000e108a449c6d3023a0caa448c89105de0bb479648919e3a0bc47fd487f97ba0f4c5a6485b847e043242bc9030e7520de41b82ef05aa419241bd09f05b2413a41ac4e7168103c60788cfe904b1f14963406b846e01aa2f2c03f0bc9204e3ec8d168aa7185c2a948118c1e33e2405c56b25cd201625488d6900308c497c47cd8fb64ac23c4d311124917ae18c85ea89a708c426942df8ada0b7a3c1c03d04c91e0601d8dc08eff184c905473787ee343239ac03719191c2e1f98d6e8def038c93f46e18352495234bc57323b1172e2d985ca8cfb379467b44f789ee4c7233cc243259119de11892708ceb102448846738fc621fa15bc047056d10d609d84348cb316f488540e181c237ea321c38b07d118ee17382d320a518de1068219022518ce17382d3209d18c618b8315134d17ae18a893a8bbf184c47e45c597d212a45f545c38c8619143ea45498b3215222d4c71b06d9163e2ca92668a9702c4056911e8a93130c2a3c1b10abd146e3e587c50dda4742286c0770881133e00e8177099d142632584428a0f01cc11344ff847e039c11344fd8c7e09ea27dc33f067607e215bc2b722ed13d611a818889c30974209865322c9134e2b6921489a325d44bb860a897712ec241846f212912ee841847320f9114e34780b90b36118a228c6c9057610c6355828e881f1b84388434b81620b3a1a4c24d095e044a16fc1a30385098e11881d8838708c40ed40f3845e49ca063c7df25c5017632b805d1a8203cc73881c3018d07c601e912d04c9070e02e83571a82370c01e80390a2504b62dd881081e701741ab8d4105d6370a02ec0f3025a00fc02e80f10e9e070c0b38d348387184c21288830ffa00e467c412d8cae18ea079c3570cae12ec090811f06a603ca092c7df25dd03ce32b84bb024200fc309805d084a220c3fe888b10361d3c2dd85bf0292052c0c0853d0a06049415080f2824b00e432e40f39bae07446df40e18cae03cc00681211a9e35646fb80e10976380427184df1bde33dc6fc40e18cae03cc090800d1a9e04dc6d98d591bee1854129800f081600e40968e01024a1b440c081c31bde03848ff84250e66220444a88af107637e433883491be607c41a28de8838738046ac8df70f8e1efc2de8509167233dc94e8df31bf237fc3d48cf4825b195c079863a824b195c0798121001a353c09b8db30c2a094c007840b007235646fb8e010da21f1c2df821d0b7a065c0928b3b236e2cf459b873306a20cfc1c186f91bda37a41dc8b1511f22c64969883b0ece0e8c43284510b8a1a8433e4125832e141428d8df881e70174079812d1bde184c8e281251c02070c0c0874f236d04960e1805d025a37bc32b80e10c26109444388f1024a37dc07986d1238a1be40c08676838701740968def0cae03843098425110e23c4445881b024a37dc0e18df90a06380436885bb120107263398a2b1075070e0968def024a37dc2de81c31be62de46a6916f1bce37fc1728d4e838716f42a3846d198904b632b8cf3024a37dc09685011bf2003c6fa81c31be62de459c8de71a9e35341728dfe838716f4248854708ce3372096c05d001e04b46fa8b3f1be61244665412d8cae33ca092c05d0cae37246f7861301c237246f785bf0b7a105c8bd8de901e616ec09284f51c021b4c8e285fd23fd04966e48def0b7e16ec29c8d3309a21ccc70086cd23fd03ce2df85bd023e04746fb8d7b1bd1038601f8041026e36ca000c43b0002109202ec4db01e6038401e861500ba003c2dd85bf024a070c0968d2a8387136c699803d0c2a16ec2df84e51a6a04b6151854b0e9e210c29e880d2295049626d80f3024716ec2df874f033614f2079c0e1007a017426d800f007216fc2de80f31bde39d42738e65082e45ec26984d11c4a046401185f90d9a17fc2318e5f024634ac20f836505420b7a079c0e10c2a098c129805d09b604ec007840b007216ec2df85bd09de13ac8538eb91c02105c8bd84d309a238f408c8023003a17e436685ff08c63a5c079832906ca0a3414886f726d5048e30a8253081601842a5883d0ff21fdc41d84530e1503ce42d85eb0ce63b146a2836281c3017407080f30246370c2778de28247136c09d85bb0b7e16f409284ef214e048c700412589b616ec2df85bd1bde3994091c2a709a6134400e85f90d2d03ce07084db1a660d5c6e940e180ba13942738dc306ae39d202ec00f00ba18cc26d85f109a218c4091862d1bc24a5c092405d89b610c426d800f0b7e16f402e80f31da20384092c12d1a6a139c0928d42825b04ec76384db025a374c27385df1bc504b630a82a3025a4db4405883f0a9504b6151861509b600e40c08265107e1ff433b865e81e703cc26d85df0247048c75c84e71d45048e27684e11d5903ce26d85bf0b7a03866b184d280bb136c8de404583ea1eac2d4400f8cb203cc00786130a1a0154306910f001e184451f86130c6d003e02284fb0cae196407981370062152426d800f0c66017451f850109e613fc0918e7f0cf2170a02ec00f0a0e1522007c54900ba13fc27a805d09fe)) (q (ReplayFast.packedGroup 6 0x23544328317064e01f49708db2864f0aec1bf826d25da31aa192ce9705871ab46188581046e1f6c90a88dd10fa061c60f42718d5a39e20c3c3cf1211037e1c78e1f22fe1a7c2af80df062a0e2c0a0c3f317e22ff42dc87d91c260df41ea8b59176e360c5e340dfa2fe1ab4306869f18c6312c4ed87d90b72384c1be838b07aa2db46058bab183608ac0d083f102c61c6c3af930f11c2238c3db881d10ca082c43892ed0b52037c9348299064e0c941618187028209c22afce1f0abe0e2c18a8c1722fd386694d8790982f0fcc3ed8be11c260df41ea80e3169e2ecc72b8bbe982b045407384508abf387c247855f071616043ed82370d5a45fc1df8c17094a173446a890724821ecc34a824b0bda39b460a86570d6618a439f9041202e0a4c5d64c178d2a384c1ea8b69182e379e0629246982b0efc35692411bce1d7c70c455f9c3e45fc356869f046e1f6c2d98c4306fa0e2c1ea8c07174630541f88e6a891f1ab474a848f0abe2bae58783171645157e2478e950abe1c3e18b8b1a8abf123c74a84a30d5a2c041e78b3e891f396c1c9848f1d2a396c35b86b50bde17b43e287cb1d420c5c6568cb30d2a09a466d85410a861c3c31a84f30a0214bc10b855f08ba2bac65d4ea1891e1ab461b448f89461f6c11b8ea10b021734469889d0d2a396c35b86b504d2150c38786350832140424782e920393a8674a86ad1d3b30c474bc317192d3a561c58e5a9d2311248304e879d0e0c6c18a8b009d0f2bb418b8af09cb7396c3568e871d1f0c545814e879cb62bca741c31717b139f627885629cb71ab472d8e789cf739ec18d8315185939ee5d6831717b539e673c831b062a307a73ccba1062e2f3272dce1f09461ab48bf83bf1cb60c5461b8c31046e49043af83d51825396e1df8be317be08dc920875f07aa2efa6f3c6c50c5e1ab42f68e5b0516379a42fc2a105263b9a3adc75b04ee217a66dccdb112a0aea73bc4f30a5d39ce3e58cdb051e01d42974e5b9cb639ca691c7d90b0208dc0d687b31a4539ce80a8293207d39b614592109cd71c6c733c75f1c0623826c1c0e30456360a731c1a119fd396e150829b1fa1395e2c28e538342058c4934e49854a0a6414f8fd29c3f1ab47248e1f062e2a8270fce1f1c922af2726c2d31de136be3ec86f51b5d247606283d302862472724ce1f063e0c647214e45a206343a721c6ad183d38f63848b189c7708dc40986f50f661f3271ccac1094a2afa71bcac7062e2aaa71aca73062e29da718c59b2471346e68d873a9c5f0eac1654e2b8e364c3a70fc38b1c3d247634a858d0f27077448e87929c4f1f7c2e74b9f973e389c18d8315153d389e5cf8a87062e2a325cfc31d063e0c645cf4e1f8d5a387c7104e2382861bd46ea4e2195420c545474e1f8d5a0c6470ec31d1741386e0be837a9bcf188c31786b51bcd38661ea8b9c9c270f8493d4e11894a4b7a2e2c5c109561712706c22b0fb21614696d29b1a59382e8b38de89c0b05ac28f4b97972e1aba701c1630c9a241c0c682a515c5380604092e0916322c45a04dff80fa0aea6fdcfe705ae3cba6fbd167242905e6030932102f2021a6fac2d71e3d37ce8a1818c9be316141e88b3a9bdf0cb46884ded8b0637a26f3cde7054a0a8476d4deb82c616a26f4c231078e48926f3d015053e3c1a6f0c7e3244e19ca6edc7df1bb308dc9784dd59f420b4c7c64dd1a27a1bea6e4c5a11b3937160308dc196664de2094c12902fd36fe3ae8c9e9b730ec41134db782c630326d9c37f18d536be2c387929b574a840c44da7a24a21da6d2d2dd0a85367e0c691270e75366602082649b2f361c0694d93806601047754c958c8232526c6c1a3254a4aca0efd21f05bd07760ee820103bd07063e287bd0381362e10381d89b0f0f848fb4d8383421d7c67f4d8185d23d52447c64100ce223c13d4d7f8a2e15026bcc5430a8213c42974d5583664412186c0431aaa010c46d830c9ae3058c6b14d6f8fc2358a69dc0750519343e6878d3a9ac708d490d442d8a0210b267ac0af19e935666ac90069ac3401c7968471202135661788f1e9aab03ac0684d53a02e0bc47924d4f947e325a6a2c37f051d35060dc83bc947f28fc808900708da407269eced505363b7a66ec07519b934ee7f282d71e592e5e0758b969a3f18fc0ca88470cb9345e16c8ed69a1f0bc416c8f1899231f8411a8c909a1b405c16c8fde9a1308d45734b198f8a1ef458c4d078e36204a5f4c21917d20c32682c1750a8122c601888b09a0720240434cff8e36058c8aa4cfd8d96089a67dc3ab06f533e63ef82370b9d33de2528b3699eb078c0664cf388de23f2678c1631041337e0088cd299bb0dd41464cdb80f2110a669c0af03c6035246bc01311ad332e0308d5e99234bb498683fe991b03f46af488f9096223c8a84be9875a02dc3574ae787fe2b9c43c4b37846a2cda42ed36110b92e5e058830c9683483c2e74b3f84762cda59ec21f02192cee81d915f0ce52cde3f192310ce52cce8d68086963316743d4482b845620aa58ac1f301a52bae2ba8ae58892437a515ca2b0b9d2b8e38d873e947f28fc80184731ffd28fe2378483201d28ae46a871b15cd25d601a8974934f06e42b1497780de46a24bac08722f223f249dc1af07712496074830c92473d2c2378f46922303a411f8114920324047ff84771e3d) (ReplayFast.packedGroup 6 0x3c5275bc22b02861bd42a84eb38dea24723d8c7b10a5d3ac6026809e916308dc71388d5120e1f7c0b192f111624b82757c2d91fad3ab687e8f429d570bac1698f9e92770f6c49d436f8462173446a88d310ca20a41b7820703853a9e49282071d4d24ee199893a8a8f16642a34c6d8f8a1f2c6368c6f18ce132419986ec9d4f050c8ed4b359c4e1c6459a4ea5847212a42e74d8b8b721d7c38d91930f1d24261ee83b6918b16e4370876711891d6e115875b07fd0ede35487c506660eda1e8c143046a0f442c589090eb721e443d864d105a362a0cfc71b02c60fcc3ec822b10c2201c46f92ed0b52067c3ad4ea1895e1a7433786c48aa3058c38d8d1a874f11240d48767074e154425983230a353a5e25286f69d2b45c406b804702213a0e0d783db1bcd0ede6f383b71cd706d41664e5b843e045272bc5851c06235490a4e43843e044a586c5a3161938f63de83d51bce387e10684049bcf1aa43e283b90776098419982cd004e47426dfc7d30fa2043406581e30192446a37fc7c50f7a168c37f87a8902708dc4094db7835e0f6c19683b896331c3458c4db38d1212f26c5cd8b03112d163e287bd16893436987875f07962396489878e918b23144724cd1833a158a654c1ab044d2f4e19983b8975b1f6437a873a91e7426447990869653006401380d48a8f13242a34b1f82da45a2424c1af1a2105ae483816b0dde4b8a1d2c07d22510db63e287cb098a1c0c376413f8e36058c11a83ed11aa234446e864d10ca241c46f887d031206341b7836d15c60ffc09f805f074a13f4424832a916322c457146eb84c2105c375860a8e3b079406a451f8086026a0b5c71d02d61f143e588bd10ca147a586c6ff0f590cd619a83b8924b08dc0a1920f23991ec626285428e83097c12e89248a3f147c95484b306461bb239ec7410f621cf20dbc55b036e1182583cb29185d1c2658383170e112c1e60f831915791ac65838315062e2f4a2c7c6b11a19037e2c7839101bd2bae71b83191855157e3ed855e952f0314079458f8d5a163c73c48a1878a1d7c37a878e8e13307c18f8aa08b1f0e3406f455f8b02171a0efc1df063a0c5455641df975a0c6454b40df8d5a1f143de8cd101be32a46d98e3d0e121eac3d483bf0aca165c2d1858f15d6157c0ef8317163e2c745708b210dee08c445041df96022c1456f8b0d0fc608ec06281de9b4f08c46d34b2f857e4a8a06fccd101be1a6c5974cd19c3e1f143de858f19521a6c668866b0d8a128c2578db7062e36cc38487ab0f520efc2b285970b4636fc6568cb319762e1c37b822b114303140d19295114136fe2b282370b92165c468889f192e326437b8c9e9b6f387c654869b19a219ac36284af0946163c35687c50f7a36cc38487ab0f520efc2b285970b4636dc11a8b371896310462e8b6d018a068c0ed882711861b841ee8c1a9b6f30846158c2916c608dc6d3cda70b9136ce70f8ca90d36334433586c5095e27426d3c8d3018a20a416f4d83816a0b32668c58f04e1228e71388a30ded32a606f858f0d5a30d661d83171949301e6038317062a2f72603cc2f06362eba5dbccc9094a33422c7ce1f25aa163a587c6e125061bda2c7c58f01be0c541c58be68d630bac5db458f8d5a387c06f92d518750b0e46980c5105237a206fc58f062e037c58d80df0b1e0e2c161458f961e037e35686b101be19ac73c40df8d621ab461a8c07062e387c06f86b126061a7c2c785310b22167c6d98ca28b1f32a470f80df095e1ac46038271062e0fcc34f837f192e328c64d8c9918d61f642dc871b123a1cec5be89030b1e36fc46f4ca99c3e037c3588c07062e4c0c6c185310b22167c65183170d3e36ca653c7d907e6329c5bf8cab1b4e32a26d9c7d907e62df464f8c9d1932369e11585b50eba068c0b2871906d1360e3588c07062e328c18b8d638dea326a603c6b10d5a301c61ac3931cf1301e70f80df095e1b1431786930d624c0c2b286ad0f7a09c46068c0706fe114403e8e430fba0f3c5938db71ac530362b28591183e08d41e787dd030e21dc47a92b31869301e362862f0d261ab43de837f08a201f459487dd079e08d44848d6310ee058c47a8c0d181236bc6034b29985a1bd46124b278fb20f3c11a8da7030d2c1e612831b174d1ac61c78e1f01be4c0c8bf84af0d5a17bc59386570c4e1acc33586290d62384c1be83d518720fcc18a8bf316b62ee45e485b901c62ca2358cb07062a1ac434a8bde8d630c543ec83bf0efa384c1be83d50596391485f8bb717662b8c890890305fa21ac82d906108ca1ac2583c565160e305e34a8c30960f384c1ea8b06976f41941699016964f0e2c70f80df095e45fc98186ad164e30e418a8be4964f1b1434985650d5a1f6470983d5160e0c545938bde960f1f646188b65160e304a594c22b0342058c967886d90da20ca593cb4f177e2c1e1158de68abf157c18b8b1f094a2c722afcb07094a2c1206fc0df0abe1c3c06f8b0f8d5a2c0a2afc38b0abd276e59384a516511ede57b8315161d157e06f86ad16060b0e18a8af281bf037c161839304e111460888451182a004400d8327847e0352161c0df0d5a0b0c61b831719410c9619283151d050c96615831b17550b0e06f82c3062e0c9424783271945123e2528c98864f037c247827105860c9433586c50c5e1f6c11b8581242a))) (q (q (ReplayFast.packedGroup 6 0x4742182c6ad060a30e2223ce8318390f461078e42860b1ab461d86a901be1a7418281d50d5a1ef43ec83d1088e08d41e7818710f221dc48388f5091a1334981859f181a1a545b344cd8f8a31045b689d913ba1a548e8854718ba15d4959448d879e1f640ea86ad091a12bc36286570e7a2b8c37a8c0906fe1ac2246cc4118a61a546d74447984630ac6108b63049a12bc98186950cf24b0422e8c290892418416a82d7213207cc7b743d1860a1ab406f83d1088e0f3c59d85811861111e11b80df0f8a27044e18c2318422d8c8e884a50b021a542a38e271852234c224880b113a0bb424643d187a20f3c71d8b3b0b0230f21e8c7c51382270c5838c2516c647441e8893b18210f463af83c90f990c160ea86ad060a111c61d930307a2305c60643d198661f6437a83d1123a3082223c22b01be30ac4ec8c6513ba1f840c391d110f221ec45e887307a2314c6208695018a16349238b2718361bbc1998aaa860b1ab41828c45189e30bc1e68cf6860b1f7c11580df0f8a0f4c2c2921511a6237444e88f510fa04940c38c291382270c6118c2123a2129434a80c5091a13344008447099233420eac6d703aa0c6418a8a710d5a0e2c18247618b0a4b3c0ef886f05e220b46f446d78d5a07545398305063a0e2c57643059c6a0c6418f8b0083bf0f4c96791070f21075635681d50e120c140ef44cd985e2c1c61281430b161e4a0eac6ad01be1f1434f86d70ec21dac427831f184627044e191d103aa2bac3ef8ea5100a234c41489091822308422380c3089230a47188ded16c507564e089c323a2308c06d82330f8a1ef43808c21094e030c0ea8dc916c507564e089c323a2242460883ef0e02308461185b90f8a1a7c0de83c70342034c49c8c2502860754413886b113e230c40383a7093a05946148447184e164c266855a927330843de859d16321ad42ec8f75041a15dc8b08c28909f1dac35686d70ec2037c5528943153e25048e8884f1c6e242454e83c119ee2a8a427c7e1046a25044a191d1154a1f143de870112122a7455183c107fe21ec43a887310d60e9c55485930f5a1ea41f386b51502176410691611d822a9a3b5c6ad0dae1d8406f87c50f7a0c6418b894b129a47443b58ac70e02242455c8925057e213c6e48a82909f037c4a5894d23a22afc3de81bd078e034c0628f37109e2b0c2ce8b191e7e1ad42bb85d9158a08348b0484f818a050c2c48f0f1e7e0d6c3d38e448ed7037c18b8319129625348e88ac10f961f4c3e8876b0f7a1c044848ab9124a0afc4278a8307ce2d147ca86b5157e38e4562845d0892417a427c237157e38e42c180c51c16389a3b2c6b525f51d863b08aad063e30b23b0c319062e2b2236bc6ad0dae077e1c581de8daf09dc1f19188860b1ab413b86a92312037c3de8d871c7a0d3c492869d01a63912161ce1d154109de0a092d505860c6418a894702820b0c356918506320c5413b838b14fd09de1be87df046e16cc3be8319062a037c34f8ea71c7a0e2c5498939127a2a2454582bf0342058c38d83f301c61c2c427890b11c60c14571873b0ec21d9413b86111ba1050616183150d3e1b5c4a4917f071605045ff497f8d2a3a424a4c319062a251e1c58a948daf0b0c18c831507e61ab406f87bd0d3e16cc11b87df0dae361c71e894722fe0df41c5833b16922d744bf898116961c6c68391d10ebe23845aa836d02d62d5a4a3c7bd1b0e2a1236bc7df046e0b0c18a83f30d5a037c3de86d7049610141be838b06a60cec1df83d51d4e251c4db89b517ea2eec5fb91d10a36038c0b184c913922fea4a3c7df062a161490a88d111a621ac47a92cf024a2f0c4d189a5178a4744264851a8daf037c71e8319062a1a7c1be86d707162a6236bc7df046e16cc1f98585242a23544688865120e21ac967894712922ac455d871b1bd6038c46f873b0dae1bcc0cf49c98ada068c49341258b0a1f7c09282f12565268620b92af14d10b0e35680df0f7a26848c292d507c610141c58229041a3b0c6f38aaf1d8a1f143de87df1d4e2a6c38687ad0aca27241619214955f2e7418e8a9c95372a9c18e8ba69373160c91041b7987a06dc54d89b893c7278c7c04a9b882e10542ad89d6836f1aa43e28c3f22c213240db4a8788c2156a4f1c2d91f152726551831d174526e64e491d093431ab406f869f1342384c71e837d07162d7c5b88b6d168e2d841f8871b0fb216cc11b8e6693431ef4543824b080a1ab406f869f06fa38f41c58353067626844ec89dd18ca312c6058c1b23a2146c3ec85b907e21c6c75b875f0966314c470836d117a4bdc62d49a184561f7c75389a1181e27944f18c57175e474428d8e03099223542698c6093431f7c115869f0b0a485446a88d1117a230c54d8aaf1556268470189b8955f1f7c2d989bf1c5626ea555d1d10a360db425984c925ee4bac62c4a9b974e380c6044a878d5a2a1c709838b1d852a1e1be80df0d3e08ac71e8a87155631946258c0b18361f643af85b901b60fc47314a8787162a1a400c5851bee2002543c7df04562e6c5438aaf1cae2a6a5cdc31d175e2e945cd8b9d0b0a036c1f88e529d8b2aac18e8baa9d872a0418e8b469d4f1f7c2bf49258d120b2a2bfc2370afe3a9c0a191cd124a0bb446982071052075a760c3cd028616243ad4ebf9936050c5be4eb78fb23ada75ec2eb05d2) (ReplayFast.packedGroup 6 0x1aa40ef869d060a45c41928bd1179e12942c743058d52037c0ea80f3062e04940a081d716fa056c0cf869d0d8a08fc18281f904320ae408a430583aa056c0ef80df0192032c3568e83124a06dc11f81e30992096c1ae8305082e0ccc2a044c983aa037c2c78a110a820ccc1dbca25091e285a199c7d30fa21f2c8e88175099e32a20efc23f0c6e07da0cfc6ad01be03cc18a8317024a05040eb8b7d1d06249435485990d3a11740cf8bbd057e077a0cfc0f3062e075c0ea814101be04945be81b70d5a3a0c0cf84a309661aa434e8925047e1f4c3e8833321fa3d0c08380cb020207940648227076e096c68244b3944a27ec50b848d846e0f2496f43b78d6e1aac35682bb09e215041bf8e7286671aa406f80f3062e04940eb8b7d0d3a1ab4741892503e609de1a78e44833f1aa406f814103aa03cc18a8317024a075c5be869d0d5a3a0c49281b70d8a067c41b827701be07540798317024a05040eb8b7d0d521a740db823f0d8a07543e582b9022a087c07385091af10c160f68301a426145213bc32517a212945e741d78d521aac0ea80df03ae09da0a0c12501e60c541f981d5028209dc182830107162d72182c3e122fd0c068bf93030aca1a7c3ec83bf07aa0e2c1be8b5516962d4c5a486f51b1505060798317194a04940798317062a075435680df0282150a0cfc1f32206044415b8d0e82834c0c2b2824d0d5212bc96083f302823a0c63c83c9033d077e5e88bd712fe2f3a0cfc6a90d3a1b1432b8d630ebe1f643c78919120e1cf20a0c7d90f8a1a7c5c18b81169a262c4c686f50b7247441bf8b730e361cec48188df261e1d745ba819f1709049635486ab01e6075435680df024a4c0c2b281df1d421644281853109e20e2c18b80df076e329406f822b037a0c5c34f87d9194e050406286951b1a1f1418084b31902146c19991d083bf075409293030aca093435686a9095e4b0407981df22fe0d4418283bf062a0f541c5837d069e2fdc5e58bbb02860afc0b18f8105d220aa182d30322fe0d4c1df856504560c543ec814107aa0e2c1a78e231785077e0ea81252606159407983170d5a037c1db81df180e32dc0a1837f18e6058c41580c5195d077e06f86ad01e60c5c1db81d5024a4c0c2b2824d0d5212bc960822b037a1f143ec81410b5a151418084b323a2067c63d830518fd067e1998d4082834b3c0d081df10de0bc490e4125845606f435480f3062e037c3e281410d3a150c0928cbf1446289465687d90b1a47440628695248e320c0cf84c90372158c88b90bf07760ef41a18e44833f32b465985ab1976117457241258a86037c35680f3062e05041db822b024a28a45138cb5195e474425280c50b06369c7138cbd11a6132441487030a3637a41998c84824b1f7c2a180df0d5a03cc18b8141076e08ac3b08585242a234c47a81250f8a0c0425991d104561f7c2c2921511aa22f446885b309b61c0c0cf8c6d065e146c1b6848c8967105c20a8a21134e27ea246c4b309924bdc65c430184be098450f8d4113f1067e366890710ca1a7c38d8ae31bd64bb40b5873b0c2209641918301033e0db450e43b78d521aac1df83c707a628a45138c85076e182a223c7d90b0248521d3c58316750c163ec8eb2836f167c98140f381e61ab461c40f383aa03cc96a81b683af0e2c75041b783aa03cc13b84af0d52037c34e86c50d56037c09fc38b0cdd03ce0ea86ad01be0c1409f89e113be313461691d1188603cc63193030cf213342b2859318aa2dbc62f8143079a03140ee882711861b840db40f3988603cc5b781d70782111a0ebc235189a12943f185cf11a2230c43589e113be47443de8e8307ce1c0460e8f95074e317a079cc4d094a1f8c11a89e113be47442c180c50b9a234c41480f3036f242460e413f860a075435680df036e075c09f857f078212342668e8318351236358848c8aff15fc11a87e101be0ffc43d887510e621ac36b84cd13b227748e886070c0a312c3de890918360f9c3808f95074e317236bc57f01be2da45b6848d260615942c98b6b0dc21ac22bfcb67099a310209fc1d7036e1aa406f813f186215fc1df83c10dfe123436b823f0b46469425e91a28dff1f143de8b0d0d6115fe3e28b3b19ee15a44e68b69139e31242a391d0827f075c18d81b701be30c42bf83c1027e123474186d7937e26f48e8413f8d3e1b3435886d7027e3a0c60c413f8b6608d43f0857b027e485236bce8318060dfc5ce46b192122d822bfcb3b19ee15ec62341d7836e2d8c0eb8c2b099b168498141d781be270c4e091d11842308c35487c503ae30942d185470dfe11743b28c2883af08dc61184a51c4e234446180df0af6270c4e091d118461ef474183e70e0230447ca86e1185106de06f822b03ae1f841e683ff10f620b40db84cd0cf227644ee857f23a119e62ce93028aff1aa43e28c41018a15fc0798909183515fe62085650aee31742648ecf150d13363f0822b079a0ffc43d882d099a4c0c2b285930eb6050c61e8c51018a48aa266c7e118823b0462941b78fc208ac1e683ff10f6236406f87c50afe2cec26985650b0606da0ebc22b01be27044e18c231842474406284cd18564c0c2b2859d0b26309461481430346075c41388c30dc2242460844cd818a270c4e091d1184608ac25285831c4e234c41489091bd23042246c983130a)) (q (ReplayFast.packedGroup 6 0x7e00b801f013501be037850893b7011c4e649d98c5a4c5216ec62100820b72170cf1705c23f3237ec61d007e13bc8fe86fc939b18bc06b49c98d6a04424e1c61513830184484475b82861d6a4dec0a9267926e617982db1e6126d67f784711fe5269e0339158917f0bf445f485f9c92217c69e49a392fe0e7a4c6c5010f59260e08f84e5238925fe1b8836292cf1864309901e8c37185430d862121912596232903c929b00d48a948bf853a22fa4a4c06704aa02a48ac4915852a24524a3c015270d250636886fa927b24f477e8ed9052e3b9249ec93d1ff20a747e7493d852a0a8c81a493b862e2e92138d2d5106e09c249cc23124b5249603981148e03150c29c81730a5d07063e287bd0f56070438091d0923b0e7c19d8e1a922b017c484c033229e0992451c03f09de454a3a6ceff215a3fec84380350bbe495c3a6489d9aa60bac7bb82e91aa5209e44e8b7d078e31e2267c827099d22761e683c116ed21e612d8267005521d61ee83ba8b1f39dc2a044cf8b1e133a437c017004a0352427cfc509c63ee2131c1a30ada098a41bc39301e520ae8eb8e6b2361209e2c78235045e2ba240fc543098e1502402c5011bf91ea62cb87a88f6f08e43db47dd8dea15f40d647d3a33204d448a8489090a42ea3e6c7dd078a1b8491a87908f6f03044dc47b1895232623c9c70106c51dae2ca92388ecb43042e890c68e3b43942e890ea8e1f08e4713470391ea1e2a37fc7df16691b5e6678acc8d631c6c2d446ab8086025a354c82d03b9073e36981ce899328dc2648a2e8d13276c59546878b0a3862319c1b51aa9181e156837a8b9b05f42a045c58fc20ffa2d4c7e115cd01ee073807a8b231f84684458f847608c411b8ae08a8f083c59e451b841e396a267cb2304562e1a264c4a5145912ce2c6857919cd123e237848d8c3225d21dbc68708c10db62d58514866702bc0568226865f171454984a5152101ce039844285870b0c18c8e2083c302bc38e41df9c9a3b820b5c689059903ce0b580f3071a09c20ebc0b7044d075618a8c26833f1c64686416b872203ca0a0c1e101a903ce0ea816b01e61ab40a08e870d521aac06f92d51d4105ae35680f30282075c0ea87b702d61f7c743917f1c260f5496a837d033e2c4c56f8b0915fa08c4683416b9d0e45fc1ea92d506fa0cec7438e1301be1f7c0cf896512ce47441b6816a83af2c4418a8af882d716cc06f869f0fbe067c4b2896716262c2c57f8afd23a21c641f7875f02d623820cfc31515ba2bbc3b08afa82830e2c07986ad0e1e2c0a092c20d253103ce0a0812501e60c5c7098ca28283049407981d50d5a050418a8e7b16b62fcc8bf92d507aa08ac1be8c0117922ee496781a102c61c2c4374141824a03cc18b838b194504963e287bd024a05040cf85a30e1a36720cfc1d5024a05042668542828303cc18b814103aa04940cf867903ae128c3de86b50f8a1c343d485650b2e1eac1df8b7d1942325c6d38c9e83af05043568e7903aa04940cf8679028203cc0eb854103aa19e406f825b03be2ca48e8833d06d907f6650848f192d077e06f81d504ce096c18b8a150665075e06f81d5024a067c33c814101e60c5c35687d30f8a1f443de87cb0a821c340fe83b7017a2ca40eb865722661ea43d5858f0aca165c27883bf07ba077c508851b04564744191832f091a058c2d4886710c220b448181db15c6068c3ef8cba891b319c6388b2f18dd075e3de81d70e1a2ca405e80df03fa19e43e987c50fa21ef403e810501fe010c06a8025015e4744113836d1212057c0be832306760c143d681df0aca08ac0c6881d103e21844148deb18ce37a463843b7862e075406f8637022202441db848d08a20ccc20a8a25142e28642ae92fb1441114618b8a10876f28441db83338d56044444a87cb23a2133c3d881ab041e044a0cfc1410d5a39e40ea819f095e150a0fec6a905960b341ee80b71bcd067e0cf854283af0dfc228419f824a05040eb826703aa096c12680df0a7e067c06a80ad056604520cfc24d0d561f2c1a486370222087c0728895033d075e0ea80f3062e037c0eb87cb0a7e28440fe8b2900964744267815c83fb09341a48637022203940488333005205720ebc1d526061ab4354824d2582159435580f3062e037c3e287bd0f9614fc21581fd017a2ca45088c9b16fa3afc8e8870106fe075c3d583bf1056058c63541d78d5209349608dd50f96037c35581fd017a4c0c2b287d30f8a1f443de91330f4e30541b18895083e1bac2978f9302be0bf40eb882a891b0c143d3858e860b18cc7fa82d51fbd07f698183490222391410f88950f4e1e8429786eb06c5077e5bf8b81094a2e1a0ebc2e71f01067e2978417066505060ea92d5024b03cc18b81d501be1f14092814103ae067c5148a27196a2e248e881b70a8e32fc65e8caf046e2edc451419f83ae050409280f3062e0c540ea86ad01be2df40db8e83033e077c25184b303fa0c945de848d179d07f60ea815b036e08fc06f830503fa07e40839213042e132412d91d10e0614542bfc4c50a81132635b86ab01be1f2c66d82bb0a8209743d891d0860b1adc35a81d50d5a037c7418925036e0c1412d834323a20db42a0430583aa08fc72281070202150415d825d1b7d077e0cf86ad01be07540798315062e04940a081d716fa3a0c492815b036e) (q (ReplayFast.packedGroup 6 0x44a5b0c47d0076108a573c7ed15cd2d163428b4496bf0a6c7954b5784220c4a5aac54b01a10cae369832a800f184c0034b538d8a03cc34e8b4b8fce1b225a3c54b01a92d160b482cb016a0c4a59ec6211a6d2cd60b28df325fd2cbe0748312964f1a141a54b2382e234ea58cc72f1c352c36085819911ad1a2e0178b0c8aab1a2c2aa8462962719a438f405385fa014a588c8af09812c2613f831283b706841e581da960f15e46c6496f8b7e4a024b6c37d051921762fc85f10cdd20c637283388f6f17440fb46cf87ce17f611f81f8869b018414c8641010e0d3495b45f587e2058c41844b78962498a250c29d0e7d125e3b98bd286cf12ac3db43298f321f520ebc2c9016a075a172c96f12da00aa13ac127065104a609482268393180c2fa869c83170f3c1e08c8881f31864309861d21d9027e1fd87f10d5a1f52033d1d10d85017628485d10fa5014e13a827a80a3014473782f105b20d9c6ad405180a2499436740519c7e499470382d7069e0d44053403d807a014c2518496807b00f402984a3044a16ec10a81130dad00f602e8e6900ce014c01e8dd7056e34e4028803501fa027c75a91c105222c8c97e8086813f014c01e8dd700ba39a403382b71a7203f40288629091a0a448b8406780a611f442e8d6c80bb014c25187d10f7e01746a686c680bb3a3402e805309461f443df86c680bb144421f8e7f00a6124410a822500a6128c0898d6d01f22b3a029ce9b00a62c44734803d1bae2c4c09b803f000a00e43098409084a027c44080671bf2017475c8b09054e07247468b791a9a38540c58eb4839300f46eb847108de35b48e08eb480cf2c4473487d1044a16f413680670142117c746847108de02a46b68eb5096e3852029c03d1bae2c4c09b8b111cd2136c02984e516323ae204fce9b162239a458980050c2600f46eb8137007e108c44084a11a720b9474681c91ada041c04f8e15015217f204fc03d1bae011c21a8215043a027c1a781f883932c447348b13000a184c01e8dd7026e00fc211888105ca3a3402380390812028c0338df900ba0aa475c8b09139a072475a4067962239a401e8dd7162604dc01f8b07081209543fb8d2900ce39fa2fecb111cd200f46eb8b13026e00fc58380050072184c20482570cf61fdc41d8d29161239fc75c806700b9128674d8b111cd22c4c0028613007a375c09b803f0846220c3fe80390bfa128402e45fd9d722c2444388f1007a375c5898137160e00145888e690c2616ec2df91c50bfa1be2172cb79167238546b68d4d05ca3ad2591c03d1bae136c0298eb906c234cc6d184e51d452c666998ea2962700f46eb834f1c9e1aec1778eb4934f09544d34b11807a21646eb4b0d81ea287221fc5bf087d21762de846522de3a32029c4ef09c6014c6d140518b7e017c0308d6a807b2c3442e803d0c560b9c0288e4e961702c4453403d807a21761698e14807b00f41748d6c807b3ae45888b0716162c24058885d163238cc01e811706560e84589403d807a187c41e826505420bac00293271d692c660588b1890bb02c45858e6910ba38cc58cc3ab162705a4586485d96223ae45838b09161a13bc01e861f02d20e8442e832a96232c2c6d182e916211e06271878123f6250228ec61f0a3a2502588cd6d0162012c8d34b0d85d63ad2585c2e71c9d2c1e08f811d160d2c2636986d1160f38cc6d48ea296031f6c6964aff8da2130257ec0ed09612be63f986c295df161411881ac95db15c448b4aeb8ae64a7a574c58d0d2a491a573d1d10d912b96118922c887f191c21f49199232241c5d64ae1a62a044256fc3e308092b1610c856295871db42b147758372494a3b8c7710eea182a393c6450e4e182a456c5b90b6e3332407c087101e22b2544c0fd12290ca636c832893f708ec6f046d78dae333c66384a919811c961fc87250fa909ae3f89229095e2a248a6910904d6152c4fd8c68827f03a4891807980f204fa560c6690cca182a55fcdfb05d20b4c7a24abba1e20a3a09fc653088503b63f986ad027e480c8c4837d07160f8c1ea88f7154e05a40764aa58d5a448c552830e956317dc2f7866e955b1b849259304827f04fc2f685ef0cd62ab2557ccfd22452ab68c486ad06fa0f5455382cf01db0c3c88f80ed05192a9e00d80eb0dcf0a348914461a22e2a9c23046e38dce1b8c3ea4a9f8e4e1f54373852e827f16ec3aa87f307ea2a7c2e1813e953f46243568a9f0eaa2a4489180eb15570ebc95a4aa989d213bc7c4417b8c5a05ea553c0eb223d2a9607582ce954746a4323807300f2448a550c7f31b2d2a7e187911f00e20abc3248a91070e0a3254ed10707512216455888495371b7436d87d495230abc8e947218ede0ef20acc14f02b247b238fc7210e3e182a1f2c3e522fd2a2e0fb80bd014d2a260748348950f1a0c2314a818c9e1f5253fd30b005647b4036831294e715c425a90e6945315c437a91c8944b1f143dc86c69447199c335916480bb01740024a218cda1fb43644a1f823e44aa50ec0610c1e0a946e04a198422448a50bcb8118fa0f2c65a4553806e154a101c5670405259e310896690eb1dbc43a449f8d4e127a28cc5b90a3127ee021810724760352284cf690903142423d848108d23d6a4f0c24d0bb1277e08386c4802b005400e809a8a131424235847d217514267b184651edd) (ReplayFast.packedGroup 6 0xb7e3ed86ef0b82280c16f83d312c6266411b875d242a234c47a82ef0f15280e3ed8413082a105c3ba855d0ab6085c3e1852f140a0f2c4b1899d1406265a502c7db141625a45028a038e32059411b8d1a93ef0f4c1e4898893bb0fb41f980bf13b927d606d8a3c9377292c2cf8992936f28c42cf898e868b462450a40ab8082188423680ab068926b63108d98935706bc1da49818082138c28e496d8fb62002373c0bf138d19de30c8cf28c1327dc06e8a6287e30fc41f989ba8b27105420b8ac284d71ab413542df8af2296c4cf41c38b262e7205fc0bf03fe285205fca15135602fc0e182de8617033472241c386ca070c18580ed1c26264c4cf899b09521f6c1c589810c120e344b14609810233c2185c3e30fd600842fd84050716084437342df817e28541be8e13130d08b61bb828c817f28544d5830b038603b430480bf063a26ca05fc565017e0c744d640bf817e08b4254831d082a105c4db83d30cee234c41481db05be26943ba89b08c1303b40e18a37145e08b430483d3017e1594254867711a620a40ed82df0f37105420b89fd0eea28d2304c3850fe603b42f9860113ee29b4254869d0d5a480c374865714de1f7c51543d9837a16aa185ca15135606f41c587eb004e180420a84170c1210141ec879b059e0c2c56291b88c131ab41fd8211042a286489187d506ee18224aec22d14a228244bd8a590b72036c1f781a112ba4924948495d8826105c0b18165128b27d406e8a6090d3290c2fa80dd13d50f5e208841500b9070e0e180ed12b5070e3f983d70042009c30085fb003203340e18aa5059e46e4108840504ee1e9c321896c83870f5c49b85c1004217ec20a84170eea25640e188d3178649e4108912310d2113c50185aa90d30e141cc894510d225725e1c3d7126e105c20a877512b20f644b087db09a5070e1eb89371786105c20a877512b2068c2b2882903852f0e01085fb077e0f4c93c89610422280c1c5844f2245255e4a280dd12ad070e0e180c512a10f5e1be87f307ae2f0a4d5c9ab129d21a6076895b0fbe1fcc93c91f5042224cc891826d10d2134a5e1c6010716182455249ab942a26ac8c2838b099a0fec3028021004e18042fd86ad0fe60f5c167877b154a447c146837724192eee11c880a935728540138019019e26aa52dca5b14d92e9e4c380dd132d296e2b68a689433009c30087c50ede0b3c88f49ab93560e2c57e8b9d0fd600842fd8a5b06160f645019279089e2862185c0290042009c30085fb154a0b3c0dd828d23720844112821f06ee0c2a52dc0270c021dbc3cc82cf14b649e25cec415082e322a57ec5f30c021a724d5c38b082210543e9831d1355296e10891b894371ab457e88e894071fac1ec8e1f236115e650185790b0a2992501c99b0ad62662472c8e50b16161452c48e5932a15f44cd48579efa03d478547e382b614522cac59509991c061e5879085b70b6c88e901c85b70b6c17a9066826b104420a8135148d19ce3e187008b9707ec4c784fb945a13341acc411082a105c5178a350ade112486c90b909c6139487083591f7d13360d8855c892b161c2b78a6883f707ec4ca43c5882210543e98a40848308ec1e2880a83f707ec0d78219004e180493d8a1b059e0c5c8dc89d283f7090452c81fb2312286a0fdca410aba295c0fd8a5d0aea2e720fdc24114b207ec0138019099a0342120cba312e6172c24a8a031bde34444f78241143619cc3f184fa8ce71dbc47244fb8dde1c1452d8857174d090612084fa892b2e8c4b98237174a157452b85b507de06a43b3867314360e3c5b68a5b02760df43ef8189168227bc40e864d0e36201c4708495149519ce2ae8a570ce62ee62b48a408ce71f8c2ae8a570ece2e8c3398972975f036c5254ba58826105c0b1816514a919ce11b921511a2230c9218a4b089229022e5c55d14ae29742b585cb14b60e3c5ce8a1a8b972e94501855d14ae29742b58ba312e608dc2e588dd10fa384c50d83c50ce52e962ae8a5714ba15ac5d18973046e2e9450d838f14b6172c46a8865174e43d48fb4ba786460cb46f589ee974b157452b8a5d0ad62e725d1c23d02a607e25ceca5d0be61804520869d079e1a5485541fb83f6090450d823f063e255252ac9ef01ba2952472c7e70f591a5e3ae86970fb21bd446188e496db09041f081f8952b160459d4445888a2faa4bbcb6d15292406547831f1799053603c814c865324046b0414d829a0ca48f3897717371b149018b898fe212c20a6c32900de053444a85f70c9e194c552873711ed2e1630893688f3b0f143ee47978f3a1e5c3ea4885910a12b25c1cff905363f3a194c3292479135e37184d69703136c2a14b7f9be22d3a222cb511be22fba194ce7916e203cc1fa832916e203cc4bb8af886530ca4327852908890ca60a68b7f227e0ca25bfc14d0fe619fa194c69d0fd60ca48c14b798f3223da572c1a10b060f1c0628ae496ef0f143c84b75a4a216aa5b9c585046246425b8c38f1cf12d7e5b8829316bd2dc679a82a11e2d19fe33f86810fa92dbe0b192e496db0c7c5ec4b07960e2fe25abcb5708092d2e3568b4a96d70c1c942816896d3466c3058685223d0de61bc8db896cf4a1c11f8227022603240b749678cfe1a1491743b7876e259a201caab08061f524b3d117061d186e30d8967200e183c8024b63849a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23843508a2e849f031c16f871900061df426d829d103a208c45c890b25ee4bfc25c824f06da0da2127c8b925ee12e497f87190efa136c127836d8fc21cec39f82a50c221bec6b988fa849f06b4430870d02ca16dc28b82e3005200840138411082e02fc50a83f50fd60f8c22382098b76167412785150f5a0df43b783f10376082409481a925250a7606380030e1a059416f85b70822105c14e81ad06da2854223859d25121452223c95b01020e2c4d9436d835a1c34208841707da13d409d85150aca16744cd895b148e068c0a3883310520f34982429d80061c340b285170822105c1b484f502760a7428a436980064b5450a432b81b6264a181c19d035226246888def064637ac4c342e38b2e2e7216fc00305b7168c20884170e1a1f8a14ec59d0a8106b61158233126d046e11b84468007000c29b8003072228ec51b81ad0006046c11d827a8237046c00187db146a15ac90a88d311ea28b434a92b3079e09ee1c68a14835b263c1e984110006055c20b8a37035a14548f585ab082e17cc0138601082a1dd4167869d165239120d6c58504621bbc0d6875f0eba1e6a08dc5990999000e001811b146d062620984170e321c6c4a2411b8236062451d426387b64aaa0edc5b70b6a297a0dbc3ed07e61b9a0c4c189129e06dc4c7418992d603bc0108019012e28bc26d8411082a105c4c789b70b2a056c51a8515145a11242ba90b91e0a020459e8357201d046e00181bd023629b402d8a48828f036c528411b945a000c08d41358fe212bc363411b837a016c53587d912f608ac0de805b082e10542c6811b0b561dd450480c515d1046e02d85f30c021a74594813480b717cc3008411082a1a74594805c8007104420a84170b82000c51d805b037a25ac0c487750b56145409d811b028d06260c4896b1476016c00181db1be228520edc5850fb608c490a88d31052235443281db0276098c13d41db837a17042f986010822105420b85150b56076c1df869d1652120411887db082a105c92080c50eae334440041db8b0a1f6c118921511a623d441488d510ca076c13dca0b04130ff405f89bf06fa0e2c4f389a504de4bb20edc3cb03b61c0434990f8831328ec02d85850fb608c490a88d110d6000c20a8417041237c405f89cb148a1dd496789fe828f16143ed8231242a23543268413082e06240a381631409098e1e588ba841306f42e08411082e151408d813b06d9061e209841713da037452641618826105c4ab411b8fb61614118921511a620a41e9826280b725ac02d8a38818f17046bf405b846e28ec3ed80030b8216cc2088413082a105c02d881d0c9a22e446a8cf9242a159428a815b014a15e43ba855d0ab6262410b87c313264c3c297849325fe265a02dca3b0006104c20b805b01ba031a02dc2370fb616cc26d84070822104c20b81870a2a159490a88d511a2241c02d88c316de06344c3892d02be081c104816502c216644f889eb13e614bc3ae9237232a1c4c46f844d02361cec39f8639097e1bcc98041878276056c0c48163130d016e11b87db0b66101c208841710ca016c08d89e902c61c6c6f58ae325da062439d8259023a184414e863f00be04ec01891310a2a20542b2910d022e20ec90a84fd04f62344351930e82371b54378873a80b7219411b805b0312058c4f4405b846e1f6c2d984db0822105c09d80310a2a159490a88d111ba016c08d814b102a045c0c38a35035227a413dc71b1bd60cac39d4187880e105420b87750b3226244958987034e330c976405b9186159401884db082a105c8ca8a350eea16644c480a5130e4c3c39f8deb0bea4bb41818639023a016c14e827b02962064425413d8c2220d2063c5c10a81000e377800312fa29bc11b87df027a140c2668a69018e48542b48a48818f235448380c6827b000c537897d0dde267c281813d017e27940c3890b018d061e3ef82370826105420b88d909a629a42ae855b033a085c3e18a530e1614bc0b28a62818f1f7c2098417018d04f63ef82370826105c09e80c78e76031c38d8608827b242c48688d910fa134c1ff89a107862832001c4db05be0b8c2818002814b104c20b87190e362e9a001c6ef014a0d5c00140a58fb617042d98413082a105c2c2857912c626743ba855d0ab608dc4c4819d042e1f0c3ab83ef0a5e264c4cb81650e3204f44c280bf014a061a09ec6a706d1000e3ed80270c02105420b850b017e2854166800307a60b6c4fb89630d261dd411b8999242a1d7438140038822105420b85190eae1d7c3ae87590ab6281c533899912f20f54706813d2106425485080030981142e11d903b11ba21f40c342e385be1bbc28184cd0a1604ec3ed82e32076485450a8239046e0f848bf893285c71f6c46988dd11ea21f41718237030e15467098a1485c713344bc875d0f1e0f241e78969142a06bc5b642df8a060b7c0ad82e3099a1f6c3778a030ad6299c4bc82370826105c8fc8551140b297c06e89f29407009c3008fad07b60d741678f8905a63e72171c4cd0fb61bbc013860107920f3c05f8a15059a2db40d78a0712d21d742b582371f3a485417187038e06234a285c56b0b02291216fc50b06a60b7a28ccaef035a08dc4b142df8fb617042098415082e0b7c7d48fa71b123eac7d685850af2258c2ae855b046e067410b87c30eae14bc4cb85191325) (ReplayFast.packedGroup 6 0x16a101c0030be617ec209841702220f44364852f040614fa0abc1bd0c0a17cc001806b0e2228e401384110032104c20a80cf145a055c4aa896112a61bd42e88f67216611c423e90d682af17440608565034218142f9800300d61c4451c8411082a142434985d502ae4c14416891b045e29743ec8700845f105420885090d26104c20b8daf14a6129c7b38f7309c63d720cfc1bd0c0a17cc001806b0e2228e401080270822006420b822f019e067c1248a49148225442c586f510ae4afc8e44249804e00640de80cf0be6180420884150d3a1f4a0cfc1bd0826105c10b852f043607642de806b0aca155c3ea869f00b6067a117c06b0be6180434e8413082e085c297822f03b1067e0358a39000629245208a430fb21bd42db819e845f000c29f85f30bf612bc09286c50407024c33741d980d6000c209841705b5058625d9099210e11b48554157877e0f0c2028a14828728e40018a471492290411887dc814b000c03581bd0b5e28e4208841502ae0f143e9823114920f2c3ee406b814a105c32c80270032035403580a50b26086410681c3000604340cd854280d702945ce85650b26067420b865903860fbc51c81431336264449b87df0472485425588dd065601ac117896280d716cc209841700d617d45d34143804e029400c8593033a070c1f78a39005200840a18161148e25443ef8231239a27d446e81d904060b94117c38d063e2852101c5b30826105c035886883b312a451e4161814a2e742b281c3074228e400181d902c21f7c1014161814a164c1068161142a1fac56f420392b603044ae41d9947207643f0827a83b30e3450a8161814a070c18f8ae512b5050e0528b9d0aca164c0ce81c307de28e40018a59148225545d787df06ce249c1e18ba5142a0e344b940a5945a050c51a8577014a128c0d48161095e076407682030dc22c3c4658943105e0f1c982420392a60c644e741d9895e000c50a83c303b228bc2bb84490dc2232c41791df0276174406341d98aee06a45258aad12a9050e0b08143000626542d083e703f5050e0b0898f0b420d62063c411082a105c85c90d909ca3efa052ca3502c21fa400180270032105491d80a5254e17644f08a150492033c0ec80c7132a264c49b856f0892129c86940c7a54e000c2bb80c712aa292c06084a71ee9031e50a83c30aee28e430285f30c0217ec0a1820309a2031c4b842038fc21d6a0ecca390fc2000c0148021004e0064520899105ca15cc1e1875a814b058491d8a350fd228e42b28303014a264451e820313961a9c07181d9142a0b8407986c683b306a43b385b507de00a401080270032104c20b87e1045e0f0c0ec8a4301ba14d44f58cff05c9080e05f826b063e2542052c0a5017e0c0c2b28161247628d40018605004e104400c841504d6033c28487a726f6080c18f8936840728e405f822f0786080a052c56502c248ec51a80a5130a273c37088cb105e0f9454b8a14814b15940b0923b146a0fbc51c8411082a0bfc05289930d4e23143f0836d14290bfe181856502c228d451c83e5142a0f0c0a18a3303b31f840d487670b6a0fbc38c8917119621cc43888e305fe0ea20a1ca15078608bc51c87e1035214d41ff887b105a21cc0ec86e1028625c21f2d23b082210541b6cb2906d90c0e2b28161247628d43b385b507de28e40018411082a29044ca830314961b844658873105e0f944e986a7161e238c25387e112aa2854594917f0f4e14221f2ca97017d0c0e51c80030826105c181436d8a120b863d3918882f33d740bc8f728407080c43d85c484070f0c3b38411082e20b443991df15d604ec2738fb282c328e40b08a65148a1f7c57289990406256418c89d7063e02fa101c3a1004e180416783e52452285418b89d682c328dc1b68a1525aa28dc51c80030fbe0db405f8a1507da080c013801901a20f8c1c591eb23d2009c1d0860105a2271c15f8319127e0584137902513720b821f6ca4115ca46144ca436d80060db41e0c56717710db61e08b3a86d312d470243038e321c6c52a42e38e3627aa16fc413082e1c6438d8a0485b719cc14ec415082e158c48f855a841313bc7b581ef1f7906b629a815c82f3138c7bc40c7882a105c98440039472000c29980c71465000e0d684130412105c00184c901ba28dc3ef80c705c605e416d88d511a225ac4a78a3513d228bc5168907113e1c6c7008dd915c64b8437b873b0c22347a0bcc0ef12d633e4468889f11aa241c3ef896b13d228bc0b1871b1bb22b8c970829d094200c44588179093d0b6e67c870f12650a7611b8b40849f184c3bf863d22e908262a081ad818e14c45194157882210543e98a46818f031c29b84c9018e14dc51b80c700060b8c20884170e1a0b6c1c68157142a14542b28a2d146a263c0a3c3cd1b4d031e4b58003018e0b8c51a40c780061c340b282df0e3216dc063824f053a06b410483ed0fc235bc0c68b35077e20743268861028e1fa42ce87ad0eae1dbc4708303100e126c50083c313250c0e0d18302841306b40b28209103a0632104ca1507c61fac1fa80bf035a1c340b285b70a2e0b8c0148021004e104420b88610412051e4cd89dd12b6068c0a38806853b093c001836902ca1c642db877d09b61f8411a818d1b3e2cd4894881d0c9a184445c92f70972250447c863d07da101c497883b0ec6)) (q (ReplayFast.packedGroup 6 0x28bc257894f01b600843cd85b5036e000c2098417096a139451980dd0a6a27a44b5823302c617446d581a30b9505ce2088415082e05cc2e890b909c643620b9c411082a105c0b941d982ae02fc02d8a39000618142f98711028e05e637a8a3a82e742d427190d0828f105486b85d121c102fe0108153028e055c02d8a39000618142f98411017e1c4406086f515fa1c742378764818329a42248a52817f00840a380c100b6000c30280bf0b42067c1eb817926f611240b98998833f168459441798b42264c02d80030c0a0f5c9bd8173818a17440bc40c1940e112450040bf87ba055c01380192606000c02d84fb019e1dbc3f887ad0b9602fc2248a2e817f009c300895902e603041668f51079a02fa0abc05b0042000c2b2856f0b12050c2e58b9d140e0f7c4cc414780b6000c0a380a58aca02945ce8142828f00840a381538a8a1e6a0a3c19f00b6008451c800303b21f7c2e388d5117a076c5008a4f028e169c2d2876f07be469411e81af07ee009c3008019059a054c6db81f513da034438d836901d222cc526414794721f7c02d80030c0a17cc20881470e22294c37a875d02ae431a0a3c02114020e341ee8a15028e264c0d78ba283b728e43ef85c711aa241c432819f0042112416f8a070406076c0fd876f0fce0f743d686ef0e7507ee51c82df0fbe171c46a890700b62eb453441db93e600845038a3905be1f7c00185a70b4a21241918ae306d60a6c1c889b083b329942248a50833f000c2a141798822105c0bc4143833e161c0a1899e82e70d048eb40a58af615bc532406b8fce009c2088019082a169c02e85d1019e09c4363405b800628c2010c1d902e61a540b981d900b6000c052802114721f6403589950b2a295c2ba81db03f60f8450a87cd1495076e4ca85f30c02104420a81db03e61a7402e41db932a165452b85750ebe076c92188c312262ddc1a241db932a165452b84491375008602d800302e628e40ec87d900d600842fd841514b21604100869503b602fc50a89d315fa0e341be838b12e627bc14789af04de25946ec420180d6000c05281d914721f640b9805b14b2160434a8a59132a0e843028029004e180420881db017e285416883e115fa421c82d837d07460ce483941db96ee462c81d4189882a2bf487141578b02119423787030abd016e0b981d90c0a17cc001806b0e220e8451c80290042009c3008407082217ec2098415082e1bd42c381db0672016c0ab80bf05a20a3c1178a3903b205cc2c3805b02ae2854001806b0b4a16bc14e87b91b0d055e0ab81890491061e46091cb217a11dc7b2405b947201ac0ec817303b6016c2ca83a10052181419c85870dea17cc00187110042009c3008407082217ec2098415082e061c13d80bf142a0b441478201045f438487390c7219e41dc83490430db2049c20d841d0c8219ec4a442018fea17cc3008411082a1744100869d0a1108060f991f6830f161c37a87d90ebe104420984150e321c5438b871b05be24b40d48201045e1744859818684f7161c124c7d9123222820edc1db014a080c2ca898e8407104c20b80dd000614e20edc413082e03741b2817303b2161c51c86f50fb21d7c30285f3000601ac3888411082a076c38c87150e2e0b7c49881a9040216941178203217908be20a8203246e230c2e8891321ae11ec3c542038892061a100c4070822104c20a90e1218e433c224844d0836112c21b41db82e607642c38a390dea18142f9800300d61c443008411082a076c87090c708de1a7487541db8826105c06e81d9147205cc30285f3000601ac38885a503b61f643af83ef0402293c52f820311be1a9c4eb80bf04d60c7c4ac42038dea1f6448192e28403161c37a87d907de080452686e1118a1a9c46189d51226228405f42018b0e1d7c2088415082e12d457690c321ba230c23789130f1505ce51c81d90fb21d7c30285f3000601ac38883ef0826105c0b982010b2a290452286f50b6a15c410180dd14861c645398aed118e230c43985d10ba6241c48988e30e721e2c34f86570d261b02101c003148207640b982011472165452289eb0e3615c43ec8bad120a23d44508550840302944c8417382e6029451c81d91336000c4ca86f511ca1f643af820307921f743c782011539080e0528a3903b2266c001899502ae02fc15f898482e7291c0b984cd03b218142f9800300d61c441d08a39004e18045208a4507821bd40ab80bf05a2272c15f906882e707640358a390006104c20a84171482291c2d288b70f86080c06e82e302e5080e0018a3903b229045238157142a0e3429e41738052008401380190826105c297817310260b920abc75f04761e720a1c565099a1252052c1bd0c0a17cc001806b0e2228e401484110032105c0cf81570b5a07643af83cb014a2914520814314521a5c0ae8535148502960ec83cb0ebe01ac0de800302ae16b40cf86050be61c4451c8203045e07641e58a390fb21d7c0d0800314b208c434388010d2602f405242038fb2104420a84170dea438487390c70f1e11c427286a9123507660358a3a833f067c2c6858914b9067e524858b1481055e0ec81bd004e006420a84170406067c3e185630ab6055c2e880d50c6d080e20a84170f72174c2ad419f83b2105420b819f0aba158c3e281570ba206f4013801901aa080a117c1bd00d6) (ReplayFast.packedGroup 6 0x1f443df86c3000a16ec2258d5d1cc212c40838d2b089a370c09b84350c5e01348e082a501de103410e869d07160f7c704887504ae02a436780310b7e4b442208e5d00c2021c41388091c821fdc1a1811d1c490f7e59380b107be0352226c1071a560a9407780390c2a00cc1698e09258a04fc72e80612681112e2dd8511083a359a223c3e703f110de7308d6711321b22033c0670bee17fc30182e5086e16f42c0856919ad10de03385f70c0617fc17285bb0b7a33542ba8cd8883b363c258441b8da21b4c7328da91c49104e61b85811875019e3df8413082a019c20b8e9308da39c220bc48308e6397a033c5ef0c0617fc44c8066882b10546ba84751d25105624484731ac9104e2f785bd22de117c89b84131ce212246ae4413890612146ba441187ee16ec3f4876f0751068e0d184490916226c44f88c3093a1ed42a74235846a3244358816304da195c6ff8d6e880f139427390871bca42c21fec58113f50fc61fa87f30dc5076e08f84e5097d06de00b81b707e2257c1f181da87e30c640c441b7802e06dc1f081da836f1df40e481b68437086c1098a8a87db01dc28340b981721a3c16643df835e0f7c2fe43e587fa39e418f80e9151d0f5e150861500660f2e03080fd1b810f1e3df87bd04da0a2411390f302e205b42a5828e828302bc0a043c5a17e1dd21e1c75d0ad6237c46880188783192412e86250e961d0c54d868d052d0ed633185db0cc10ea63258a808007000c57343a380062da21b6c00316cd0dae00192ac86d3000c589436780061dc21b0c0030e4d019e001806686bf000c53f435980064a2a1a2c003250d0ce60018a228657000c38f4159800605620e0c00303810c8e00188788617000c319430380064a32045c003011506ae00181aa85ff000c8ae42f58006466a179c00310490b9600191f085c7000c8e842e18006243a16fc0030fc90b6e001916a857f000c8b2416f800605ba0b6c00302d905d60018174853b000c882402b800600aa14bc0030c15098613090fe84f7000c1fd854b163e4aea137c2e905d63d8a130c2e905d63dfa042c6190109092614480e1044d08be3e286c8841308c44b640ab89ba02aa101c76d0f5108063568b0883f71fcc8a6409f8b76027a0f7c0b11555076600182fb031247b20e1c5691b4d067e3ed876081e31b7c07841738546270a066c15b03ed005e0c48017033e0c5c8c28a10802f005c16a82d303b100963188188802f098412f819f23ae070c12f825b002e0f1c7eb886f02ad005e00b818922fe0c5c4c540178312009400b80cd02e60c6449a4173878e05ca0edc189062e0c644a5419f8312076c15f819f04be07240f7905483b7076c0e1c1c303120c5c4fc41ef84be096c0cf8189057e0bac7eb41db83b6098412f83b5035e21ba0edc173033f076c0e1826104be0f3c1e9819f1356262a0edc18903860c5c51341d98312096c12e825f1fae0bf47e741c3a2fe0e2c2f58188836f096c012825f002e0c2a0d6c3e71745067e51383c913f1062612f825d225e27120c3c3e7039105e67578ffa82e7096c12f815702bb3c7416b8fd682af0b4c1748f3682a7090c2cf81f6828f188448a41438c920ac48da40db8a4647ba067c3b9076a1a3425e40c78d6a1af454d40c599b212cc5c740c18c7e185414b865e817f012404c40a580061dcc3bb8ac080d719044d3405b82fa1cbc6bc40298c3a1092001c003072626a418d8003071e2852013c88d1379008635684b1144100663ed9214800728b4010815300b601ac30285f3000600a43888143014a006451c8415082e16b401380bf08fa030486e80c71ee1030620a841709c6082205fc411082a05e485e40278052000c02d806b0c0a17cc3888a390c021044232846901821bd434e90cc8033128c0138411003210548cb81472606499c23280cf1ec100a603584c9017e01ac02d80030c0a104420a8417018a00a423e80db09023dac9bd84e31ee1036e0cf80be805301ac05f8411082a00a40cf84808053105420880c5082e42dc03584a3247602fc02d80030c0a00a400c937b217a139c7da819702b9031603584a32476070c05f805b0006181401484110032104c20a841708ca11ac0cf84811eb23d7c9bd84911eca293c27384b51e2606b452640bf82ae01ac25180270822006420a9197014a48ec98180cf1eda11947b040a5899201ae02d800300d6029403580bf00b6008451c80030c0a17cc2088415082e031438881470b4a16bc3ba8a0d0dea062486e90bd2396031e27281ef1f85031605f805b0042031c0a38411082a105c0b990b7217a139c7da80db1eb60314176907d07ba0f9c4c44173882a105c0b990dd09de3ef406d8f6b090e436c3d382ed212505ce208841509c613947e180db1ee2061c3d382ed2135051e2088415082e42e486c84e321c1031e05f805b082a051c063836106be403c1739094828f02fc20884150f421e940a390bb05de41f20a3c7a50f4202fc20a8417028e424c17790da828f016c3d287a1017e105427281471f520bbc7e041478f4a1e8405f841506c2051c84c901105e6036c7b74147817e105424380db1e460bd47a540db83de2ca2035c0bf00b6000c20a815703b2070c0b9814701b648ec86987a100d5036e0ab8411082a06dc06d85d12171036e01080db07ba27f20dbc415082e174486c40db80b6))) (q (q (ReplayFast.packedGroup 6 0x34d408f80831086210440c88f100a6052a041c05500ce00f40428d19015213c469a811f0a06350c368867d1a5602040078d1d008218844d680830df623fc40c814903020a8420e80048107019c01e800f1a3a16ec2de877d010616aa054c067007a003c68e85bb0b7a169c041c1f305ce349a040c067007a13bc2728d43038a34d202ac0a901c2019c01e867d001e02040028039082e01547308dcf00820a8c3fd8b3d1c1e210c26d8733101a45248db4055801e02a40708081000a105c01c8067007a19f42dd85bf010602142258121026e094c30a87fb00aa20f44218845115e14ec2068067007a136c28184f11cea399420d811f098220e422a8802826f019c01e85bb0b7a370c309813709b6140c27886751bc6374c4458887038e047c40d88f10df61e140a5413780ce00f42dd85bf0b7a14f42d287330e9e1df437e8de2810b019c22d803c8107001420b800f0b7606040cb844b0242021415187fb1086203404180ef09610216033803d1b86184c4c18dd3038a36a46f184751b750206033803d0cfa10fc0408dc31b9e371c27c8061083a03bc35d81811bbe11bc04240818eaa1c1c033803d0cfa16ec2df80811b22398420e85390d76060426d850309e20a7c8be8a1f1cc9020631087550e0e04f409b80ef09f2366c0aa8181010246dc0dfc4db16790556033803d13063a640e28da91d3e11d4716413d8eaa10fc2dd85bf0016018420e84370a7206046ca84db238904de310829f1211038659c8067007a19f40078d311cbe372c7448055000a1aec1758e92815302a459c800f1b96019c01e84a3044a085408a8b1505ce391a054c4a30fa21efc3648067007a19f400780a91b86019c01e82e705d6390473881f3040902a621f800f08ca02a468e8d2f0c420104248842305ba220c454831d095902a600780a901fa119421f80e1268a371a070c465053e0b72054c4a308ad0156310803905464d4a029c7851281011614f8b3c801f003c02285bb0b7e14ec1ce91d4808b011400782b5000a0a4409b84db0c26119a022c469001e0ad40028039054e038409b829106aa1f443e3821d0b7a112c6958417069e0cf471283b9023a01146a48e5f00a62d147044053881a09540548052808b39041778e70801f0d5c09e8055001e0d541a78067007a011428084f108ee39d209ec055001e101409b800506aa019c01e87c70f7e19f41a78357089639c472087ab1cea183c3c38067007a16ec2de85ab0b4a06f427888351cc901560078405026e0014033803d0f8e1efc2dd85bd007e01541a783570f5604f426d84f102aa45bc2d581bd037e052c40b88870cea34fc2378d30837f047408f841508de3aa20aac405000a04dc007834f06ae1efc3e387ab027a136c033803d09e2184c01f8039084e220c3fe8155023e34d44088ea882ab00143098137007e1efc3e38357069e1eac09e84db084e222c40d8067007a16ec2de83d9029504f60338d8500790156007805506aa0d5c1a7804580ce00f43e387bf0b76085410e85bd008901561aa800f00ce00f4281834f0865003e2028137000a0d54033803d0b6216f43498d49069e470402a844b03a604f42048613039a136c28184f1089a105c33a888111162234457881b05da34047238e591c9611c405186d1023e1e048988aff03b6055445187f70fb21d7411581bf2566060c38c85e904aa246c48988df08b2003c24d820a889b349c6a18d351a621cd48c7844c839b0d548e080671b9a00f202ac0551b6104f610a821d03ea001422581d31c820734033803d0b7616f46e685ab0a0613c43be8e75027a3992202c62922e21012210c11d084110161a782150eaa08943df8405021a36841c0847288ef39046c88d5d1ce2154c73244758c3a4dba239c7d1044a47841898b9e8867019c01e85bd042a08740fa85bb0f7e1f1c219446980ce201401e446780724d8a14ac067007a14042dd85bf0eaa14e2091c067007a140c09140898066017c14a808888bb0abc649444d8c261792102c067007a16ec2de82048897112c01f80351a31112e6c880311a55111e0588690884300fc0a5918f084110de0cb841c886b066c20ec5bb0b7e1d542a041c78da21b4c0e38dd2882b16fc2de8e291af63a2a0e3cda91b75055689a803f038d019e0aa8067191d06b61f780e310da49820aac41502aa159410a821d035a107421a8446883b019c2b28215043a16f421b845d02b60e3c0fc844d077e2cfc5db856b198906b66d6815580ce159410e85bd082a107420a8565042a08740aa81f9071a06b41df80670b7a11342258b3e88bb33a4677444d995615ac657444b80ce2edc2b587ae883b06b420e4415882a019c2b687ae886f019c2dd85bd083a339c676857119c510d62b287c70f7e0f9c0ad87ad0e0a46da20ec41d0afa159c675441d99ca15ac670441580ce2e2a1efc3df172a15ac5c943df8ada161467540678fa21efc20a86c3082a1f443df86c907be16f4033845d0b7610d420e8e5e886b0f7c2de806708ba105400280390b7612143098d65096203bc0838d31006a0a9432e88ed101a021c20bc05f00c2003a20ac3df0b7a019c22e84151132105c72f8e9308f21aec7444415882a359435d847f1d110f7e2de806708ba119c23a847308da0f7c21a86bb082a226473844358fa21efc21b43df88da11d423380670aca) (ReplayFast.packedGroup 6 0x22648438621121112a644c9086828f127c8bf849f01de0f5c16982e709524b1428890491cf20ae41578ee9028e4092254c2e702ae4b0c22c8013003602d424e846988d21aec088449f87ae0ba417582d305ce127c82a8e551eaa36cc25e85f70bde1a34040866f094f0e2c384449f87ae1c2424082e905ce055c22c8f330526122c24ec6b325861a145a280b7087d0f5e24f917f05ce0bac25390ad07ae127424f81071dfe00cc30a92f501de39e415d80791b8a4242253c49f22fe0b4c173849d258a414c28883d7093e041c77486150542364c0778e79057601e46e2904a893f127c24e44a19b662be4384449f89021c2224ec2e905d60b9c6ab81571eaa4b0c009801b016a02dc24e849f0496043401c818f0716026a24fc2e705d20bac7aa81572586004c0bd8f471ea60a842508e79093e0aec31e80791e911286173815705d60ba47aa92c3002605ec7a382a11cf20ab4799863f093f1854689449d85ce0ba47a982a10e1212561c5848b951e0c645d043d787ae45fc1eb848109150f5e24583d7258a1b121ebc48b05d60b4c173905520a614448248e79092a0aec1eb837f2671125602082ad204a18fc289448b85d20bac17381571eaa3d4c96182a10026006c05a848b092a126e1cc849981e6498a24ac2e705d20bac7aa8f530542055c9618013003602d424580b91e963d343848111055a3ccc31f8499092a239c3f387f90d92072c0378f48892b18fc173815705d60ba47aa80b91e96126447387f903963d2447b88948807100c61a44938336235a245cf4d1cf211fc04c84899d9a03f454744879a3e197418c8b32890b04dc47b43d785a60b9c18290531dd20f5c8254481a4f6034a23fc24b022511de4da8e9c88e7270484844718d6610fa234c09b0d76119e122811288b726b47a344598c92005c96186850c46006c05b82cb052e43dc3b983b88333010c46d419191ae06440cc803888af3d2c7a484911e99115649d8bd0804f3fc401393571fe5009e232861326f2124401388e6889b06fc2a1442385e60eea004c61308ca12440048422866b021414b42e3802e1f1406f82e3066a10c2225c191007110fe00b86670c461ae40708296886f2f0479444358f3204ea219c2130446044a213c13102fd107617582d91fc1106e29787bb0f961b1a20bc61f0f05105618d83151845033606683e888131ec455e440586ce1582168c66f156204ec1fb82d0814b0fdc052803c880716142b58b8c87e34b5443a882687db04f496843df84d21a721ecc3d90d8a2264995811087b314443168ae082e30fe40b88038878309140748038836b0b140da926d223d0ea631683a2873b1af41e843798a2e148c990909086db01d4038803884eb184c31e865a821f00fc2128881022e043c1b2837104ea41ba0ffd0b109de2cf2087c2ad00da066c0878ffb0a3e3602087c2ad021e421c0cd806d050e0d5c8df90b1067a07fc837839f0da61ccc4514333854a18fc740402989de23248c7802885ff0bfc1998fc909d23eda199c4dd09be3eea17fc84f1f950bde32481430d720bcc14b87290079081635687f307ea092c8bf80e923ce081401c81c719ba2be42f685f7010a0b7e3cc869c840b48a48bf86ad0fe60fd41d680b7040a05a416792030e8e2ac2151c3f506ee0dd410280b700710a56084812084fb1c4436d86dd0d6e1afc01e4005800a0fc213dc0050781094e00283a8818f0014063422b800a09ea113c00516d50896002867e843b001426b4215800a1e5a102c005080507d6002837883b700141b64129800a04a20ebc00503ad074e0028830839b001454f41c7800a2aba0e2c0050665065e00286e282cf001454d4155800a2aea0a4c005243105160028724827b001427f413b800a170a09bc0050e6d04ce0028920825b00143724123800a4b2a090c00505fd03de002813281c3001493e4069800a01a2054c0051251021600291b2810700143c44081800a1d12033c00505bd0156002913280a700148ad403d800a1f5201cc005044d00de2488061101e12b2007c00507da110a006cb9907bd0016002816700190016006819b0e66003c033803d0b7616fc29d875509b6141400281210072184c01f842511061ff432d400f801e0034033803d0b7616fc280819b0a75003e00687d10f7e02046e1800f056e1b0a007c05500a635740548d91006e003c73a8067007a37342788e65010623fc40c8735226239040de8204810701540548067007a014c6e684db001a020c0078e7508361be43998166810701540078e750c22185c00286bb1ce1020602a80530109015600687d10f7e10d43644053825a0032007c123001b003c02a80811b860a5400280f71b8e014c6a58d1d001a04ec041868b1bbd0206029800f00aa352c68e80810e661d543a7800d1bc6071c277894c8103475400780550e0e35f4033803d0b7616fc28184f11bc6374c30e85e113050156174805300aa02040548d471ad20112054c06704fa00f2040c05300ce00f404080a9001a04846ae850f0a9902a63aa82950e0e3642040c05302760204041808585d23572041c067028a00f2040c067007a02042808d5d05ee39c2040c13b00ce00f42dd8215043a16f42d285a707ce07d202ac05305d23452029c00f00ce00f42dd85bd0cfa015468e8d2b0c4201040428d19010202a428184f11a86)) (q (ReplayFast.packedGroup 6 0xba47a982a1000e1ab40ab868507f6005c04c877d0fce1a6c5a580c71eae085414182e5057e065c3d68f4f066626047a34333a62a485c76383331e210cd64b782e4842b0b9c1748017000e0fec0ab868509461a6c150826d0d5a2a3c5ef831f179a03b493d926f17c62d3c57985831ea20854195837717ca376c5d940c78d361f9c06387950669026617382e91ea6185415081570d0a026411d8f4706823b3434e85f10c563d5c3fd8b3d107e13bc27187fd1e223d3c9bc84f71e910d0600384a3055a0a8413680be847718b434e40bf85d20bac1738a8f17ce0c7c5e680ed24f62f8c5a787db16e616143d9836f06fa2eca04cc2e705d23d4c30a82a102ae001c183826d0d5a1b247a692630fda1fc404c8201017e3b3401980fd07962b4c55e8ad5156a2b5c7a4823b1a0e32448f78ad10a6629e205fc2e705d20a8415680999e9a12247a6806d029a026405f8f49005a3d1c667863d07ad0cce273851c85a3012c1b1420d85420a7c77e41cb8656019a0abc2d305ce001c0ab9357209a48a48dc912f042201e493c904b039618ec35d830509222b3c18f8c9883971444824804126ae4134150863d07ae1194236904f260e41420c8c615267d051e02780d0800f051c003819107ea1fcc1068891039636cc25e80b10bde1a34040838b05a108360c89279041a1fcc00380170c461acc0e58685059609e607082970c8a04dc34e41cb832245fc93d814701a605720c8c007028e072c448827905aa0bbc7f28ddd017236cc25e80b10592404434680810e120d042fb85ef0cde0ae4770803501de2a447ea805f052217fc6ee808710121fe419986bf0212014c0c8900d069a45441b285170e6106468d48191001d0cce0778ee1202e049419980ce868322648034279828e072c44880071b7a3fec16c8fd7017236cc25e8ff30bee17bc34680810cde2a4414882b91f9e3b6402f870901de123c114c8991fdd072e00381470d760d049628511060a124c11482d50e1203bc1b981251dae00d473c8291055e199c7e6805f010e20243fc8279104e08fc064892516f6072c7ed4279802e108a114c147068214449628493000e1aec32b8fd70e1203bc1cc8ed9006a39e414882af0cce19b47e7805f05fa021c60f8c391012443464a82791fe2249411486b08733001c1b9c2b91cf10d06003814702ba4b0c34284591b061274009801b08d22e7a199c465068225d430e90208633013c46d4007828e001c448837306660b541778fe51bba36cc25e80b1059217dc1cc84a115f2042473c82bb06fe0c621ccc0070d890cce0a3800711223fec16c8fd71b662be40a3800711223fec16c8fd7097a17bc05c8ff31ff2183c1b98ed90e1203bc9098fef08de00d42ef8a1d06663fc403c8fce86e7051c003889106e60b541778fe513be06621b9c147000e22444ef8147000e22447fd82d903323f5a18cc28f02aa06460d792d0816b0b541778fe4800f06448bf8007028e02d4962851109260644077831905aa3f8c76b8613054a00d473c82bb00f237147ed4319800e051c05a92c50a22124c0c880ef1ff23b647eb8613054a00d445f8fcf00f2009e6e28ff0800f06448bf80b5258a06440838305028e1444249800705aa3f8c3098e7905220ab47e6863f0cba239c3fc80271fb64d5c0e5c1cb1fb9009e73c808d020e005c0018442800f02d49628191020e0c140a3851109263fe47eb8e7905220ab40138fcf00de0bf43648c1f000e1f9c3f88413167630da001c5ed0bee17e40018b52831f3fcc2488ff0816b06440a3848702ba02e496186850026008c05a80b70596063c088810d02f6092c1b982ed1d923c8c78f82a51cf21af435a82bb01c201e418c8f2086e7051c0ae92c3016a063c086824b002605ec05c84771e39063e0a3839905da05749619265016a02dc201810b0072063c96c82ad1e2e0a44009817b1e3e184c34282cb0046006c35e86b501c20dcc47b84431e424de488c841486e71a1416592c30046006c00b882b026e0b941b9872b02fd105647b837f088605fc790851722a1100e0a3815d07320bb496180b508fe044c5b18f25047e07f41e6831716c90f661e98ca48733051c0ae92c3016e02d4009926501723c741cc810b02f600e44da8fef031e4b6414882ad1f9e18fc78e803b07af184c9aa4399828e057478e92c3016a044c12292d905220ab47e7863f028e3fd41eb83d91fdd031620180c482bb057416a82ed1e310e5e2488f22867f105422a41918e1212043848147090e064419f84a3072e0bb476482a509290e5e0a384870e12462478e8ed9054a03d42458ad307320e141cb82bb15aa2ad453c826d1bb50cfe0c88147090e126c16a82ed1d920a94245833f0575126e0a384870e123b64152849b091511260bd8f1e8323051c22481471b7a3c7416b8fd7258602d405b819089273fbc16a8fd8890f3fe41768f2a88930b541768f1909264b0a21cc05f0c7e0a9401a8613090d0c6631e8061006a184c9bc88e711da1fe44068889087210ec04385df0cea145c18f83190892136c61491af0ee90cfe7958f191e4a3b249618685003602dc16582e30d921ee41dc8371067e0d0499c8ec71e5e3c8430883ca87af184c7408b60828f0b9c16982eb05d20f5c24f80ef028e415472a8f551b6612f42fb85ef0d1a0204548866f206e0a4415c8eff00be) (q (ReplayFast.packedGroup 6 0x2c0ae800706120c1c78e88910d0a0fec00b8ff901123b6415280f5005e04647f7862d01e208ec35e81bf1ffa18446e28ff10ca613848f7896f0751046676c80f50832445c4da8acc8113002c4488089021f27647f740f18c5a03065a5869c8113002c7fc815d1e3a022404a8ff10c7a02fe01d841907ae026688b89b4812b0ab40a6408985220c6c18e8abd013a1fcc8fa404180f23fc2019d117031d002e0038033008203a4005831300df1d54079400b800e010401982eb05ce0b4c005905505d23d5425480ef0c4201bc77f92f5027e11ca037c621061203a405883fb008601b4082835f024203dc7d890a509ca043a020c03305d60b9c169800b20aa0ba47aa800705f601bc81b8293012a2264843804103323bfc356912315461afc8488b57192a223c0ed884b0a2e1ba4406888901124bcc0c084db0a7d025684f8099206e0a4c058862103323bfc02f80fd12ea11941db909880df02c41fd8017060e0c2403792f5012a22648438b3d09b6034c68580a91f6202fc27584e504f6189413e90ab214a1f9c2cd821c812b005c0588307061201bc97a83fb213e025404cc319210d025616e80b108ca11e40699099215602a43479163234243ec2aa8453017e16641dc827b0c4a103a037c043056201b495d80f1012900ce17582e70016001c17d90ad054200cc81b809901d20c4c079873300de443447380c080df065464a8eff00de424204cc2eb05ce002c00382fb006640dc17382eb215a185415082d320aa0ba47aa8d1f03323bfa019c03305d60b9c169800b20aa001c18390ad0c2a0a841748f5501620fec00b81e70132421c0278173021203540de921324ba17bc26d834b035e0db414a802b1f6204640f84173809e0c9c08a409983ce3bfc0778307215a0a841fd8099021205cc0f5c04b03d505ce7d88b3d02e6139484880db214907ae14a814106d902660f38307215a0a84058909f022a08fc0f5846508f2035484c90ab00961a3c9998fb1013242920f5c4190e99079e1848307215a185415080b107f6005c021806d06be041408c812101ee3ec485280d5037a0d140fc840703e102662728b3c80670bac173800b05d23d5416990550d8a0c648438007060e42b415083fb013200ca0abc6ab01e308f411540339dfe42b406980a91f6202fc01988cf167a20f427584e50ff242ac85281eb06f203c205fc1ff1f6102a605880a903ce01d4090409985d60b9c169800b20aa0ba45858f548017001c00b81570d0a1ab404c8b270016188c35c80bf224607d610c827883b706441f28bcc83230c6c18e8abc817f1aec35c8623164e1ab434283fb002e192417b829701c204940d780d28017055c04c80070016144405f91e701a6236c02591230432479c0a3c147096102fe00b800707f6055c342800b013206fc17380b1114e083405f9085211202c44538ef7006618540c880ef027e371483d41918162229c77b803301a6236c0de804b03223e920dfc62b018e1a720c8c615082e210c41f88190ffa44c49bc908101b641ea05fc2e702ae0264058800b114e083435e8b27000e1ab434283fb002e02fc34e80c7026e1dbc3d68651052e04b407088490372034c13581bf0b4d02fe05f862b02ae02640588b2703220ec40d782d101a9064604c800b0212001c135862b0bda055c18382e70162229c1068b2707f60db414a836303ea064414640bf8d36055c003826d05ce0264058800b114e08342518b2701a6236c0d7804b028e02fc0c8c393167a0e445c0414784863a1201bcc9b063e2b42005c157013202c459380070d5a1a1417382fb16961b243f8800b23ce448c0a3821904224d5c34e80d311b618342f8804b008607e449e8191006e40c468f8ef683233bf481a8a89213900de46d80431a162cf426d85a50eea46bc29181908017001c35686c91696055c04c80b1164e1a1417383fb002e0c1c001869d0c1a18ac316833303b60d3477e9085213a42bc01980fd006e4cdc2a282dd08f242a499990a309c61b442128c8d1102002c58840379dfa00cc84e9085212e01e42328037211d0d365a586850d3a18b41fd8b270d5a1b2418380170006076c05883330c1a0d3483f8ef700660f2c03c907a869b0fec59386ad0d920c1c00b800303b602c419987f10fda01e41a681918dae3bec0c8908c869b48042264341847a22ca0edc0b1002e010c03688db0056035408281b306b2076c87a8123078e109a199c291041a010c036844f21ea035204cc0070d5a055c34282e905ce005c04c91e7154a448c79982c50432084414992790666188c35c86bb087e038414b86450c8e455c543845715260c7c5e8433385ce0ba404c8f330526001c0ab8685154a1ab417d8f530c2a18fc32e8d1f11ce3b348868c951e92225432784848133001c35681570d0a0ba417383fb002e026431186b90c920a5c0b381971eae3d3c34e877d05c201543d6872902863b34019829f0a3a138c2738f47266a3c4210ac6230d0a192435d814305620bdc33782cf07124b6204cc1570d0a0ba4173800707f6005c7a982a10132085409f8f4906661a6c0638f570c2a4de44778845082e3c44217845a86671854150823b1d763d1a10ac09902220ab404c811105ce0ba47a6800716963d4c30a82a102ae1a140a68f4926f2239c47687f911121a7488b862d1e9600247a3409985ce) (ReplayFast.packedGroup 6 0x1c4888027016a03bc18486c70fce07ec36280090016043c76c8ffb1fea00cc114861908f6221447e4033804e02d400580790065009e0048007004e479c186804109021aec04491228083001c0138009002e010431186ad0d7244bc891868503ea2c9a020c027000e0aec35692630077479c0ed9122804f0024003803b0d76009c0218107114e236c05691b8804f002401d85110016001c356854b00823b647f78ff9006a184c152802701a2034c02580a900160a9400485111fde184c01d8007006a009c06986ad0a9603440258b27035e051a013c0ef027e009a020c0090076001c02080d30d5a152c068804b00e602a68dc821904224c1c0fc4073801200ec06986bd000e1ab400b8b27035e038403981370ca20b92039c03b0012001c1fd86ad0d7a034c2a580d100960c1c59380170d0a06fc1b183b3007a06bc07088f712fe004414683930e6212c4121852d02450106356854b0d7a0fec00b80e9245245fc4b3810901462c9c0df8041019606bc091836d02ea05b40b7842706c5010635683fb002e043c34d81370ca20e8c09687928077002400380410d5a152c4529229020a00ea020c0070012010431186490d7202a4288800b01a6031c183807326ae0c14078849280830024288800b017e3b647f78ff51ff200d430982a50796010205fc00b0012144400386ad0d921fc42a58b4b24c6043c4888191017e00b402580790dae0c14800901520163e1c34286131aee03045c2862b2031043e08783d916f9043e1e783cd172100be3478463005e156434791a1005e1bac1dc40b5801602d40bc40f1801603c416a8fdd1dae3f6c23280fd268903c676c8ff3031e03f42328ad8818f1ab400b91b907462c9c0d780e08153005c07480a9074502fe068891101a902a63569229024a038459340a3821207aa04cc00b1f160bbc7c14095816202a4926403b8d5a152c021835f07f6005c5938227036605bc098814307721ee4364402f81621a3c8d083c508c50026005800707f6005c448815d0d0a0024077802f027e479c35d81bf090e00ec7908f2f0c22025476482a51b8a00b401a8448812b001c00491e7055a002c4488009005e057434280950d3a1df4003803b13b23c7c00b83fb23ce06fc797917f03263c3437e87330336268a04ac00b000e0024017889123ce01b400b83fb02ba1a140df85ed051a46ac4bf403b801600bc44886bb090e005c00383fb02ba1a1400491e7037e04fc07782ed1fe23ff4308803b02f627640168ed9054a371201dc00b005e224435d8487000e002409f82ed1fe218f48bf815d1fde026401d8c9706360f5a017c00900160574448800707f6005c088802f0d5a08548f3402f8012001c0748113047e18dc088847f0016005c0178f1d104e06d43568b4b0d92479c3dc87ed07720cc414e8094805f001c35686c90fda1ee400491e700160bb47fa848701d2044c1228637022211fc077889102ba043c3098b6111061ff403c8ff126ee00ba04ac09510fe0f341e78b5c812b002c0048111029a3c847928f1d000e03a40898245047e18dc23f815d06360e7c1b883b923420e5c50b402f8c2611f45b0888311520e7c2568371031e0ee48d040098012002c44886b9000e1ab401782ed012a3c7c311815d0d0a0fec00b911101460a5c33386490231028e0b3812d06c50256005802f05da2244004862302ba1a1400383fb012a3b2435686b9014602fc89140a3802e192414b86cd02ce065c7978f2709c625343998a90812b002c004889102ba1a1400383fb002e1ab435c82150626028c5a24009800e002c448815d005e0bb400480950d0a03c478f86b502f608ec00986bd02d2031c15d811986262d5c0ed40c78d0a18b400b876f0d7a10ac1fd80c7131903c6005802f05da3cac04a8ec901e210e478b40f1801600bc1768f2b0c26005c003889102ba002404a8ec9054a1a141fd83090d7a06fc79780791e424de447680f11112065c33a84e31e4d03c601a88e711da1fe444493210cea2e1428b84db09c63c3426a8f26812b0024005802f05da3cac448815d0d0a001c17d89d91e3e184c04a8f1716be18fc552865d11ce443464a8f21227e225425884110d390256005802f05da005c00383fb112205743428009012a06fc7978f2b13b23c7c3098f210d7a03c49bc88ed11124cec9838f0d15521dfa078c291032247d404e4009801600bc1768f25000e002476480fd0d5a2d2c931806195ae0f3c55e4009801600bc17681191e423cac448815d0d0a001c17d80f11e3e184c0048f1716be325442393788013002c0ae8007061200bc1768f2b02323c84792861300c22d2c36492630f721fb4004831b063a2b2c1e483d303360e7c55c8db715050186309829100134de447388ed0ff2222400480608233005c001889480c3445c791402f80c2001c017800b1122057434286ad22461ae405fcaa5014708645ab847103b50186005802f1f9e3fe431f8b83000e3c74448815d00c202fc7f786ad22461af40bd8b570092022615d81da80c33fd435686c90fe21b5a017c00b1122022435d800b02323b64044807900163fd40058ff100c2102c78e802f01ea22440ae86850c46005c3248297000e0c241fd86b9025a065c7f48ff7222e09640938ff3031e028c23584ad11561ffa08cc089001622440ae8017000e0c241fd82148113))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc00e80af0282078406a826322da0d140d882c902c2016466281230242325c6438cc719921234120401d800e09a490980030016031c1488007054e0d5c19e8393072203f45c081230242046402f80f91abd000e06384a70006041c251838b018e4b14288800b000e099c2578035015e050406a8391037a0072028cc9b062e30ca00ec0c7000e0a9c1ab833d003a04c417e8c1f186e2cdc58140358726000c0838109018e4d5c257810101de4b14288800b000e099c1348291002e0a9c1aa8357067a0e445c0803500a215040ba80a100d617742f185e70ce21a743be807520fa19ec824407580ea423c6658efc80eb197447688eb111223c433a86fb1e010146295850c806b00e402882488007000c15980068007031c96281250a22002c00b800704d20e4c07986c90f720eec3e0851b01de099c14882a706aa0d5c19e8035037a04f400e800316a6110c09882fd0ce21a0c03582c1182500d628880f30d921f04092851b01de4b1400b922301aa000c5a983ed014219c4221806a8017002c018c0c7094d002e1c580df018e001c134800b0132277c909810f024e032419e8136801703bc06f82d5018e001c13380170a224b140678107020204241c5833d07260e440a580f10d7a12bc06a9357001615040ba814300f60d12005c00704ce03540de80df07160e441c9833d06ae0d5416a82690522057402c807702860794054800b1f323bac82c8031010e46b406d400b85aa05bc0a7808900ea002c21c80350052411a0b7c0170f5a0afc21e854082bb001c133801706460d1422081770285033e00382b3018e001c00b851b024a0e2c1aa833d07260e4406780f3104e1b2411f85fd00061eec3f889251af1055e01a86131b89053e0c58c96829702bc06483f1021d031e41b80c701be2cbc3628b890d85031e06f8017000e09a441b8313061e08645a2826706d60cc434280c681bf0a9c00340bf867a0e3c0798313061e2d5c10c80bf1689035e00b80e90626037c17a80d70026011c35788cd092d051e0a781aa8263414c0988ee8803b3b94818902f1f22007481c405180a2349421c8e50828700e412480511c2e10e4690413781fa06bc164413188724122095c1a10411049e16a82ef205641ac778843920b5048e77f82d91dd1048682482d9210d047616a82ed1e623d0476584391e71046681282d9206d03f605880cf059103c68eb812b07bd038681282d71e65036e31f84390cba184482e40a9a04e3b8c7c7902d204640a401a80a8818f344434e40c19dd20b5c766406b818e038412a806b1dee3c047698ef31dfa036c77c406b818201ac7d788bf1f4903868129031206a3e4481c902f2066095c06dc4ef0da6093a060c05f0062030468140c78816103484540c1a21a00c402f825500d61fdc17e811d032a41b2035cf97208a412c82b905300620474369861100d502fe3dc83b8816b2734008837d050d02b66bb86748153074401440a38ca208b204cc0170fce07043614095a5861a14165801b016e1a74171869925860b2c00d80b7026e37bc328828e81133bb4777846d1dd501d67cc8f9d08da3e6a019c8f305e2248a017c5ab0b5e0d9c73e4027963a0c5c582401d806a00a2005d05d20c611b48344009809a03a4136828922e217b42f780df0a9648bc06a82cf00c201d40914007800e00cc004802f004e02d400e83190162002c17d9123042249e40c8803f114e0aec551808905de3f3c7f78ed91fe2325442588890cee445c7f94089803a00bc00380332246084493c803f0012009c05a80b1114e0aec55186ad0dd2064418c84a300160bec7ea90071dc200d402f8439201a223c64a884b101a021c18f80fb19461bfc65085d1076e353a019c009003a12040058033000e002401380b5003a0c24044802f0d7e19247fd83191fde00fc33580d300e611bc7f9868f234243ec07091c28113009c0038009003a02d4005831900663fbc7fd830924062be43f387f100e61a542418cd916763292039cacd063e325a019c009003a1204013800b002e001c00480b5060e0074184831907f6025404c8033055e00fe0c8890080670bbc1fd920315f21fb43f387f10322043c019804300da055a019c1bd0c36407c8038ee10066136c27585430a72407448f8340806700fc33a888b1aee206c806814b01b6047c80d401d800e479c013800707f6002401780e9016a028c04c9117027e09ac8bf810701de128c005801d1db23fec7f88ff3006228747fc88991fde11bc64b8b3f198d0076013800707f6002401780e9016a028c04c9117027e45fc1848109020e03bc058800b002e0bbc770900d006200cc32488990d7e0abc00e80cb021e209c09b82c70ede0da43d5862523a5007680383fb01aa06f4030801d00ea0a141b6812303ca074c80e8a3f1fda13ac2104061851a0d140b780388067407c1528dc50c1a484c30d402f8012009c05a80b1005e010c06880070066479a020cab1059d00ce017800900861482017c0730012009c05a80b10016001c01980610d5a448c3628a250d8e07ec0ed8aa30fce4b343338041005e3b640c780fd159d01ce013800b1fea0bbc80b4061800e00cc004801701d204945cb83130f8a037c5e982f48067009c05a800b000e0c2436286c703f61f9c019819100823b647fa80fd055e2a3a020c2ef1dc2405c07e80608067) (ReplayFast.packedGroup 6 0xe2c1c9839106a600241ed80b50d8a480c25187d70fe2038407b802906321d4404c80f5863e328407d85cf11aa2194063cc6b19464bb458d409981322b1c5598ac91bb629da014c0030d5a0aec140830706a20cec1c5835300120f6c1f380e101ee02d490187f107220e4c13f83fb09b606f41488003077e150409180c71d8e1d4413080df00522cf404f80f51e35048e0f9812103d21454293803881ef0bec0c483fb10b608fc065854b03e60d2c01585ef0245038605a92030fe20e444e840b58012000c1ed8b2706a201ac15d830707160e4c1c883e7016a054c42d869309620382078c5250ef600f2070c541057609fc3568003077e1b243dc809f0a920c7c6508ca5193e10245dd40db8c5a31a205ac6ad0a861fc412187b70d91027e53c8abd15aa08d455a4099967e04c2004c00306a60e441c9838b06760aec183828104fe0a0c17d818907f602d400492030f761ee43f887e704a2190c16382c5075a00e404c809f052e18d421480e0813f1bb407b84c502fd026690187f10a85002605a839107160aec3568009013209443f885d70d91026614182fb03120c1c1d4862d000603c43428391050209fc35683fb01320e4c5a940998d7a08ec4b783dd0045002600180db00d602d41a9839107260d4415d8307050209fc35683fb00ae027c00487f10d92175c2e88531013100261a9839107260e2c1a8825100d60fec01c86850a82149c0048515058a4502098ca7d15b608d455b409f800603c4035839107260aec18386ad07f6150c3f8809f02621b220a0c141063e2c6c5be8c9b18d6328c75b8ca4828329e45428ad515a22ad475b8ad6826314fc2eb852d007103c63cc83af0c85036e06980b580060d4c1c8839305760c1c14186ad05f606241fd826b016a480c09f87bb0f721f9c32182c7075a036c2a381330a8214bc26284f301e1036e90187b90f761b14001835307220cec15d828104fe0a0c35682fb03120fec0848b47128e00e4027817f0c6a036c14b40b584d6000c1a9839107260e2c19d835105760c1c140827f05061ab417d818907f61a14098854702221af40a083a904761da405a4141800601ac35682fb03120fec02b854302820fa417287a70287065c28a414185f606241fd82c5075e00ac01e8139098e132c3984131800601ac1c5839104d6133c1a9839306760d4415d8307057a14440f78b2707420f7409886ad0a9602f413580ef050209fc141854126ae2dd42a084db0d261ab414882fb03120fec00183bf0a2a158440f8525098a00ac01e83a3005a1f5c306813706420ffc43b884d05f22cf41328841107e23c43fe8141028e050c5954147801a2cea0a1c23518ed05061da90cb262641c209bc85110aa214c08b8889107e109413290091fd6224c7c24131872209ac4e84129869e000a093c337077a1ddc14b4121875a0482091c0f7060104860f183e8823b094c22141198e5a1ca414b411585f606241fd82c5075a05b401c410f8a4a14b401c83ad0c8606ec8d085970ab503f676e82d31ddd03e675589e281e318d414b40e18012150206fc26f1ab1036e29386ec81af207c09c40cf8bde0d2a063cebd1e1a0bc47c540ad8c36407c8068ee1015a401a055c0ab01820bfa055d0e9219a438c83c80ab21d5030627784ed218902fe5a2830e816b25bc2a0402387f60c1c03581690072008c0bf40a985a60ba459e8f3881433f8c16b8f2a813300e429f812902fe03dc28a40958a5a150203bc03d077a04b4398400985f606241fd82cf02ea0022035c3ad016e05a2004c3ad0071001e3a487530079000e003800300d6002403b862922ee45c40098ead02d60b34164868d156202261fb808080ef0024001806b00eb39e457c8047871e03ca019caf91cf100260038003001218a48b886ad0066035c189821124f200fa019c62900ed002603580030012480c89191e70fe6076a004c04700d6001c001918d24061fcc0048ead222e00cc00bcbdf0636325a004c007000601ac35686c5002e01342a580d102120022023c06b008e1b1490191e71711011e001800700ea011c8f28381166101d603592030fce1fcc03a4087809a2d5203ac003000e005c01f810f01d2216c11f800880d7001c001862f238227344ed8011002601d403592c3247e1aec74a80890182021c07040898006001c31780750d763a544e6801100d648fc00992c313b6470416a82ed1d963cc4043c299091501de8e9838323c101d60038003139a004c4ed91c1231a01ac9618e7922fe02d4245811d01c20a64060406b800e000c31786ad07f627340098011067a01ac01f80bf0fe649e40518211044a00f48dc82cf0ede1a72035c6ad139a004c4ed91c10c5e259c34e922f119a46c40b4405f87f605b41e04003800e0ad400140358426088c08a4003800e0acc0014031842e0c2c0eb401d844a1a72005cb0d0895000e0188003018e001c133838b006a002c75680b9000e0264087885900663a72005c003000e099c0bd8035119a03bc0638291003a272400580c100d601d421c815701c201e402f40759e8e0b5c824406b9ea60b5c829405f9e920b5c825400b84d202545a2868500161a7201ac8cd002e216c0a38896803b000c1c588cd000e043c413800b867a3442001c0310006277c1c580ef0006002c063800704ce09a414880170d8a026425192130212)) (q (ReplayFast.packedGroup 6 0xef405781b9064616ac06280f900e20d4c01440a987ba022c47b8d4481170d3c15d40838f7208ba036c54703ae09da02dc2312481015e11f81f68077077c1758d1680170424080803880131f9c00587990105001e00380090d5a48a4054803e80171ab417d818907f61a643f3869b0f32046401e40078016001c01d87ef240500ee0798af880331004151400b803200ec1c0800a8077002401d400b8012015c18391b50bee00fc00c8057000e480c3f386c505f606241fd8003011e042c08a83e9059e022c00540198012015c00386ad24061fb400c839f257a4b6c0a687f1222e150402d87d3002d017e1f485af0b5613c43ba4057801200fc00c800724061f9c3f887ed0d8a1ab400482fb0312000c074813f021a216c92783e9058a0e7c95e8351069e150c09180dd103e13cc02b802a803301b41c080030162001c90187e7024201b400c80bd24061f9c3f887ed0fae1b14251800907f6000c1df80e923ce042402f826d1166030418d8c9d194231ac6518b7d194a1c642c2836e81832f345f38b7f17c501b6001800724061f9c09080b10fe21eec36286ad0012229c06080cf018e034c0f480d10626217c036821f19f5034600392030fe21fb41fd83070b9a00e2067c6c507f603a48f3810906ea00e2060c0070181031e758917107b6033a060c00924061fb41cf405f85f606240f180cb00bd02b635682fb03120fec3f6832b0079001e00186850012001c1ee879f0f3205a400d82fb03120fec356869b015a2a92003c009000623dc00383d502d20df4553406d80060efc0608977065e01b418f8b3714e101b65e78a8d177a03dc5e84007800e0066004803e800f23dc001806b00120fec8f3800716460f02003c0e90012000c00383db047e05a4593800da5b20432003c00d0d7a479c356800300120fec1f483af007a0ddc003839e801b03a4001806b05f6062406380db07d20b14006808f00bd003600180e901b60024063814d222e479c03686ad0d921fb43dc87bb0fae09ac342869d0c5e01ac34980d10636147c0fe83d1003200346bc8b87195a1634809400d899e15046bc92510019006618d8ca4801b000c1df800d2026006446988f5256632c42528caa81b70f6c11f8b270225034600480c7029a445c8f3806d0d5a1b243f687b90f7609ac342869d0c5e000c035851f07a22f8c00183bf0a8235e49288147001a07f480940c78d5a1b243f6826b01d21a1434e862b0c5e183400180db0d260af4488920102220fa426780bd0756031c18d8ca519420c6c5be8003077e161489d82091602235446982070c9a20a442681dd05f20a8414f8f0325ca11d477a40c7822224445a3800307d20eac01683a101d2480426780ef00120bec1df80c317c6031c5a88a951699031e2c28df116022f6c19086f5026d030e5ae8bdd17fe0e9c5f740c197ba0c7c54c40ad807a021408c828c815303b425b409f85a60ba479e8f3f08da3ce204bcdf51fb1008679082d71fb5002635680210012498c07680968043008490180090fe21b1404bd229096101c620e80ad05a6419a014c02909da13ac86682eb201100a620e80c121d50086004912f04fe0a0c20f8009225e09fc14191b900e203ac10f821901b248a435682fb03120fec0018391067600845a587e70d321e643d382e507ce128c230802901a615840cb835102720764191805700ff106400183bf00e6027c061831f16fa326464f857703450086001833b001246e41c88097225e01c4075821f0422086491482fb03120fa40ac807f04ce0c8c09c86ad0152008440f40a98fe21b2406880c680ff0bec0c480092372000c04b83e902b20e441c98003012e0fa400491b90422086491486ad01521b2403f80c7a60e07da03fc693012e0024897827f04da46e407580d92452000c1df80d1013e00b418f8ca3194a2c6c0638c79141e284c64c8c6b0fb208cc433886310ca0fbc3af85b90e36058c411820b11ea23840c681a7034a1e3435286a100fe1bc4379915881530024897800304fe09b491483bf0fae1fc40ab809f0dae03d204bc009225e0a0c8dc82190d5a0bec0c483fb012e1f9c3909203025a0b9204bc0092372086404b92030f720ef419d8002812f0e44004912f050646e403880eb04320bec0c48003012e18bc1a181270645025e00183db001244bc13f828323720864914829105f606241df833b07260ef434082f30ef208ec98380d30282027c03984db063e030c0548ca5193e15d479440238d02004e3b9829680130bec0c4814b0fce480c34d86850d5a0fec0018799007a04640358b4b0012053c552910102d20a0c14083a312de002c0b48013012e042c011414f80060f740a5c6ad029e2be4004800307aa1a141c2814b1549053e004814f0552479c1348c691735053e0a992030fe21b140a784b082a70e441c9814f0012000c1bf81530d5a235c555868500fa0fec47b869d0be2057435e84b1007a14c4398415d8d921f5c3f8815780060efc04f831f16363284635840919e1054e1c883930012053c46b816900060f6c1bf8140829f0024074820123ce052e141841e82671c8c28a85250a8104c626d87228247175c2a040f784723842004c129001103862bf8132816b025401e409995a62b5c1fe8abc80531ab417d818907f61a6c0e5400985760c1c140827f04da1ab400183bf06a2) (ReplayFast.packedGroup 6 0x8400f401180060004003866d01e60adc01a851b024a00540148010805b073c45a931880530adc01a81250a360fb48d440218a46226428a81f325a246a2008c66d0a82013433582ab056e096c3338cd3003e00d428d8a25083601ec6d280e1002245bc2238296803f013466988990cd60d6c15582b706ba096c333866d0d7e007c005807b0f9e0fdc3e480111af203248a28642803f150c2a08221012a05d4293803d0166032428a82bf005d005635c866b0cda150400a852900aa089416f40158cda15041558b2f258a1ae43358343056e096c333807b039a004417280c90035001e0008007055e479a003c001000e044435d84af0cda04a42a184db1c8a02e474e8291002a01c406f40158002001c08886bf0cda03cc04280030d76391404f803d017212bc2a188cd0a8214942b1835306a214048e3805700a100461a1835b01ae0c8a003c2b90003000c003801100020054021801f013a2e7c67a83f5048e052200fc02100220054083801f07361262010c003002a004402180010a3e041400f83f519a601a200fc001005100560088001247a007c008800125b2001c00a81291c8a05ac0194015802a007e0cd8010802b00040038e79002a011c9314015800200444ed800725b24b0c04580150092025c309802d029a008431e807d094612bc00f85410a86145c26d84251102220c3fc87fd087609d432e8065062a30dc96b8b02803f00040038b70802b00040038011029a276c96c92c31cf2092c1fa8021011618f400f801500fa2cc404d81ab00da0164034834917422f84579819d17c627641f980e30b7208dc04b861326f2239c47687f9111210ec28b81650a764ae426d877e8003001c253839301e60044048808d0126001c001800113be041408380ff258a020c36487c10fe21f9c2a080270c86334c0544027819207241ac4001872603cc00880910126000c00087e70d861b243d187a70f3212bc0bd8541004e00c493280628063024c36484af0d8602440bd803d06a204ca013c5430f4e1e8c12d82a906b614540998523098a19541724001872603cc0088093000e000c06880011c8a1b149ac8af904be02e404f810b020612bc2a080310072149c2b1802700be0146062843705d60ba47bd4027800e03440008e450172097c00893590d8a042c0188003013e0e4c04984af0a82040c01c85270ac6057c2a184db012203cc36187d709462be4148815b07b602bc2b2842d01be009c0388050804f004403e800700060efc59f85c7104223444698027164a227c47a80c0800303441c980f30022024404980070006000405c809f258601ac932868501ca38bc1a4854100f202d43eb87bb0fe61af41ce8607002201f40038003077e017c92880c520261a240fe8317028e033a05ac6c9007a042c04a803880f30d2411f80db016a00e2000c39301e6004400180010c8601e43dc86bd0c6e02a619d83bc80f30fdc04880930d92042c08184af0a820724054830b017600e46a4809522ad0006068808b072603cc0088091011a024c148800301b61b2406684af02f615041fa8543012e145c03c84db0c26008431e937911ce23b43fc88890001036e11f87bb0fe21af41ce81130a8608fc0e488f7035622546bc8150819b08fc068839301e60044048808d0126000c3648103095e05ec2a081c90a86018c18182db007202ec04a8d4922ae166406640d185660042060c6950181033e6b88c0a80c7033c16982d700c5033e6da82e91aa1031e22881888183031c95980c1185d031e65e87911901030674b92b3196902be18181f6813f1a3404f40a9861605d401c402180420b4c1748f3a8143071406a406d81162d7c150829b05ae3f32008c007002201b416140058fe60fd41ea838d06a2150c2a0851509860014078406d871601b204bc09705a60ba479c409f875e0b2a045c0a105a60ba47a04075877a0fa2036c011000e1c22028ccad062e3102008c011047e001c00183db00a24d6403680510d8a12bc9ac80110006384c06480cb03c6002c00380031cf2022c12e8391072605d42a040518022000c1f38e13047e01d446688f7000e01440014075800600441f388f703c6384c11f800700a339e4045826d06fe0a240aa40118022001c03a8003069e014203cc11d16f2110a028c011000e000c02883e31cf1014603c8085022212bc4668011000e000c47b805104960f541be815510be2efc5f38b4f1742067c5f140858426088c08640798022001c00183bf017a4704962805107ea4b541ea837d071e03cc93184af02024b44188885f177e2f9c5a7812b17c501460088029800e39e200dc64311ee008c1de40118006001c1a8808b04da097400d82890c860f8c3f382710d921b0c25787a70f461e6434d8699010a00f414b8119032e0a3c00880e725a205ec92785150262014200dc003011603bc1ea80290222151c46684af00f2006c1a7829107220e4c07985430d86136c3dd858f000e391405c80df1d3a01c659e83288037000c1ee808b000e23dc6a2800307ba23dc04583d507ee09741a8833b0522001c0088059003605ec9618b7b077a3a743bb877900460f7c0df85ab018a183455f809f01fa400c5548d5e8053000c045800725a202a436284af00f20dfc001800725a202a44a383d507ba022c1a8833b05220a3c21885ed0bee1b0c90984bd0f72))) (q (q (ReplayFast.packedGroup 6 0x1c001800d048a493c5918ab1011e0f0408a80b7059d0036000800b23ce1924135922901d20fec002800700060814558866f0c52189c2a1800d073e053496c82cf075a150406e83db07ba071c261810b08be227428481fd06361112006c005001609ac00091e70c92001c33786290a86136c31380df15620814356875108c2005c02283288017006c00280010032001c005801500161fb40008669000a001c001800d0d6e09dc00380010006027c00792d901120b22007c003013e001400780008037001c5b840198d76001c21986b9004d00561cd8e78801f0214040400d82221b1c74a92d902d63912005c005000e000400180f300160914558885d001a1afc00782b70206391404f82cb075a0fdc01e813b116605c4398400f848a0014001810d1b0609da006c0050002044423382b7001d002e00280070002000c5588e7904960d3c72282cd1b060032002c005071a001412280070002000c01183fb01d248a435681c70162002c1d6804080170fec91781ef01010016002874107f6001c00080032452479c35681ef01620204005862312ce1aec02a816905ee046486a839e8017000c003800507f603a43a091e7245202c400086490d9600540f786ad25a2002c05187e70079005611f81e3019604f4030400b8006001c00283fb00021ab491481ef010203a48f3864925a20a3400c8353014600f43eb80b101aa013c025826b017a0efc2a180150a2a369400d831b03fa002a00dc4cf0186006c5e78b4d03fa2f5c0e18bd8803711140a38695160e2d6200ac00507f600043568003245207bc040826b0a82145c2a184db01d2479c324800725a20a3400c8353014600f43eb80b101aa012c22e82fb22e602f42b284f1002a006a00ecedb05d63c2200ac31b00060fa41d084cf077e329400b8b1b16fa328465186950236082400a88d5040e0a7c877401b80060fa41d084cf000e03bc1df80c300362cec5ed8bcf15e20c8434a8d23003e214200dc0010cae000c1df8bd917fa2fac1ff85a90d2a21dc3d99180800b00040038003000a006c28887470cca1acc35c862322e602f41c78351004a029c033801c80370014001801b03e6000435d92670d72188c00380031c260f9c743839f1cf60c94603869d07f21a04341822524721c4c010833e8037006c1fa8001000a1ae400380278026000a00dc00500060d4400d400580021d54016800307c200040138007156200b41fa91730056041c01d86b70d7e12bc08081091132128c05e8003077e0f5496a835306a20df407c80050aca00d401c819d005e3a3c57b893915b900be0c28183006200cc0008657005e2f1c3af8bfe806b000c1df815f012a00f43ab80311d1e2bdc57d8af500b62b72018c185006200ce18a8299180a30dc6ed8c388063000432b8003077e00bc5f88bc716b216e40d081ad175500be2e488d5120e00bc3ef87db180100be0178ae316b62fb45728bc8805f2d245da8ae5176100b601384af020204240008007000600b41cf854106760fe40be8b190072337c91f40278002009c03788e8804f289401580070002000c01680f3004e1b1c19d8649051639b43f38125047e01d2016c7550001009e0038e87000603cc09a86c706760c943eb87bb046e009a015c0070002000c0f79325097a36cc0408ab0804f001c7438e7b073e000432b8003123a0dec01383a50a35009e013831b03a900a633280a500ce0fa2013cba9062e2f52011c0071cf100863ef82370b66000432b8003077e164401083f3062a1a9c1e18bd6804330a497d8c208037000431180070d661ae40129173017a000c44c80a70026199400d86990395006e31186b307d21a743bb80808027188c558866f086a1a72003c38b000d004617580aa801f360c722400b992e32845be81c3193d001e1c88001000619b400380111132004c11f81f303da078c981821b0a82002c35d800f011a03fc01c8027012a1e6402a400f83e64c0c0f181ed0192032c28d83ed030e150c015881f02720d1c28a400b800219b40018007002607cc9818541002222640f6821b0192032c11f800b011a03fc06382da801700043368003000e004c0f993030a861504008889903da086c0f180c9019608fc333800f0036002c29383530a29006e2a0851b07da106c40f80c70055004e00380010cda03cc3358667000621bc00986bb0d72006c2a0853f260619e41f5864300460c2c092401b85721ae435d92d110de19ac3338035024a008459792c5067600b400d4013800219b407981350a82000415c80010cda03cc09a854309b6001c4a3886f002219ac333800300520fdc01786bf0212040401880130f8602541b08691001606e48b7401387ee00f40298012806307bc058810f007900be000866d01e60abc597813511320a4400186c7144a04943f3833b077a445c02f8561018a3a7451f82eb167a4312016c3390669008e01183dd18d2006c196807680431ae433586670042190c17083348043008c010805480530abc5979323113202f4335886f0c860d4c1a883390fce080c053803d22de1a441b0402186c21cbc14782c72451007e08b88af003e1b4401684bf023e3e8a00fcfc7112641d200acfed204200b480d4011800e000400182b7009a00442579303049a00d428d81f3014100460018001000e0d6c1ae866d01e6004435d85410a86) (ReplayFast.packedGroup 4 0xfec07987f1000644bc89180eb155600f43899117057a03640768005036e000432b83bf1132034c0978b151a161dac008872f02321ca429f84d9058e14543778017001e22b418f82331946327464f8c790e7a05940d483ef04e5005e00280010cae000c1df8b2d0e7a240c4358017063e2c849228b16802f29ec9228a7480231fc400280d300062c54897912301d62aac88b812f000222641fd80f3007a03b41a9833b07b62a942ff87310a6214940398037002228fa006c00b000a286c0008005001a0ad425880050dae2272006c391001900560b38142801b00340018005000219b4079800b0a9604bc1fd82af225e22642a18541000607bc079800500020efc06981f30a922d0c00a803d0fce1afc36b8073003a026451f80fb063e0bac6528c9f1016328200ac3530265003e56a85911579003600280010cda03cc043800b800a129a004c0050e11001e5558080800b001400380010006002c1fd80e90e82479c356800d0c461aec4b391870222044c17b8009047e0fa2006c0010016479c32480e9000a001c006800f249e0e248da400f801a1fb4000800b23ce19243569229000e000c00791b525b22aac0a2400f801600340038001040a1fb433486ad0e8203a41fd80050006216c3a38028801b000400591e70c9248a407483fb000a)) (q (ReplayFast.packedGroup 3 0x474a00ac3fb0d72188c056813b23b900360048001001a0046157912e801b0004333866d00120fec00386b30d721aec3118005036e000c34282971546003400a85430a7e176410781cc801f17642a0400d8bfe188c9bf400b843e1b2c1894007801a006400883fb001e002c00080030d5a19941a78e45070e2a9c0034019801e04a4722800d0022002c000800315620f541be8017859e2a943248aa68023002c00282c2801f0014550800d800a00fc005c00105720e441bf8001056a19b4333866b00160034157800f0fe2000c8979123229a445c10880d917d2128c0768005036e0d4403985d100ba07dc202807e801f) (q (ReplayFast.packedGroup 2 0x1400480070002188c001800b002a44bc1ca91d280170e44002c009000e00043118003000a0054897875523a50016004800100220004333866d001a00241fd80070d661ae435d8623000a06dc3428297154631d4157800b22460734108800e801b0014006803e802b1acc3118685002a0ebc05f80170706) (ReplayFast.packedGroup 0 0x90006001400083f5000e1ae43aa801280130e2c002c00306a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31840 : (runProg 6 (evenMask 217) (s31840,get4 s31840 0) p31840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h86 h88 h90 h92 h100 h102 h103 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,Z7250,(R u1 Z3 1)⟩,⟨(R u15 Z726 15),(R Z4484 u103 103),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u92 Z1644 92),Z5312,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z158,Z3632,Z7691,Z158⟩,⟨Z949,Z4753,Z949,Z949⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨(R u113 Z2731 113),Z6594,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z383,Z3854,Z383,Z383⟩,⟨(R u24 Z1135 24),Z4955,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 Z2173 108),Z5910,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u90 Z2998 90),Z6838,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5140 u103 103),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2362,Z6110,Z2362,Z2362⟩,⟨Z3184,Z7038,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,Z7292,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),Z4536,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1734 u36 36),(R Z5455 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2551 49),Z6406,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z194,Z3682,Z7719,Z194⟩,⟨(R u24 Z983 24),(R (R Z4803 u36 36) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2003,(R (R Z5713 u36 36) u100 100),Z2003,Z2003⟩,⟨(R u63 Z2820 63),Z6658,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3881,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R u24 Z1207 24) u56 56),Z5007,(R (R u24 Z1207 24) u56 56),(R (R u24 Z1207 24) u56 56)⟩,⟨(R Z2214 u44 44),Z5970,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z6908,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4194,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,(R (R Z5212 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2390,Z6154,Z2390,Z2390⟩,⟨Z3220,Z7081,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7381,(R u1 Z45 1)⟩,⟨(R u79 Z787 79),(R Z4596 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5477 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2610 49),Z6496,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z262,Z3724,Z7753,Z262⟩,⟨(R u22 Z1031 22),(R Z4851 u103 103),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2108,(R (R (R (R Z5753 u36 36) u100 100) u102 102) u103 103),Z2108,Z2108⟩,⟨(R u120 Z2906 120),Z6708,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z470,Z3990,Z470,Z470⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5047,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6026,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6943,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z677,Z4326,Z677,Z677⟩,⟨(R u22 Z1502 22),(R Z5249 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2454,Z6194,Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z7150,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7466,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4680,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5502,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6544,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,Z7814,(R u15 Z318 15)⟩,⟨(R u22 Z1084 22),Z4910,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2143,(R Z5797 u102 102),Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z6762,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4048,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1334 90),Z5090,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨(R u63 Z3137 63),Z6997,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,Z4364,Z702,Z702⟩,⟨(R u90 Z1538 90),(R (R (R Z5269 u36 36) u100 100) u103 103),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2512 49),Z6230,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3271 63),Z7198,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z7256,(R u1 Z7 1)⟩,⟨(R u15 Z736 15),Z4500,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5436,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),Z6312,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3639,Z7696,(R Z165 u36 36)⟩,⟨Z965,Z4771,Z965,Z965⟩,⟨Z1944,(R Z5679 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2739 113),Z6604,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z394,Z3861,Z394,Z394⟩,⟨Z1168,Z4959,Z1168,Z1168⟩,⟨(R u108 Z2177 108),Z5930,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3008,Z6867,Z3008,Z3008⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4144,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u92 Z1430 92),Z5147,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2366,Z6125,Z2366,Z2366⟩,⟨Z3196,Z7049,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,Z7303,(R u65 Z32 65)⟩,⟨Z758,Z4552,Z758,Z758⟩,⟨Z1758,Z5459,Z1758,Z1758⟩,⟨(R u113 Z2571 113),Z6420,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3690,Z7727,(R u1 Z213 1)⟩,⟨Z999,Z4808,Z999,Z999⟩,⟨Z2039,(R Z5719 u102 102),Z2039,Z2039⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6668,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z5013 u36 36) u100 100) u103 103),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2223 108),Z5990,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),Z6913,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4216 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,Z5216,Z1471,Z1471⟩,⟨Z2397,Z6162,Z2397,Z2397⟩,⟨Z3224,Z7120,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7434,(R u65 Z65 65)⟩,⟨(R u79 Z791 79),(R Z4620 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1873,(R Z5483 u103 103),Z1873,Z1873⟩,⟨(R u113 Z2624 113),Z6510,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z275,Z3739,Z7766,Z275⟩,⟨(R Z1070 u86 86),Z4857,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2115,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2115,Z2115⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6714,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R Z483 u26 26),Z4003,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1322 90),Z5060,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2302,Z6034,Z2302,Z2302⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6983,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z684,(R Z4334 u102 102),Z684,Z684⟩,⟨(R u22 Z1509 22),Z5256,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2476 u44 44),Z6202,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3256 127),Z7162,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,Z7485,(R u65 Z115 65)⟩,⟨(R u90 Z905 90),Z4708,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1927,Z5591,Z1927,Z1927⟩,⟨(R u120 Z2684 120),Z6556,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,Z7842,(R u79 Z334 79)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4917,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2153,(R Z5809 u102 102),Z2153,Z2153⟩,⟨(R u113 Z2956 113),Z6782,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4076,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1356,(R Z5094 u103 103),Z1356,Z1356⟩,⟨Z2350,Z6078,Z2350,Z2350⟩,⟨(R u127 Z3151 127),Z7009,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z711,(R (R Z4432 u36 36) u100 100),Z711,Z711⟩,⟨(R Z1550 u86 86),(R (R Z5277 u102 102) u103 103),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2520 49),Z6244,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3293 127),Z7216,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3366,Z7270,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R (R Z4514 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6326,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z179,Z3651,Z7703,Z179⟩,⟨Z970,(R Z4775 u102 102),Z970,Z970⟩,⟨Z1978,Z5692,Z1978,Z1978⟩,⟨Z2750,Z6622,Z2750,Z2750⟩⟩,⟨⟨(R Z402 u88 88),Z3868,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1179 u88 88),Z4964,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2181,Z5943,Z2181,Z2181⟩,⟨Z3012,Z6890,Z3012,Z3012⟩⟩,⟨⟨(R u108 Z600 108),(R Z4156 u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z5156 u36 36) u100 100),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2375,Z6132,Z2375,Z2375⟩,⟨Z3201,Z7057,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z7343,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),(R (R Z4564 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1762 u100 100),(R (R (R Z5464 u36 36) u100 100) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2575 113),Z6434,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3701,Z7732,(R u65 Z226 65)⟩,⟨Z1006,Z4826,Z1006,Z1006⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5727 u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u127 Z2850 127),Z6692,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3950,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1267 90),(R Z5022 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2269 108),Z6000,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3068,Z6917,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),Z4236,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,Z5235,Z1490,Z1490⟩,⟨Z2401,Z6170,Z2401,Z2401⟩,⟨(R u63 Z3233 63),Z7126,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,Z7440,(R u65 Z69 65)⟩,⟨Z810,(R Z4636 u103 103),Z810,Z810⟩,⟨Z1885,Z5489,Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z6522,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3758,Z7797,(R (R Z296 u86 86) u102 102)⟩,⟨Z1075,(R (R Z4861 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2130,(R (R (R Z5767 u36 36) u100 100) u103 103),Z2130,Z2130⟩,⟨(R u49 Z2920 49),Z6731,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z492,(R Z4016 u102 102),Z492,Z492⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5064 u102 102),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2321,Z6042,Z2321,Z2321⟩,⟨(R u108 Z3114 108),Z6988,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z690,Z4343,Z690,Z690⟩,⟨Z1516,(R Z5260 u103 103),Z1516,Z1516⟩,⟨(R u108 Z2491 108),Z6210,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3260 127),Z7181,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7594,(R u65 Z126 65)⟩,⟨Z925,Z4734,Z925,Z925⟩,⟨Z1931,Z5604,Z1931,Z1931⟩,⟨Z2700,Z6564,Z2700,Z2700⟩⟩,⟨⟨Z354,Z3805,Z354,Z354⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4926,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R u108 Z2163 108),(R Z5824 u103 103),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2966,Z6791,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z544 79),(R Z4092 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u92 Z1369 92),Z5101,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2354,Z6092,Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z7015,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z716,Z4448,Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5288 u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6260,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7239,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7277,(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R Z4524 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,Z5447,Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6340,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3668,Z7710,(R Z190 u100 100)⟩,⟨(R u24 Z976 24),Z4783,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1990,(R (R (R Z5709 u36 36) u100 100) u103 103),Z1990,Z1990⟩,⟨(R u120 Z2781 120),Z6632,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4995,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2203,Z5960,Z2203,Z2203⟩,⟨(R u63 Z3024 63),Z6902,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4172,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u92 Z1438 92),Z5186,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2381,Z6140,Z2381,Z2381⟩,⟨Z3212,Z7072,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z7352,(R u1 Z41 1)⟩,⟨(R u15 Z767 15),(R (R Z4584 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),(R (R Z5471 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),Z6444,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7744,(R u65 Z239 65)⟩,⟨(R u92 Z1016 92),Z4838,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2095,Z5738,Z2095,Z2095⟩,⟨(R u120 Z2896 120),Z6700,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,⟨Z1287,(R Z5035 u103 103),Z1287,Z1287⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6016,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3092 u44 44),Z6936,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4318,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,Z5245,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6182,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7133,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z88,Z3555,Z7450,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z4660,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,Z5494,Z1894,Z1894⟩,⟨Z2656,Z6532,Z2656,Z2656⟩⟩,⟨⟨Z300,Z3762,Z7804,Z300⟩,⟨(R u24 (R u22 Z1080 22) 24),(R (R Z4868 u102 102) u103 103),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2135,(R (R Z5785 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6753,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z502 90),Z4032,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5069,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2339,Z6060,Z2339,Z2339⟩,⟨(R u63 Z3125 63),Z6992,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,Z4354,Z694,Z694⟩,⟨Z1530,Z5264,Z1530,Z1530⟩,⟨Z2504,Z6222,Z2504,Z2504⟩,⟨(R u63 Z3265 63),Z7192,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7632,(R u65 Z130 65)⟩,⟨Z938,(R (R Z4741 u36 36) u100 100),Z938,Z938⟩,⟨Z1935,(R (R Z5653 u36 36) u100 100),Z1935,Z1935⟩,⟨(R u49 Z2717 49),Z6578,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3842,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u22 Z1101 22),Z4935,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2167,Z5879,Z2167,Z2167⟩,⟨(R Z2989 u26 26),Z6830,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4104,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,Z5131,Z1381,Z1381⟩,⟨Z2358,Z6100,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z7021,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z720,Z4470,Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5303,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6280,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7245,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,Z7253,(R u1 Z4 1)⟩,⟨(R u15 Z727 15),Z4488,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u92 Z1645 92),Z5431,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2536 113),Z6298,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z162,Z3633,Z7693,Z162⟩,⟨Z950,Z4757,Z950,Z950⟩,⟨Z1941,Z5659,Z1941,Z1941⟩,⟨(R u113 Z2732 113),Z6596,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z386,Z3858,Z386,Z386⟩,⟨Z1148,(R (R Z4956 u36 36) u100 100),Z1148,Z1148⟩,⟨(R u108 Z2174 108),Z5914,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z3001 90),Z6845,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z567,Z4130,Z567,Z567⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5141,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2363,Z6112,Z2363,Z2363⟩,⟨Z3189,Z7042,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,Z7294,(R u65 Z28 65)⟩,⟨(R u79 Z754 79),Z4538,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1735 u36 36),(R Z5456 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2568 113),Z6410,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,Z7720,(R u1 Z201 1)⟩,⟨Z986,(R Z4804 u102 102),Z986,Z986⟩,⟨Z2030,(R (R Z5715 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u63 Z2821 63),Z6660,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3882,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1235,Z5008,Z1235,Z1235⟩,⟨(R u108 Z2217 108),Z5978,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),Z6909,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4206,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,(R Z5213 u102 102),Z1452,Z1452⟩,⟨Z2393,Z6156,Z2393,Z2393⟩,⟨Z3221,Z7105,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7394,(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R Z4600 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5479 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2621 113),Z6498,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3733,Z7758,(R u22 Z263 22)⟩,⟨(R u22 Z1032 22),Z4852,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2110,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2110,Z2110⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6710,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z472,Z3992,Z472,Z472⟩,⟨(R u90 Z1319 90),Z5050,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6028,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3099,Z6944,Z3099,Z3099⟩⟩,⟨⟨Z678,Z4328,Z678,Z678⟩,⟨Z1503,Z5251,Z1503,Z1503⟩,⟨Z2469,Z6196,Z2469,Z2469⟩,⟨(R u127 Z3253 127),Z7151,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,Z7467,(R u1 Z100 1)⟩,⟨Z864,Z4692,Z864,Z864⟩,⟨(R Z1922 u102 102),Z5504,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6546,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7817,(R u15 Z320 15)⟩,⟨(R u22 Z1085 22),(R Z4912 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2144,(R Z5798 u102 102),Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z6764,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4052,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1339 90),Z5091,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨(R u63 Z3138 63),Z6999,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z705,Z4366,Z705,Z705⟩,⟨(R u90 Z1539 90),(R (R Z5273 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2514 49),Z6232,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z7199,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z7258,(R u1 Z9 1)⟩,⟨(R u15 Z741 15),Z4508,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5439,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6314,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z172,Z3641,Z7697,Z172⟩,⟨Z966,Z4772,Z966,Z966⟩,⟨Z1946,Z5688,Z1946,Z1946⟩,⟨(R u113 Z2743 113),Z6608,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z397,Z3863,Z397,Z397⟩,⟨Z1174,Z4960,Z1174,Z1174⟩,⟨(R u108 Z2178 108),Z5931,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3009 90),Z6880,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4146,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2367,Z6126,Z2367,Z2367⟩,⟨Z3198,Z7051,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,Z7305,(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4553 u36 36) u100 100) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5460,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2572 113),Z6422,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z218,Z3691,Z7728,Z218⟩,⟨Z1000,Z4809,Z1000,Z1000⟩,⟨Z2045,(R Z5720 u102 102),Z2045,Z2045⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6670,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3902,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),(R (R Z5017 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2224 108),Z5992,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),Z6914,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4220 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,Z5218,Z1478,Z1478⟩,⟨(R Z2398 u102 102),Z6164,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3225,Z7122,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z7435,(R u65 Z66 65)⟩,⟨(R u79 Z792 79),(R Z4624 u103 103),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1874,(R Z5484 u103 103),Z1874,Z1874⟩,⟨(R u113 Z2632 113),Z6512,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z284,Z3741,Z7767,Z284⟩,⟨(R Z1071 u86 86),Z4858,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2119,(R (R (R Z5761 u36 36) u100 100) u103 103),Z2119,Z2119⟩,⟨(R u120 (R Z2911 u88 88) 120),Z6716,(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨(R Z484 u26 26),Z4006,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1323 90),Z5061,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2303,Z6036,Z2303,Z2303⟩,⟨Z3108,Z6984,Z3108,Z3108⟩⟩,⟨⟨Z686,(R Z4336 u102 102),Z686,Z686⟩,⟨Z1510,Z5257,Z1510,Z1510⟩,⟨(R Z2477 u44 44),Z6204,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),Z7169,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7486,(R u65 Z116 65)⟩,⟨(R Z913 u86 86),Z4716,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1928,(R (R Z5598 u36 36) u100 100),Z1928,Z1928⟩,⟨(R u120 Z2686 120),Z6558,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3797,Z7851,(R u79 Z340 79)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4920,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2154,(R Z5810 u102 102),Z2154,Z2154⟩,⟨(R u113 Z2958 113),Z6783,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4084 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1363 u28 28),Z5097,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2351,Z6080,Z2351,Z2351⟩,⟨(R u127 Z3152 127),Z7010,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z712,(R Z4436 u102 102),Z712,Z712⟩,⟨Z1553,(R Z5281 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6250,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z7217,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z7274,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R (R Z4515 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5444 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6334,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z184,Z3661,Z7706,Z184⟩,⟨(R u24 Z971 24),(R Z4776 u103 103),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1983,Z5701,Z1983,Z1983⟩,⟨Z2753,Z6624,Z2753,Z2753⟩⟩,⟨⟨(R Z403 u88 88),Z3873,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1180 u88 88),Z4965,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,Z5954,Z2182,Z2182⟩,⟨Z3018,Z6891,Z3018,Z3018⟩⟩,⟨⟨(R u92 Z605 92),(R Z4160 u103 103),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5160 u102 102),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2377,Z6134,Z2377,Z2377⟩,⟨Z3203,Z7058,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z7344,(R u1 Z38 1)⟩,⟨(R u15 Z763 15),(R (R Z4568 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1763 u102 102),(R (R Z5466 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2577 113),Z6436,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,Z7740,(R u65 Z227 65)⟩,⟨(R u92 Z1010 92),Z4827,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2083,(R Z5728 u103 103),Z2083,Z2083⟩,⟨(R u120 Z2886 120),Z6694,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3976,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1268 90),(R Z5024 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2272 108),Z6006,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3071,Z6921,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),Z4240,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,(R (R Z5237 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6172,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z7127,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,Z7441,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4648 u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1887,Z5490,Z1887,Z1887⟩,⟨(R u113 Z2636 113),Z6524,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3759,Z7799,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1077 22) 24),(R (R Z4864 u36 36) u100 100),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2131,(R (R Z5774 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u49 Z2921 49),Z6737,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4020 u103 103),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5065 u103 103),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2326,Z6050,Z2326,Z2326⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6989,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z691,Z4344,Z691,Z691⟩,⟨(R u22 Z1520 22),Z5261,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u108 Z2492 108),Z6212,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3261 127),Z7185,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7595,(R u65 Z127 65)⟩,⟨Z926,Z4736,Z926,Z926⟩,⟨Z1932,Z5607,Z1932,Z1932⟩,⟨(R u49 Z2706 49),Z6566,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z364,Z3813,Z364,Z364⟩,⟨(R u22 Z1093 22),(R (R Z4927 u36 36) u100 100),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u108 Z2164 108),(R Z5828 u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2976,Z6807,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z545 79),Z4096,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u92 Z1371 92),Z5116,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2355,Z6094,Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z7016,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z717,Z4452,Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5290 u103 103),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6264,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7240,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z7281,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),Z4528,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1729,Z5450,Z1729,Z1729⟩,⟨(R u49 Z2548 49),Z6342,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3671,Z7711,(R Z191 u100 100)⟩,⟨(R u24 Z977 24),Z4800,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1996,(R (R Z5710 u36 36) u100 100),Z1996,Z1996⟩,⟨(R u120 Z2790 120),Z6640,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3878,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R (R Z5002 u36 36) u100 100),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z6904,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4176,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u92 Z1439 92),Z5209,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2384,Z6144,Z2384,Z2384⟩,⟨Z3213,Z7074,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7356,(R u1 Z42 1)⟩,⟨(R u15 Z768 15),(R (R Z4588 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),(R (R Z5472 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),Z6446,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z244,Z3718,Z7746,Z244⟩,⟨(R Z1019 u88 88),(R Z4841 u103 103),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2096,Z5743,Z2096,Z2096⟩,⟨(R u120 Z2897 120),Z6702,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5036,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6020,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6937,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z669,Z4320,Z669,Z669⟩,⟨Z1497,Z5246,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6184,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),Z7136,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,Z7451,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4668,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1896,Z5495,Z1896,Z1896⟩,⟨(R (R Z2668 u36 36) u56 56),Z6534,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,Z7806,(R u15 Z309 15)⟩,⟨(R u22 Z1081 22),Z4899,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2136,(R (R Z5789 u102 102) u103 103),Z2136,Z2136⟩,⟨(R u113 Z2940 113),Z6757,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4036,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1331 90),Z5071,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨(R u63 Z3126 63),Z6993,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,Z4355,Z695,Z695⟩,⟨(R u90 Z1532 90),Z5266,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2509 49),Z6224,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),Z7193,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z7688,Z139⟩,⟨Z940,Z4746,Z940,Z940⟩,⟨Z1936,(R Z5654 u102 102),Z1936,Z1936⟩,⟨(R u49 Z2719 49),Z6580,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z370 24),Z3843,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1129,Z4936,Z1129,Z1129⟩,⟨Z2168,Z5882,Z2168,Z2168⟩,⟨(R Z2990 u26 26),Z6832,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4108,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,Z5137,Z1393,Z1393⟩,⟨Z2359,Z6102,Z2359,Z2359⟩,⟨Z3175,Z7032,Z3175,Z3175⟩⟩,⟨⟨Z721,Z4472,Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5306,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6284,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z7246,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,Z7254,(R u1 Z5 1)⟩,⟨(R u15 Z728 15),Z4492,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),(R (R Z5433 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2537 113),Z6306,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3635,Z7694,(R Z163 u36 36)⟩,⟨Z960,(R (R Z4758 u36 36) u100 100),Z960,Z960⟩,⟨Z1942,Z5662,Z1942,Z1942⟩,⟨(R u113 Z2733 113),Z6598,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z390,Z3859,Z390,Z390⟩,⟨Z1155,(R Z4957 u102 102),Z1155,Z1155⟩,⟨(R u108 Z2175 108),Z5918,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z3004 90),Z6859,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z576,Z4132,Z576,Z576⟩,⟨(R u92 Z1425 92),Z5143,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2364,Z6118,Z2364,Z2364⟩,⟨Z3194,Z7043,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,Z7296,(R u65 Z29 65)⟩,⟨(R u79 Z755 79),Z4540,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1736 u36 36),Z5457,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2569 113),Z6412,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,Z7721,(R u1 Z206 1)⟩,⟨(R u24 Z989 24),(R Z4805 u103 103),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2032,(R (R Z5716 u36 36) u100 100),Z2032,Z2032⟩,⟨(R u63 Z2823 63),Z6662,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3883,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1247,Z5011,Z1247,Z1247⟩,⟨(R u108 Z2218 108),Z5986,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3051 127),Z6910,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4208,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1454,(R Z5214 u103 103),Z1454,Z1454⟩,⟨(R Z2395 u102 102),Z6158,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3222,Z7118,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z7412,(R u65 Z63 65)⟩,⟨(R u79 Z789 79),(R Z4604 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1817 u103 103),(R Z5480 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2622 113),Z6500,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3735,Z7764,(R u22 Z267 22)⟩,⟨Z1063,Z4854,Z1063,Z1063⟩,⟨Z2112,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2112,Z2112⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6712,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R Z480 u26 26),Z4000,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1320 90),Z5053,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨(R u108 Z3105 108),Z6945,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z680,(R (R Z4330 u36 36) u100 100),Z680,Z680⟩,⟨Z1504,Z5253,Z1504,Z1504⟩,⟨Z2470,Z6198,Z2470,Z2470⟩,⟨(R u127 Z3254 127),Z7159,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z7472,(R u1 Z103 1)⟩,⟨(R Z888 u26 26),Z4696,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1925,Z5505,Z1925,Z1925⟩,⟨(R u120 Z2678 120),Z6548,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z7832,(R u79 Z328 79)⟩,⟨(R u22 Z1086 22),(R Z4913 u103 103),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2145,(R Z5801 u102 102),Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z6768,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4062,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1341,(R (R Z5092 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2348,Z6072,Z2348,Z2348⟩,⟨(R u63 Z3139 63),Z7000,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z706,Z4368,Z706,Z706⟩,⟨Z1542,(R (R Z5275 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2515 49),Z6234,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z7200,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,Z7263,(R u1 Z12 1)⟩,⟨(R u79 Z742 79),Z4512,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6316,Z2541,Z2541⟩⟩,⟨⟨Z173,Z3642,Z7698,Z173⟩,⟨Z967,Z4773,Z967,Z967⟩,⟨Z1948,Z5689,Z1948,Z1948⟩,⟨(R u113 Z2744 113),Z6616,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3864,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1176 u88 88),Z4961,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2179,Z5939,Z2179,Z2179⟩,⟨(R u90 Z3010 90),Z6884,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4148,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z5152 u36 36) u100 100),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2368,Z6128,Z2368,Z2368⟩,⟨Z3199,Z7052,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z7306,Z35⟩,⟨(R u15 Z760 15),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5462,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2573 113),Z6424,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3696,Z7730,(R u65 Z221 65)⟩,⟨(R u92 Z1004 92),Z4811,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5721 u102 102),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6672,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3922,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1262 90),(R (R Z5019 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2225 108),Z5994,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3062 127),Z6915,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4224 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,Z5220,Z1481,Z1481⟩,⟨(R Z2399 u102 102),Z6166,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3226,Z7124,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z7436,(R u65 Z67 65)⟩,⟨(R u79 Z793 79),(R Z4628 u103 103),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1879,(R Z5486 u103 103),Z1879,Z1879⟩,⟨(R u113 Z2633 113),Z6518,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3746,Z7768,(R Z294 u86 86)⟩,⟨(R Z1072 u86 86),(R (R (R Z4859 u36 36) u100 100) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2121,(R (R (R Z5762 u36 36) u100 100) u103 103),Z2121,Z2121⟩,⟨Z2912,Z6720,Z2912,Z2912⟩⟩,⟨⟨(R Z485 u26 26),Z4008,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1324 90),Z5062,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2318,Z6038,Z2318,Z2318⟩,⟨(R u108 Z3111 108),Z6985,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z688,(R Z4338 u103 103),Z688,Z688⟩,⟨(R u22 Z1514 22),(R (R Z5258 u36 36) u100 100),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2478,Z6206,Z2478,Z2478⟩,⟨(R u127 Z3258 127),Z7173,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7585,(R u65 Z117 65)⟩,⟨Z917,Z4720,Z917,Z917⟩,⟨Z1929,Z5601,Z1929,Z1929⟩,⟨(R u120 Z2691 120),Z6560,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,Z7852,(R u79 Z343 79)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4922,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2155,(R Z5813 u102 102),Z2155,Z2155⟩,⟨Z2961,Z6785,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z539 79),(R Z4086 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1364 u28 28),Z5098,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2352,Z6088,Z2352,Z2352⟩,⟨(R u127 Z3153 127),Z7012,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z714,(R Z4440 u103 103),Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5283 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6252,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7225,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7275,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R (R Z4516 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6336,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z188,Z3665,Z7708,Z188⟩,⟨Z973,Z4780,Z973,Z973⟩,⟨Z1987,Z5704,Z1987,Z1987⟩,⟨(R u22 Z2773 22),Z6626,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R Z404 u88 88),Z3874,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4984,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2187,Z5956,Z2187,Z2187⟩,⟨(R u63 Z3019 63),Z6899,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4164,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5164 u102 102),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2378,Z6136,Z2378,Z2378⟩,⟨Z3208,Z7062,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7350,(R u1 Z39 1)⟩,⟨(R u15 Z764 15),(R (R Z4572 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1783,(R (R Z5468 u36 36) u100 100),Z1783,Z1783⟩,⟨Z2593,Z6438,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z232 65),Z3704,Z7741,(R u65 Z232 65)⟩,⟨(R u92 Z1011 92),(R (R Z4828 u36 36) u100 100),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2084,(R Z5731 u103 103),Z2084,Z2084⟩,⟨(R u120 Z2888 120),Z6696,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3978,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1274,(R Z5028 u102 102),Z1274,Z1274⟩,⟨(R u108 Z2275 108),Z6008,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3073,Z6929,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z658 79),Z4250,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,(R Z5238 u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6174,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7129,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,Z7442,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4652,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1891,Z5492,Z1891,Z1891⟩,⟨Z2645,Z6526,Z2645,Z2645⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3760,Z7801,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1078 22) 24),(R (R Z4866 u36 36) u100 100),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2133,(R (R Z5779 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u49 Z2926 49),Z6748,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z498,Z4024,Z498,Z498⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5066,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2329,Z6052,Z2329,Z2329⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6990,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z692,Z4348,Z692,Z692⟩,⟨(R u90 Z1527 90),Z5262,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u108 Z2493 108),Z6218,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3263 127),Z7186,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,Z7621,(R u65 Z128 65)⟩,⟨Z934,Z4739,Z934,Z934⟩,⟨Z1933,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1933,Z1933⟩,⟨(R u49 Z2707 49),Z6568,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3823,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u22 Z1094 22),(R Z4928 u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u108 Z2165 108),Z5846,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2977,Z6815,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z4098,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u92 Z1375 92),Z5127,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2356,Z6096,Z2356,Z2356⟩,⟨(R u127 Z3164 127),Z7018,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z718,Z4456,Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5291 u103 103),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6268,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),Z7241,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,Z7288,(R u65 Z25 65)⟩,⟨(R u79 Z750 79),Z4531,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1730,Z5452,Z1730,Z1730⟩,⟨(R u49 Z2549 49),Z6344,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3672,Z7715,(R Z192 u100 100)⟩,⟨Z980,Z4801,Z980,Z980⟩,⟨Z2001,(R (R Z5711 u36 36) u100 100),Z2001,Z2001⟩,⟨(R (R Z2804 u86 86) u102 102),Z6644,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z5003 u102 102),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R Z2210 u44 44),Z5964,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3037 63),Z6906,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨(R u92 Z1440 92),Z5210,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2386,Z6146,Z2386,Z2386⟩,⟨Z3217,Z7078,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z7375,(R u1 Z43 1)⟩,⟨(R u79 Z785 79),(R (R Z4592 u102 102) u103 103),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1811,(R Z5474 u102 102),Z1811,Z1811⟩,⟨(R u49 Z2597 49),Z6448,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3719,Z7747,Z247⟩,⟨Z1023,(R (R Z4849 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2104,Z5746,Z2104,Z2104⟩,⟨(R u120 Z2899 120),Z6704,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5037,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u108 Z2291 108),Z6022,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6938,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨Z1499,Z5247,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6190,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7146,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3560,Z7452,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4672,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1918 u102 102) u103 103),Z5499,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6536,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u15 Z314 15),Z3764,Z7807,(R u15 Z314 15)⟩,⟨(R u22 Z1082 22),Z4904,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2141,(R (R Z5791 u102 102) u103 103),Z2141,Z2141⟩,⟨(R u113 Z2943 113),Z6760,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z507,Z4044,Z507,Z507⟩,⟨(R u90 Z1332 90),Z5072,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2343,Z6064,Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z6994,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,Z4356,Z696,Z696⟩,⟨(R u90 Z1533 90),Z5267,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2510 49),Z6226,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),Z7194,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7689,Z141⟩,⟨Z941,Z4747,Z941,Z941⟩,⟨Z1937,(R Z5655 u103 103),Z1937,Z1937⟩,⟨Z2724,Z6586,Z2724,Z2724⟩⟩,⟨⟨(R u24 Z372 24),Z3847,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1130 24),Z4953,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2171,Z5890,Z2171,Z2171⟩,⟨(R Z2991 u26 26),Z6836,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4120,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5138 u36 36) u100 100),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2360,Z6104,Z2360,Z2360⟩,⟨Z3177,Z7033,Z3177,Z3177⟩⟩,⟨⟨Z722,(R (R Z4476 u36 36) u100 100),Z722,Z722⟩,⟨Z1606,Z5308,Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z6286,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z7247,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,Z7255,(R u1 Z6 1)⟩,⟨(R u15 Z731 15),Z4496,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,(R Z5434 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2538 113),Z6310,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3637,Z7695,(R Z164 u36 36)⟩,⟨Z964,Z4769,Z964,Z964⟩,⟨Z1943,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1943,Z1943⟩,⟨(R u113 Z2738 113),Z6600,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z392,Z3860,Z392,Z392⟩,⟨Z1167,(R Z4958 u103 103),Z1167,Z1167⟩,⟨(R u108 Z2176 108),Z5922,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u90 Z3007 90),Z6866,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z586 u28 28),Z4140,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u92 Z1427 92),Z5144,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2365,Z6120,Z2365,Z2365⟩,⟨Z3195,Z7046,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z7297,(R u65 Z30 65)⟩,⟨(R u79 Z757 79),Z4550,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1737,Z5458,Z1737,Z1737⟩,⟨(R u113 Z2570 113),Z6416,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3688,Z7722,(R u1 Z207 1)⟩,⟨(R u92 Z998 92),Z4806,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2034,(R (R Z5717 u102 102) u103 103),Z2034,Z2034⟩,⟨(R u63 Z2826 63),Z6664,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1248,(R (R (R Z5012 u36 36) u100 100) u102 102),Z1248,Z1248⟩,⟨(R u108 Z2219 108),Z5988,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),Z6911,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4210,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1470,Z5215,Z1470,Z1470⟩,⟨(R Z2396 u102 102),Z6160,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3223,Z7119,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z7420,(R u65 Z64 65)⟩,⟨(R u79 Z790 79),(R Z4608 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1871,(R Z5481 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2623 113),Z6504,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z269,Z3737,Z7765,Z269⟩,⟨Z1064,Z4855,Z1064,Z1064⟩,⟨Z2113,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2113,Z2113⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6713,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z481,Z4001,Z481,Z481⟩,⟨(R u90 Z1321 90),Z5058,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2300,Z6032,Z2300,Z2300⟩,⟨(R u92 Z3106 92),Z6982,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z683,(R (R Z4332 u36 36) u100 100),Z683,Z683⟩,⟨(R u22 Z1508 22),Z5254,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2475 u44 44),Z6200,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3255 127),Z7161,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,Z7484,(R u1 Z104 1)⟩,⟨(R u90 Z904 90),Z4704,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1926,Z5587,Z1926,Z1926⟩,⟨(R u120 Z2680 120),Z6554,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,Z7839,(R u79 Z331 79)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4916,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2146,(R Z5807 u102 102),Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z6776,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4064,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1355,(R Z5093 u102 102),Z1355,Z1355⟩,⟨Z2349,Z6076,Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z7008,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z708,Z4424,Z708,Z708⟩,⟨(R u90 Z1545 90),(R (R Z5276 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2518 49),Z6236,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7201,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z7268,(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R (R Z4513 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z6318,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z178,Z3649,Z7702,Z178⟩,⟨Z969,(R (R Z4774 u36 36) u100 100),Z969,Z969⟩,⟨Z1950,Z5691,Z1950,Z1950⟩,⟨(R u113 Z2745 113),Z6620,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z401,Z3866,Z401,Z401⟩,⟨(R Z1177 u88 88),Z4962,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2180,Z5942,Z2180,Z2180⟩,⟨(R u90 Z3011 90),Z6886,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4152 u36 36) u100 100),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5153 u36 36) u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2370,Z6130,Z2370,Z2370⟩,⟨Z3200,Z7053,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,Z7321,(R u1 Z36 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4560 u36 36) u100 100) u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5463,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2574 113),Z6426,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3697,Z7731,(R u65 Z225 65)⟩,⟨(R u92 Z1005 92),Z4812,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u120 Z2076 120),(R Z5724 u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u127 Z2847 127),Z6690,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3934 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1265 90),(R (R Z5020 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2241,Z5996,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6916,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4228,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,Z5221,Z1482,Z1482⟩,⟨(R Z2400 u102 102),Z6168,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3227,Z7125,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z7437,(R u65 Z68 65)⟩,⟨(R u79 Z794 79),(R Z4632 u103 103),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1881,(R Z5487 u103 103),Z1881,Z1881⟩,⟨(R u113 Z2634 113),Z6520,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3756,Z7793,(R Z295 u102 102)⟩,⟨(R Z1074 u86 86),(R (R (R Z4860 u36 36) u100 100) u103 103),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2125,(R (R (R Z5764 u36 36) u100 100) u103 103),Z2125,Z2125⟩,⟨(R u49 Z2914 49),Z6729,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4012 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R Z5063 u36 36) u100 100),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2319,Z6040,Z2319,Z2319⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6986,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨Z689,(R Z4340 u103 103),Z689,Z689⟩,⟨(R u22 Z1515 22),(R Z5259 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2479 u44 44),Z6208,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3259 127),Z7177,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,Z7586,(R u65 Z118 65)⟩,⟨Z922,Z4732,Z922,Z922⟩,⟨Z1930,Z5603,Z1930,Z1930⟩,⟨(R Z2697 u100 100),Z6562,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4925,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2156,(R Z5816 u102 102),Z2156,Z2156⟩,⟨Z2965,Z6789,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z543 79),(R Z4088 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1366 u28 28),Z5100,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2353,Z6090,Z2353,Z2353⟩,⟨(R u127 Z3154 127),Z7014,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z715,Z4444,Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5284 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6256,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),Z7238,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z7276,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4520 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5446 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6338,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3666,Z7709,(R Z189 u100 100)⟩,⟨Z974,Z4782,Z974,Z974⟩,⟨Z1989,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1989,Z1989⟩,⟨(R Z2774 u56 56),Z6628,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R Z405 u88 88),Z3875,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4991,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨(R u63 Z3023 63),Z6901,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4168,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u92 Z1437 92),(R Z5166 u103 103),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2380,Z6138,Z2380,Z2380⟩,⟨Z3211,Z7071,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7351,(R u1 Z40 1)⟩,⟨(R u15 Z765 15),(R (R Z4576 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),(R (R Z5469 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,Z6440,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3706,Z7742,(R u65 Z237 65)⟩,⟨Z1012,Z4834,Z1012,Z1012⟩,⟨Z2089,Z5737,Z2089,Z2089⟩,⟨(R u120 Z2891 120),Z6698,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3980,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1280,(R Z5029 u103 103),Z1280,Z1280⟩,⟨(R u108 Z2281 108),Z6014,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3082,Z6935,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z659 79),Z4252,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,Z5243,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6176,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7131,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z87,Z3553,Z7443,Z87⟩,⟨(R u49 (R u1 Z830 1) 49),Z4656,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,Z5493,Z1893,Z1893⟩,⟨Z2647,Z6530,Z2647,Z2647⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3761,Z7802,(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1079 22) 24),(R (R Z4867 u36 36) u100 100),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2134,(R (R Z5782 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u49 Z2930 49),Z6749,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z501 90),Z4028,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5067,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2331,Z6058,Z2331,Z2331⟩,⟨Z3124,Z6991,Z3124,Z3124⟩⟩,⟨⟨Z693,Z4352,Z693,Z693⟩,⟨Z1529,Z5263,Z1529,Z1529⟩,⟨(R u108 Z2498 108),Z6220,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3264,Z7191,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z7629,(R u65 Z129 65)⟩,⟨Z935,Z4740,Z935,Z935⟩,⟨Z1934,(R (R Z5613 u36 36) u100 100),Z1934,Z1934⟩,⟨(R u49 Z2712 49),Z6572,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z366,Z3830,Z366,Z366⟩,⟨(R u22 Z1095 22),Z4933,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2166 108),Z5853,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2986,Z6829,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z4100,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u92 Z1376 92),(R (R Z5128 u36 36) u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2357,Z6098,Z2357,Z2357⟩,⟨(R u127 Z3165 127),Z7020,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z719,Z4468,Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5297,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6272,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7242,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,Z7290,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),Z4534,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1733 u36 36),(R (R Z5454 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2550 49),Z6346,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3680,Z7716,(R Z193 u100 100)⟩,⟨(R u24 Z982 24),Z4802,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2002,(R (R Z5712 u36 36) u100 100),Z2002,Z2002⟩,⟨Z2806,Z6652,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z5004 u103 103),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨(R Z2212 u44 44),Z5968,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z6907,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4188,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u92 Z1445 92),Z5211,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2387,Z6148,Z2387,Z2387⟩,⟨Z3218,Z7080,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7380,(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R Z4593 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5476 u102 102),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2598 49),Z6494,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3722,Z7752,(R u22 Z261 22)⟩,⟨(R u22 Z1025 22),(R Z4850 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2107,Z5749,Z2107,Z2107⟩,⟨(R u120 Z2902 120),Z6706,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z463,Z3984,Z463,Z463⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5041,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6024,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6942,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z676,Z4324,Z676,Z676⟩,⟨Z1500,(R (R Z5248 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6192,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z7148,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,Z7461,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4676,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5501,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2671 u36 36),Z6540,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,Z7813,(R u15 Z315 15)⟩,⟨(R u22 Z1083 22),Z4906,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2142,(R Z5796 u102 102),Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z6761,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,⟨(R u90 Z1333 90),Z5089,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2344,Z6066,Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z6995,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,Z4362,Z697,Z697⟩,⟨Z1536,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6228,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),Z7195,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z146,Z3620,Z7690,Z146⟩,⟨Z948,Z4751,Z948,Z948⟩,⟨Z1939,Z5656,Z1939,Z1939⟩,⟨(R u113 Z2727 113),Z6588,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z380,Z3848,Z380,Z380⟩,⟨(R u24 Z1133 24),Z4954,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2172,Z5895,Z2172,Z2172⟩,⟨Z2997,Z6837,Z2997,Z2997⟩⟩,⟨⟨Z562,Z4122,Z562,Z562⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5139 u102 102),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2361,Z6108,Z2361,Z2361⟩,⟨Z3183,Z7036,Z3183,Z3183⟩⟩,⟨⟨Z723,(R Z4480 u102 102),Z723,Z723⟩,⟨(R Z1629 u28 28),Z5309,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2534 113),Z6288,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z7249,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31840 ok31840)
