import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s29196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 8707908148962381332554) (lf 57349)) (node (lf 270351) (lf 136351119769646) (lf 270351) (lf 270351)) (node (lf 7181295691) (lf 107764957872164) (lf 7181295691) (lf 7181295691)) (node (lf 16040943791) (lf 972854491231846412) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 10994736881380184383498) (lf 8265123224305089069100) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 135804116164807) (lf 882803389875388466) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 8707628896098669903892) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 8043645186436697161744) (lf 9731940489) (lf 9731940489)) (node (lf 2007219) (lf 136354072559706) (lf 2007219) (lf 2007219)) (node (lf 138553499295900) (lf 1004418179181199434) (lf 138553499295900) (lf 138553499295900)) (node (lf 139105067245789) (lf 1062957271447273508) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 48932092846101) (lf 131951596797976) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953428125) (lf 860285394758287372) (lf 12953428125) (lf 12953428125)) (node (lf 16577781959) (lf 828737101985251336) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 7969903264829696196658) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 1564823) (lf 113262583201856) (lf 1564823) (lf 1564823)) (node (lf 6241738765) (lf 127550328922148) (lf 6241738765) (lf 6241738765)) (node (lf 16175177961) (lf 8560054939110678544396) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624500363) (lf 3342709) (lf 13624500363) (lf 13624500363)) (node (lf 1417387) (lf 9298276001523035996206) (lf 1417387) (lf 1417387)) (node (lf 12691900407449987498008) (lf 972882535221231672) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 70926621024313) (lf 7453367392674450538516) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 82814444134824463330082835) (lf 9298167898639304491024) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 9298240000213807661152) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305049) (lf 1044950569250971730) (lf 15101305049) (lf 15101305049)) (node (lf 1007711) (lf 1062970465587003428) (lf 1007711) (lf 1007711))) (node (node (lf 101715094446217) (lf 1277980) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564847) (lf 990868890211549196) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 7453286321284087955464) (lf 1925227) (lf 1925227)) (node (lf 3424531) (lf 7748515317645549535288) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 1006706695) (lf 1006706695)) (node (lf 10805813393) (lf 2064508) (lf 10805813393) (lf 10805813393)) (node (lf 13893165199) (lf 1004411579695415334) (lf 13893165199) (lf 13893165199)) (node (lf 8255332403) (lf 8560172032700990390284) (lf 8255332403) (lf 8255332403))) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 9298086860234290741312) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357895706) (lf 1004418178778546244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238745) (lf 9003074038853966594068) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1243008891927830546) (lf 123155503644696) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1405189058732695576) (lf 1004393985495842824) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1990887) (lf 1044957723861254236) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 7969795174040592597034) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 113260167282716) (lf 6107389979) (lf 6107389979)) (node (lf 56630687883271) (lf 1004396185324437524) (lf 56630687883271) (lf 56630687883271)) (node (lf 9224444023324234301610) (lf 7305793433487435923464) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490079) (lf 8707836081472738623544) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (node (lf 56628540203047) (lf 102266124582956) (lf 56628540203047) (lf 56628540203047)) (node (lf 1522279351986053138) (lf 882810541734133802) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 1675407238955417700) (lf 8560280119092047478796) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11745222795) (lf 105562780467216) (lf 11745222795) (lf 11745222795)) (node (lf 131953073684624) (lf 138552290541646) (lf 131953073684624) (lf 131953073684624)) (node (lf 53332555816989) (lf 1004413780866187334) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 909824986230177828) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659591) (lf 9150368770466037219352) (lf 5838659591) (lf 5838659591)) (node (lf 11585104751532957843482) (lf 990896930509520904) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241477) (lf 6789032397843495747592) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 9003074050948594499626) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361557) (lf 95669054717996) (lf 10537361557) (lf 10537361557)) (node (lf 1630345) (lf 1004421474092253204) (lf 1630345) (lf 1630345)) (node (lf 1135039063399415980) (lf 666609713080860684) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3309867) (lf 8560280149878373056580) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 8560280160873489334360) (lf 155659)) (node (lf 778255) (lf 113261912113206) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 108858027065380) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1098955282677268492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033287691) (lf 3244397) (lf 5033287691) (lf 5033287691)) (node (lf 129204361715851) (lf 9150666019036560490540) (lf 129204361715851) (lf 129204361715851)) (node (lf 9076798002144061571270) (lf 1004423675128807474) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 7748434233061047418900) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187981) (lf 8265069165716397735952) (lf 1187981) (lf 1187981)) (node (lf 16443187349) (lf 138553498501216) (lf 16443187349) (lf 16443187349)) (node (lf 778327) (lf 990902975072010314) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 972888576092618788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 48932092846089) (lf 8265105198911463276568) (lf 48932092846089) (lf 48932092846089)) (node (lf 2072749) (lf 882810539720867852) (lf 2072749) (lf 2072749)) (node (lf 1908841) (lf 1044909887320260616) (lf 1908841) (lf 1908841)) (node (lf 3227913) (lf 8117513246216660074546) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (node (lf 7315431437) (lf 129757338239012) (lf 7315431437) (lf 7315431437)) (node (lf 17248952553) (lf 8560090967907697573900) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140957195) (lf 3506553) (lf 1140957195) (lf 1140957195)) (node (lf 15906218155) (lf 8855301946572114755638) (lf 15906218155) (lf 15906218155)) (node (lf 123709622509721) (lf 1004423675531460664) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643491687329514818043960) (lf 9002893894868871446548) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161191059) (lf 7895909108658213191704) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 105014501302310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272225) (lf 990910678095855704) (lf 15101272225) (lf 15101272225)) (node (lf 2105595) (lf 7305676356389798494246) (lf 2105595) (lf 2105595))) (node (node (lf 119307817394313) (lf 138548935098396) (lf 119307817394313) (lf 119307817394313)) (node (lf 11806492703664705568800) (lf 1044912086343999500) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960491) (lf 8560090965708674318344) (lf 7449960491) (lf 7449960491)) (node (lf 3326229) (lf 8707746009480191049784) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764852231) (lf 3293523) (lf 4764852231) (lf 4764852231)) (node (lf 12953329817) (lf 136354475212896) (lf 12953329817) (lf 12953329817)) (node (lf 1695889) (lf 1004418176765280294) (lf 1695889) (lf 1695889)) (node (lf 16443662547) (lf 8560181039900245147660) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 7084234350616960499728) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 136352327729216) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733373595) (lf 1004423676336767044) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 828755793682972708) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86321931657363) (lf 6715389545532692463640) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719513) (lf 882810539452432392) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315726437) (lf 1099000919389798492) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 8707691958588081111082) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 8855364982673246896156) (lf 14698111123) (lf 14698111123)) (node (lf 1468229559387742214) (lf 828743701672427540) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7315742765) (lf 8560172030501967134728) (lf 7315742765) (lf 7315742765)) (node (lf 3227941) (lf 8707908139066776682552) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1324114368627269638) (lf 9150449846254446313516) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 119861130453138) (lf 1004411579963850794) (lf 119861130453138) (lf 119861130453138)) (node (lf 16980549875) (lf 9003074034455920082956) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892968591) (lf 123154966773776) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 8265123242996786741326) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 972886377539240006) (lf 6510321693) (lf 6510321693)) (node (lf 16846315739) (lf 1044932977064558628) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 8264979098121896673304) (lf 12282175639) (lf 12282175639)) (node (lf 16845856939) (lf 1044957718224109576) (lf 16845856939) (lf 16845856939)) (node (lf 1099008067021611204) (lf 8117197971152999383048) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17248952513) (lf 7305793456577180106802) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832345243) (lf 113261241024556) (lf 14832345243) (lf 14832345243)) (node (lf 1908933) (lf 1044957719029415956) (lf 1908933) (lf 1908933)) (node (lf 7584211051) (lf 7453151215494289850380) (lf 7584211051) (lf 7584211051)) (node (lf 3457327) (lf 9003074065242245660740) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8707908158857985982556) (lf 1204357)) (node (lf 1319055) (lf 136351656640566) (lf 1319055) (lf 1319055)) (node (lf 119860593516682) (lf 115461539381284) (lf 119860593516682) (lf 119860593516682)) (node (lf 13577380161132323242088) (lf 7969741114352389636108) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204810) (lf 9150404811357684154414) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 9076798001593970114710) (lf 1062954527366152242) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 7231952420594004721684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812111379) (lf 123154966773776) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 8265123247394833252438) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 1044957722653294666) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 1098989367538040868) (lf 16980549869) (lf 16980549869))) (node (node (lf 101715094462613) (lf 9150593950447406153752) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 1004411577950584844) (lf 1564735) (lf 1564735)) (node (lf 1621357445551800420) (lf 7231889363602151653384) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3244301) (lf 8560262125584258891826) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9463472261) (lf 9463472261)) (node (lf 6509830173) (lf 123159127523406) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 860285396503117862) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 7969822179145682452492) (lf 1990771) (lf 1990771))) (node (node (lf 3020136461) (lf 3391869) (lf 3020136461) (lf 3020136461)) (node (lf 15906218125) (lf 9150666024534118629430) (lf 15906218125) (lf 15906218125)) (node (lf 16711950553) (lf 891820491177246788) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554777) (lf 8707773011286746021908) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161240211) (lf 9297861658262689251352) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 860264503768612872) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 1044953867785855064) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 7969822193439333613606) (lf 2105535) (lf 2105535))) (node (node (lf 7969714099905612644488) (lf 7084369465202851627036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2105537) (lf 1062972117002059788) (lf 2105537) (lf 2105537)) (node (lf 16846266603) (lf 7305739390291907379208) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 7969903268128231079992) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79187223900077411688054791) (lf 3490135) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8265006124671490523280) (lf 138555109113976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1843345) (lf 1004423674323501094) (lf 1843345) (lf 1843345)) (node (lf 16846315731) (lf 8560199054298754662412) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 7084252365015470014480) (lf 5301739535) (lf 5301739535)) (node (lf 16174669997) (lf 9298167925027583557696) (lf 16174669997) (lf 16174669997)) (node (lf 9224371956933029675210) (lf 1062957277017636932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812229816) (lf 972870983906312228) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10268876933) (lf 7895981166252251250712) (lf 10268876933) (lf 10268876933)) (node (lf 16711688377) (lf 1004411577682149384) (lf 16711688377) (lf 16711688377)) (node (lf 7852630117) (lf 1099005865245966440) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 8707755008982864412714) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 891794096455729172) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194605) (lf 8560199052099731406856) (lf 7584194605) (lf 7584194605)) (node (lf 3162407) (lf 8117477227315245695044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188963496839159814) (lf 3514795) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 100067236438150) (lf 9150512896649229615148) (lf 100067236438150) (lf 100067236438150)) (node (lf 1761367) (lf 1004423674591936554) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 882786895388770324) (lf 16980549861) (lf 16980549861))) (node (node (lf 1224988445433233416) (lf 7084324422609508073488) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1378164161762451474) (lf 9298167932724164952142) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 139103322218715) (lf 1044943972181205062) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 990893079265738788) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 8855301930079440338968) (lf 12282159239) (lf 12282159239)) (node (lf 16980123835) (lf 1098953083654496264) (lf 16980123835) (lf 16980123835)) (node (lf 7449927751) (lf 6272559592575707807752) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 8117450195821876772914) (lf 3187075) (lf 3187075))) (node (node (lf 10805813389) (lf 123156845821996) (lf 10805813389) (lf 10805813389)) (node (lf 15637979273) (lf 1099000914557960212) (lf 15637979273) (lf 15637979273)) (node (lf 7449960527) (lf 9002677717688710758412) (lf 7449960527) (lf 7449960527)) (node (lf 3309875) (lf 8707854103567829532742) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 80273610948740) (lf 3260741) (lf 80273610948740) (lf 80273610948740)) (node (lf 1269903) (lf 123157785346106) (lf 1269903) (lf 1269903)) (node (lf 6241738821) (lf 120959097602084) (lf 6241738821) (lf 6241738821)) (node (lf 1657395039200706664) (lf 7231889365801174908940) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 8265105211006091182126) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526426882073) (lf 891813887665029176) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621122617) (lf 8117396136133673811988) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5570224147) (lf 8265105194513416765456) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 9150666042126304673878) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12986944728738600517664) (lf 1099000918181838922) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056887) (lf 1044953867785797668) (lf 1056887) (lf 1056887))) (node (node (lf 119309428007063) (lf 94568469331996) (lf 119309428007063) (lf 119309428007063)) (node (lf 516143) (lf 1004418175020449804) (lf 516143) (lf 516143)) (node (lf 16712016103) (lf 9002776794681489833992) (lf 16712016103) (lf 16712016103)) (node (lf 3457297) (lf 9003001997752602951730) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3440975) (lf 13221601413) (lf 13221601413)) (node (lf 4362346513) (lf 1785946) (lf 4362346513) (lf 4362346513)) (node (lf 13893198023) (lf 882810541465698342) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 9002839847275296391180) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 8855364999165921312826) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117015867454570648) (lf 909834883244310596) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775325369) (lf 8560280123490093989908) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15944596496403) (lf 102264782405656) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023577) (lf 1004384089891045384) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 1062972122102333528) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 8707755006783841157158) (lf 2056383) (lf 2056383))) (node (node (lf 7969822190145161560200) (lf 105563585773596) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15302434948) (lf 81370236092436) (lf 15302434948) (lf 15302434948)) (node (lf 16040943787) (lf 8117396129536604045320) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 7969939296925250109496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3293529) (lf 13355786375) (lf 13355786375)) (node (lf 160535408844804) (lf 7084369473998944649260) (lf 160535408844804) (lf 160535408844804)) (node (lf 63228026216531) (lf 1062972118746890278) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681444) (lf 8117540246923703418892) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 8855139796094808195088) (lf 5301985295) (lf 5301985295)) (node (lf 16174817453) (lf 117661569302606) (lf 16174817453) (lf 16174817453)) (node (lf 9224371956382669815962) (lf 1098986069003329604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 1098971775351734308) (lf 2056315) (lf 2056315))) (node (node (lf 1677910023) (lf 7084333434206809341976) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 945860934235734024) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 1099008066416705644) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 9002983978956046925866) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875818004) (lf 8265105201110486532124) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15637995717) (lf 945837291984273428) (lf 15637995717) (lf 15637995717)) (node (lf 139104396091565) (lf 8707854069482969071624) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326247) (lf 8117540277710028996676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268778631) (lf 3228003) (lf 10268778631) (lf 10268778631)) (node (lf 1035927981531652230) (lf 136350985551916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 103367511432038939215151126) (lf 1098971775352168490) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 1098959680723779604) (lf 7986896951) (lf 7986896951))) (node (node (lf 79724190736521) (lf 9150359758868735950864) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515699) (lf 131955757547606) (lf 1515699) (lf 1515699)) (node (lf 138553499295962) (lf 1062972120894373958) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792889672658419804) (lf 909834881834975268) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759301641) (lf 8265069170114444247064) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980074669) (lf 76972189581324) (lf 16980074669) (lf 16980074669)) (node (lf 16577798375) (lf 8707529810309797806088) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 7969885250431186681906) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 105564793733166) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638143113) (lf 105014769303588) (lf 15638143113) (lf 15638143113)) (node (lf 16175194343) (lf 882782497342259212) (lf 16175194343) (lf 16175194343)) (node (lf 3522871) (lf 8707836091368343273546) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 9003056054142271029322) (lf 155653)) (node (lf 778273) (lf 138550143057966) (lf 778273) (lf 778273)) (node (lf 5302214667) (lf 107758515421220) (lf 5302214667) (lf 5302214667)) (node (lf 16040911055) (lf 990868890009763852) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812045835) (lf 3260777) (lf 1812045835) (lf 1812045835)) (node (lf 129204361732267) (lf 8855446056262632734764) (lf 129204361732267) (lf 129204361732267)) (node (lf 118211661586583) (lf 1004410480989077554) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 9002776801278559600660) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 8265006115321614434320) (lf 9731940489) (lf 9731940489)) (node (lf 16443138197) (lf 138553095848026) (lf 16443138197) (lf 16443138197)) (node (lf 1826911) (lf 972888583004946506) (lf 1826911) (lf 1826911)) (node (lf 16980599029) (lf 1098986069003108388) (lf 16980599029) (lf 16980599029))) (node (node (lf 31338296188937) (lf 136349643374616) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980123821) (lf 1004400582834143244) (lf 16980123821) (lf 16980123821)) (node (lf 16577781927) (lf 882780298319003656) (lf 16577781927) (lf 16577781927)) (node (lf 3408135) (lf 8560199075189475590194) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 1826967) (lf 1572928) (lf 1826967) (lf 1826967)) (node (lf 7315480589) (lf 127558314950692) (lf 7315480589) (lf 7315480589)) (node (lf 16175177961) (lf 9002776796880513089548) (lf 16175177961) (lf 16175177961))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 102266795671606) (lf 11611234445) (lf 11611234445)) (node (lf 1549304248486510616) (lf 972878680957845560) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66527500640313) (lf 7969876226739257507860) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 9298276037806919712880) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821469) (lf 1044957723190165586) (lf 17248821469) (lf 17248821469)) (node (lf 974959) (lf 1062977062656868388) (lf 974959) (lf 974959))) (node (node (lf 119307280490633) (lf 123155772080156) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 1004423672578670604) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 7748434226463977652232) (lf 8255283307) (lf 8255283307)) (node (lf 3178773) (lf 7969876246530466807864) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543577607) (lf 3195219) (lf 1543577607) (lf 1543577607)) (node (lf 12953329821) (lf 131955757547606) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 909832139229970470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 8707745985290935238668) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907479523466) (lf 5756068777307456864272) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745419407) (lf 117660629778496) (lf 11745419407) (lf 11745419407)) (node (lf 121510733439179) (lf 972885284470063172) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 765703198936973348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243006692703223812) (lf 131951596797976) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526455) (lf 860280996443275272) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 1062970465587028060) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 7231952432688632627242) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 7896134290838605381660) (lf 10537361555) (lf 10537361555)) (node (lf 1468229559387799623) (lf 801722101760671764) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1941613) (lf 7453367386077380771848) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 9002983986652628320312) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 13356032135) (lf 13356032135)) (node (lf 56628003266567) (lf 7600923344060025405484) (lf 56628003266567) (lf 56628003266567)) (node (lf 1522279352254488594) (lf 882798991828877354) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 1675407239156768868) (lf 8707854071681992327180) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 13892706443) (lf 113259361976336) (lf 13892706443) (lf 13892706443)) (node (lf 1080969475363537040) (lf 8043744299713359953998) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 6241869853) (lf 945864779774967878) (lf 6241869853) (lf 6241869853)) (node (lf 16980599019) (lf 945853783786012708) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 8264961083723387158552) (lf 5838921751) (lf 5838921751)) (node (lf 12550824107) (lf 990866691188293640) (lf 12550824107) (lf 12550824107)) (node (lf 16443613413) (lf 7231754255613330292744) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 7231952437086679138354) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230805) (lf 100067101294636) (lf 121506572230805) (lf 121506572230805)) (node (lf 14564253833) (lf 990873288258060308) (lf 14564253833) (lf 14564253833)) (node (lf 1135037413930598572) (lf 6272559594774731063308) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3326251) (lf 8707854102468317904964) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1161938600137375748) (lf 3440961) (lf 8707854113463434182744) (lf 1161938600137375748)) (node (lf 86441664369572614215221262) (lf 1490998) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 122608834625572) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 6272640659568023879692) (lf 1974385) (lf 1974385))) (node (node (lf 2885902347) (lf 3285391) (lf 2885902347) (lf 2885902347)) (node (lf 837765199746654346) (lf 9298276000423524368428) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8191327264458147414166) (lf 1044932977064665138) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 7969795161945964691476) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187977) (lf 8855364976076177129488) (lf 1187977) (lf 1187977)) (node (lf 2007189) (lf 136355548954736) (lf 2007189) (lf 2007189)) (node (lf 778319) (lf 1004423676739420234) (lf 778319) (lf 778319)) (node (lf 17249050861) (lf 990902974870536228) (lf 17249050861) (lf 17249050861))) (node (node (lf 84628054252200188107210772) (lf 8855401009271242670104) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2072733) (lf 882782499154460684) (lf 2072733) (lf 2072733)) (node (lf 66528037642343) (lf 1062924286098178056) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260681) (lf 8560235103986494619698) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 2214830105) (lf 136352327729216) (lf 2214830105) (lf 2214830105)) (node (lf 7315628045) (lf 134153237332004) (lf 7315628045) (lf 7315628045)) (node (lf 17248952553) (lf 8707664920497642422284) (lf 17248952553) (lf 17248952553))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417357) (lf 9298023804341949300790) (lf 1417357) (lf 1417357)) (node (lf 16711885015) (lf 1044940129259290680) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 9002902902068126203924) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013723795) (lf 8043483061248158040088) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 107764958093380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9445746397716005191840) (lf 990910671653404760) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105591) (lf 8707628905994274553894) (lf 2105591) (lf 2105591))) (node (node (lf 119309428072601) (lf 7084324429206577840156) (lf 119309428072601) (lf 119309428072601)) (node (lf 1441222253865320480) (lf 1044957718492545036) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8255266859) (lf 8707664918298619166728) (lf 8255266859) (lf 8255266859)) (node (lf 3424537) (lf 9002893914660080746552) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3342675) (lf 2617434119) (lf 2617434119)) (node (lf 15100813465) (lf 138553498501216) (lf 15100813465) (lf 15100813465)) (node (lf 15101190289) (lf 972882534013272102) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 8707754992490189996044) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973579) (lf 83572547584016) (lf 1140973579) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 138551351017536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 1044942878508122180) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956054201) (lf 882798990016725028) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10268876947) (lf 7084324427007554584600) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184567) (lf 882780300131205128) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 1062977068226936936) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 7969876238833885413418) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 9150512887853136592924) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504854511622) (lf 882810540257738772) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 68727060930661) (lf 8707745983091911983112) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260709) (lf 9003074058645175894072) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9739988966106397196292) (lf 3440993) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1324114369164140550) (lf 7896134299634698403884) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 133055269986450) (lf 1004418177033715754) (lf 133055269986450) (lf 133055269986450)) (node (lf 139104933028069) (lf 765693303332306964) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 32439284424723) (lf 8855419053356566134862) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057693) (lf 1004421477447696454) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1098976173398310948) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429659287) (lf 105563317338136) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 1062954524547579912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 7453367409167124955186) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223348365) (lf 1409068) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613961) (lf 1062930883168428052) (lf 1613961) (lf 1613961)) (node (lf 7584211047) (lf 7969660049559096819724) (lf 7584211047) (lf 7584211047)) (node (lf 3506479) (lf 8560199086184591867974) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 9003056064037875679324) (lf 1138823)) (node (lf 1564833) (lf 138550679928886) (lf 1564833) (lf 1564833)) (node (lf 128656686538890) (lf 115455096930340) (lf 128656686538890) (lf 128656686538890)) (node (lf 1657386792662171752) (lf 8560036924712169029644) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422538) (lf 8855274920576303972398) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1777753) (lf 1062972119552196658) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 7305739396888977145876) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 131951059927056) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508531) (lf 8855419057754612645974) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827023) (lf 1062960569982378058) (lf 1827023) (lf 1827023)) (node (lf 16980549853) (lf 1044950569250865188) (lf 16980549853) (lf 16980549853))) (node (node (lf 119307280507029) (lf 9298167903037351002136) (lf 119307280507029) (lf 119307280507029)) (node (lf 532543) (lf 909804096918732812) (lf 532543) (lf 532543)) (node (lf 1621361843598311524) (lf 7969759126551875895304) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3293453) (lf 8707836078174203740210) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 2214797329) (lf 136353267253326) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 1004400584578973734) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986913395) (lf 8117396131735627300876) (lf 7986913395) (lf 7986913395))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (node (lf 15101272217) (lf 891820484734795844) (lf 15101272217) (lf 15101272217)) (node (lf 136905775554745) (lf 9002920916466635718676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 94568200896536) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 630578720997998600) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 1044957723592818776) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 7969876236634862157862) (lf 2056439) (lf 2056439))) (node (node (lf 7969822190145161576596) (lf 100066027552796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526433) (lf 1098983321835044876) (lf 12953526433) (lf 12953526433)) (node (lf 15906726091) (lf 7453313342881852227592) (lf 15906726091) (lf 15906726091)) (node (lf 3473693) (lf 8117477220718175928376) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 9597689991) (lf 9597689991)) (node (lf 160531650748420) (lf 6862972516317008347180) (lf 160531650748420) (lf 160531650748420)) (node (lf 1974417) (lf 1044940128051331110) (lf 1974417) (lf 1974417)) (node (lf 16846315699) (lf 8707773006888699510796) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723147) (lf 7600761199080276983824) (lf 5301723147) (lf 5301723147)) (node (lf 12953444497) (lf 9150666030031676768320) (lf 12953444497) (lf 12953444497)) (node (lf 8191345281055680184474) (lf 1062957271447494724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9187586568371679461560) (lf 990885382684229668) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 702645114753925252) (lf 8264916047727113371672) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711622809) (lf 909832137216704520) (lf 16711622809) (lf 16711622809)) (node (lf 7315693637) (lf 1099005860212703327) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 8560199070791429079082) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 131951865233436) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865442438) (lf 1004411578487455764) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8389500973) (lf 8707773004689676255240) (lf 8389500973) (lf 8389500973)) (node (lf 3211559) (lf 8560199085085080240196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188963496839159812) (lf 3539297) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 126456052433063) (lf 117659287601196) (lf 126456052433063) (lf 126456052433063)) (node (lf 48934106587207) (lf 1044928579018416170) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863588) (lf 972858889278357524) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784716) (lf 7600833256674315042832) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1378164162030886930) (lf 9298239990318203011150) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 123709890977949) (lf 1044957722384859206) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084845) (lf 1044936275599491108) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905047) (lf 9298023787849274884120) (lf 14429905047) (lf 14429905047)) (node (lf 1532077) (lf 666609717040283660) (lf 1532077) (lf 1532077)) (node (lf 7986798631) (lf 6567707497755597504520) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 8560172053591711318066) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682637) (lf 131952938975276) (lf 121506840682637) (lf 121506840682637)) (node (lf 1908953) (lf 105014500835364) (lf 1908953) (lf 1908953)) (node (lf 7449927727) (lf 747674506507878412) (lf 7449927727) (lf 7449927727)) (node (lf 3326259) (lf 8560235117180634153034) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 1564827) (lf 131953878499386) (lf 1564827) (lf 1564827)) (node (lf 7315480645) (lf 120952655151140) (lf 7315480645) (lf 7315480645)) (node (lf 16175194349) (lf 7305676342096147333132) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 9150548926545760272430) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526963769369) (lf 1004411580903374904) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077785) (lf 8560117993903508357140) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422773267) (lf 8265123208911926280208) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 9298276023513268551766) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095537184) (lf 972892981051457618) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056879) (lf 1062968266563715108) (lf 1056879) (lf 1056879))) (node (node (lf 88520954912905) (lf 100066027552796) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581247) (lf 972882532268441612) (lf 1581247) (lf 1581247)) (node (lf 16712016101) (lf 6789203534629336137736) (lf 16712016101) (lf 16712016101)) (node (lf 3490065) (lf 9003056040948131495986) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 6509830161) (lf 1835104) (lf 6509830161) (lf 6509830161)) (node (lf 16040714443) (lf 882796792805621798) (lf 16040714443) (lf 16040714443)) (node (lf 7986896979) (lf 7453367388276404027404) (lf 7986896979) (lf 7986896979))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594819598) (lf 123157785346106) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 1004413780731969604) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 9003001981259928535060) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944596496389) (lf 105563317338136) (lf 15944596496389) (lf 15944596496389)) (node (lf 1405158271937331224) (lf 105012487553032) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1925349) (lf 1098997069152944216) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 8560199068592405823526) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 8265006121918684200988) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 122605478903828) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 8560117987306438590472) (lf 16846250187) (lf 16846250187)) (node (lf 3408159) (lf 8707809059874974351416) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3342681) (lf 11208351879) (lf 11208351879)) (node (lf 1315106069726666756) (lf 100067101294636) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 63227757748243) (lf 1098983323579875366) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936103172250681444) (lf 8560262104693537964044) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956875) (lf 9150287701274697891856) (lf 9731956875) (lf 9731956875)) (node (lf 16174817425) (lf 119860592590926) (lf 16174817425) (lf 16174817425)) (node (lf 1810525) (lf 1099000917779185732) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 828760191729549348) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 95667712540696) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 945830694914506760) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 5460866824533992112136) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 8560280135584721895466) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875817996) (lf 8855446047466539712540) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13356277897) (lf 1004418175557320724) (lf 13356277897) (lf 13356277897)) (node (lf 1135039063399416036) (lf 9003001974662858768392) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162411) (lf 8560262135479863541828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268778629) (lf 3309923) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215052822) (lf 1099000916034355242) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 9002758786880050085908) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956877) (lf 100065222246416) (lf 9731956877) (lf 9731956877)) (node (lf 12416606357) (lf 136353804124246) (lf 12416606357) (lf 12416606357)) (node (lf 123160135155868) (lf 1098987168514957382) (lf 123160135155868) (lf 123160135155868)) (node (lf 14020102025499227619436) (lf 972885277557686308) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 31338296188949) (lf 117657945423896) (lf 31338296188949) (lf 31338296188949)) (node (lf 1581229) (lf 860278797688422412) (lf 1581229) (lf 1581229)) (node (lf 15638257831) (lf 9002677715489687502856) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 8117459203021131530290) (lf 3293443) (lf 3293443))) (node (node (lf 14832345237) (lf 113261375242286) (lf 14832345237) (lf 14832345237)) (node (lf 1044953874094915720) (lf 105015306240036) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175194319) (lf 891789696731217932) (lf 16175194319) (lf 16175194319)) (node (lf 3277113) (lf 9002983996548232970314) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 9003074068540780544074) (lf 90119)) (node (lf 221199) (lf 102266795671606) (lf 221199) (lf 221199)) (node (lf 50033081278475) (lf 122608700391460) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 1044912086343516172) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 9150593961442522431532) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116164759) (lf 891817741525762098) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 7305712375291212873748) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 9298023783451228373008) (lf 10805715085) (lf 10805715085)) (node (lf 1515669) (lf 131956428636256) (lf 1515669) (lf 1515669)) (node (lf 794719) (lf 972888576562495562) (lf 794719) (lf 794719)) (node (lf 16980599021) (lf 1044943972181000228) (lf 16980599021) (lf 16980599021))) (node (node (lf 48930482233353) (lf 138548666662936) (lf 48930482233353) (lf 48930482233353)) (node (lf 16980123805) (lf 860288693293219852) (lf 16980123805) (lf 16980123805)) (node (lf 15503777959) (lf 909801896485879816) (lf 15503777959) (lf 15503777959)) (node (lf 3178761) (lf 9002920932959310135346) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 1564815) (lf 119859653066816) (lf 1564815) (lf 1564815)) (node (lf 7315628101) (lf 129755190755364) (lf 7315628101) (lf 7315628101)) (node (lf 17248952557) (lf 6789203536828359393292) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 105565330604086) (lf 15906218155) (lf 15906218155)) (node (lf 12691900407449987498008) (lf 1004421476508172344) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 113643749955258445950943288) (lf 8560172037099036901396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403094675) (lf 7084252369413516525592) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 122605479125012) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304993) (lf 1062964968028889170) (lf 15101304993) (lf 15101304993)) (node (lf 909407) (lf 1099005860212703268) (lf 909407) (lf 909407))) (node (node (lf 119309428007061) (lf 131951865233436) (lf 119309428007061) (lf 119309428007061)) (node (lf 1441187619047669792) (lf 1044912086343737356) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315742795) (lf 7969795155348894924808) (lf 7315742795) (lf 7315742795)) (node (lf 3277077) (lf 8117450199120411656248) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 2617319431) (lf 2617319431)) (node (lf 15100813469) (lf 138552827412566) (lf 15100813469) (lf 15100813469)) (node (lf 1843407) (lf 1004413778718703654) (lf 1843407) (lf 1843407)) (node (lf 16577896691) (lf 9002893890470824935436) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907278172292) (lf 83572547584016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (node (lf 138003542139091) (lf 972885278027612228) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641107641) (lf 882796790993436708) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1243008891726479364) (lf 136349643374616) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12416639129) (lf 860285394489851912) (lf 12416639129) (lf 12416639129)) (node (lf 133056612319460) (lf 1062972122370768988) (lf 133056612319460) (lf 133056612319460)) (node (lf 9445859000902036996286) (lf 7969822195638356869162) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361547) (lf 8043708243428550230044) (lf 10537361547) (lf 10537361547)) (node (lf 1468220762757849094) (lf 801722103908155412) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 68727060930667) (lf 7969876220142187741192) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178789) (lf 8560280143281303289912) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540137479) (lf 105564659515436) (lf 56628540137479) (lf 56628540137479)) (node (lf 12470512453668972421138) (lf 891817740988891178) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 139104933028083) (lf 8707908114877520871436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 1179664) (lf 11745222791) (lf 11745222791)) (node (lf 131954281660560) (lf 8265105228598277226574) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 972875381952888868) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 8855256894083166552088) (lf 10268893331) (lf 10268893331)) (node (lf 12550824091) (lf 1004423672310235144) (lf 12550824091) (lf 12550824091)) (node (lf 15906676933) (lf 7453115184498247565320) (lf 15906676933) (lf 15906676933)) (node (lf 17249018049) (lf 7969822200036403380274) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361549) (lf 102266124582956) (lf 10537361549) (lf 10537361549)) (node (lf 15637995657) (lf 1004423673115541524) (lf 15637995657) (lf 15637995657)) (node (lf 1135039063399366828) (lf 6789068428839538032652) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3391789) (lf 8707908145663846449220) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 8707908156658962727000) (lf 1106053)) (node (lf 1319067) (lf 123157516910646) (lf 1319067) (lf 1319067)) (node (lf 129207314768011) (lf 111063492804644) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129856946281) (lf 6789149493632830849036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033385995) (lf 3375473) (lf 5033385995) (lf 5033385995)) (node (lf 1053944579064430763) (lf 7084369475098456277038) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9076798002144061571222) (lf 1044940128856637490) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 8117369114535909539860) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 9298086833846011674640) (lf 1319057) (lf 1319057)) (node (lf 134152768077972) (lf 138554572243056) (lf 134152768077972) (lf 134152768077972)) (node (lf 1843423) (lf 1044946177043005514) (lf 1843423) (lf 1843423)) (node (lf 17249050845) (lf 1044946171204288548) (lf 17249050845) (lf 17249050845))) (node (node (lf 84628054252200188107210760) (lf 9298122867041077215256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16979959965) (lf 1004410478438940684) (lf 16979959965) (lf 16979959965)) (node (lf 13282196226605860044900) (lf 1098953083654012936) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293449) (lf 9002956961756329164850) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 2214830097) (lf 138551351017536) (lf 2214830097) (lf 2214830097)) (node (lf 1495245658788495372) (lf 134148203995172) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1974505) (lf 7231952416195958210572) (lf 1974505) (lf 1974505))) (node (node (lf 1946296333) (lf 3219847) (lf 1946296333) (lf 1946296333)) (node (lf 1941677) (lf 131953610063926) (lf 1941677) (lf 1941677)) (node (lf 14564384921) (lf 1044957721445335096) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 7969903248337021779988) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161207443) (lf 8264843990133075312664) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 118760074371160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 1004423677678944344) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 7231925408891845099558) (lf 2105583) (lf 2105583))) (node (node (lf 119309428007049) (lf 94568469331996) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581241) (lf 1062926485121654796) (lf 1581241) (lf 1581241)) (node (lf 7181262891) (lf 9002812823478508863496) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 7969885253729721565240) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (node (lf 15100813457) (lf 136355548954736) (lf 15100813457) (lf 15100813457)) (node (lf 16174932113) (lf 1004421475300212774) (lf 16174932113) (lf 16174932113)) (node (lf 16577880275) (lf 7969903243938975268876) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973575) (lf 8264825971336519286800) (lf 1140973575) (lf 1140973575)) (node (lf 12953444525) (lf 8265105220901695832128) (lf 12953444525) (lf 12953444525)) (node (lf 120410684874907) (lf 1044942872669577284) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360920) (lf 891806189405683748) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86321931657349) (lf 7600833261072361553944) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614297241) (lf 891817738707189768) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047258181) (lf 1062977062656868447) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 8707746001783609655338) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 9298086840443081441308) (lf 14698373275) (lf 14698373275)) (node (lf 14430101703) (lf 882786897200971796) (lf 14430101703) (lf 14430101703)) (node (lf 8389533805) (lf 9002893888271801679880) (lf 8389533805) (lf 8389533805)) (node (lf 3309861) (lf 8560181070686570725444) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188959098322862084) (lf 3473761) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100617059360903) (lf 8043708252224643252268) (lf 100617059360903) (lf 100617059360903)) (node (lf 133055538421906) (lf 972882534281707562) (lf 133055538421906) (lf 133055538421906)) (node (lf 16980582645) (lf 801722100888141844) (lf 16980582645) (lf 16980582645))) (node (node (lf 9346855575561) (lf 136349106503696) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878470707) (lf 9298140911126400680014) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369885) (lf 990900776048754758) (lf 8389369885) (lf 8389369885)) (node (lf 16846119099) (lf 882806686598234148) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 7896071238244798824472) (lf 12282159251) (lf 12282159251)) (node (lf 1581243) (lf 1062924286098661384) (lf 1581243) (lf 1581243)) (node (lf 7047274567) (lf 8707493781512778776584) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 7748515314347014651954) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10805813397) (lf 117659287601196) (lf 10805813397) (lf 10805813397)) (node (lf 15638143173) (lf 1062972117538930708) (lf 15638143173) (lf 15638143173)) (node (lf 7584211023) (lf 8559955859918876213260) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 8707836089169320017990) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 9003074085033454960744) (lf 1204359)) (node (lf 1826977) (lf 105565599039546) (lf 1826977) (lf 1826977)) (node (lf 128657491845258) (lf 118760074313764) (lf 128657491845258) (lf 128657491845258)) (node (lf 1657395039200723052) (lf 8707610877302113878028) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 9150449847353957941294) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 882810542673657912) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393833) (lf 7453313349478921994260) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 136349106503696) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 8855446079352376918102) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 1062972121162809418) (lf 1843297) (lf 1843297)) (node (lf 16980484317) (lf 1062964968028782628) (lf 16980484317) (lf 16980484317))) (node (node (lf 101715094462601) (lf 9150666008041444212760) (lf 101715094462601) (lf 101715094462601)) (node (lf 516155) (lf 1004413776973873164) (lf 516155) (lf 516155)) (node (lf 1621361844068098150) (lf 8560054936911655288840) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375377) (lf 9002983983354093436978) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 4362346521) (lf 138552290541646) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339945998) (lf 860288695038050342) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255348851) (lf 8560117989505461846028) (lf 8255348851) (lf 8255348851))) (node (node (lf 86321394720907) (lf 3506557) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 9150449853951027707962) (lf 25841409253391) (lf 25841409253391)) (node (lf 136904298930329) (lf 1004411581708681284) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775456473) (lf 8707836061681529323540) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7748434236364146507923) (lf 95667712540696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 1004379691844468744) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1062968272133914712) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 8560172046994641551398) (lf 2056431) (lf 2056431))) (node (node (lf 7969822186296669536392) (lf 102265050841116) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 1098955282677751820) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 7748461248061741924360) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 8560199078488010473528) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 10134560903) (lf 10134560903)) (node (lf 160535408902181) (lf 7084333445201925619756) (lf 160535408902181) (lf 160535408902181)) (node (lf 131956429406352) (lf 1044926379995160614) (lf 131956429406352) (lf 131956429406352)) (node (lf 16309182643) (lf 9002920912068589207564) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239495) (lf 85771570872336) (lf 3154239495) (lf 3154239495)) (node (lf 16174817455) (lf 9298239982621621616704) (lf 16174817455) (lf 16174817455)) (node (lf 9224371956933029675162) (lf 1062972120760156228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302006923448) (lf 1044928579017981988) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237015) (lf 9150359763266782461976) (lf 1237015) (lf 1237015)) (node (lf 136902151184537) (lf 909801897895477256) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315693605) (lf 1099005867393450088) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 8560262121186212380714) (lf 8657969249) (lf 8657969249))) (node (node (lf 18143888187405) (lf 136349911810076) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630405) (lf 909808494965243924) (lf 1630405) (lf 1630405)) (node (lf 110016824881924623630630956) (lf 8707836055084459556872) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260711) (lf 8707773037675025088580) (lf 3260711) (lf 3260711)))) (node (node (node (lf 84122371432583) (lf 3162467) (lf 84122371432583) (lf 84122371432583)) (node (lf 126455515504774) (lf 123156845821996) (lf 126455515504774) (lf 126455515504774)) (node (lf 48934106488855) (lf 1044957720505810986) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 1044916484390027284) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784712) (lf 94567664025616) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12282388627) (lf 119861129461846) (lf 12282388627) (lf 12282388627)) (node (lf 139103053766813) (lf 1062958376529264710) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558125) (lf 1062950674377408548) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7896026202252887867526) (lf 113259898847256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1532061) (lf 1004384090159480844) (lf 1532061) (lf 1532061)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 9002893911361545863218) (lf 3219847) (lf 3219847))) (node (node (lf 14832378013) (lf 136350985551916) (lf 14832378013) (lf 14832378013)) (node (lf 1777801) (lf 91265840758820) (lf 1777801) (lf 1777801)) (node (lf 7449731119) (lf 801717702841630732) (lf 7449731119) (lf 7449731119)) (node (lf 3424567) (lf 8117540281008563880010) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 1826971) (lf 136351925076026) (lf 1826971) (lf 1826971)) (node (lf 5033730061) (lf 122610311200804) (lf 5033730061) (lf 5033730061)) (node (lf 16175194345) (lf 7969759128750899150860) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 9150593962542034059310) (lf 59926403915789) (lf 59926403915789)) (node (lf 1549304248956297302) (lf 1004413779926663224) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306077753) (lf 8707691946493453205524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 8855446040869469945872) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 8855446081551400173658) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 972892974609006674) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 1098997064119549988) (lf 1056863) (lf 1056863))) (node (node (lf 101715631349909) (lf 105563585773596) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564859) (lf 972854491702034444) (lf 1564859) (lf 1564859)) (node (lf 16712081641) (lf 7231925392399170682888) (lf 16712081641) (lf 16712081641)) (node (lf 3522833) (lf 7305793459875714990136) (lf 3522833) (lf 3522833)))) (node (node (node (lf 882786900221427845) (lf 3490127) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 6510092321) (lf 1966192) (lf 6510092321) (lf 6510092321)) (node (lf 13893197967) (lf 1004410480183771174) (lf 13893197967) (lf 13893197967)) (node (lf 7986896947) (lf 7969876222341210996748) (lf 7986896947) (lf 7986896947))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (node (lf 51133398278219) (lf 945863686705791044) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283609) (lf 8707908119275567382548) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182728842672787832836) (lf 113259898847256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405189058732695606) (lf 74773166325768) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1990885) (lf 1044956066809086015) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 8707836071577133973542) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 8855301932278463594524) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 860278798225293332) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 8707691939896383438856) (lf 16846250155) (lf 16846250155)) (node (lf 3440927) (lf 8117540271112959230008) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 1522279352254513235) (lf 1099000915765919782) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 1675407239156768882) (lf 8707836057283482812428) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9731956871) (lf 94567664025616) (lf 9731956871) (lf 9731956871)) (node (lf 105564794618000) (lf 123159127523406) (lf 105564794618000) (lf 105564794618000)) (node (lf 6510321755) (lf 909835989198389318) (lf 6510321755) (lf 6510321755)) (node (lf 8389615675) (lf 882803388063301668) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 7895990173451506008088) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 972882532000006152) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906709733) (lf 630578717038575624) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 8707854088174666743850) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164980977407000588) (lf 9298167905236374257692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1777863) (lf 972882532805312532) (lf 1777863) (lf 1777863)) (node (lf 9298240007368016167084) (lf 8707908112678497615880) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3244331) (lf 8707836088069808390212) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10268844169) (lf 3342691) (lf 10268844169) (lf 10268844169)) (node (lf 32438747504683) (lf 8265105209906579554348) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311441748119) (lf 882803388063408178) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 6567806583544469602324) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 102264245534736) (lf 1187983) (lf 1187983)) (node (lf 16443187379) (lf 138552827412566) (lf 16443187379) (lf 16443187379)) (node (lf 1135030266232520860) (lf 1099000917913403462) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227619420) (lf 990899676335603748) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 31337759285257) (lf 119856968712216) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581213) (lf 1004393985764278284) (lf 1581213) (lf 1581213)) (node (lf 16040911047) (lf 765686706262540296) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 8560181060790966075442) (lf 3318163) (lf 3318163))) (node (node (lf 14832345229) (lf 1425454) (lf 14832345229) (lf 14832345229)) (node (lf 1663051) (lf 105015708942372) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 909804095509135372) (lf 16175194287) (lf 16175194287)) (node (lf 3359035) (lf 8560280153176907939914) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 8707836095766389784658) (lf 155655)) (node (lf 516111) (lf 105565330604086) (lf 516111) (lf 516111)) (node (lf 12175328519692063694858) (lf 108864469516324) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040714415) (lf 1062926485121433612) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 3342697) (lf 5033271307) (lf 5033271307)) (node (lf 129205167055019) (lf 9298167914032467279916) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116066455) (lf 972882534818578482) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 7453286327881157722132) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715085) (lf 7896134284241535614992) (lf 10805715085) (lf 10805715085)) (node (lf 2007225) (lf 136354475212896) (lf 2007225) (lf 2007225)) (node (lf 778331) (lf 1004421477716131914) (lf 778331) (lf 778331)) (node (lf 16980599005) (lf 1062958370958917668) (lf 16980599005) (lf 16980599005))) (node (node (lf 48932092911641) (lf 8043744270026546003992) (lf 48932092911641) (lf 48932092911641)) (node (lf 1417373) (lf 828739303625916428) (lf 1417373) (lf 1417373)) (node (lf 9076870068535266164902) (lf 972852292208590856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211529) (lf 7969939293626715226162) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140627507527822) (lf 123158187999296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241689613) (lf 129749620613156) (lf 6241689613) (lf 6241689613)) (node (lf 1974509) (lf 7969795157547918180364) (lf 1974509) (lf 1974509))) (node (node (lf 15944059559947) (lf 3449251) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234445) (lf 8265006136212335362102) (lf 11611234445) (lf 11611234445)) (node (lf 15101272279) (lf 990893079467360312) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950812216) (lf 8707745989688981749780) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013707411) (lf 85772107743256) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 12818571300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821465) (lf 1062972121699680338) (lf 17248821465) (lf 17248821465)) (node (lf 115457138689183988937637950) (lf 1099008059235991588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715631349897) (lf 136349911810076) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441222253865320504) (lf 1044940126306500620) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315742763) (lf 8117369107938839773192) (lf 7315742763) (lf 7315742763)) (node (lf 3293461) (lf 8560172056890246201400) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 4764803079) (lf 4764803079)) (node (lf 10805780625) (lf 131956428636256) (lf 10805780625) (lf 10805780625)) (node (lf 1974479) (lf 945860936248999974) (lf 1974479) (lf 1974479)) (node (lf 16846332147) (lf 7969885229540465754124) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907479523460) (lf 6346364587667236257808) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452239) (lf 131954281152576) (lf 16040452239) (lf 16040452239)) (node (lf 138003542139083) (lf 990899676537126980) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185305) (lf 1062940778772611108) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1243008891927830532) (lf 138548666662936) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16711622839) (lf 828737104602660872) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 1098999263142862940) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 8117396148228301717546) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698127515) (lf 8265069172313467502620) (lf 14698127515) (lf 14698127515)) (node (lf 1468229558850871302) (lf 1004400583371014164) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7584194667) (lf 8117450172732132589576) (lf 7584194667) (lf 7584194667)) (node (lf 3195173) (lf 8707854095871248138296) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 1324114369164197927) (lf 8265006130714777223212) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 133055538446547) (lf 891806191083634730) (lf 133055538446547) (lf 133055538446547)) (node (lf 16712114419) (lf 9003056020057410568204) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706439) (lf 117657408552976) (lf 13892706439) (lf 13892706439)) (node (lf 131954281644176) (lf 8855401038958056620110) (lf 131954281644176) (lf 131954281644176)) (node (lf 8389402717) (lf 972886383981690950) (lf 8389402717) (lf 8389402717)) (node (lf 16980598971) (lf 990889780730806308) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 102264782405656) (lf 10268893319) (lf 10268893319)) (node (lf 12550758555) (lf 1044909887320743944) (lf 12550758555) (lf 12550758555)) (node (lf 16443547845) (lf 7969624018563054534664) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 8707691962986127622194) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (node (lf 1777861) (lf 1044916484390510612) (lf 1777861) (lf 1777861)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (node (lf 3359023) (lf 9003056050843736145988) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 9003074076237361938520) (lf 1138821)) (node (lf 1319063) (lf 131953610063926) (lf 1319063) (lf 1319063)) (node (lf 128657491869899) (lf 111057050353700) (lf 128657491869899) (lf 128657491869899)) (node (lf 70926084186217) (lf 7305658327697637818380) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033517067) (lf 3408241) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981860438154) (lf 100067235512366) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9076798002144061472918) (lf 1044957721042681906) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 8560090972305744085012) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 1044946171204460618) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 1062960569982205988) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 84122774184073) (lf 8855446045267516456984) (lf 84122774184073) (lf 84122774184073)) (node (lf 1135012671697289372) (lf 891789698409218060) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 13282196226605860044900) (lf 6789149491433807593480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326217) (lf 8117540267814424346674) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 4362346525) (lf 1687630) (lf 4362346525) (lf 4362346525)) (node (lf 1495254454881517580) (lf 860280998456541222) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2105585) (lf 7453313345080875483148) (lf 2105585) (lf 2105585))) (node (node (lf 3020038157) (lf 3375485) (lf 3020038157) (lf 3020038157)) (node (lf 15906218125) (lf 9150593966940080570422) (lf 15906218125) (lf 15906218125)) (node (lf 136903762043033) (lf 1098983324787834936) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775554793) (lf 8560199058696801173524) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 9150287705672744402968) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 127558314950719) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 1044953873624399960) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 7231952430489609371686) (lf 2105567) (lf 2105567))) (node (node (lf 6789122479188201341064) (lf 8264916049926136627228) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581217) (lf 1062926485121916940) (lf 1581217) (lf 1581217)) (node (lf 16040960235) (lf 7231952413996934955016) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 8707755016679445807160) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 4765048839) (lf 4765048839)) (node (lf 15101075617) (lf 138554572243056) (lf 15101075617) (lf 15101075617)) (node (lf 1974497) (lf 990896932522786854) (lf 1974497) (lf 1974497)) (node (lf 16577880243) (lf 8117477196528920117260) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 85771570872336) (lf 3154255887) (lf 3154255887)) (node (lf 11745468561) (lf 9150593972437638709312) (lf 11745468561) (lf 11745468561)) (node (lf 138003407790235) (lf 1044957722250641476) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 945849385739436068) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537345173) (lf 94568200896536) (lf 10537345173) (lf 10537345173)) (node (lf 12953526425) (lf 891787499385962504) (lf 12953526425) (lf 12953526425)) (node (lf 7047258149) (lf 1062977070374420584) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 9002893906963499352106) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 117658213859356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15503909063) (lf 1004410478975811604) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930605) (lf 7969903241739952013320) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326245) (lf 7969903274725300846660) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188963496369373188) (lf 3490145) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 8265069181109560524844) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113170) (lf 972870984376451114) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712114405) (lf 828743699055018004) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143082815497) (lf 138548129792016) (lf 18143082815497) (lf 18143082815497)) (node (lf 1378164162030911539) (lf 9150593980134220103758) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 12839492374438441861148) (lf 1004423676470984774) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9298289549712696230074) (lf 972878680487821348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 8265006119719660945432) (lf 14429642899) (lf 14429642899)) (node (lf 12953542813) (lf 1062972116733624328) (lf 12953542813) (lf 12953542813)) (node (lf 7047274535) (lf 666607514057605128) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 7969876243231931924530) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 119858310889516) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564237449) (lf 1098983322371915796) (lf 14564237449) (lf 14564237449)) (node (lf 7584210991) (lf 8707529812508821061644) (lf 7584210991) (lf 7584210991)) (node (lf 3277107) (lf 8560280150977884684358) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 1269911) (lf 1523770) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212746) (lf 118753631862820) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657395039200723048) (lf 6789167508031340363788) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 9150512897748741242926) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348761) (lf 882806688410271800) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122649) (lf 7969822183543728963604) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 3422740499) (lf 138548129792016) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 9298167937122211463254) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695256) (lf 1098989367538212938) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445872513900345131228) (lf 990910671452045348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119307280507017) (lf 9298239960631389061144) (lf 119307280507017) (lf 119307280507017)) (node (lf 516151) (lf 945832893937762316) (lf 516151) (lf 516151)) (node (lf 1621361844068098148) (lf 8707628889501600137224) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408145) (lf 8560280139982768406578) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 6509830169) (lf 1753174) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339913230) (lf 1004403883113906214) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 8707691942095406694412) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293049483) (lf 3539325) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 113262180548666) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711884953) (lf 909834889686761540) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456441) (lf 9002983966861419020308) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 666607518017028104) (lf 66524279136281) (lf 66524279136281)) (node (lf 1594336947366314084) (lf 1062968266563772504) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2056415) (lf 8117459196424061763622) (lf 2056415) (lf 2056415))) (node (node (lf 7969822190145161576584) (lf 7600923335263932383260) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 178127595151364) (lf 105013292859412) (lf 178127595151364) (lf 178127595151364)) (node (lf 16040943819) (lf 7969822176946659196936) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 8707773031077955321912) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 11208302727) (lf 11208302727)) (node (lf 1315106069726666756) (lf 7600842279266732589100) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1728595) (lf 1062954526560845862) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8560235083095773691916) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 8264843985735028801552) (lf 5301723143) (lf 5301723143)) (node (lf 12953428113) (lf 9298276011418640646208) (lf 12953428113) (lf 12953428113)) (node (lf 9224371956933029609626) (lf 1098986074036666436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854496202495295672) (lf 1062942977795899428) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1677910035) (lf 6715398552731947221016) (lf 1677910035) (lf 1677910035)) (node (lf 1116998273120780440) (lf 1004413776705437704) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852564549) (lf 1099008059235991647) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 8707836073776157229098) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 138548935098396) (lf 51129237020685) (lf 51129237020685)) (node (lf 14564253893) (lf 1004413777510744084) (lf 14564253893) (lf 14564253893)) (node (lf 139104127639725) (lf 8560280116893024223240) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309863) (lf 9002920942854914785348) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907719) (lf 3195235) (lf 9731907719) (lf 9731907719)) (node (lf 126456052375686) (lf 131952938975276) (lf 126456052375686) (lf 126456052375686)) (node (lf 65426780905495) (lf 1062972119015325738) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 1062930883167944724) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971768328) (lf 8264916043329066860560) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1089973376620322962) (lf 123159664394326) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103322218653) (lf 1062958370959122502) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 1098979471933243428) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1253401) (lf 7896134288639582126104) (lf 1253401) (lf 1253401)) (node (lf 2072763) (lf 105012755988492) (lf 2072763) (lf 2072763)) (node (lf 16040927463) (lf 7231790284410349322248) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 7453376416366379712562) (lf 3260675) (lf 3260675))) (node (node (lf 10537312397) (lf 138550008840236) (lf 10537312397) (lf 10537312397)) (node (lf 1908873) (lf 122606686879780) (lf 1908873) (lf 1908873)) (node (lf 16175194347) (lf 828739301008506892) (lf 16175194347) (lf 16175194347)) (node (lf 3506487) (lf 8560262138778398425162) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 1237135) (lf 138550948364346) (lf 1237135) (lf 1237135)) (node (lf 7315628107) (lf 127556167467044) (lf 7315628107) (lf 7315628107)) (node (lf 1974511) (lf 8117333081340843999244) (lf 1974511) (lf 1974511))) (node (node (lf 13624369291) (lf 3309941) (lf 13624369291) (lf 13624369291)) (node (lf 1351139264859242508) (lf 9298239972726016966702) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1549291054346977304) (lf 972878680487878712) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 66528305946681) (lf 9002839851673342902292) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 9150593946049359642640) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669463) (lf 9150666047623862812768) (lf 135802102669463) (lf 135802102669463)) (node (lf 12987084341976450662432) (lf 1004423677276291154) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 1044956066809085988) (lf 1007727) (lf 1007727))) (node (node (lf 119307817394325) (lf 113260167282716) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564855) (lf 1004421473555382284) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 7305712368694143107080) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391763) (lf 7453367412465659838520) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1105927) (lf 3539279) (lf 1105927) (lf 1105927)) (node (lf 10805813401) (lf 2031736) (lf 10805813401) (lf 10805813401)) (node (lf 16040714439) (lf 891817740720455718) (lf 16040714439) (lf 16040714439)) (node (lf 8255332435) (lf 8117450174931155845132) (lf 8255332435) (lf 8255332435))) (node (node (lf 702640716170477700) (lf 3506559) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452175) (lf 7896134310629814681664) (lf 11745452175) (lf 11745452175)) (node (lf 50033349713947) (lf 945863680263340100) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283577) (lf 9003056024455457079316) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182728842672787832836) (lf 1245208) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405189058262908952) (lf 860278797419986952) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925351) (lf 1044956066809110620) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 7231925411090868355114) (lf 2023615) (lf 2023615))) (node (node (lf 3959644179) (lf 9150449837458353291292) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 1004393986301149204) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 9002839845076273135624) (lf 15772246187) (lf 15772246187)) (node (lf 3473695) (lf 8560262128882793775160) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 30239724199943) (lf 7084387488397454164012) (lf 30239724199943) (lf 30239724199943)) (node (lf 1522266157846519826) (lf 860285396771553322) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1675405039932162148) (lf 9002983962463372509196) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11745239183) (lf 100065222246416) (lf 11745239183) (lf 11745239183)) (node (lf 131954281660588) (lf 136353267253326) (lf 131954281660588) (lf 131954281660588)) (node (lf 68725987057755) (lf 909835982755938374) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 891810587452260388) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659603) (lf 8264925054926368129048) (lf 5838659603) (lf 5838659603)) (node (lf 11585104751532957909018) (lf 972852292678778888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443580645) (lf 6272523563778688778248) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 8707908131370195288106) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 9298239962830412316700) (lf 86322065875085) (lf 86322065875085)) (node (lf 1908935) (lf 972858889748545556) (lf 1908935) (lf 1908935)) (node (lf 1080994218402152620) (lf 9003074032256896827400) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3260715) (lf 9002983993249698086980) (lf 3260715) (lf 3260715)))) (node (node (node (lf 684626317392527492) (lf 3178857) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736874783114616842) (lf 9150548925446248644652) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 135804250415255) (lf 882810542271004722) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130803) (lf 6789167512429386874900) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520417976457) (lf 105562780467216) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466517) (lf 123159932829786) (lf 1466517) (lf 1466517)) (node (lf 138553297944732) (lf 945866978798223434) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227553884) (lf 1044942872669356068) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 48929945329673) (lf 123155503644696) (lf 48929945329673) (lf 48929945329673)) (node (lf 2072769) (lf 765688908842614796) (lf 2072769) (lf 2072769)) (node (lf 16040911015) (lf 801715503818375176) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 9002902918560800620594) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 123156980039726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6107553867) (lf 101161445556260) (lf 6107553867) (lf 6107553867)) (node (lf 16040943823) (lf 945832893064970252) (lf 16040943823) (lf 16040943823)) (node (lf 3391803) (lf 8707854105766852788298) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p29196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433628287550a391f6605d80b70fb2016c00c50cb8aaa169c042909d04fe432682087c4a18f18e4089814305e243163f687a2a187031c3ad8744a183144c28883d28d6f1adc3648744a17f05fc0a150bd8596026c0748412a177023c13f47ed91561fb2543c5d10b9a2a1a0dcc1b90ab215547f441b99e02154478141b5836a083c0dc50b9826611ba18bc397062d42de3b88816a02f0e4c80b50b580ba03a41e950b380c60b1413a50b1812e1042857c1c7038a10423f3c8bb0fcd42b643487b191661ec2855c249215305ac0db504b8c2e412c41b40c78dc61b842a240c38186003c06350a7812e104a361c55f0d86167a852c20501e5428e04b8414a13f15742d985dea137141411e90170a3a4246407886f90e221ba847c03720a20062846c16904920d240db46df8dbe07041af50858a1e0e7437687449f87044c0a24fb98a9e09627d8c575009e0f2240fc2570f0f01b43bec7c70ee322b43c340598ee21f343be881b00b11f460188103017d016602c8fbf0ac242147d1477180b23efc2b090911f4503e63b887d104d1016607c80591b6e3ee47e185651f82207c7d88423055638c207cc0591b6e3ee47e185651f82207c7d8841f08463ef47188109007203e27e1c0591b6e3e8c7dc85471f86421e3e6907f8efa206c1db4fc380b236dc7778fb9211d1b9e3e282588daf1b9c3a246d38dae1cac3694fb980423bba7b2c75d0e2d207e7b280591b6e151c29d8eef082609643e28771103e42327b2c0591b6e151c04b8e31003a3d947d183b700b236dc04b8e31003a02847a2907f0a8e206c3be87cd04ae3bba7b2c0591b6e025c718801d01423d1483f8017210e3f0c2a385651dde3f042d382570f8a1dc443a842b1f7a3d947dc86370a6e15b41ea8fac9ecb14f483e4779a08e205207cc1fd018d016607c8fc10aca3e8c02c82ad0ef238c42138fbd108f189c3edc7150bc11de6007809702023ec4063841903fa3ef207cc5c3210e16241f5856880b3421c7e185470a760164777909b1f46159401a8fc1003203e474b802b1eca427c798856f0fb61f143e587710ef221d442385a50a6d427e8438fc300b2426c7d1803500323d9484f4847908e3ec27b2c6370c723ee40998f64a1431bdc330509f9dde03e474b802b0a8e09643e2877110ea426c7d185651f82427c7a285a70a6e15b48504847908e105284fc0590a7241ea07cc059210e3f0c777909b1f4600d400c810f0aca3f042a3853b024e3d9431c80f90f8a1dc43f682f306b2427c7a2829321460af479850a38a76421c7e180591dde426c7d180350032049c7b2810f0c72151c2b28fc101f21f143b887ed05e60d6484f8f4505260acc3e8856f04d2013c850c3db1f59427e77790871f86016484d8fa3006a00640938f650c72043c2a385651f8203e43e287710fda0bc418788750a72169c29b856f04ee3cc207ccca1194a42747188255052a03e284ec0272105426e84887cd0efa206c842d0851ddd42468488eeea12b00c484a509983a20512837c23f036503e607f81f720a203e405e405980b23bbc0138e3105560164777802720de38c284bc0bd03be07ac113405980b21f6a84ac103018122264518888a0df0154029800d1942329483740ff83e203fc05e506f820202f40f881e5044d1f6e2a382591ddd01667778015007e01647d6906f1f4615947e087c50ee221d43ed87d100ae3cc42b6800d210e3f0c2a3853d04d60c3c84a8f450b4e0a6429b86391eca0bdc1ac8281010a38c408080bf070e0302837c7cd0efa206c83750958a7601647d6856d00ae3cc43e287710fa200fc13482b321270a841475087a10e3bbc2b38fa3212300bc847c54704b1423621884391f5a422e2b69089808e0f1a843c7cd0efa206c77785671f464216017906f8a8e0eda423c847113a41bc33086f71f79420e14e825aa1031a3c0b9832aa0ff0a5c777507d898611b283dc2bd04e920ae41588ab0f8941e60cd818f044d41de29e83b8a0eb04540a250738ab2096a838c68f02e61232837c4bb09863ee4836c637022a118a835c14520d31f2c3d2c88b0f49419e260820b10ba22cc3dd50658d5e1aec3a2506382ba19d40c686ab20c31eb443888a8a0bf1b9426a46c7812a02f235ac6b50d8e1d1282ec57b20b70c6c82cc05f04ed415e2df80a1082541562a286090c8e1d12829c095057a0a3a828c1250246089a821d0430fa1407e289860708851f660ef81eb016e089c09180bf0032077c0f5901e8f031e043ec504f8fae209e4328826a09b1c9c30b88b9209722ec4465049915620aa823c771103d411640f9043915621fa419c8931065410645587daa07f05ac113503d8ef2211a440c56d078d1dd63ba8880a077164c29986588fdf1de43f748218eea208281cc82d1146211281bc3d51e0940d63a486168fa722b43e950338ace0ee2818c8ab0fa11f7645187dca05f15bc2c9502d81ee1e6643685e591261e622f0c5e50a761782815c17102da0062814c16702ca0062813c06304ed081e10382050dba0d8437f87fd117622ba812c3930755408e8118fa5083a3eca811c421084e3e7a810d0211f6e10a47cf5021884610747d4501f80be089a80ec0390771406e80d901d003a00846f0501da03635bc0138d5aa037007c012802b1ab9406680c8e5d084e402a80cc429084a396280bc23d0751) (ReplayFast.packedGroup 6 0x40948be80f2a33f46248ced16f0c29466e37f87b78f6e22da70ece1d053a3d5a8ccc1db0f671ecc07951978422087c0d8519582d20cb28c9c05704e946463a584e70ba6463e868851ca31b15ec13a518b8e9a40928c3c1c709ad45e62f68434a2cb0ab42f048ad846245e2446c749230e455a30cc6dd115a17bc13e888d0fce1ff48b282b8840f1b7437f8207115e1f9c15c46138c321c6c3095189845e460a8c3c86910da21f44459180a30b114417351838eae40928c0c6ff0e3e18528bfc0f522fb1e6c407517b8eb240928bcd157215a076a865c759219545de4458616a2eb06ec0ed5173812e03128b8c1db215a14728b7c811112d45b605885d1053d45ae8b0851ea2d31f943cb51678f5a203a8b2c20506c1458e28e916190de22528afc8370f2945762bd91028f6717943d9515ba07a20628a4c84d08f1438e10f81b6a1a31bfc867c87d10d1432e812880f10de147285fc78310cd40b611d80af205a147285dc05300aa089a852c55d0b3d428685281daa13740b48ab479d81e618543ce8896a12f004c03f50738aae4522831c55d224140ee1e6848e9f87034407a4a118e9613ac28d48c191161852401c80310e522fe37e85510dfd1f6601b87d8917b155c37348bb806e425a45cc54b2075207e010881e9167126483148b1803e42fa456c74921a122ae2a890a0914f0e4c84d40db8a1e036a451c42321c522760118e529127449c50848918726433a438c29d219521962d690ba90bf00ac83940ff806203fa409c02d1f850ae61cc82b88a3b141428e4319872e0c6215dc39905750ea61c983a8874f0e4c1d343a587260e92260c507098110d628584348f43204c3d0481190262042401c81310051fe640987f88f3b204c3ce420b90e2082a3dac8710f6920d64388834907b21c441e480590e2217a3cdc8710f351eb643887ac8017201400547cf900a1f3a3c7c8050f1d1fce40287f28ef721943bd485990ca21623c9c8650f25212643288489117224c448483b912620ea3f4c8930fd104864538120909b229c426477f91661dfa43ec8b311612176459885c8fff22cc3ff47e591661f9243ac8bb10e91e0e45d8782906f22ec41b47fd91761ff243dc88b1139215e44588568ff7222c3fd482d914620b23c8c8a30f21215645688548f8322ac3e0476f91561dba420c8ab10811c9e45e872690f323043934877917e1c9a43ac8b90e4d14de43c85368f8721dc29b47c190ea14da3dfc87d0a6d1ef643d853684171f0410547b98f7e082a3d0c7c304151e7e3de820a8f071ee410541218f4204823bfc79f024101463c1805080171dfc005477b8ef6002a3bbc77700151dce3b9800a8edf1dbc005515980760ee21afc39506bd0d861ca836088f3142423c447b8a1211ea21bc50b086d146e282851a8a2f141428b45198a0a146282fc50f20bd44de11e9136a21f143488750e58a2243928abc23b2199405e3ac9016a173195485c51558aaa427236fc3950dbd41de01c907685970e8416544438a26110a268c50f09a10ca61cf8328865b0e7c196432f873e0cba1b5c39d06d512462888490891f1444247448d8a221232193c39f064d0cae1cf832a89131444244448b8a22122a295c50d0a55136628784d889ab143c26a44d38a1e134a26bc50f09ad44e61a69138a0e314448385081873e42028a9c03b2065431617890c502891eae43588a70f55454681382770af60fea8a7c2dd08a60b7a859c58521651eee3dd820aa29b00b41db514ba1b20512428c87110a11fd645387f4a293197c8a3c3b71036227a8a2c7a7113d450e2c1857b0d9d45062b283b8a27f092c25981b6a0bf072c82f513d80c616141e9513b81ca038400c5139873e1a140b4832aa26f14143ac851aa26b08bc899c1bb03b1036e0e580db044d44c6118887303b21ede40987b6a22b08f488a512f848e06ba28fc5050a3d44b62fc85f70a8944ae1cf8169064d44a643588a5914e2292893d12512760cd449b512586720cdc5035123845e445451d51218af6167a88fc057006601fa88ec2bd0519395620d84291ca91cae39587330e2d446e016814321b343641db51178caa445a508ca1112894466288902722061a2c2475117826611aa88ac5050eb2146c8489024a22716fc2a246c7806e0a8c36351118a1a12cc125875f0a5508361068217035d443e259824b0a5544362d380850a6e09fc43e87e3900a1f8a508ca2b06662842885c215044606ba884c12908d9441e00a807ea20b144428684b8a207015c13b51018a1e144423350ff8b0615fc3a250fd847e06ba87dc12908d543e62b680470b2601bc87bc8850f1b21943c650f5848e06da879c57b04e50c562b9863d062a14dc135878110f943c62df80a1052143be2a68592a1db18143008544a1d711cc25150e9810a0a02727c3fb087e0f4a71fce3f031205fc6f24e3f9c6205f46f54e3b9c76393c71f841b1cc5393e71d8e4f0832390a729c54d076d393e20f8e3b9ca6393c2128e3aa1cf1ccc39486d4a1cb05ac24650e3884210747f150e1841a085c0d8481b90ca206a86fc20d042e06da86ec115005641cc86dd06902851e9e43287a6a1b320743d4c8050f51435e21284271ad9409e2c29026a1ab15742bd80c6a1a717bc1cc80cf0571223e45888b3111d0eae3a58393047a0eaa868c5ef0b9e1852867c74d0751)) (q (ReplayFast.packedGroup 6 0x1f343d38a55028a2dec0e88a8d03ae313c84c8c3914ca316c0ee8c5317e6153c5468ab50056096c3e5887b0626493c62586610de2498e2908500a4bb0fac59f524f8d36197a532cbf303ba314c2a78ab5151a00ac12d87c70eea0c1c61a8a6507de49743518c4aa1332dec92782ad17e60774629854f156a2a34015825b0f9a1e9c52a839d073610a462b8427189e1c5484c838ea49f10a462b4c4383a21bc41c74b298ace4072569c7ad03152a365de830506162b4a4acca8d066e2562569c1dd18a630d4398873f0736316c367869d14552ad60ee8c53073a1cc439f83a1073626ac6178ad3177a0c141858c3518b61b3c34e8ab504fa2a52569cbf3135630bc14b8b7b052a0e841cd926514aa2fcc01589ab185e0774629854f07420e6c12c87c50fda299418382f918b630c418982f304fa27e2532cb3f026e0884109839b186a06bc93141dd97e60e841cd81dd052a26ac617829924d6315a4d5c29517e6496c930924e8be707441ce839b03ae2dec158838e83bb07745f9855b0be507764d58c5b03ba0e741cf839b15662a94176830118611b06324867283bb26ac62d8bf303ba00ac12d87cd0f4e1f143f68a550736050c1838301186a30c40c082f118960cdc3608ac894bf0e6c1558a6493570c4c5f981dd0056096c3e5887b0f9a1e9c4d543138c720c4c61849ab83ba29541cf839b13562a9252ac1150226311c3df8c309357197c5f9802b028626ac19b8c3493572fcc015839f0736197c0a1869302ee0d5a3dfc39d073e1a66099865505ed196e2d985da8be70fa461c43ed85560e3a189c39d073e18c431b82f70266311a0eec1dd06260aac5bd4313977a49a45698c5683bb2ef49348c5703ba2b4c5bd41dd977a49a462b8c4305fe30c41858c5b0c722fcc2ac8305186a2ca439c839d0e620e441cf873f07420e6c05281f724b60e3c61786f10e2e0a6426d8a5514be29644d5835d06b60c4c0ee87af0be6196c53488a10da21f3c1f6825b005e30e22f9c5590d3221d412a85f30f7d49a61d0839b24d20a54935c62305bd49a61cd82ad13cd310e2d38c43185d499e44485d4a4bf0a949304ad3885230e42b0925e95532b4c19b8aa8a4cb040416e525b873a0e8492d526382fa24ea52eca6906662972930c39d0742472a92fc42922b230e2621c39d074216842d282930142310a92ec5930ada0f5461f525b812a0a2a92cc14320d23ee292bc56d008e0f2292ad06904b143be2b690eea4a7190c08f8460a4a3096c32f887b0f95493e62b829d16f505660758158a49b0e841cd810b0c5a0b92925c39f0742492602b8270a45312649145247872a1b7443a51df8eae468611c91a08ca7194c8ef46ff8dba1bfa922c02b04a5490e06c91e0a48305ac0d8520384760344901851ea47f00842ac923d80de1df412c523b839a1bb426a52398ec61b4291bc763246145f68be83a8a46b06ec1afc6dd06bd48ce346832ea4630914295522f8eb248b23bbc23b0eed48b611d851e863319f40b18318a45713ac0ed522982ba19d423c522789da466a3dfc7cf0f7d48962ad83b6a11f17b430a4b21812a423a543cdbd02fe3a72541cb21150e2a0a3d5c3370f55488e19b815b244319dc18c4b21950e174c5904fcb9f963f2434f90149f971a6c3518fcaa43f126457b521da1e2136404e921b839200627ffc17309211a9e33a86a68f57056c3d54fd19c76228c7e884291ffd04b6098812d044d3fe67fc8e5d083a3f7290cc5d10b9a2a2a4cbc5d1132d24c627384e91261406680c8fd8a34b46940b482ff0365485e27384e913ad1eae3a8823709361eaa90ac7ff101147362da828ea2f708f48bd48c189da17343a48231239a23048c750a1845a1e6c3da90a0a42702b411691cd24231e6407947b98f7203ca907c031017942fe282849702ba42fc28f520d808a09aa905c2a90bc148262de8290a40f08c48e652058db61bfa400c80103b1480e21a9201907621b28ffc173091d21e60b5848e8ff31fe443c420784fa081a8c7c74b231d47f63a4822d0b9e02ac3ce51fb8f4220fa3dbc7b703b520063da8800a33706ec36e919b03b522362e7888c918321b438f88c0a3f300dc05e51f78ef61f828fac775102d450601c9140a19f433c28d51f382d206ca8f8c84d10d5457e8af8434a3a31e648e8485d90ba21a28f7d17d202d47b681281db23d71ed4407477781a203ca0acc60b05c9055e0ac815705e21fbc3bb41c38386071400c51e98c9243ea8eec22706420b2a3dcc5e50f71434e2f780cf10ce21b43f385e51116434c8ee80f2a3cf1d348e251e58e9a46828f1c837086947862fa8434a3bf193c3a242b98bea0ae28eec29b0c29476e2c991d98eea1f1a8ebc80f10de147a8eac76f23a71f1412d515fa2be03ca8e8c0cf01e5473e39d82caa39b13ac3a5851c86c306ec36e8360a39716d4146503f8a2240fa8e4c74d204a1bfc8e3c87d1011471611c80af2341470e0a68149003112a625490a8a38308f4865516ba2d618523d5c51f0f5606328cfc757233d46fe10291a0a37b1e6428f51bb8fce1e528dcc21f035d46de14185c0a36b0ea48b3818ca36740ac19651b181b210da8d7c4eb115946b611784eb219546ae37684d8915b08c40559157115a21b410291a98bca03ca8d3c1bb09d608c443487b1015a076a8d2c1690655468e01b80bea343) (ReplayFast.packedGroup 6 0x42de4d58cd0a0c305642b780670f8e1dd45c490610b1e182c0848d4aa0c30884109839f0736354466b830305fa06bc8938c949aa31a7417c8c949a970e841cd82e499bb01b487b859099972e2414b8c60998715b42c848a18c9211aa0eec189247d05660ee88a102b132de089811517f61efc6084cb1a16e0eda646c085010e31849148cb6990b209c3de4c39866e0ce452c4bbd8f1a19020accc3902b22ef42a7854d18012ef6665855b183d056661c81dd177a05623cfc7f50f3d2ef61d0839b055a189c16f484f9076213a5a6c5630ce6150c2ed4127873a0e7c09382f683170574353906103152d0e305859094cb16cc8534739873e0e6c449835717f91906023806e852700ac0be923c82b32ef41d0839b052632c46658c010ada492c5a48047004209643e687c70f1a1dd403681590b210a4e3208bbd0e7229946618293184a2d34017925d076d0a4e661856d0c720e741cf83a11922492c59d804704e209cc009853f05262fe42d3841b0f7a30344138b4308251ce639c8c8519191ce639c8c85873a0e7c1d08c8504e13246017908704b1317e2e387c08c830e741cf83a10c82337439c8c5f190b005417b854104e5317e1cf83a104e12d16023817d00dd1ce65de839f074231fc6428bfb192209c46a5853f005e0e741d0801300ae0a4c5a28c5f0e720a6412b4d4b873e0e841394cf599ae0c0463f4cdd9aa20c0464646418c82332c661cd4b16b210a45d34c658f9e45525b0c09505252d661d0839b02122d4e15582dc968710c41e346418c822d0c9258b4896872d0c5a6d24b16d52d0e20d8b5324522d342d38b42969b106c5a98b4d0c862d625a9d24b16a52d661cf83a104e209cc92580130a7e2d6420a84c3084a2d825a6c41b18ca1f0c4108bbd073e0e841388273249600fc009853f169a2d4c2098431110131965de839f074215ac2b6827900ae2d325a1d24b168519065de8641196229966038cf514ca106c66e4a65805e2ef49148c6505322992320c6411802309420d8c0d0ada48a45fc85a719861ef4318864318220e7c1d08425085230645bb84c3012e11b420a80150a7e09e2661c02320fd1ce601184290836457a320c56d008e2ef439c8743044a0e4410d802124b22cac6688fb90c821f143e687c718c2411c3c6877524520f24037806d0b22164c2218cb708e21264075860b0b4a330c3e084550c62190c2908cbd09ae119a92ec0210ada011c1d0839b103a205c3c787cf0eea01b412b859101d60a5430582e2a4b300842b68047113a205440e8817208e1e3c3e78775110201bc03682570b22164c11980d1015e1d3c2e885ed0f39457e2b680470f8a1f343e390470f1a1dd4440806f00da164411980d10c1a457a914c39d074216fc05082928c8315b402385a70532095c3e287cd0f8e411c3e0878d0eea22041e486430c8218f403785910b2617b4914874f10a221da61cc1dd073e0e8461c853904e549160108fb8a44b47642c852238b4e1f028f5c7130ce532be8ac81b0987330e40ee4cab8226311c62dd1451161311e2a58c4698af0f24299846098a740f44124c4b8a9e476c7dc477d8efa095a623c639249d30e61cf83a1077200341384bf38ef61f325dec39f07421614031827896f72dec5de8d3b0d3a34ba5dec6a30d3e35425bdcca119561a6c65748a1873e0e84879448d805605f492c43138b3a1b320eec48d187207745de831314aa314a189cbf30a9e22843e5887b091a30e40ee8bbd22a60f9c62d8c4b0626493a450cbf311422dec013848d18720fa47dc8c52914304240ee8bbd091a30e48a98c5b06262fcc1f48c530a9e0f9c625869b0cbe22843e78c4700424972627c013017d311e5f9854f07420e6c12d829505b912362468c4f084a109c62b8b7b13570e841cd8627055e042417141d9a3d60762246c9ab03ba2ef45f9848d18a6295461c855b005e096c3e6881b17e630fe0179224986b06240374a558ac24562246c9ab17e6153c24683e7187200bc12d87cd10362952617c43920ad29565f9802f0a9e0eda246ca55188e16244d581dd177a2fcc11087310e7e312c2468c2f1872454c62d86cd07aa1a6c61f8c3188e62bea617c54f151929565f9854f135607745de8a5522b22a3461c4b3f8ada0f0a52ac1dd177a2fcc2a7853d21f6295461c89ab17e62a360178a65a10e096a52ac2210e7e0f9c1ea848e8be7130c85141dd94aa2fcc01585f3189e2a343e287cd0f961fb43d3887b028a050c53281dd18b61c4c1838c3503022cfc62541dd83ba08bc18986610cbe1d3419c83a9186a202c17c87f51862488c1784b3f94aa2fcc01585f3189e2a343e687a7028a07449314a6594ca2fca546c9ab17e600ac12d8a658ab6153c61c83e918a526ae5f9839d07360a544d58c2f05320a5c62b8b7b14bf1c540fe838e8be72fcc01585f318b6156412c85f318b60c4c5f9855914aa00ac3e687cb0f4e21ec52f45f394aa2fcc01585f3167e2a343e687a7028605f45324a8d97e600ac546924517e6155462b854f18a60a5484cc711156b188c2f04a8d84b22fca532c307186917ce5f9802b07420e6c1f58c390ab617cc3e6825b052a26ac617829705ba04045bd45f397e6295401587a7028a109462b87110be5297e4558c57028a198437885f283bb077455a8a5e83bb2fcc0ee8c530a9e2ad4546802b04b6))) (q (q (ReplayFast.packedGroup 6 0x138449352839a82143c1c5897d0a1a25fc26f8984a50311cc67942b981b20ae2589c1fb09f513f627e82230a2208544bd8b13199e0fac1f381b696272c4c657d27f1a212c4e287851115ea144c1ff8ad8930f08c44c3851c957f00bc6114929893e215440b44fd957e114c28685110a1e144c27e8ae516220ffc688840f082249fc29d800f0772333a27ec4fd0a22144c56c44fd92522afc58984fd07d6333c93f8d110836189c6a74b138a22143c1f38ccf24fe34441ff8af489fb088c10a81b109fa350426e8b1289fb14342878caf199e49fc688841b083a353c5d581f90186176427e527f8a1e144c8589271175610a46a74caf8a1e144c589915907fe14ec2078d10957f14342898455157e2c4e288850f15e92afe49482230a1a144410a850f0a262afc57283ff195e3442573d2751a452afe494851315ce1d54198851116261374453834f157d2c4e3aa85ed0c2e22544378b1309ba1472589c7550bda185c44a883d04020ffc21a4ae78446143428882150a1e144c5738b1307fe344422a8cafa162103c938807d175614ec6a78429199e0f9c657527d8eae17b411c927ba2ee0ea24c4c75522ae261e8b0861692ef0eb4173496d8eae0e9a494c51112522544289851112ee143c4c3927d24f60ffc5d58d4f1a220a6c82b8c749253144428689890a1e261c198927f13160b644b68759114e138426f8929071a263293fc5110a1a26243aa851312ee17b41988617112e204480b83ad12d945de8bb880ca4f7144c28889770a1e261c938927aa4fb144c28889770a1e261c858927b87fe344293cd1c70df949de3be80729733042c03f4b838a22143c087811502262e645c1865508dd49ce288850f24e549d63249100a4e704a42344b7d972244f45be526ba4e249ac9368ba2a4e3143c289926f8b66103a936c50d0a1e1c5427c526b8832109c5ca44f78ebe13dc91851bf89da46fa8f6c07d05cd46fe056822d0e9246fc8f6524f8a5a0eda874c2b101851d763b086d48daf1d7436b47ff8d46164a36fc12d08d50f062a5924e82c30d6414840d5809e09a2028c7c1010a4104874827f10821dbc231846102c2035413183c10dbe1ffc0284d97852e365a934c36321e141ae83591548fe321243f8526598a61172931c71524bb16d415485e2a4b316d42ef51cd857a473292ac2ad0bc5492e2d98412a4531964906c5cd0b19479629f8274a28f16fc20a4083823a020c3b741ab8356066411350db89f214040e384d8a18b169c14d90e8a14715bc906507f8ada164a7ffd0db22a932de3478ffe9887009c0108d62983f1f4c3e34c1989864422608c55b181b00bc12c4a5f85620e741cd8a5e8237303408d8bca96c3005c0604a8f85e21fb43e2411b823601a463f8113171205645478311192a2d8431c8c1096c30aac5b08c11860e335a5b0c02b0ab22d8412c4a8fa0c231841558a8e981b2d4c08d4bf9845e47b25dbc10901852d861ce839b0f9a1f2c3d3887b028a310c3304b538ab63242551c7cf04b12a3e1ce839f07422a8c547827d14b52c9e92a8144951b156c5464aa582fe01ba459c2af0ac616cc2f1411b80d2300408d8bfd17f60e741cd8305060e2edc6158113005a18e45528b27113e1e9c0a281d111660e3a593c557005a0e741cd86610de20e3c0e8914a954b0aac5bb49ab8872025c47dc4c3082122ce61586390aae00b437891470cc1201629d83ed8a8619ca08dcbfb02b20c445bb811b0a5e154c2ab8c2518560e741cd871105620e3c18581d1176e044c01690c482372fec1f6815906222ddc59388050236045c0848391073e0e841cd8a8f154a23ec06782390f7120165db8b7702120564188839f07420e6c1858c2b0c720bc43f688990cc22a3c47d8aa5019e1ce611c91e487db2fec0ac831116ee044c01683ed1822042439c81430f461fb4178863113563094212841b18323034261846d03fa022239cc18102fa30541fa8b3a87db00b408981590622190c1788127a0fe1fc2034c069100a01a43df88b316ee30041f68127176e0e741cf82f7021e304431b8b530cbe00b439c8819076d1ce6349802d0f4a050c0bb873896a700b48a343ed8f7e304431b85430a7a2d845fc83ed184a2d4c65b86611132210423184bb214630342d68c1e996f1bc49144c1f82b21f042b78c1f0c460abc2ef43ed87da2d4e65b82ff176d0fb62a187bf182218dc5a9889f0cc21bc41f64b538c6e2d4a1f6c39d07361bdc60c81fd07d92d4e42484630976106c8518c0c969305f488d48b380d222cc2ab8c00916701a4402c301185501a6034855b0ab20c0466b4069992201a22c7c013018102260088017017d01a617f858f0f7e2cac5c48cbd179600ac5a98b4900d2096431b811502b20e443e287cd0f9621043d3887b08c2118c83a81430cbe198424c867502ba1b6c27281bd04561d1c35588b311520114402820b0ede0224260406981d600ac5c4806902b12d26075802b02b2335c17e8c9500d309643e6878d00d204045a44069808a05f40344b5387420e6c5a94957866a0ce44ab52298a7a150c9144b61873a0e845b05229855e178a8afc5cd0f39449e34e865e8b1f163c01790871f714186151925a9aa3042405f458f8b1e3ee40158cf585fe2f2a2c7cb8907420e6c3e3877520c22d242c7860b02020b922c7c1590ade0ba42c78d5119e9) (ReplayFast.packedGroup 6 0x2eec40b87e917e218ec0268adf0a9e1f0c3ba804916ea042441d841b179d20ee0268bbb0a9e2b7c286851307ce2f8422a869b0c1616323f4c04916ea20ec3f4850f0a26106c8588bd6907714ec2b3883b179e106c5eb483b8a1e144c04b8416902f16942d38bd7252e2f023f4d01d179d10162028bd68e4f042422a463b8a22143c31b863917b642e45e344df8476426a22cc5492445099e18882668093137c93884590092137c94784291809140e2e2858c88b330a4024c4df009a31d40248bed097e11649398d26897f1444289856f0ada25f222cc4bf0a9e143c28984590b42103a25fd297191e1f1425f44598f82190c31b8c9306063562024cc6909be4a5c63a8c8f009a31dc63d88170a2614441fe8b2515be2f6c22c8bbf227a2f4c04280270a06169c2a782570f8a1f1c82090470f821dd413f863f0c761644306860f0e4e1fa441d82bb248601241e344598b4e0214013854f0a22140c287851304ae1f143e390410f821dd413f863f0c76164415a82b70c1e1c9c41d91e114da1164535481795be4a5c64780270a9e143c2898411081e004c29f8b390c16205a59cc50d0a261154075810b059e09d459c8bbf193b011440f4c7ba536137a63bcc6909be013428785132536103c29d842922b2009c2a78be9198231dc3e2908298ef169c3e086430c6e320c1818cda98d70eb41724c6989be4a5c63a8bc1252e31dc026854f0a1e144c94d8411081e31ac00985a10a7e4304634856d193a1f143e08637061631ea64ec0270a9e420a647c29d052e31da63ad27109bd205e9128256886710cc40b42698ade01141344c598a9e095a4beccf9227a316226fc97d09be14342878b12981716d41484bf78ade15b45fb913d1815317611e87590752424489b497d89be25f45eb4c2386fa0b9a4bec42324da2fb226fc97d09bd2b7e28885130ade15b45df913d17a525f656f897d184610840268d1918ea317434e869b193a341c0d2910498eb1cbc39e83e70d99317662e83e71a0d31769398d010a220f546188ce098472b7c2138c22988b1444289856f0ada311489e8ce0989b47ec21a4c3d81a208ec8de80f49847108465d4be98a22144c2b7856d187a44f465a4b698a22144c626913d19d52cbe085911e960714442898c5d227a33f2580cb6507b633ba56fcd0b15be4a7c57bc41d19912b7e2118d44957f314489e8cee92fb0c2c26f483f8b6a177227ed1610c2909e615e827889bf2f5c2108be4897f153c25ec02704b510ce3ba858c880b143c28990b0877f411c420846108be14cc1ff83c2809b25f40268ccf077e454c5f443bf809a333c56f84fc81a71c4c27c404d81a62afc02640d38ab6308a046ca230666282a026c97d24ea348c0268115023e2fa41818c8e809b2bdc1db881516060f7467985110a1e144c0268adb15ea034c1df876f080a022c0468b00880b143c2888af509fa05742898adb046e2cbc28187a1107e42fc38d84030869013657b83b7102a0f74679897d24ea348c63a804d097e32ba026c4fd160608dc4be850d0a2205dc25c86c5195a124c93a8d23165e140c02684bd086614641fa886716d205e43c1404d89fa08dc420904712fa49d46918b2f0a06034c20284610a660f2426f863f009a419a26fc97d0a22137c3368afc880b11642024b019602344263ac513145d2eae0278575078d2c0e2868a3a880b143c28983bf077a1dbc3e08081080a168420b8d1095ef25f493a8d2309fa14342888d3316062bdc2398cf317562fa40bf83e116d12eae39e872f1606143428884fd1a66487c58386d5061225f2581cd3309fa1434288850f092e2bd45818afd09be13e46a04b0389fa125c288849b15f619b44bec50d0a22143c6aa897d199e49fc2ab928b1a22353c20c841d1a822eac27d84f903a207e43788be9005a2c0c69190b92202323c3189144960718dc942907492fb143c2898b03175642c46888c751a9e107c4be8d4098eb2c0c8a08baa960713f49478d110846353c94f8be915bf0fac5b4817f25252b6656f849915b12c0694b8c748d5744a43554ae78936487a27ed2811a222c0427e841b199d13f69408d11160213f44be8423175525f6286850f03fa13ea27ec97d1a4613f46aa8b010b864a0468887370e5e143c6a08717097a1bdc581497da4e625f41118215253913f657384fd25270f9c69944fd89fa11cc1ea8cf2960314442878b011a4649cc234910124ea2fa4008810f0a7a35541dc8ccf0aae446a8a2c50d0a1e450427c84fb199e1bc40e885570cc245144094b019a9e4a8494992811a2213f425e92a516014a4e6a792811a2213f49498d41254a34cc2398cf307aa4a8a952d2811a220f9c951c419199d4a4e3879292a54349b46a0529f8aca4562580c50d0a1e2bfc397873d1a661b3424a8b00a53b0fac1f381b0a537144428785130822103c00b92998a8611ba940c5110a1e4a0469185132532105c00b8468a5334a04691854322014a062878513250242c45d552978a1e144c05085bf082d4a069388d4f09fa10a466783e707aa4a046995295802602f2949c50d0a1e13e24bec97d2523143428784fb071613e2947c50f0a261044207928d801e14ec1dc528ba4fe106c68840d78e361472069c0d301ae1dba944c5110a1e42e2943c143250b45143305283860e1c5a4becd4125061434287897d12fe)) (q (ReplayFast.packedGroup 6 0x76a965c74715a1433e27590cea4db1d0c3a0812b24d94b267e48e3508523e9a753c75707512c66094815293172c64753898b131d3a9e24d84991629262e24a898a956315f41e94971883a3a9a06ec0dd00c925964b2833512e12aa65588aa8a58f08f4118823712490936126852aa58714e496152c592de08ac4dd4e4f9c9e15f41fd52c38a761822960c0930122089a95fc5b9051d4af604e8226a57712b443c52ada0524ab400c514989b221ac22b914892f712544bd52b9802e054a95bc49b15894ad619c849b09d23172959c5b905194ac602a8174a55f20f440752ad829606ba0b8c32b065205c413a449187ba124238cc71914e944a62d785dc8d5344a435452ab8aee167a954c5af0bbd4a9e0108787195d49de7e08fa3085238c261cc03702a5297661c8a5c8e3349dc4a746ad82d20d3487a46a98d5a1c6435452a586da2792951c74b09ce145a0edc1db0a314a862158e3c82df123c0b78488a36b05748da50cfa19e1bfa8c3c4f5230d4a763a8851ea26305cc197497da26214721a5c34b0d9d1fe611b823311d1076e85681da872f011c92b897d00d90c661cb867d0ff20c62558c33906662ac294dc4eb18b905be0b7846c862f056c18b5295846245d20e4c4d709a2072423552938eaa147a945c7550a2d4a162b68c4aa503125c57c5087808e421c661527f89ce29ea93bc49b14f149d60109276a4db04bc113526ba04238dc716841b1c5d499e6ee8dd1084635aa91ec6350f8148c62ba83caa457008465780470f0d1eb63d6818ca44705cc19640f981f21f1290fc021004e35b2902d2670f9103562ba80d494fb29f453f51ffa002399420e8fe4a3f7403472d84291fb51ede0de87b724092c6658f8995092e2c62507ca29066a283a8f0c94314520ccc50751b5846a46d2885c09322153c3e7808e07083a3c3a521c943149a12645215145a28a2c2a1b5c1cd06d5475e0318274a34b42fc91880c2a31715bc13490430b2145164c0849b160944de02b8055065d449e3a882370936147a886c00d252925464a9849512a129f624d849914f929fe4aa8a85092e29fa885c1e5017944163eb88271f61432e2118434a17b08f485e4949866a2522864c01f1b0543061b38290a17f07f406150bd8eb2426e8eb9016a10f43dc03650838d3a403a355c6ab0a3d41ee4f88933092e27b283ad1290a3d0b261648608a0d741ac77c84231bf141ae214841b1bf9419e04a80c0a00b3fa4802841d1cd1414e011804504d23ffe59c806c9ab327cc6aac5d3149d353e21d90a69a83044c5ed4d3380260a3a691c02720d534660138ffe9a2349d436f418b8932062a67ec29b221933ce2a5912699d708c49154ce5868a469266dc3a1217931262bb8c48988308ec6204ccf80560962660c54d22991b5e1ce86d6996b08ec8654c9b8536326a657c02118b1310e0178c42995b08bc8c544a9849612a2654c2a320a5326e0428c938b4e09fa648c557076d323e2618414981b15346064c7b8d1e47fa63bc5770af21d1263ac57b20f50c5e33b8316886f14749008436820f005c008810703e602fa634c217041e07fa624c5af0aba1512622c05d044d230e1178239046a230a5f4c49517d13106067921122ad229e3ac88a6986f03442f68436849f093c3b5852a9867027c2648414980b02541484bf78eb61b325f8c5ed1311076e11881da97db0cd419989908f6708bc05580d10f6645d25f4c7510d4d2f8682387c10802422a5edc63905e12f5e1838ca897a70aac9074bcf869206ca5e3ca37092a28ea5e0c17700fd2c9e0158b268d8f07dc3634bbf8ac62c0e2da8b02977700c402b8a6a96fb0af41454b758d3a28fa5b4c001076d24ae49584dd12592d4642f90c910c92d268458b45904e1f325a1c01f16892d063e086e6964b0424363448d8a9e1234003829296071c4415685dc95bf07dc8fc44bf8a1a144c0818b4308a905863f687c105e616840b043d78ada12fc5f4856f07ae0f9c5b444bf8a5a324459243d78ada15bc1eb8b030d36124c39e85890e5e1b3451f43ef8056050a1ebc3070ade15b45be858907ae2da4351873d0e5e1b5451f43e3a4e610121ebc56f0ada2df429683d725120f8c5a883ef097e2f0408a8b48897f14442898c49227a33921f7c3ef07ae1624181840487df15bc2b68b7d07c62d442968b03164a008412c87cb10f62d021f1c4bf15be0f8c29683ef17d2421c1f1852d04b22c925a0c52d0a66449a25fc1a3097d0f8e01683ef17d10f5e2b7856d16fa2dd456f83d71882088c39e832b0ad6440c2b7856d16fa2dd456f8b5102fa2eec49f43d78ade14b42888513227a0f8c6198b4107ae044c0be911b17d12eee111873d065615b42b7856b22160f8c8818c4096eb088c39e832b0ade15b4296856b164a12fc0bb81a316a2008412c87cd0f1a2dd4620806f007e09da5bad0c1007e01ba5a8c5110a262d4489e8b40897f15bc2b68589026e01245ba8bbb107612fc5df8bc187ce2fa25dfc50f0a26106c8588c4497771624397850d0a221cf436784b896fb14442898c9b227a30da5bac5110a262df259cd0310f092c96288851317ed1fa631d87e894d7040403f497d8f1e20a241dc405009220ec31d9153171920ee024863b24d5205e022923c8fd349ac5c6440580922dd42028bed0c77143428986270e4d10160248b75080a) (ReplayFast.packedGroup 6 0x45be2dd840e8fd716c42ee43a7907a1faa0a3c757233a0e9a0a0c147000605028b3c55d0a7e16c435b859e97e701145f98252a2c70aac4bb4f29854a49624c3c755130d0b262dc82c88c37186c794511b8ab64c4a876c1f9261541d62e192eaa0bf1d4496548d18466234218bc337062d3fd62fa91b09fb3008c6484f5f8dca461a765c68f2445353e2c291d6989b16dc6a74a7f8a16313253ec3a123b9055e0ad815692a329fc53e89509d930a747644b079fb2396420e8ff48907120c237497b92f64b745834e199c320a7414d8eca9c33386414c8df89eaf16dc2074e1d9e463d7c73246718ce22c120c6c18d22ce0e92707c4e309d22bfa06dc10b0c3e036a507ce1d1ead036e1c480da8f0f0cd450546c38e9e062a27ec75509fa4a2a338d281130118563aa91630c29182622486088aff24fc51f849b14750b262bf82c88cd3153c023878681b7383c361837f01b61cec2288fff26020b7c3348a0f0ce246542e8873593ce27d419a89e28ce3174476b46698e6a1cb488d84db0e2e19c433490ec9daf279c499833913e9383e1bf8ed71c1d3ffe96f83f325e13b5e16082de9c1f0dfc2f38e0f13ce27cc1c5919f1331383e361837f0212036c16f860505664c040758d971c1e381c763801d008a01b43c2903120be03541ef8f069c1f3b5c1f983e907be4bc470786710b3d3b5e76b83d520e93d2677a8e37052e3d22361c6c308a23ffa88dd11b22453ffe06d83312506136c7ff837f2237174451488a7148d3ffe1bf91228d871b0c16091708d87036c8b784512506136c198810901d64c047ff85770d860fa41ef837f060a448c80d8d971eae383c7808e771e4e155c88d4fff8212036c198928309b64c0497f845101d60acc16991231b2e3b5c1ea8f3920ea381c82f801d1ffd41d698692fd25f53b5e83a931125f20a5c76b516f88a245bc19880db2506136c24992ff05a645ac2e89306a2df0f9c1ee83f308a2036c941833122de4bfa8b8c377256545be16082d30566036c24984db021203ac980916b1b2e41d4988930ca0eb3c8c76390531e01357e83a8d5e9b2721c46c94e1d9c3a3b4414d8e00a247279c45389f0a0eb0a6c14e8d7c9eaf3d5c72e82971e35417e79182691d8d28e651c91829e9f28e41d24aaf944e283419a8a488dbf08f436f4a0f949a28a45078339232a250a36fc231133913464f390bd13e1036e22492a925864c04086856501b615741fd873b0ce22fdc16980df0a7a11442e183770e2a0e2c26886df25d243d40308e4e8dbf0e2c2f38aaf1e9d13461fd873b260a393c36f801300c213448b84aaf8bce451495b8aaf147345bc97240db8926112422880db096e4aa496182d30b864aea3a1d05f2495036e22492a925860b4c06f86710a7a0f7422884930b861d0c0869301224641d498d8193029e054406e92ad01b628e298dc4932577179c7a7c38b1e9d41d62f3873b061a0ddc1c59075065a05a47a7cf4f125a4aec98384e9148d4aee970919f144d45ae4f38c5d13e1448e954844908a20f7408692c301be14f4249873b22464aec0cc86df07164aa4961810d05a61c5451c84d18e861cd426880db24951b7e3a187410dbd448e95492c326020b4c39d835722460be4197512386ae05cc25c4f4f9246268c8b589a49c1f383c2ad85591e9e0a5c7224f298aca4aa2707c78725ee383c02382971e5128e68918a3909ba28ea98cd029225d4c5e2ab8f248fbf21ec3ef477d80421df403553158a9e4052982c30524824c12989c5530a9a3c8a988c54f0aaa156c7f2530f8ade312a8b8c7430e8200540309170a61b3ce43c351239342448c511511b876e20743c7817f00d6001c88d530b806e2c62507ca0f14994c264f8911513cd4c1e523911514514c161ab82f922614c0e3368bf6a6030b1497fc37f05bd357e6af82991ab94bf62a78f5f852e3d7a97dce070a9e39926cbcd6d1b2e362a76bced725ee3caa97cce071c2a4bde02287869c3b0a6470e52f58a92154c7ed52ef808a4bba979c5550a923c62978c72d0e7649b2977c5550f0d39ce739817d1ddd1e1e010878704b14b4e81481b69c1f011c0228e0e9e73011c0228f388cab19549694d77805635da976c55504b14bae2a981b8a58b3d0c14c8eec925b24b49624a5d94ba252a941c7350e5a4a0a0edc23103b545de3ab9177231148069009242a5d312b485452e783762fe24a4ca5d129225527e4cfc9053a3bca58fc755163d4b1e2e892e4a2d71d5411b916aa58b4b1c9624bed825a11a258fc5d122d52abe4968b1f0ea640924b1cbed155e0ce44b152e58eae1852971d28b22c3458430952e18eaa45aa95bcac9256e25aa8bdc23d0eb2147c848917aa5bf1cb439d866d0d9d4b7657d8497130549b633686d095cf45bc8c1497b95ce25ec4bf5171839e089a58fc92d22f6460c58f492da58e08d4117892ca0eb49b417b4803a40e200c1b04aaf97da2aba5f4c751092a41d45f44ffb842e087c05190289fab16dc21d840e9fa308ec8b84e3b9cbe108c7fd48a39c763f44451842b084e3f528b8c0ad09d245c296dc04f04d54b662e686fea5971d4c96548d1846a08ac46852d789720fea355c7510cea125435552d583e20942969c13308d94b462788716a59f053c87e5231809e48c2966c77d00dd2a6e24b8a9a9533126c24c8a98989f003462741db8376)))) (q (q (q (ReplayFast.packedGroup 6 0x33448aa87c50aaa0a8463085a7004e323414a8159073a0e7c63f8699129232f431b8bf300a1045e2d3835b06ba18e418882f1000e045c18a833d02f608bc115833a82f702cc11c89b08097294c1508c61055a33442d382ab1712323414a8c0122aa1f1482082810f9222243e587fb0fda056443882b5056e1554013838916560e441cf839b06020c2c1838c7f179632541ad835d02260c44178863d0ede012c19e81d502f641a219ec20b101e21dc19e8aab2306175219ec74d0e8e0cf2529ca5318022bdc5c4925b18c20a6485b4a53873e278c5808c7f14a630040ac82eb0622325418283071796046c66b802b191a217c3e2815907422afa580ccf5073e278c1cf839d0d3232f4600815900d2009c64681150742094c3e28abf8ede097c4f04a53980205641ce839f07422afc5808bcb023600ac6468af714a6097c12987c50ede044c08a8c7f0d3232f2580cabf073a27940ac8af700d231fc188830519292bde60080a5053a332c9308cd0957f0e7c1ce8a0492930e741cf869905fe32f408a8bca919b0e841cd914e8ee70e8c4a444bf846a08e446643d9812e42520b0c56f0622164c43f90310fda09ac00382f0824f307425f804d07b2058466481270a1a144c1f5845516ca03ac55f92a687b30f642aa854f1a8a188c02643d98c16058466483d902c2332409383d70b2221fc44390470f9e095c657800100562d945f283db24e633bc68f83c908e60f9c69644bf960205860b08773097e143c28990b11a1618849aa44bf8ee6182c25f8b650ab6049c02683d7244a32ba3b9c1610a1a144c39344bf8ab600bc0b0812707ee01341eb82570f8e1dd425f416182c22d943b983eb19911dce5d1841d1a1610a457b41619746009c09387731a92156494481611a16095c3e6881b164a0edc6644b25824e009c12b87c50a1e144c20785a10f820fa41eb804c96030fa46644af7a4e235120b0c7731a9215645d18087157e009c0938257083a1f14664876f22fa05823b9c773157f14442898045008e2afa3b9cba3004e2bdc6858087083a33248a98be507ce45f469683d50ee605fc67787710c812bde9388d4508524a3c66448b388e6495a0b0c3e90091049e0b08cc9024e342c459841d174522ce0938d0b02c2332431d9354824f049c94b8c7105320a5c9a88d4511662e8a373c10b05c1058609383e9009a0fac8a9854f07aa2f946778b65008e0a4c5eb4127824e31c414c829726a5049e6a48295252e342c592812717460a740438d4515ee16d4015917d251215640b086e687b30fa402641618fda1dbc0b0911d18a2013c0228b0082c30d641b182f31911049e6a48b2522fa4a242ac8295012a049c5a08c8926ae1fb40b082f307b20d645be8c50a6af00ac2ac86e69683025401592890ab20a541b182910516168415e8c5116820f661eb8575009a0f646774127812a4a5c68582951992049c644836318164d52093cb251a9245f494b8d0b25120a54093935588363512093c02b0ab2302c1ac812705e52c969aa804d164a15742da82950c46177a592cbe51a8a0a745d181f716494d565f282950b1201245d1809503ee04248fc5353974618ec6a2535185321c446a2517d822a044c8be52898c7218dc8becc892512347a0a3c74d0b9e45f40a3534f8a9e32bc8ec907e81f303e412b534da45a4244753534b8d0612229a4c30b060e06ca90dc3012101072e0e5921aa68f00c498d48b782d608fc0d846fb8df622dc4089024a68b157c33953358ac64cd28d5c353036907360e691aaa68743b467f46e98dd21bac2a252eb85624baa9a0cc530789456e2ab915aa573003c95c533f8b9a334a99ec50b0a0a2b7299dc2bd1a9d4ce659f8b4ea6174c2c98f53378f9e216a99ac5b30a8916b632f88551135023e2858507011e16b42034ae98a16141c284850516220f3457453338a7e177a998c7610d061b32997c01502a54cb669290ed17d54cae15580c2a65320ac203532790ca4c9615982e0a6470aac85f52eb806e4baa990c4c3002e11b28adc3b722b64c7e2838509263b18dc22e531b812e0062989c5090a0a05fc24f92ff26172104429530790ae2092982c17f093d2cfe2858509167d4c0642b849ea5ff141c284811508bd4bf60948018a5f7411c92b52f9808e0f12978c7cf195d4bae0fb9172811741040458281037e1dba974c64305e101d603a90f4a5cb007403652938f8a4a4a96fc829208e1f3c949c87f195e174466151f1895e01ca23dd29323e211ea887c763221d0aee06c82baa5bb0e7c3428744a28f02848a352cb8d061b3a5b0c01116c14b0e345848ea4130da490452bb8a7a1a42928c55924a120060dd880106c11946328864d0e894a2e15890be994b15ec13b46478c8e19143a24ca1994a3284113509b8eae08f484d52838d0219fc2a2517d8e3e1bea07ac23922fa03d2940c5992501031e37286e10e6612ac5fb866b02de0f3c063522d8eaa48b2940c59b018d1c5e3ad871690f31a0c1aa887907c212a2039c683091d01c6039800100e1488e2c08744a3bb43840ff41c5829a05241d0913b044e07148e151d7a1e20b2a8d8c23914710cbe8e7832e874f08e481242bb8bea490c1d382baa33b45f4079519582d206ba834c02b04b241a409e43ed8ac60fb42ee44678c92119a8c3c5ed028d45c629c853f0bb91ede11680ab0f6d) (ReplayFast.packedGroup 6 0xf541ed8f911f163ba40bf81151a310f6e01283db1dca3e1c2d58f7887b700940bf83db1dbe3b8c023847324ae045431fc8290b8f1ea43c7813f015a01aa1f8c5c707e2074c211846b20fa11c431f45c787e2074c21583e71f1e1e7c7c4846b08e2171a3cfc5c708e60f547bd45ab853a32bc08a804724561f14054876e8b53152423584710b5241f42d58ee68b5315242d48ee08c7f3b842aa83e907aa3e0c2d4c5a91eed171e773855507d20f547cb85ab9ef616a696f925687ff2ef43e643f183a6150c29e83b9001e0fc421183ff08c715241ea83e71ef23b947c0841325be10c484543ff87d20f9c7c843f18a7a0ee400785430c62074c211842b07e20fa41ea8f971f063df46478413082a011c7c5843109760454239934108c50fc60e9817f0a7a0ee400785430c62108c21583db1dce3b8420a83d509763b7c1f88c8f1dc50fc608a846318a622ca1edc549004a0a7465787cd24ea1e9c3c680ad00de001c09f41d3884610ac1f58d7f1b4e36841f483d507ce36a46cf8da50ada0f6c2b39033001e00441ce8da3022a11cc0e986310a8611842098843086220841e141d38856369c38986730d2645543e387750f9a21643e28841208e15b42aa84231b4210ac6d3858d0b8e183c3e0863120fa368c08a847321d618fc69183c308be127411581d307fd0f6e6bf85551b5a455434d87cb0f8e21ec3ba920d0cc50e76324907c84cb157c2b08f74844b056c3cf831680a301446438221044a1cc4109821b073e1cfc1cd826505fe0be42d5426580a2321c2d4804b073a0e7c32582f7002240ca028c15904420894109821b182a01441828ca106220f6c69a83f104ca0a7414c8b9b20c231b21f8cc1502b2084c10d8221044a01441828ca106220c2c69d85590b52012c01d8295070e09543e290310fda2f6c003811f04d6346c2b78b191a5e0fc40db43db982a0564109821b04420894028830519420c441858d3b0ab20f6c156826487b7497c6368159052e2e6c0fb90e901d6040497b8b5c84cb0e7c4f140518f5a2e6c60a82651a6a497c6368297010a16a4025805117ba044c015815917e62d7440983071a76217c3e2876f009e0f6c673426580a21eb45cd8c1517ba00ac0ac839d0742455414e85550f8a1efc636828d0516168404082648f7f30543d68b9b22aa1f142aa829d00a22f740158159010a169c132c813060e099469d4051855a0e1c1c48d35136231b460a87ad173645543e2903120820e1c1c482950b52012c5968159073e0e6c0428871218a0adc3df8d2f0ade014418892db07aa339a3dfc5a907d2012a3d6c2ab0b52012c5ee8c1500561efc40983071a76217c2ac87c50f9621ec3d6863920c231b42d4804b0072056445585a71a5207f4062808104c9204e0ac8221044a084c10d839f19420c444f147bfa0c231b460a85a900960a643d6d1411a6916ae65081b30da2224a2d4c3b50b5216ac34ac30b023516ae4ad8d350b52107438885631a0616cc92a45a9982a281c4ad8d350ab634ec3df8c87005e497c636829704b61f3440d84271a521c543e5887b0f4e1f14042863902b22cb41c89251083a198468187470b66294c6978b7b0ade33cc44e8695060a1f045ee85a90b56044c409814310ee07540ab87ac94a7157431085da940f256c69a83b51736046c52f92eb1a52106468147bf85fe1efc68d83011a7618dc1da8069005e256c69a8221044a084c10d839f07362f7492f82f918da328414b90dd224a49424d8c39d07360a841c742658fda18e408987c10ede09945ed495b92b610a420d84251736340c6948967806e025c0fc8d5092b710a41da811a917f150c236467b8ca60bda33cc0b117f10d863fe84eb0dba06ec1b092470dfe22fc67586790cf633f24a4c2c304e9121e24383d286cb0d9417b488995522652100c03325f903de15e91e5195103c6078820101ed217610982210361137606891de87ff13741ff84c18a3a2174260420786fe081c465837d124e25244bf88891302261416a895b019e484a4a4c889089e2602444c88906f6253a444c20711960df449380ab06fe26143a485cf235e25fc44490a1088a2254847897491230f7422147c9a2e2429216dc74925b1081e1bf898511120b4c4ad82d7129e0b6c4c087490bde173c10387c891130df427689268f930db44b347af84e609c429f8d328f2745848ab47738c4e178237ac28b01324af234cc66d0da518f634286d48bab1d54869922c8ae7195465b435d823e4ba21adc77314b90cf62ad854f1f4d0cee2a9854d0aae405218ac54d262d0bd62e88d5485d7486454485d316450a0629f853b0b3d098e838902684c31a14195425f85ea0c9a0bdce191e9a3c0414b8e42822f14844514051804e094c3e687c52082326c1ae8051022e0bac0bd41179336284c2158a07045e22443a6927880a3009c12987c52082326c2d385550f9a10ac31c87c104c609842b785730ef6044c4cd802704a61f2444480510dea491c3d79135140d01462aa8aab22ee1752025c39b073e0e440ac8b2b1802294c14a82a105560ab41c3838918c22e246688c8d004e455443887c50f9a1fb40258cd700a2045c64a83051796044c5ed817b84be1dea08bc5a722aa1f1482082810f9222243e587fb0f9a1e4c3f68871056a0adc2aa8027022d01460258cd71802294c1558b89055a)) (q (ReplayFast.packedGroup 6 0x169c042829b030a10a41ef8f6907ee3674023801d07e63dbc63e842b1ee2108c7b584630f0a1e24820904701161dbc3c88c9b218a043c05982b306b207440908f2d0f3e15ec879815f078a31ec0b884730d1210ec7b6412197563ec415a82b7248611d42398a7f10720754090415f801610a40c2804b190610ac7b884231ed615ec82e877f02be09d2231c429030a0f7c7b483f71b3a08a602392e482bf016c11384c9039d002e2148185001608a4796805700c636747b4815f1ede0fcc7b9840b91723b720afc40b0016061421482291e5a015c031849307f604342158f710a4a3da46ce815f08aa10c400a803f041e108c7b59041208e1eb41e282e521e611c423983b306563db4326843b898611ba205c7c508c509960258c831eea09948329120845310a40c2810d08563dc429284231ed608a47b483e107be30bc21c8d9d1ee63cfc22a85490536182c4d8422984ba002c0098429030a04342158f710a4a084410784231ed60eec2ba806507ea0fdc03c8f6f1ee61524114904710fe1ffc7b183b303ea094218bc4550822182c26183171ed908a67d88bab08e610c447d8f6c80170614214800b1b3a0f847b482291e5a013c1fb8f730ada15241fa8f6f021a102c2188447078e20a4823878110fe1ffc7b183b314ba0b92205c185085208a4796800b1b3a0fdc7b983e11ed20fd47b7810d08563dc4292804b1906108c7b584550c16187c31783171eda130c328932108210c5e2a484731f62411c43f8cc284530614214810d0096320c2158f7108463dac114831704ea111c317853f21fe131c2074229830a10a43d690410f8a1182005c429030a04342158f710a4a108c7b58a0708aa10c421c8f69008e002c007801104523cb418b87ad0fc2209c3dd83c51ee611c41f98f6f08e63db42619299191d0c5e21d82708453061421484231ed604342158f710a4a115421c8f6908622eac088c82901531f3c231400b830a10a42118f6b021a10ac7b88525140e115421c8f69008e10c400e8067045231f4640840b0aea2eac41490470f021e3c43f8a5d14be3dcc1fd85492146124c03792e50b26056c05480ed066e0c5c112800b0fee04445694a5f821a0fcc7b78c351ec60ecc1724a5d85660352205c1850852108c7b5810d08563dc42928a0708aa10e47b4804708623cb4205827104ee1eb42b587e1104e0f1a205c1850852108c7b5810d08563dc42928a0708aa10e47b48f2d008e083c52e840b0877083c13a82e50b060ecc195440b830a10a42118f6b08723da4023843b086200740258c83057a1eb479f87e1010a209c3bd908b078a043c7b9801907e6102c7b784731eda11bc29e86510c9a4484364832a94bb061421484231ed604342158f710a4a115421c8f69086211c484083c5076620a417287e30f59281e0338429030a012c641842b1ee2108c7b5860b0c5a187c223862f1ee6415c2a48f3f0536057c7b483dd13623cb489e91510d1e41c43a284c322dd26c62b78591110e1f3c4adccaf1db9057e0c2842908463dac22390571e7e169c042829b0c5a3dcc2a4860b003a08a463e856d008e256c8c58591056a0adc43f90470ede022c92b908b02be29fa4adc429030a18b47b985490ada182c4ad887f0b21256e82090470f3e422a45cc54925be4a4c84590410f3d22ae238846e9027422c82782688f7f30cc11347bb904e15b42a4842b085206147b884231ed60074023908b24ae10c415d905708223cfc261808519fa3db422d877a8f3f108c21481851ed610c415d90570f3d1eb60c2842905660af43cfcc9b1e7d1dfe2118429030a3dac00980a104ea3cfc1598c9a8b8f16ec26384148b5702842df90928b5319442364561a602209221ec09b087a1042231c185085211868aa8edc83a7131c8b741858f3e074c21183e907d60f9c0c28e871f0636847c091531f0a3b8434d829d269d06161f383eb07d21e7c0e981851d1e35cc745854908c23a2445992df1cd911863cf8047003a15240e9842b1d1a2f145e184570986451c7368e7d053a02142d3922b25264b7c3b780ef01da022c92b815f0efe1eea0c2c3e707d60fa43cf83bb084610ac8a9803b030a3e646d38f971f1e15442818f8902520ee429e85a8830b454c1f383e90f3e45642a3853b0a7a306423185611dd2322c2d58f911f3618dc2398047004e108c8aa87c50f9a411c42080830f1a0f241e284610c8201b42b88119030a03b453f446387ce0fac1f4879f084615b43d685c71f2a3b946d284630c6e028494984591e81171e2818eeb1b5a4b7c459450388e615b434d86370b8e001c1e48825208e208443d887f0f86140c32c47ad9dc6368c14e934f1f1a1a6c7c3479f83a61e7c2a483eb07aa0f9c6cf8e851ef2454c7bf8edf0d360a7465787cb0f8e21ec3ba85970b9a22e23cfc3e907aa3df231fc63724a1171e31b856d0aa211cc34d8461108621043ba8899245116ae1f58da88ac30fa47c543f182fe0454012804708e60fc4299863f07910fc60bf8115004a011c23984610b8e212a1edc77d0f9a02b43d3814083a7108c21581d307e200440878017077214ec2b083db08c605fc68c8ee7191e3b82231c3e708c50f6e1f880110772158429d801703a6108c1f383db08c7118c7c843db87e200440e983b90ac20f9c1ea810f02fe0f6c68c8ee887e30f9c1f881d307d2) (ReplayFast.packedGroup 6 0x134c3728500964b28ec4d08a2325362902583c8c307492c063ab927a95ef3bbc7e082991e890c4e3b0831295a70c043674171860205c255fcd5f1b2d19e6342832c8a371d2c28d45178ea2145a271d0231c6506f60de84e30cf12a261be850094bf401472a8fd70846391252ec5ef2099281e11a8ea6936308ec0ea80af23a125ae822907e8bab08ec2ea495b852e38c2326c74b0c9923ee3ab861688df06f4237463f804e18fa0ecc1d9074d22fe0568c409173485491a48ab843a1d12447c29d1c61213e31382e690931a1419448398d9248b241bc5090a0e1192418cff910623f3c2118e3c90672c1c4198fcf084238f2418c41b106120ce20c84271c9920c62148e4c90270a8406247ff8ab6095a3fbc779076d1f8e39987290da11efe3ad926c8f7b05a41a6913e8f7715d496d47ad815e03c23cfc5ef163d1e4611d80f28a3b08ec908851c8f130c7413b47818962093a3bfc5ed25c110d6056917481af20c4419883710da035c21a46f984761464364c86d0bca1dda32ac8950f3603c2308c27d0c2119369179091074d18463bb91bb057116c6074901e8b57167425593308b27173430a44c1a0d63c3a0e0c1c10981140e8d3899c89c3158c2ef44838cde1b4a23ec439249511be11884e112f911a62758231231d118e2738a40886f16bc2d8874481b303642fa843688c319bc2b44133826641c222dc73b0e5a1b5221dd31122363c042a48efe881b3c6434e8f1c8817420c80643178742038404f8226856f160434183d2856b3bcc34d8ef684cb238419a88de84c7081c4b542618af6057a112c5d109d218520eac23b2539061633a849902ba17b40688435109e11e20b0c6f9111e18420afc16920b1048631c8160823b43640a041198d1e44c2088c4c30ca9043e1249194815315bc3ff407383121902005c429030a108c7b580731ee604646ce83f507c23dbc7b4856d023a3db4239800b02220f241e180070862103c25d80a91096117a005c185085204646ce83f51ede01cc7b983e11ed204747b684730ada108c7b5853f0b7e3cfc00584bb021e3cb48c982b319361f8441388490792001c22f410f884610a40c28f6b0016103420485bb0b6e150c29d81191b3a0fd47b780731ee615241f08f69023a3db42818f7508e615b40258c8308563dc47d89047021621fc18b87ff0a4613c47b187450d6619ca005c423085206147b5853f0096002c08c8d9d1906048485d83e11ed20fd47b7811d1eda11cc21e8227021e104400781d51e5a3ec4822815e83ab440c0b48b9882bf10a40c2804b001604646ce8c83024242ec0398f7307c23da42b683f51ede15243ff8f630216065403f410f830a10a42118f6b0b7e3cfc08c8d9d07c23da41fa8f6f023a3db423980731ee615b42a4810e8243061421481191b3a0fd47b780731ee615241f08f69023a3db4239856d08563dc42118f6b0992027c8a384111e7e043e218844708920f0c41490470fc621fc64d82b30ffe043a08ec429030a002c0258c8308563dc42118f6b098610f4096811d117e30ca08ec1850852108c7b5842b1ee2320c025800b098610f409681191b3a089c85d811d082a103c007844900fe05ac234411d88520614025800b0232367464184231ed610ac7b884c3087a089c0968fd5228e0f841fa853f0a8616ec2378c7b090a440c3a282cb021618bc1d882e4823301cc0058429030a012c641842b1ee2108c7b5806702323db4261843d025a04741fd84390822103c04f85430906089a08ec12d09862fb483e847d0a861efa08cc429030a01cc7b981191ed2102c0c2842900e63dcc08c8f6908463dac08e8f3f20ae10c42d582b310250476214818500e63dcc08c8f69003a152463e8c81010a047409092931db9048602390470ede116c92b4119830a10a422b801d00e63dcc63e84231ed60f7461784391e7e048414d80850b4e3cb4022815f2082022c3b78c9b02320adc15a8edd145e4a9c0778a7e82bf1f144ad411d808a15bc2d38085003a152422c8cfd0f861ef43c2887f056a1f4c3bd806d00de164c851811d01de0892090c263227902ce932925680e7061421483f71b3a0fcc7b783df1ed2108c7b5842b1ee201cc2df80a1191e3db482b8431008e11cc1e288290f9e1182039c18508520f7c7b483f71b3a011c00e83f31ede002c0258c8308563dc42118f6b1e7e169c31680b301d601cc79685750242130c7ea843d059604b4172839d1eea15441d68f63186a1e1482387c11f6218c44554121830a10a41ef8f691e7e01cc7968575016603ac31683f71b3a011c00e83f31ede3db423983c910521f8c3c78c9b186a0acc087cc6b1ec501ce21481850c5a02141ef8f6907ee3674023801d07e63dbc005804b190610ac7b884231ed604843f0882710921e343bd810f02be0b1403984bb0986131c7b6826508e64c72039c57b0c5a0f7c7b483f71b3a011c1f98f6f03aa454482c801308221054218854305020f14039847308de3db20eacc83009618b40af82c505860f7c7b483f71b3a011c1f98f6f03aa417461a8f6283ab089c04f8c330b8e0a0435b826082bf15ec87982750026017c02d85c7044e13246198fd505024b743648260824315ec05980eb08520614316800b0096320c2158f7108463dac86287ad0efe0d6417282e104ea005402f805b044e13241c081ce8167))) (q (q (ReplayFast.packedGroup 6 0xe848148c32866f0cdc4b74cc98422087c61a81ae95232a441998960997b064c0cf822682431a742a581209557415c418497395560cdc4b947898b061e2265dcc8d0bb929960c4817d1d69134e26984fa889b11345324ca98d3a3d620f9c7330e521b3a0f3c1f303ce089a23fc47f0b060c940ba84b70d211b5e36b908509f1328601c9066992b08fc81f4c8da5061fa2645c5650bbd32260d3819516ad321e0d38195044d06a6022856f19b9065e0cb81a9044d32165ab80c08387070c1134c83820a03ec1134c7f98fe381c2a48e0498ff153c2aa8e6498fb086410f8134955340a483745f58bea480a4b2c70514d522265548965111131de2ac8cce98e34c1c24e4c6d90ae1272635c09f013629f262bcc5718d6392c14b8f5098d70a6414e8e1a98c31d943684c579bf63c1c14d8ecc98a73b4c701829b1e4130a601b818f03362d5c61480bf03be22ca628c09f082931169009206988308448dc4c37873e05a41134c358296054489d4c33848e037c1134c2996ae00dc8e180be983b44ec1654bed857a0a3a5f0c05f00b6089a5ebc54b205d01de02a807700a620ea5e3d12b1d96445a5d8c55722992e7e0ef8226972b0274113434b8d0a0d2a5c8c2490d0a12dc6724b8d882610442dd84d48fd7157486a87ea94a7158c38882ad0c46294c3f591290f0a0a02255c68309561b525b7cb6f17072e0c0c4817f1cdd2e0e6c081811add2dbe7398d86809301245eb457d809215f25b2c04916c90c5e0248316886f012421b45a9809216a235ac0490d6906ae02481aa8deb012437a467b809219ea0e2c04903892d5e02492c08ca3012432846478092191a59ac04922cd2c8602492dc94fb012483c4a6b809231da36bc0490dad194e024865292570124590412d809204b245dc04914f922ce02490ba9077012445d4817809243fa3ecc0490fb11ade02486b68fd301248614785809241923a2c04920a91cf602490508e6f01243a242278092089a397c93f1476125c51b4727a5061b4231dc03114d5049e01490728093012494881268c631f1c3ba8cc285e7190c17946038a7a167a289c0211895144601088168a1f463416891208a1b0cdc320441788e60f8c6299252880b4a6420b411d805a04721f1c4731f610f5e5e38a3e8447383c4d0421d81a217b42e7879c842b01e400c404d8a8614f42ef4049809a143c024821c809b106420f84210092335431d8b8c80930fa4287804908420f8c3f483e30a1e0124210804d07aa18ec5c8404d87c6143c0248421009a0fac31d8b34809b0f8c2878049084201341eb82151076007c023850d0a261154075806d0f0a411c84584030ede18ec5c1421587c6085494f8404842b0f8c2878049084208541f3863b173d085609b806704461cbc2868511042a1cf424986cd036225ea1f1c3e30a1f49c43014049809208766198cbb1a2a109c31d8b9480930f8c26d82230a1a085410e850f07d60f9c5ab8d070c762e5402481d7026e05fc0d881ff12550f8e1eb850d0a261c9c5d843d78a1e144c3058737081e18c4316804d0c4e3454619854907ce0f541f58d0719c22d5c023804d07ae164443f8885208e1e344598aa507c63402318c627083e106466a83d519f20fac5b783e71a7218b4305804d18520f5c2a78be10b2218c443f9047116644046934be18a9e16445f0887e8e6f189c39b458f801a163a3a0c04717d91cde3a087370c0617045d88c1d1866345420c8cd49867109420f8cba983b00e42298c198546419a5d8cc191762108468a4c198856107c5ca46038a1e144c858928f0c0633542158b8c8c0710942138bb08bff1cec39686030bfe19bc3684c15860e486a600cf2717f339a414b8f6085bf0df416f4bf389ce229a337c66f0cce15125f6c47302fe045424f8853208e210462b496b92d6495a5f2c4e723812f7614d8f2697b712648da4435845a13b421a48bf89d222fa5ebc06118891ede2cd85990a89139627287b6979702b4850479589ce43322dfc0ab23410a3e05085bf051d1c6e079871b23c61e525e1c5ed0ba228e2073c0e700312ef61a291f2975702d405c90289747429c29d901c889b025c01c80c10aca16cc22685de878f32141e34225846208923ddc73b0e5a1b3a2c9c4e70b25165e88287ba8b2b165c2968594954b007c552457d8afa488a5cdc4f3049d2a3e089885f0c722a3a5c4c299053a382a5becdf305363b0a53fcf2b052e38520c6c235031923ee08c83569157167434184ab0eb9086e10d88aa915f08c445743a984720ea23ffc5ef11f5160611e934c890f00bc3ff43658b02121a1a4c12f06c90c562ad8314821f0d2408744bf8a9e333a03ac16700e9097e11e84be82db05b412f497d854a473245ec23112f922be3a590ce90eb00bc45e43198a120c62413c6491a211fbe05785d10f391f5e0b591f08fab034407a47d3847a18523e1ce21053238122f8c2391d4d11de25892368803087c16542ef83760e54116850b0dba1d2437f88b5115e20f4105887508ee30da0dfc4e92381060e30082ca82f318e42ba85570046011418887bb0fae1f543e988270f1a1fbc3e18bab0c8201b45ed82ef0be21004068818302f206fc53f4b01847a17b45804b7b857a0b7a5b2c6b10d7a1d125aec1f91683025c8d14b2d8e761cb436645878d02161a595c231045e08b448144d389b2) (ReplayFast.packedGroup 6 0x2b2c70b8afc9d0f019c280873119964062521c5431dc5243e48788cb09322452197c067148628bc79f88e485070b941738357223e3a1c17d82830d110bee770842d0066447c17d902b22760cba547d00f1d6a3c6c5478f928c7f403c78d8e5d0c7e401a57dcafb1306385c56440c78d06036c3ad80c70e6d3b9e0e58e7c95872b0c564849904c532ee29f910303052ac62ae859919751f7e62387df193526ce48789111196125c77347c99482288c5f28a3a8e6326cc77589b902b6249a0fac607156107a60fa81e9044d19e6198867901191776140855d0f921c2c2ee46cd8e7e1cc43664f5983e207941134f09805a452a097c12b025d3a862d486e90e6d38be39f87310da918f63b1863c99cb408c2718f09083238ba4b8cce512e2108c2148ea09ea3153c8ed82569e9b33742074f498b9a2c22647cc8f0a8641f27a0c4ab0e5d3cfe3ab87d48b6f16dc2dd86b705013cb63ad86ce99bb16dc66e4f2b8e061ca2787cb2112093c268118e2c9e0f3b5480c4a09805e282269ac4611a693c0638f91c89dfb1d8c22a4ef98b5e352259ccb39145904468408111196d2c2e4a18b0b1451386e3378cd09bcf00a470d4a09804e00ac6f347298e661ca436646038a82180a199c93d14120ccc5104ef7944642f451d4ef38b621152775c9d1139e125c4934ee791fe31744884ee38a7a1772527c99913e227dc45789e4934b26945278a47115e286a50ec9a7149229444018a1c8d0f19cc360868696170ce45264af993022c2c57c8ac697b714e49994af997b62be2770c011220d3b7e06d86ca877f0efc3d144338a9a10cc1db4dfd9bfa3b7c77e84211bf13b7e20c841d1c0537f66fe8ef9084e3c2a743c42d006601fc8d982fb226d11fe02f847e80ef004c03b4bdb86722f6a0e2c23f0389332e2748e86816b02d46654cd588a64aa2063d281018d28461188a1098670e8461942a9855233521b2c06106c92cd6261853b082a005c29e846c902f097440b42ef81a20bba0ecc22d03b11f4e2f687d2930f13a44c34879847e4772257c4af10f116be2d78b349dab485c74389d0885b003c84b434986920c3206bc0d708592b5e82f874b15ad076e5678c511daa317450a81db13393b566288e4484eb14fc00982749da728fc5118339127d3b365138a4906722502764c75115ad38ee71d900e9d8f43ec26c46878d0e12224b1ceef151a3e8a19bc963066d1e1e51f878714453b0e20d8fb2825f04bc113408d811a24fa758c46316113a3e3b086ce9d1b36bc2148dbc9d17108c7d94e89942a281419a8a1c96732ce44a34e8789da2c226e9ce0108463c224b2d12d12c91f5e27387d69acb374c6b2841b1ad9374e214841d1ba51f5e3a590d125450f963eb816b095e0f940db495392a62a1419c8a669d0b0c341bb82f69cfb027c2084e73a4fe29d2539ca7914e629d20a5c151029600623ddc9f12612139c27489f7071626622fcc9e712660ccc4f145f78bee17e433787ba9c7b0974139881782b2205a539c49514e534568578d14898f131c27c4217842e028c8154c5189ce38f20c6c1cb18a1056e0ad818c941b25045138333141929165228947092e292a736c73d02a5395627489a09c8b289c5248a1913461d4c9734e3f8c8e19ca71ec4ed1345386e0168de092b73d144ad8eee9c333d0c71682971dd9385e0ae818c9c1f269c4cd83351339382e030816b07a529fe53f8ec69bf70f5c5074df385320a747104de98a7215043394d459a8a4b4a6d6c38f05f20daa6d4d02900321cf40d94b6f99d62dbc6814da79ac2360414e8dbc9b4b0a747d44da39c0a0a6c76a4da1860e1b326cfca4b22f628b25b7c29d16dd36766ea900d1e3619a47f64d97942628b419a8a509af33d246bc829b1d9135e66fb82991c2d223e7e0888f1ddd031696780c49ae715e43484d5f848e2c0c8974d01a5722b7a675cd0119d5356e82e81b09aab02748604d51a1e213624b2c5c10a891f264b287c89a9315742ef496592ca429254ec95f15322a726a2c037036934ee2ab855b20ea3c9a69cc09708852c0e0a892ac907f16d441f8b0325061c2c368413585f20c1409a4cd18e761cb43684133826642023f8c7f124a51bd666886f49a6b4a0c3664d338e22158c694c4370bb91bb62de8d2886d71bb41b5436f812a0dbc1454d2f8eca12aa062cb57018905d600981749a5b01241e94d2986d20a32693c65108d5348e72d869d1cbd0d2e3b2834a9a3f2f841384241848207fa68dcb8d114533be3838cee916f12b445b4d19807a0062665c1e50172332a68ac1e91145341e3ad8b2091bf231419988de96730ccc5094acf935228b44a38a51256a292a482c81704ed240618e87368db7241448089030db6341a553c2631586125c562497392e62b5a037cb3900dd0cde5538337159d3446223913c9a0f341c685c2371191341e4819191120925ae34e896a8d7f14fc35f4d0394ca35e40c08dd488173f2c2054d019c7e356c0c08d6699f338dc717841f1c6533d63288cf3825a11aa677c70d0e6d33ae71f8d6099cf38c434d8e3492e325c47584ce59bce37bc20d8de8932f174c4cb46898d1a1a242a24ce187420a141b39029044d33762dd873699af40cc36946bf8a861a42359c6b30d7e1cda0bac01702e933561b3809d181533461b382268d971c1438587368d731ae436587369997)) (q (ReplayFast.packedGroup 6 0x348a44bd00d1baa3cf478d9245183e09a23d7c3e90516051c02885dd0516051c36d8a0f0f5e1e5e3c980eb0f2e225c6ea8f3d1fba156c97b4897853a15546b392f71c211e5e77d8f1b085238023c9ca0f05ce0db487888308db7042414588968d93181c364428b8c5a051c3cb828b0eba120c369866d0d0a1e4c349860b151e0ee48a9800f0c4e283c36d8a0d167245ec2e98d0312751e5e145862d0f26051c3ae86810cfe120c3138a0f222620c23c9c62d0516120c80e828b0eba1a0c34084530b1e1ce236dc2d50f2d1b663c98a868517051c14582750db2189c50746d98c4e18b4145868d229e0b0c2fe827508a6051c0288af711263b3496a826f15f200e488588bb044e0c94317917b0e6e030c36c838b03ee0c342b386e90db608ec8c88a2c95f3114c54381731eb2030a364c0e905950cb646288ed06722382145c453028e2be41458ecd088e45ec515893b11c21b24510428b95f60cb40a382d50c4e283c1b6828d251a0a2a57dc32d028e2be422980390d1a453c44985fd02da44ec65082ca8d1b114c1be80c2865b18b40a38af907f6189c1968a0f185e20c2196c61f07f6114c061837d229e224c765832d05960dd457d432d9d96087c85a868d06592bee2298c0520ce14fc006873895f3182c6db8eef1e6218b47df854f248a15bc9124275857a453c1b6828d04ea0a2a543cd1107f5139e67584e7053a2e0a0a3c1470afd1ebe15e8c75229e004c3cb473987f6111c1e94147828e1ebc39c875c8f5f18b40a3457d857a1eba1a4c7370afa1a42095c00d265d02f6186834905ee004400b812b190602f2344c6890651194e3b2837d1642329487982d3221904be09787650ca5281e7048bdd1db12616011806a9247157c35786bb0cda34a2473d14f130a0b9a44bcc23018521be2af859e81f7453c17380fb059516e62dc85bd0f091fe65db87bf87161782097c765075e2c8409782f6820b00dc680815301f6041439e479585ce1e548a7479786da0a2a1f6c71107d91e5607e82ca8f270fec84090268cc7206434d8c6c8cbb42cc81386cb06fe1a3c17384492279195608482e689cf340c54344e586161b4a1d5c6d30cda17820c3c6630a5e19720a3c57f028e061c369872f0d061b543b28c150119061e51e81870e721efa0c3c589030e051c2e885e107d2184c44a889710de20442728947240e0eac49144e58312372c5a98d8a830f051c0c386d30e5e1a0c36a8765182a28320c3c589028e25040c48187148e17442738613112e204432a8fff06fe4a042724655948e174452585e10e9240940848a271ada0df42ffc0b11345139e52385d111d202bc32a861289cb341c50644978b9e1d242724147892e1b4c32b866d0e5e28f434186d50eca051c52087971445051e51e89411496289c11a81471d4d125e2c483df092e03ac22a85ff0f2a28f42e8879309ce239a3cac0eb0b12250452387f9015e17443098895112e1e6c40880f30be20324513844306fa427c0618e36892f281c24b84490f2a250c49e85ed160208944914795947a08dc2e88613112a21bc866879511cf1cbc34187bf1d61125e47588c50ba208dc24b861311ce2254341886f0f7e1e544774a079282291c47485d10c26225c4088a07144e0df41bf89a30bc204240588e36924724ec1be8922958f0dfc5254ab399ce38e2364d127015e1b22556c2811a912a3e7df8db71dde16548ec924493a71d6c7a049b985824afa4d9c5ef130d261606f8182922741c481384890916160c82c4797a02e051e8e381468e8f1a0c3ae47398d061cba398c811075519462f792e089ab1d943b082e685bb17446ac421988a2113c173415b860e056c1cf835702161cfc1d082e507ea0c4a0adc10b07ea0f8410c835718f6056c21682e7212a189c227844707d60cc44bd883120ae283c2684219860e042c0ad82e70c5e189c30f83f507d60fdc198872926620c4c5908d350cfe042c1738627089e3b84033846b04323d941c5837709b61cc489189b301622f2c078880f0f2e2c1c3d88ac5252a2aca10cc10b05ce3b84958842d212a189c22382dd07d6086415f828720ae0e3c0f488a28433042c173844f085a4254313861f05ba0fd465d85c10192086421e84d509b6448c4d98a0f154e479c522432f9e36109478b4283a28e32ea0adc15b0ca21114227830702160fd41f0835718f60c3c14a833100ce0a0c156838905f21ce41978ac28e732a3c57d89850e8e173457c465182b60fd41f0835718f625ec1f582ab05f70ab41c383890a023c1a141c35702160fac1fb82e505060bec152856882b70fd41fb815b0d0619443b18da08ca3042c1fa815b0d060fdc9818331060e16ac1c38651242e229c5658ac70ce323044dc4651961218fe4888ac5160a46fc4e8415b87120d1c156829507ea0fac198830705560e1c150837302b6113c2808a3b1daa229c553901882b70fdc08583f50e522cb41f083eb1dc210b403382e502b618fc32884450ec634d465d85c1019208645c684db0ce2244c5868ac713a602b439c46718ce223fc5658263156626e405685cd0e9223448cd467191861d5c75380f51012245c47e887d25b119463388aa70e6246240df8ccb101e2f2c488463f88d615042a186512206336c3b18ef282b71a4c0338e870ec634d42a1846b0c7e26142e68aad158e056c4c04985930a) (ReplayFast.packedGroup 6 0x2bf20eac0bd049206dc0aa90ab211a06d409b90df051a27c44fa899913c627b43a882310cee12540ea82d3051e1bb4237851f229227ba0eac4950cee1d444cc813711ba0754237886b13de213423c845704f60dc43728d5084f72664118827b026e27dc275880125490a3605e826f2156423406b81510c1206d426982d309020dc4959828d0d7e1e4a240c0bd036a054406b90ab04de134c22480bd036a035c855830b090229244d38a4d1466294411885ed0b9e13ac30a4481817a09bc0a883d709010d261a483fa89a70dfc18583d7090229244d38a4d11da46bc5284481911e2a3c205426f8ad206d42ee8095048e351206bc44701ae054432e86d28267195436940d7817a06d40a780d7229e120431784d70bfa02f42b482cb0aee05443048a0f1af2134c137813307aa31ec1eb45a9911e2abc44b830b22f62a3c51544818c5e035c8a782bd017a06d417f912b0902135e4f889e7037e2662240c5fd0aee02f430481b509021cdc1b4838f19de1b943709109044643941eb86aa8903415c2bb80bd036a120426b803b077214e495d44d7a4d6134e7078aaf09d2134a240c73320ae17f42bb845302a202f43048569036a437c0b5848100ca0fec245803b025200642d4828509ae136c26989a3144e23a451887b31431134e8e08a2289030f5424080d989a6228a06bc2d50cfe05442bb80bd215609240db81b508a603641fd83b500763fec1fe8dfb13e223744f489990476034405684e901ad03661dd83d7141e27c44fa88dd13d2278411d8e550ea2036233fc2d50c3e02f412481b70ed21824376873706ca06d40a8867f07f51aae8058f17053a396233fc03b06da0ee429d828c8aef02f40da81f70757114c061423d82d631ec961827682a305442ae862d047a02f430483ab0d5a01d4652883f14a633445c143ab8aba18242b482e705c2092484681b714a620fc0b38cd1194a0b2a0a8c3ab017a15dc11e86ad00ea32940a8862d0b3219fc3ca88e71c3519fe05e823d01d605443498177074627ac6bc8abf00e20d063c587fb0681194e38985008aef04241d5c1510c5a08f405e856905ce0b84124908d036e059c65282cb0e7615dc07d4151817a06d40a7823d017a18242cc859b21be06d42b4862d0d56194c123807508920fa41d5914f05821ab42be86090ad206d40a88b0319c20cbc646838e8b7316e433743aba0ae01d4123892b0eca0b4c37683ab0da219fc763879703f6228a3cbd05709f6228a329c0bd0c5a0b9c12481b702ce08f417082c1057a1d942b481b50b360c2c32946ab8c5a02f40b590ab21ea0b9a304c213044206da2eec037012a496c814883a847b02f42c485690c5a180c2ee914f05ce01d487a816902d6329430482cb189204246fd89f113ea279c4f189ed047a0cd43554609817a18b42ee82e721ea05ac1238075119a06d42b4892b08920fa4556905707ae20c22eec62d050217742bb879705a618223cbc62d0bba0b8436cc60708a9177636c80bd211a09240db8167194a233431685dd036a15a4855858905960b8408483d7141e27c44f089f30bde261c0a789988db318b414086d90aee0b0430482e08db302f4466862d0c0642348558d730db20b4c3c9c3b10dda1cda36cc62d07d202f412488cd036a06dc0b38569125642ac2ee83d70f2627aa2b4c21121c5099613288ec826706d454386d902661a3c8388ea1060615a23a2d15903691b6e7678dff05363c5232ec0bd0cab0c2c0da46538da24a0c1978b0287571abc2dc8744865f0a24165428b8c0e16c407491d6828f27c446e899913ee27948d38a10820b114c46e912710da02b48d440fb919a0b841738c610cde16e40c140bd93d6197414580fb017a0eaa07dc65d0516051c05e86d30cda1b6c4478a0f04ea0c04185884916de24dc4a189470b9e3cf41888f92817b0fa4145832f017a0eac32e40bd865e0a2c32e814700a2248c6688ab1017a17842d98715106502f6028892319a21f8c05e86530ca902f6028892319a21f8c2ae883f0f7e03ec3b2837f06da2c84521810501790cbe0a3832f04ea1b6c507432f828e0a2c3cb814705161ebc1978dd5143a3712197c32f1df63f747998555053201149778f4b052603ac04a8adf1d450cbe197855b143a3cf497b851101d62994583c1f7018528762e8842505ba291c88a837f14510cbe197895b83fa2eda3d7cfc11f46223c7988db71dde4bbc21280eb26463ef232ec147160e197413a895b0516287459685e106fe0e2c5858ecd125a112458f917b0bda288232ec65d143a15941458b2d19aa1ebc5c1cb0d0f291ebe2da8c8a8cbb28743d7828b028e01445c183fb0cba17825c1cb83028e0a2c50e8b07171a1f6c2f080db06ee20cc8788794971b0a2c5868a1c97070a2c50e8b2d961a0b9a467c0b1015e233a586c37f0bc12c1e084828b143a0b9c2f08385176d2a261bf8a8895fb32a47aa4afba01a37547ee8e5d1e7a02bc8294af9a01a375479e840b201e09a48218bd6943b1ebc14581470db6283c447827515f62be450e81470f5e0a2c1bf80eb07aa0b746ce4af9828e1b6c5078275111e1ebc1458af915f72c2c8a782b30ba2225a57cca1d028e1b6c50782d3051e20c250ec1470db6283c13a827b111e1ebc145805105c20b9c15982c107620df41bf836d112e1e4c50e8a8f0ace38fa547c40d053a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146a0edcacf18a2114c0f481db015a268c85e899c82db087c10b410591e223e419c88c681cb189c2dc8503020a136430f85dd0596224c19380e101ca05b417f8d188bbb04148a745b98a06041426c83410b5103ee07d85b9084e10a47e345b99c6e109471945a99af21342281c10509b20d042c8844720ae140a2c8d26b0afb111c82b410589b20b54544837d088e114c08288cf075315dc1bf836d075115de2e98c511cc512164fa89e113e2237424289e8820b114c4f888dd0476111c22989f513e224cc46e89e91332034408245039062224c76584b8839f140c0e784251d85140e7d48fc708323eda273ca41144628ec32688e489b3114c34680c307161f22269ca2318ba28ea24cc50314290c9e4498327229d10062e986dd0fad0c9e2008326890b1d442fa4481a58a3ea21d4ca03143e23bc51a861114950d06313849302650a3604b80c0826704cc316801507f60a1e1688d4e83d3238445388e882670a1c0f4862d026507a60f482870ec218b422d90e71642005416c808c83d30a1c3b0862d0daa1a0c34086d31c5e005416c82d10c1607a414690df036a113c8f4845307f6111c39c8013009208fc6278d1b05d70e24280428d889e1d8431686d50d06114c55383fb088e274c1dd8a4517e61d3447489ff14620ea49578ff4850f113c14382eb0682005416c81d5036a0b442298447051a0bfc895428d955e383c1328e550dbe02b428c879905190d0600a82d907ae3b2c3c342eb850e005416c8ed2851b1e443bb80cf13f50a1e00a82d90c5a182c0f4857f21be15a430483d7192a09364d08a23147613a445341e9852a3efc6db8fc11e6215bc97a85911dde4bc444341cf9f4a107c7cf412f96ae02fa07dcfa91f4a10ac71640bd946e24fc24c8a3e80eb481412b407393e617344fb401593d6005403a80bd0ec601cc36983690c4e0b9c126870f0bc101ce03a80150c460da48c24015817a01d403986d308a208641d7878104de113c38982e105ba0c2c36987810ec6439c717863d0d26406c00a9033001a24141be84d31c0e39949878e14802b11143b186d50d0212ac22d8e2f0c7a0fec1b290b5056e409c0f482270596004c00a84d306ce073c2648481098101ce03980bd0b3201d489f815f0ad2166c2ce845105ce0b840978183250603ea097c7630b3212a43048445049615a40da873d221e07ec86f9057058216e469387e309b20dfc27f407380ea02f42ce845105ce0f7c1f4826f07461a4c146812f157e05ec62b8a0f0312008c1a08072825f01d405e88cd0b3a114417382e1051a0f7c1f4826f0f0216642cd82bd05820afc2dc92390fc64a0c143812f06fe0bac0fd8b6f040d0bae26982dd1ada2eb47258e691c8638540bc8e2a851b0fa4222826f08de35e20fac44f018613dc2f040bd80ea139c05e81b5051a0bac6bc8abf00ea15a412581b702ce437c61b84a9089e114410c82e1049e07ec0fa83e907aa454c62b837f05ba134c2058e1d1c0e15b428941f5941e35e455f915102f60b2c0fa8e4f2556121462b42eb80ea08642d480bd0ad2437c03a824b186e15f40da8577049e07ec146844f05d6454c1bf82dd09a6102c7038e651c2a487c98742eb817a01d4227856908a20b84160824b119a06d412781fb0566111482b85a921be30dc2be8577036e0fec70583650a721504677867305ba0bac57c45a9817a0a3403a81b5049e07ec227837f05ba134c71b4577817a06d403a824f03f615a486f824b186e0a3425488cd0c5a180c6b98451088a0fa41709057058233bc9a2926b10620bae14682ea817b01d405e84e786d2189c3ed82e7049a1d7c2f04369908e093a05ec369051a01d405e8abf1af2283c0c489450d4638742e885d31286251c22984f7119e1f0a05ec075051a0da405e888f089e233422882e705c21dac12782b3057a0b04273857715f2191c2b391ea89cf15dc57d44d388a2233a05ec369051a01d4273918508a20b8447282b3057a02bc63f80bd09a6174471b40bd817a15de1bf82dc817b399405e8d6c89cf113c03a44d79f9238d2269ce351ac2462c706436980ea18b422882e707460a341b48a0f1af22afc0c48262890b008c2a383b7103a1e3c039436980ea0fa4222828d20ae20c4316807508a20b9c1bf80750c5a111482b845105c20afc16082811aaa0b9c127876b075e180c14688cd090a1cdc90483690dde2e6c95c84d2890b089c399848509b213fc0fd84d389ce081a242c48519e50bae2608a5f0d3e0bac467848196a6390a237d05724d50d2624c89ce851b01d4137810905ce1d9c8d2426f849e0546084932281af07e406140bd8d4606244a24075817a06d40a884e5017a1824137807521ea05a406b83490e0a1c2c0b5845302a206d4026929f05190d2606b826f04f7114c2f0426f84f609bc173428d9c9e0d2213dc26f161a035a137c62701af02f406b81d5829e06d206bc0bd02a204cc06b80bd03aa0b9c87a816902d609bc4f889f513e6279c4f189ed066a125484d426f83aa02f406b82e721ea05ac13781091bf509be0ea914f056602f406b82e721ea05ac0b481b502a209bc5bd83d70b51075606b80bd036a04dc0ea89f113ea27cc4cc875109d2230445e89f703760dc44f241d586fe02f40ea90ab01ae09ec52489a7149a2304528427b817a06d40a883d706162bdc206840b0532) (ReplayFast.packedGroup 6 0x6960d281ae80e30fcc038845303920fb446686bd0d6234ca0e4c071095a12dc1ee844907ce0664249830b0cae091c0bb80eb232a0c5422989f1133207244fa89ed04622fa41bf8734862b10ec55f817b18ae011c41d407188a611240cc854107ce0fcc1ee84b7095a01c407581770bc2133c53d8a7514ee23044d641c993ee27a44f8899913e617b411885cd25c101c6466883f092a0dfc8a782c508a6013487d845317b601340bb80eb0fb61b2c2fa81c90d22088c18784e3062a37f42c88c4304b21f343e5878d0ff601c419f869d1bb512560bb80eb099e0dfc24a44cf899e2afc011817a899f0c546bc8abf0f86134462b90870d3a17446004415899e10522a0c8cd0332091c2299195035e08341f38449096e160c0af8d1f17b60b4c4268247035e05942a091951d09160e123919508a620fc2f0886b05a614042c1486b88a61784426c5010f0e03ea41fc45306fe036c3ca458391460ff45178a3b13fa26846228a4083931b940e444d18f862afc62b8801107e41fa1b3c5012475069601e8ffa83330d9c0d2819903610d9e0cc834f229e30cc1a28353119a160c26882c106ce35541c7853f0a8633bc25686908b0706641a7914f18661344154836721e20f9c45144d1869e453c07e834506a6233424984d1109a0b1422985e108a61b2c2c184ad009a1a42426c3310596036c59244d1834a406c183834f07e60cc424984d102ee03ac55f87c3109a0f7462b484d9002011c035878f103a0f9c1db817a90930b14480433b867621247f385511fc921262a4854b1fd120fe87b8070907726140118cb0899b1e4c8e0899d13f226cc5144405899239f21d4c3a908463f4a098c131013e13342024833875a453a32cc54b0cb120062a7854b0a923c9a3ecca31230e291a3c9c9a313fe289c3c98a468f8738743e18da28faf159479447c39be6387224ac9f513da27c424a87ba8cb31a6c32c47938bde45da12fc25f0f251e6612f87990466240a3dfcf49148d1ede47585cd11dd1ece14c8e228f5f0afc670479984be1e4c4b7440f873e3d34208840f063a0cba3cbcdcb1b86108c6b144d989b238223c9c23b1a150526061803702911dde22785e08ed70ab44234767855a189c4bb474591862492051d0df0ad2028a3a1c5050a12142c57246678cce1eda0cec19d006e06440a7812e8e7b084410f8c3503651cee2b2929f077201ec0da4739859631f460e473387ee06d2385c4b124711bee08a8b268ddf3ef471884271f4508763a4821c8cab313c32a43cf8d160f3a376c2af176d0cbe070832e8dc3136c45143618e960d82368c22d23310bbe2f682ee8d87079468a440b8662102a35fc15f035d1ab65488a948ca319443bf8a568d5726e439b467f90ba19fa195c16d06551a3605688f48cff43841fd92411a5919f61ee85b08cef09740ac87d8842b01ec10a444387be110a339c3eb0e890f3e1e784888cbb42d489e82ca8363092c25981b08b770f541f38c7a81c70f54071845483db07b40f088b28a4f149c3b643158b760c54781854b1dfd195604493468bb72a7432a85db12c1195654e8a99153511ee33e847a8bb7125424d895c886f148c21b85da8c9b008c0168d6e8c23224422a4609948228ec51191ad1341026e04d924a81cf02b44d440e38886038c07345f58e8649ba0f7c5ef0bda27ea0f1c1b103de078c11345dd84661b0a2ecc56f01f116ee18a85590a9e3f9a2d4c2cb05c916467f08e61083a3ff22bbca21046e1dfa295c3f50a55146605680f089f7042c17244d98d3638121a4c34913a912161a8835302b50d0e1a2834302b50ea620e84292001076e1368169038a43f20a6c5bb214d05260f58c848267435c6e5842b1ac503964e880ab12210196313806501ca12dc099406580ca0e1c0a4838b00c90526313806501ca053c0a480e5036a113c032823f092646541ba837d155e1eec0a68d96829301940a480e506fa111c229823f041a07fc0ed83a88293189c26c80150a42124c24280e500ca08fc8a788cd0292465439a83751b2e2abc0a6c4011d1105260a4814d03c644ec65e44d989b21214072806503f631042c8849889b307f4032448586fa01963138485071204cc223844f07ba01942d483ab01ca228c82b83a880cb13ec242870709b616a42298133092613641d580e506ee14648958169178e0bfc620803d0752019490e45198aee391436f851910d21ec474492951c1d13662d48485075613642ec813301f6148412645b9933a02b447044d9802a124c31380fb0a4213622d4c37f090b189c24245778e6a09940558e0e890b113c24282d90f91146e47b80ad135d121622784848a071a7c3518e66890b121422380e50a02453c2fe83ab1146415c1a044858266124c16a83ab08a61404223850311460ff4242450388a6233c2bb8a5111de280c4d88a4a87570aac1d54499a29e187c16543a9a29e187c1a0409981322e521a0ccc90595051e5ab91f881cb113c31680e50ec2051c424868515a5051e24c808d0c4e0b641b6837f06fa0b5422983410756051c229837d119e0dfc2238501075113662c885a8893312641a08ef68933189c16c837f06fa0eac28080fa864f1d3437d42a791be238210bc4291b8d07a60488d3883b70a9c82b90bf039d039607282d90682114c1c3838906e62b3c4968c5103b63b341968be50932)) (q (ReplayFast.packedGroup 6 0x18b475f8e79035210a499d8df11d560a8c07b8540850f1a243138ec10d5237c41438e831cf20a742c28d7b0c1606a42a0933b1d551aa622982871d0600e460c42878c4e3b042c28d7b0c1618b475f86a91be239e40d482990a820796755828703ca353a354c6271d8218b475f829b1cf216146bd860b0a821a461ea8eaa8b0b0f8475583eb1cf23aa401783f71d7e153c3058cc3110e1f3c62c82950a1907963448453018614341618bef1eb207c40f28d7b057a161407b86908b0b17f430585411d561614813905b11760c32348c6271d811a263168ebe8cdf41048e9465d855620ca327c3eb1af5192e19881a903160a5414e80f71be1062e0238021034a095c40f934f0a8208cc3e2874f03164bea2d0c189034903de5f7829901ee3a0a2c3d33b1d06353c159850d1af6161c75f8297010a32bc31387c5208209fc2d085df07ba031a2c3cbef07ee188c3f5906321661ad435b80148a1b161c1fa8e790a1a22142eec81b187d14361fb8ebf0216177476087671d3e3adc35190ef0a1917760858429083637c41358eb28b0f0fac754450d87c23aaa135c031051906a673d81a904d62a341ea8ea884d715bc022802118b21f14818826b0f9a1e3482380671d56161c9a78541079248ac28685dc8c630f9c75b41a9852a39ec31881a91be204243208ec105323a0c65090bf1d52109475d46418c4e1fe20d4c54f004202bc0d44631852a182c2e88ec10ff237c414b8e830fb61f5c75d84271d5118063b38e9e8beb108c75645a981a21b42266c60109990a0689082810d11164614a88cc8933126417345879af6149c755458385960a84173457780d60e1c611457380d6114c0ba917b1d9a1f620bac06b08a605d449d44d98f121e52108c4d91c0105d65148577144d02660ba8098836718dc32f419fa1ce116c78740f7857a03dc8a7805b00be0ebc37a41938422087c0d9412f80d6067c0c9812e890715640108258830b41fc661908b24ae0614320444d8686440a071c627055e1bb42f08039089a2d8430d848301c51576084916288f3019c270420b812e11f2041c8510416020c23c45418a9e18c465745278a9e13de02381a489c71a1479644e187e6005213dd28b0e2a09ea268cc890859133e5f08ca4899b1b8c8db4495a24e126c35440f381e61e443cc4491854616a2244c045034901d62aa807489070f9c27b438d871a0e1410c43658246320a15ac0330365031e3b9837f018e213a0e2c5ed0bde2a5a06dc2b50d461a7c79240c78216005431385e1119a3b7c31385e1119a071403580db018e1a3c1ab40db8c4e178408680fd119a112408585650aba0fec1b28227038a453c06d85390552197223dca67016226ea0e2c10b075a005203fc03300fe063c0e244158c4235221f6c06b05cd0f4e88784b50e261b4a1e8cf4f101e1e6c41e90cb01e50da63a8874b15150cfe2d984e0865f3bb46d28e2c86530ca43258544862b482435542f5875a056a16ecd790e310a1648991cf091109366f18def05323782123ca091bcd09065258a19134622e4656421b95ce1ffa0f1c1b92031078614a801483930eb474f41b983724a847ee41b9884e109472e41b7825a0e720d2c021259906461e8848e82cf13dc3bb40c586d2213a05dcbe10f1101ce16e80728173124425c40b59b1205fc73a407d80d6114c4cb40718d062fda035c07100d60e1c466406b816a01f4038806b017602e41238bab018902d603880b500d7059c03e83f300d601c41838387002901ae0b381c900fa0fcc00a83df07d2114403880fd106601ac43c81e1032230ca035c07d002a114c0b38ef9075a0594198807103a2091c0bb80eb09b607ec0f188b720ba0d4c1ba838b036e0bd40d290f101b23ce403541a5957e05ec79c883a82cf042c0b340b5817602d4419416780e2053c0b384b72355059e038814f089211440dc81b507ba0f9c0848071048e06bc0b381b509264654106817708a603ac120838706fa0e2c3ed8527007a4c6410d8275120a074c0d2421b88761eec6cf83150ba60284260930d01b106e603881b90322091c07e81e1044d06e603888b708a20cc41a781b883930e1c038406b92e2036400f806b0f161e940a041b987ae3bda0dbca7322d5058e2c3832f0cdd02760db830510b901c608581b900e20054228809d0b120b3c16b8453099a39543c9409d88a206e40388247215206d416b81630e76456424183890139058e03881b505ae091c0db81692152114c1fd84e507760f5c0b1409d88a20f541eb809c8233046491983d2837311441a78331049903666b2879680e301c416b84b300fa01c424983f307ba0e24156809d8a02114c0758d9f18a202743df85cd01b1058e51d8a37147a282c36f816308f5027e04f8415043501c60858070833315cc8404071821201c20b2cd3b037103760318018813b37647908ff10cd24042038c4b300e203f4466809d01ba0aa465e40dd8332091c0d7816500e2465404e84531e52178402685631d0903668bd8a28813b233403880fd033203740e482bd013a091c0d7820d02d60f9c224882720ae036206ec8cd00e203f40cc81c905820af4142809d832632f404e83dd01ba357a142c2d3048e46540d7816507ce112401e905726320a141c78e85061a228c3278cee83930f9c038828f0392140445141c986fe453a038c4b300e1) (ReplayFast.packedGroup 6 0x396a004c3d51c920fac6b58047001220a43c78aa4816b0a545f687c28013155400f83d51c920fac6b5804702fe00ac2e180b50ad614cc2ba8e1300120f1423884731cae445c7148113024a1fb4178830f02861e943e5827304b60af43e141258f460fba004c3d51c9215d401583fd08620ef482b87c30576474c82b8e2107aa39242ba8e130a6615ac2989041108209fc00480810826104429d854309760ee4232800d0022395c13b85bb08d502d60bf8047005615545d28ba90b8642241e4843108e211cc23a90571cae1f0c71091170b4e38a4089825b0efa1f143e680d101161e9c3dc822d0279007e092841b0846007c03a8e4102a6174c2aa83eb1ad600840c38ded033a0c1c17c8e671c520f9c72d817f016906766f683eb1ad6008471a92ed0f9a1e341ea8b431c91061e1f58d6b07ce454c1ea8e5b1cce392402381dd030d054e092841b084601d4720801f0aaa054c6f683e707d60f5472d8d6b1c92011c2d08187860a38d20a9c3e71cb60fac1ea8d6b1c9205fc27b4149812a07f440940bf811230e203ac151024a106c20f8fe100ea0f9c8044075824a107c20d8fe100ea0fac6eb8149031202fa0a4c125083e106c7f083d502a63fba094c03902520ee429c853d20b643ec0a48c7b0cee313c13b4153824a107c20d8fe100ea454c809801f008e48fa05fc3051f8901d6092841b083e3f842118e6100723ae41f583b91bae159c0bf9013024a107c00f84231cc2054c20d8fe100721554084802b1a7a34fc2d282590f9a1f2c3d3887b028219840c381d10c6a18cc34b80bf0186025414a8f5b00ea29745a84153803e0494211841f1cc2106c7f085d310be1f343d3815302263e5c0ce814103a209c6084932a833b060417c8fc482a722c41f58dd6803f049420f801f1e3d02d60898639250d007e092841b1dfe007c1f58d88803f04942118e0507ce00e45948067003e2d640fc907707aa022478c8f0502a601ac0ce80d70da6036c05a84a905d502d687d8c311e25007e0928e75206e108c7028b2904f63c941f380670a8e09c4789801f0c720ac4774401f80ce3c6405a8f2505260cc4023801f0b4a0aa434b82b11dd2044c86388b10f461e9c82387c10ede227c2ba8571080619841e286f306310ac678c80b505f20a4a154cf190552445c23885ad09450aa6774865f0226316a149c1b50da6036c4c1427184e23c6213dc423203a3812138c115003e05fc23983bf028504967868271024a39442e183a90aaa0a741f38fb51fee0fac6e883d50b42011c7f54271860a049472885c3075209c41f38ff684e3170c0928e5107523c342aa829d1d5e3c3413d8ff307d637440bf802507aa12247f58f3b008e0a4c7a982bd0552400c8198649001a004423585bb04e10aa60bf83db10bd09ee1f58dd107ce0f5413d4293810a0be47868eaf1f06044c8ea427b9fee0fc47f5412582124cac13d8fd3084a07f47fe4089824a0d94044427b80720ee41f383eb1e1a0f5429c85470a7a159c7fb8dd11fd6400c0238109055205fc14985111f6a3cec15880c30112313c13d42b19a1a416c02d8f5885533fdc75781f71a1a030c044829502a616840ce8fb484f70a5486e8ff308d631ec13b40bb8e7e02ea0a4cb590291097e5ac8c2880ef2d6403b41758ebe05d202dc05b129106463458190848f0ed412342298f32145412f4227856209ea04cc4530131088e0f58b59173d0816282836083cb0f9c33941cd8cf23b4a0a3cb59028d0726499806b11b906a6156877682eb1b94968410d840a3f42083c8cf0d1a26b207ec22b045a08bc464409981320a9406fc0c71e510266228817505a6026424985c3089215ca04cc1a9241605d416982a501be0e840838bbf0b6a170c6a4804d01321124271875b2596124c82b810d08a203f467981cc81fb088c07e4099977e482c0d485b5054a3524271875b259605d41d0806b1816043404c41a9a41605d416083a10e0a1ae20bac2a50bc20a948e58371229d041e1c5920a81fb01ac0ba8a3b18ba47843e9833281e708ec8de80f281ef17cc2618543087a11b4083812c81c7038c75480f71d8210a42128df102a23aea07bc2ad0452042c07b8bef01fa35241f985af002903f607b8229009a178422481091be2042c6bd810d01fa03ac73c8bef1d7e06a40e48487052e079474180c7055225f416486cb044e005c23f44879d7e121c91583dd1d5508a61148df1050f0abc3204229850e1804198850d04511616156801484530ab473c82871af63afc0d4860101ee17842c2838504520a5c0f28e830a760dc488e42299d7e121c65789ad07ba1f340568eab0f1a08a22c2c0f705cd143615684e0850f0ab428640e387d2038a0f2c0f7052a0a5c92c8e8281c7193c07180470d21038e75f8e790a9e038c6f881e51d820a1c6f880f70fae3a0c1f382970b423ada243c33100ce3afc75b81b50da61a8c0c48954850f39e40e4c2ad0a9e06a407b85871d56062c14b8e8303922dea0f2cebf050e079474f42879d7e038c6f88549003a0f5475586310d46062487c41e59cf21a442a4864a81c73afc1558e79007203dc084828d1942038c7598e831d820a6465787c520824c9a07bce790c4e3b0407b8e83050e3aa42a985851af6182c14c848708521f1c3168df10eea3afc66181e5035103de1438ea90c4e3b042c28d7b0c16))) (q (q (ReplayFast.packedGroup 6 0x20b43109259213e059e631808f197101c627d8cc5050e2e2c15681210a16333434d807108a211140b387670da629c405889ca80e30ab428280710ece1b4c54280af123d01c6156850b0a0a114c22485e10e8601c457744fb8242142c284850507e60f741fa8ccd19662d2c2a5896b192e1d9c27bc451089228c2271cb690789089e2848505044d133e64882578ef22cfa113c6631921082605285c30dda1784101c7250a0e080c104871d0a0a0e347af8b1d0f3a246a090c2571aae089c68b84cf16e20fd41568120899f089c68b8c2d04ae355c2678cfb185e082c1ea8c79176a336414b8a8c899f133c6a98c2d09b32cfc41484d18f9e4912267c2271a2e095c6ab83978c420ab484f4227899e33641cb8bb504ae355c20c82271a8d133e1cb8bb504ae45046ab4397985a1424013841d19b20fac1ea83e916e233ec6a98b3f072e20a43e780af195d12a62858505089e111c1568a6e89471c94283820304121c742828a8112361fbc58e448fa07a4bfa12bcc2d0946336412b84291769095e2518cd904ae17743e644878a16142497c4257891e00842aa8257021215542438037199e038a251c48f004215542548bb50072128c3e282570212121a251c3e91aa6142c25144a989520fa46a944a9853a123c2858caf0f8a128e823908b07aa33ea247cb71091e2ed41f5842919b10f2e2b6850b0a12013c12b8b450795123e24783eb19b1123e20d8d170062040c155828c890f0a5414c906718f111fe03d807923862aa223ac07d070e1196232914e88db3bb4235c4291de90ad61c382b487db08e48ce42b5889e0df41f6416b870e0b9a0acc16b047e056415a90a888cb0b3c201c40313d601ac49f823508a628f45e18449145d10de3a4922688270bac1b1440d8b9e1852201c07d14451006167801487ff111451743f9849a0a6c14e8e6a87e3491401083fe83bb28bc51e8a2309ba23920cbd0950122024c0cb842c8097012c0ee40f7809603da1f7c04b190d0226025808887b7012c73643d1809631aa097c04b025d07b602581ec833f012c0cf43c98096133a18ac04b062906de02581b6878f012c42443bf809610da0f3c04b03cd0ef602585b68753012c67943a180963d621cfc04b19b90e6e0258f0e8723012c3654371809638fa1b2c04b1b51065e025819686c7012c482436180961aca18cc04b19190bae0258be08093012c02442d780962d920d5c04b03550b4e025867a8593012c32342c1809640fa15cc04b14f904b6025812c8563012c45942a980961fa2149c04b0f0909f6025873684f7012c67a427387d60f9c00a423789d608c490390ad22e908865c8913906021a141a6806b05ce18b47474213847217b406883d10be102fe02580be8387012c2688bd282f3153c2ec4159809608fc0e1412580ce0052090c0c70279046e025812481fb0b148c640dba29e01f417040bd81b61034777409d8bfa1b62028c69d01c5012e02583e707d60884109809d0e7e012c1ea822107ce123c02883e901fa38bc05e40fd80960f9c1f4839f07360d5c18386cc81d703f4468874480d302b4707404b81d6056402580690d2a046c5ac8ba717662e0409083051709012e466804b055a049c2148c24824f0a5454640eb8096049c2ad8591005e18b40bc82570f9a206c0758b59046e10a4025423780961a545d98fd9166105e61d0839b09f503ae0258591024e18b42ad924d02b223346a582ad01d632745b54127846e0bfc5fd8b5916ee012c185830518562ff431c817907f2014434f812682f308dc1828bfd061630ac17f8bfb009605641c88b3b02f20f7c6034237919a0ab408d8295009610a45468c2483df1c04384881683bb29ac36a41c98d3a41fa0e2c3f31989067621c90a6830f26044ba8263160225fa092c1252129054e173806b02b5050e00684d8827b16cc31385de824b042c268407d88a2114c03e8a4700fa049422882d306da0dfc4ff8a4b0c32286203ec37f00fa049422482d305ae114c09e823709360db40a18153030e2a4c2008a9e830f449c43387e7057209f450d415395e6100455c414380e607bc970413d86da0494169806b08a6250c49a89470c3224e203ec12508a20b4c0358453027a01f44b08991132a17bc112837d125d01f609e812508a2042c16982d700d6114c1be837f06a2178403e801506da0f741f983e70a02050c4988fe31bb23fc480880230a9a43e20a1c06b08a625a44c9895f0c32263a09ec12508921144084810b05a60b5c229813d06fa0dfc1a885e100e600541b68493134a140476a81ef1cc613f42ff413d824a1144169806b08a629345248a01046e15fc3cf412586fe0b5c07581c902860b5c2288449024a39cc169813d046e27c20a1c2d708a601ca09ec143027a27c20a1c45313e504f630a865109360712092c44908a2042408582d305ae114c1be837f06a2178400a83e70a02228c1fe89f713d227844f88c45135900260048e04816b2cd41dc800f0022323a004c01f07aa39240048ded22a6399c05a83d51c9215541f58125008e35aa092c3d51c920f9c72d812507fa0fac8ac8d6b0a76008412d87c52082411c1e28fb1079210c429890570826388404082bb04fd049623884731cae43ec29e9158816b155400f85c3052a17243e180b520ae43c4709843106c615d40278e290c720f1a004c00907ce) (ReplayFast.packedGroup 6 0x526000807503f22f3401b8121197e4c7c422882d0292318c0478967197107e609080bf00ea32fc98f88411132212c3d48637198a04541e088b1199a06761fb8b4a825f07f400040bf800207f403a8001017e2f340908507180604bc3e29049108241b465f80f71972023c63182a3176d04be000812110be0a545db40d78f9e035a093c29501af217c60140758002035c03a80bf806e07e409780be80eb035c00083f5024213f48ad807507ba049a03ac12109fa456c2908075033a03dc5ec419d9762129c0ce881480eb13f403a419da08e121c5ad4075809a048426783f300ea3532093c521009a338c67b84a70836337a06bc00101ae06745af8023009a34dc0938120833b035c0008121033a01ac29d83bd006e07e4876853522e60a542a58a8d1679152e011915b151a304a29acb5519fe008c8ad43bd80d614ec09084fd077a2d542988bd489fb008c0168b36877b114c09085090a0a089c8ad8c911032215c24e869f0a9614c429a8bd917920ef42f9419d81ae00040ce853b09fa2d545ae854b966e0484016822716ce14242828bb122b620645ad8857098617cc24e90b10d3e2d1c22383bc89fb04840118fd90a6220548ad9047090e13f42a58bd513562f622a5cb5d268514ee090804d0a76008c298841b22b64cb229dc04d08362db20cec12101ae01340bb853b16da106c090855702ee138c06b853b169e0004285850516aa2d7421c819d0a7e382c0d88adc8a77142428289291fb113f666f8b5d17a1138e28585090a0a127c4298857208e206427140d7809a13f469b80010242035c5ef802d024f456c20d8d1d01ee341206bc10301ae049c60b44fd8002040c09084fd01ae0a541fb83e1151a302427d8c2089fb13f409083e117a213ec1fb8be689fb0484000804d005a456c11383f71a9a348420d80f71a1d000605a8121171600045b9802d09fa2e741138ba90a620fdc59945318a1214147ec817f125113f605a802d02420f745c784cf09ef0fcc5d444a78a0e14142618afe800302d40268baf16f200045cb84a7173a148427b841b172513de2618b12894f02d409084a716663f6440e84838f9e120a253c0b5024200bc11383f71751000605a812108ae0002251c82b090510565a492448753142c284923085370a8413a40b5809a0a6c14a80b50946334c01483a919ee105469b83f3094e353220ac04d0242089c6488d4d102a0fdc82384148947013409083d507d20f9c1f58cf71a9a34dc5b6869b269e309a05ac1210a12141425183d507d20f9c1f584f70a2213f434d849d10a6411c59f8423085602d227ec50b0a1233c45b38047078a20a43e78423085613f2288c50b0a12144441285310a7633c2298c5090a0a1a6c59f849d2616338a288c5090a0a40f442b931f093a1a6c69044f799d213dc69840b599be02d467644fd89fa34fc2548c1a89fb02d468784a9181d128e090855105360a54285850909460fdc1ef8429169632cc02383c510521f3c00e825b1805128e25184291999128e21481210a1214142518b4b07c20fd465984fd1989128e09085310a1214143e287cd208e216459f8cb307ba1444662429b809a128c14d83e707e60f741fa8cd3196633345a58b3f10521f3c298c4a918050a6e251804d02420a6c69b8cd307aa0fa467b84fb1a990a6e25181210a16142414d850d0a620fa41f58cf116ce011c1e28825207a108c68783e9263e348405a842b1a7d14d669885090a0a4c145f345318a1a142c2848cb3199a0fdc5a58047078a20a43e78529a2aa300a286c3d507be333214dc52907aa0484251850d0d36142c28385090a0a1274429884108464c7c65c8cbf087230bc631842b0536331c2618a6c8a530484251850d0d361424282852919661274429884108464c7c66f8ce3016a10ac67645298a1a13ee34d85090a0a13ea286ccc507aa0fac67484f796be2cfc41487cf182e12a614e8cae8947128c253c3a9024200a40268429099e33da251c3a9005201340908c91102a411c2148d4d19ee0fdc20ac48716d90ea602683df07ba0ea42148d4c87530484014804d044e04f62148d36810f10a469240719a420fdc5ad404d82420a1c156808700e201340008029083a12a48ad8cff0b66427c2ef8d21018e304c1ee8ce3167e411c43a40018a1614245cb915b263e00040118843166620841f083c5171d01360908287055a021c038804d0c4e155c284809b0ece2e1c09e83f307ba0fd45d48b8f12d62cca09ec5090a0a031c06f8b9d0bbe2dfc34f85b3093a2e4c4299049011d026e285850509ed013609082ad010e01c42ab850b0a0a04f4254842709ee16cc2ef80c707ea0f7402684150a121d9c04d84450946130c69f8ced16c625ac653409b88aa026c2538529075112a6285850508a612a4223844f015e242209ec627010e01c420e82ad0bc2109c38a8d08810f0f9c2b282ad050e04841ea83e9010e04f4286408787d20f542b2850b0a0e1424282853119d22e3c67880870d36127442988552092226c047840718ce14d492e86f10cb114c61f5850b0a1214c459f853b878a011c5b34531904a208c42b882d011e152c298853b18e5152e637853b8c4e037a298c5090a0a144634d849c8a1b14242828d0f19be341427ec69b09f731c459f4071855a142c28484fb018e01c41fb83df169632cc02383c51046)) (q (ReplayFast.packedGroup 6 0x89a069d33d0002034c387825682c31c3c2b184530c4a17ec31183710ece1d1a069c00101a64cf422381ff09ea4cf422384db009a023c21c8429017e023c00086570e4a1c8438e850517d633dc05a8b0502c22c2212bc44722c907ee0fd8500848740e403a4227811e013420e84271a1107fe047804d0002107421484271a26071c68441d7a0e20f7465b41c9811e013421484271a8506463818360811f00040e48243088e06440e3808f19a5071e3879164811f01340e4808f03ae071c12184470322141c2828aff160a13d47a44191839207fc12183cd1966013404781d7179a00046638c69044e40ec0c88645084232e499a842b19a5089e00083f507e62d2c06b88290f1e2d0c1134243838e4cf2113c307192d071e026808f0392075c2858507088a113c1c681a919a6071c57585cd15d9075e5e68227088a1144227850b0a0e075c46989c5139202bc4d682ad19a610ac2e68cc709e227320ebc0010a16075c05880ad198e23cc4858713055a4cfc48642278002142c2828227138e075c3298cc6844f112422380010a0a089c46b89db015e26b41568cd308561734663871313b9089e2238449000214140eb80b1015a331c28d891d0e260ab499f892083ff0134284850503fe089c4ec8743089202b448c42278a1614242288445138602b448341ff8392142c283850903fe089c22284f315c5089e28385090a0a2c443a184f5088e2c5c8b2933f162907fe0e4808f198e089c2278445071a09148b286c303fd071e27981c7048a07fa113c4db009a1c9428385090a0a2c443a181c70856111c22481ff162a246412191b11599072604781c884471114279841083fb0f545e841d3890e02cc412848f1a3907261f483d507d6072459b8bd117ce13645dc41c983920f9c1ea81d3181202cc60b41d387ce0fa41ea80010a1214140e9882910b6121c6748cf102fe129435183071931074e1f383e907aa134467880b31a6107261f483d507d62d9c59e8b4f167e20a43e784be82530c1c5a3408f809a023c1ea83dd07c214346628b4b024f000428485050612325c60186a30312491499b84a4811f00040478121a2a632ca047c0010242049c2af819d10521f3c0e48cd3011e18840948cb8833b121c0ce41c9824214a2093c1210392049c66941c98242333459f808f039232e2047c0010ac6208c416808f0842318c9318cc68393189c0bac001025f158c094c7110cb5049e6668b3f10521f3c2a4909d180504868a9800081af2cfc2438b66817f0c2c00040758c86047c41b404d800201341858b72809b01345c5807516660f845c783f7175202d612b8cc08103074c291827c80eb01345c585090a0a01d45c783dd173a05fc24f8857103222741ef8ba880eb01345c584870166411c5ce8815198213da026c3eb07aa0f9c5998b8f01662e72000c075016a00040268b3280030fac000404d816a01d400083e9175204840268baf0aa20f9c5ce83d50d362e3c83f9045090d01d600083e700ea00041f4812107d60f5406b8127010202fa093cbe709f62f42040c0b302fe33c46048081266e491206bc50b1a622d7c60b841519d102ce284850502fe158424340818a12141434d84a080eb042400083eb07ce0fa40908075010202cc610931f0906212a059c00107d20f9c1f580750102048431b85070a12035c09380b319d1049e22b851081af0f540004081824200045b38b5f09f60f545a7407580020fac1f48075208e0f54040933916cd02060008075208e00e41dc854707aa0f9c1f48121090e33c42848505167e33a4604869b01021f3442c849c80eb00041f583e90f8a01d45ad8d21248a304a03ac87f0f8a00041f583e9007204841dc83d50a8e01d405f8081000200e41dc854707aa0f9c1f481211842302434d81c917ae2ffc0948bf4817f2d9c27d8b4e810300840fb80c3052a096a03ac00100720ee42a383d510fe0f9c1f481211a6233a40e48305194500060408001009a049c03a80bf01ae109411384191a25035e000812700ea020405f804d077a350a05fc001024e035c09081750a6204bc0fe804d017e10941ee8d3683fb0134676842519ed05d6026816797c610945f541278102000405a804d0242141c2828b8b19a6331c37b841f1972059c3e2886109de07445a080c3024e2f320b3c121208e01346698001198e107c65c86f701ae142c2838505090e32cc21c8add15b605d457040d78102000405a804d0242141c28281671716334c6638b4b0dee107c65c826b0caa0a540e881fd09de2f3406b886283fb141c28281d103be07ac27782b110c241244208149263e080465f41f980aa014c111416782ce0204000804d03f2350c5b181fd17c60ef620d8d09044f07dc5a041fd8002048401683e119da133c1fb8d3e83f307e4026842516da0fd469b41f9809a04842128b6d184e00bc11383f71a99059e00080748103000405a808102122e2a097c4870ef22ec205fc3dd1a5502060848075816a01345d7842517410006282800100ea02fc6628081179a04bc0358103169605fc4bf806b0a16112c4ba412f80ea300c097800101860a540908075017e33140408bcd0a12141442f87c50f9a412442c814917a64c145a54149812e02540b34081829204bc026807519a60004090850b0a0e43b4035825f01ee468c5a58c03197202042d284a3080d) (ReplayFast.packedGroup 6 0x1ca2081c6cf03e601863428e3c80bb01743b083df07ba111c15b8da10eb90176229806100ba0e8462740dd8c3e09f206bc3ad05f223ea069cdd31e3500de01b931a817f00846bb40b5861a0dd416940b380a60e8204dc095241d024e373801481233eec7d78dbd0e823a72008d03300222282041c07f229d00060008082811f00043dc408980021e0a043c0010f4101d6000887680e345746ad404985d609da003c1f307350016332866b225a0644381866b0cca44b416b8761225a09f43408b210c4e00144b282ab08a609ac00a40058d02114c1518ca1012a163c84a827900c9000e2af82c90a8900060008003000a33a400383e71965001e001800516a63022002c00707ba0012003c00107ba2d4c60b40058002000c67483d519890006002800118420f7c0244005800201d4024800507be2d9a002c007000a05fc038400180ea001c000808702fe06040944087800e001401685090a0a24a4729407587c20122026c1d1028101260018049169e001c0028c0900e205dc0c082f5193101260018007000a05fc0388c08800b000c0268001000a2ca4659400587aa001c1f08b4b02fe143402685090a0a01240a48005197230bc23e8c6319a6127c42d87cf18060a646574049905e1f3c0244005800a023c6694005800e142c28385a5080e001455287710f8e01269228c02800f000c003804903fa2f32024c007009a021c02481eb00ea4ae4035819b07aa05246018b4b105e00843e780c3052a094a03ac04d03d6021c03a804d03d601ac8d14049800e021c02680890122024c0ef80492385024e003808900d601348d18091809a0004048809305820c0c8f48b29029232fc1218c808113013404481f725710226043809b00eb0f54000804d006e2c6465f83030612320464b8087009a00dc08f864300ea212c3f982f10622022406e8c3a813707dc0264087800604840004007817e0134084800709260134043809b17d602cc26d841b01ad02ce0268493010e059c04dc2ad03e9021e0438b3700062f44249804d0a161414574809b17d61d9c156820b036a2f2406181891ebe095c4bc409ba67a000c5e8843908362f52003c003017e2f441f08006810f000c1f08bd0800f02fc0018bd1000e0f7c5f34007817e2cdc27e8bd9000e021c0c48bc8810f000444e8815108201d417e8bc480e314242828929187d001e2848505093e141c284885310ae210440c807108b9000e04383bb0136001c1fd809b010e000c1dd80010a16142405a80d31a422f9c32490fb18f602cc1d483c50786315401f856b04ed02ce04d80d31842040c05940d3967e209442b80d3016a049c09785090a0a2ffc351849c825f00041848bb8824f02cc59f8103a08e205461f40d38166026c0438d31167e20a460b87cf181902d6059809b010e034c05a8d3081a702cc04d80b5184202cc05a809b009a156c61f84e3102a05dc82383a917763152059c007010e331404d8ccd01a62d2c05981271799034e003809b199a2cfc411882d009a05240018cbf02062f4c0698bcd03f20802069c007010e331404d8ccd167e209442b804d104620b40a480d31876425414a8c030a9e00ac1e540d3809a040c01885090a0a015c5e0849e8137034c04383f7013634dc5b680bf01662faa04dc0d3009a02943118175055a2ad404d82030185034e1fb80d281af01345ea80f717c5034e00380d31696001c0438cc5016602fc5e640d38006106c06b842501a5035e2a980230fee121a069c04d16b62d8c07b8b54811f01340008109055e189c0978208810f001c04383f51696121c41487cf18060fcc9228ccc810f0fd404383f301ae20a43e78c111841021e1fa8b3f10521f3c0438c0d1679021e59f9047102a2272003c0010ace407402640038002115c0038003010e454c5ef83eb03a62d7a043c3e70007000c04780871799023e97f88431042001c0018cc5038a0fd406b4087800e000c662808700ea210c410848707ea2d2a043c00106063202003c003000e210c4108087011e2f340598b4b167e0fdc666408f800e210c41083e907d6035a043c8431042000c0009153167e0674666400780064bfc03a8001000e0c0c8a98c80800f01340008b291799000e28585070a12021c22f845d0006001a043c50b0a12210c81e882110320f0c1e2852d16d101c629783b6809b01c404381c9009a023c014850b0a0e1424069845f08ba001e003852f0fee0f12069c08f010e072402680290a161424421903d1042206492783c280e3021c0e4800102c206a40698525036e148405f808f17b2347405980b500e1021e00081610352034c29281b7011e013422781c7010e000406981a9089e071c290808f009a04f400080d30352113c0e380bf011e01340ff842917d507fe00080d30352113c0e383e1011e0134989842916d906de261843d036d0726047816101a60134000844f025e10a467b41a982c2034c000844f025e07220b0c227011e013420e808f009a05842148d1282c3034c0b084f1035105860698521011e0134000850b0a0e142420e84291a26158c3878af515b605845a68683077d034e0ff80d30ca600020ffc0d3009a07fc22984470a1614144e380ad121107fe0ff82950002089c19f81c883ff07fc224933c83ff034c02685050a360ab40e440d381a6072406980010ac61c441c385e30b66)))) (q (q (q (ReplayFast.packedGroup 6 0x445412042a984c21d9a039c073145e28f447289a1148228dc1778a16854b0a9425b8058854b12dc00a822109aa01e4152845b0e7a0b2a152d15d033d0a8e503829d0f650a7e72f84291fbd0a663518faa852f3c9c1f58b531fd10a3612382798da628fa135c5552629098603e82ad08c900260048e6484bf13b45e540f1853e45a407841dda5061b520a1c1dd071609840ee8143056a097c26d8a2311ca11dc769844f147a084c1ff426186fa077212fc451028507760ee89a109da29020eece551476268426d8451222224fc1ff81dd096228fc472822b01a2097c2278a3d0e9e17b43f7838313d5097e0688a3f14461d4c2df838913d50776127844f088a239405681dc842f3b84216803500ae0062086c74b021a484a099c1331ad2085c6ec42578ada15bc79b42538d4628fa126c38b06fa0ad43e441d398a6074c14c829d1c3d091e7e5840b0001090e2fe8c1c84632d0c87b8cc2844f1d6456b41ef85562c1a0e1c1010385012e340804a813f0e7c04f4197801e07ba012c247004902fe3ab819680bb040402e402f805e02fa107c5d70999082e24882e683db3d5c207412b83da04aa104c3ad1af102c607688f90162236a101c9eb0ba629020ffc4b3036907f67808a3883f308c427585cf081a1c7c23441f7821610020facabf1af205f40c841f3875a36b20f7c017012a30720f5c5cd086d077e080932a8153153405441d9a04a460c0cb41d39cc60a5c7ae41c983760762001c61d0005008e3b08efc803b008c6218d83003a37e20e3c37b01b507161e8814a82e7068417a416d848e00941f5901a804b28246fc80251ce105766d7815d1b7210942138dbd050e35820aec15d052a256a0aec295108e369a07fc013001a03fc080910b0561049609280c71af1049670c815d024a05b42138ef082db0a5c2138f4682bb35e414a8846824b35e40638e2d16a637da063c62707ce031a091c06b04bd03f634e928481df07bc6f440a9815247d472940ed815a02bc4d6408f8dbe2cac4dd408b86d6104203ac15f227d00060008db701163f041f58fa3085238c403a8962811700046db83eb050e1dac37740759f82042414a90bf084a3ef2000c00105560492000c125055a00047df83e924ed000664f80fd1f82049414a81230c1e18340b683d51f5a022c7188eef003a15b40238549195e48ac9a785270f8a03b4077904724ae19d40ae8001115201d435385a32479022e0b683d51f5a011c07e8125052a3f0464f80a505463bbc7a28021195e48ac29385a70f8a08cc823808b2116495c068815d011d05b6092829512c5048e092829512c6049414a83d51f5a150477740fd80ce161202fc8cb1302098c93e8974806f03f401b805f20ba15ec13b8321061903f61f4805f194a017c07e855f0246017c0b686bb0a1d05b6192827d0af6000c2de839f02e605b4155812282e7048c01b82ab07ee00f2091c3f320ba01661fb8014806f0984597905d09c20c2c1f9820f043e098401b803b070e0f6a01bd05d0af6017c13b8325231a0b4401b86030e1614f416282a9055607ec0e24037855a41741558a5524d6048c02f803714aa071c82e805f04c215ec13b817300b2463419282c5038a166c4bd8081888a02020e3c05f0af6463416782d114aa09dc1908325058a4174140854505521c2c22a840909f2071607d839719c906de05681a98472034438d91a0833b00bc326402d805a00ac86441978ea61d34591419187f2093473b82971d01062e00f90108287118c51d40df85420c52063c18b055a178406f861b018e0e441bf81430771062e15683eb0029031622882ad018905d63f8835c82df2e2453f416994be20c434d801f1f95059e084828c82c7062c0b1876b1d39058e73781690316064474d854902ce3a441f5829d02c635d20b4c16707d23a420b3c3b502ce3a740ba8d7502d23a6c2a681971bca059c74e81751aea227440e87cf1cde05bc25e419782ce0a1c74e419182a237920b7ce6f053a05bc74e418b83163a7415681970322379474c801507ce109c748418b832e35d473781911bca0a742aa819d02c70fa41ea83e71d363a4c74b8163031506766f284291d21065e0c8817507d603ea0c8c1911d223a6414384251d3906460c88e951d32450420f8e9c83230f54749809707d23a6c01c83eb1aea011c08480c1052a2e8c218888110521f3c6578e6e83030aac00a4175855a0a1c6f283eb0c4e05d42f085b30e2a408a0bac2ad0c4e177c1fa80c682df0a5c04c8e7e82cf10a46f282ab02cd05a6748847905560ab46f284291d39059e212895b1d31058e34d934e80531abc1cf8002804700a4011802f1ab90586538894d0672298a08ec181023905263ac874b1d910506356895712b104f625a834d0f7a0fdc31e412f84920d541f28d2e82531d4c06883ec8133189c15280991659049e15086c8824309240b48bce81671a6c0158c7718961f2c299887b0781017662780550165001e9a5864902dd00163168121024e114c15580c306fa163c02e87610bee453c0038129033e0aac09085f7024e001c249844f000a114c061837d09cd04a62fb806502c64252003c4530b1e1d843698007032e0192093c03907d20f9c66b4121855618b40908493089e0d441988ef68243114c5b0858f06a20d4c0ad805d0ec20fec01c8ca10c3e453c60e839b2066) (ReplayFast.packedGroup 6 0x61c03e810906f601ac08584750ce228b203ec06b08ea114476a91c080d701f42288a2708a2292c035845108ea042c49684530f7e11d42288ed503f904262298a3d025e11d4228806b08a6112403e8109125a27c40dc8a83037e11ec11041bf83fa2f0c27689c683732b445e18af0825f01f40dc81bf08ea114c097806b08a224b42298be5137a164c2f68449136d06e623a807d037207ac4eb41b988a606e456a41eb80fa06fc22484e9044a47042f68ac0837f27dc23a89ad08a6230453b41b997ca114c0df89de830f0e2420141838c7a1a14001923882eb007c8ff416f94fe05bc5be41718b9a07f208fc11f05e505ae08086c6828315bc133410b88a628f207dc08523ee326a049c4ed03f9023600091fb048e1a7414f405f88463c4202dcf0b1e42108c701403d81f60ab401e862722ca213c0a18385020e38ca01ec26101f500a62a785130a66197a003c46d1bed000e00383070abe18b489080291d96000c0b583f300be0004444803d066e0fa402d83df0b12023408482ab265611548a78375051502368bd81e303721c4c97185cd12e5017e1808003011a0c1c0b5809300be04241f4805b007a001c00180fb09b6470495b409380be0424183855f000e18b489080291d960fa402d803d000605ac1f9833701f61c4c36083cf10dd017e01e816b0006001c95b862d007a001c0b591450c5a00f422a816b000608a4183855f000e44840148ecb07d2016c32b85890eae460c10d880b101a229444586130c2e17442e6872300be0b8c0a082ab0d4a03ec3898aa080bf00f4003862d0abe44840b581270e3100a6001802906020232014c03d0006157c003862d224205ac18383f30b12000495b898b12da203444587ff0c26176c014898b0ba211540938950807b0c2c1808003011a1114228816b07ee18b402f4003807a001c1c18002811b18b4003816b060e157c140889280b70ab484c40138026003c5cc40598072030201ec307006f0fcc02c4029860e0fcc0fb40078c5a001a006cabf031235e2003c007001a0dec0b58029011a0c2c00382e508a2042c0b5830707e61624000803702c605fc224818680530c1c35780070b3205c2006c30707e6024a003c0070b3200a41f983070d5e003402d83f7002a0a841f4830106560c2c01e405b82d60c1c1f9863b030100a635786bb060e157c014839f058a0ca2003c3f70b320fcc18381f70d760054166800700b60b14014844302d60c2c046805e81ef361c6ea8d931acd001e18383f3002a0a8400381830ccd001e2af8301060e0fcc00a82a105561abc2cc82c705261ba418580070b32157c14986e908ce03dc39c400787be001a02fc30707e616240b18001006e05fc02f416b86160c1c1f9873281ef0fa401e40038abe37a440280030b3d03ce11c822f11b1025e06885ed209645e2016c02d1ce1020606880f2802f130c1ce8017082100de1f984e1055a36f432b858900020fa41ef8daf1d1a36c4212841b1ac236e46d98097189a171c14980f71b6a00dc239816b010209f431487090eda05d41248d4482eb262c2e68b1b131a125458b416b89c20ab41ef8db100020fa47468d611b7a36bc2128db9083636cc07b8db508e600dc62680970b8e0a4c3228d73061e05ac19181751b3505ae27082ad07d23a346b08dbd1b5e106c6d98c4d084a36e404b85c7052615e4032886e806f138415683e91b5e00047468d611b7a10946dc841b1b6603dc6da83df1b62122c01b8d8f082e0c046cd40e5818605ac4e880e51576030c5628a3d122246240f58b0905a6203a0f5c38901860b9a072c0c306ea18fc1bb8b08818701cc10280e513fa0b340618a7481cb01cc1be820513a207ac51e837f16120dec06785ef23fa29d2061c07306fa08140728295147a0dfc58485cf0186088676a85010bc2398a102c37d134208141bd89ea840b07ac51e88ad06fa01cc1bf8ed483d707ac1bd88f483d70df446a807312220dfc48b812f83f228f204cc099024901ce1be837f074601cc1318a3d06f60db4102822b025e245c0f588fc825f08141b6837b06fe04bc53d8abd015606ec222878115c2136c2d4412f874601cc131820504560db41bd8a3d044202ac10e812f088a2ada097ca3d06f60db410283a300e6098c11582210b9e1d24097919a844329840f5c10703d508161bd837f074601cc1318a3d11aa275c11989ad11aa111416489c0825f136c3c04073825e12d4160837b025e0ad4039412f8aee28f4097837b11aa0dfc4e889ad13ae485c446412f86fe29040e886f106f604bc039c073264a27f2039d10f09b60d5425a8249095e005403d8445054a1ebc039412f86f6088451e82e1056604bc102891114ea08b405581ea840b1b740dd920703f211a411b880310ce21a452d85c50b96326c3fe87b110fa08143ee835f0bd60bb429b412f86f60b8437881d104921d9451e82eb12222aec53a822d092e02ac57f821d15ba04bc074860704f60d9a175c37b147a07e495242d38f6a10d2128c3b304a1000e3158002859f18e43e042c9820e0872160c355070600541fb83d2856f0e2400a42b1829e22da157c8a7134509b614d8a0e83bb1d940ee409b8202026a0ded189101a222c40487e5101e20d43cd80ab09ba1d5c2e881bd258e47148b685190c2617a40658b53248a4ca4217400d801a004c13691b28483)) (q (ReplayFast.packedGroup 6 0x1dec3e0804f0c723cbc7d592490222119a00bc03b002e0744155803d1dda05147d482ab1c5a0a847a1837b071221c428082b3089e0422046c56d00630f847ce40178076005c1558e2c802f00ec00780a5007a005c1fa8eed004e02940a280191f4e0f847ce856d1ea20c2c046401787ea3e9c0a28fa9012a221c42588290002058c7768027014a00641f08f9d0ada026421880c705423d0c04285a724d6108c00b8fa1022a0f8c23982bb08be09fc25d87e108221e9c0188012818f0004776833d1f4e3eac369869b06f60e1c2c6811d042626fa04ccfa70ada00041e1842308e211cc7cf8fa10986119c85c830c812b3194776403182ee04fa00cc019050e026200cc2951dda0cf41978481006205ac04a809b02c6074400d81f101fe01ac00c82bf025a1bec7d0403b87d6003e0ab8daf001e031c6de400f801e360201cc2b310e1003e01d8db902ae36bc0078d6100720aac0b3841f1b6500ee00781511ac1003e0c58dbb0aaa055c6d791550f8e1dd4007903307ce36fc000869b20fe0f546d8400f801e10ac6dc400f831636ec0ab8daf0076058c8aa87c70eea15540ae81571b5e159c38983e707aa07946d8907f0d261a1c007418b82ae0fa46d7415d9b7e0f9c059800082af0ed40ae8d81151a36ba07dcdcf1ace108c6ea40cd803e00240c584212001029e0a2871725023caa043c4eb22ae21a443e87b110ce1ff4439874b072a1bfc91a81bb22ea1b7440180a70dfa18e40ab80870112033407d42479f724bb475e4241852e377a10dc6bf00c9071e22781c6833b18b406ec3870201023e31780dc805f086c36f802f011d012688190df0091065e04e80da828b189c8b2814186fe0ab4120411b9566140c69141198aee053c00d81b481c3499c1f5817481bf050c8e0405180a2058a043c399019e021a046c08d0d360a6206bc145164e1e8c7628eed1dfe3b748188140818b1a8c507402f84720312016c19d005e00b202cc271049a157431680050c5e065c32e82ab0446046c1d6827106ae0be406f821f01c20b0c074811900b2035c96b40df8aba19742fe82ab075a0e8418d831f01bd065e227855c81bf091c0cb80de84d72a3479040c1803e4032035c06b018106e603581b881e701ac079408180d6020202cc06b00b101ce0358072818701ac06140e580d60392128c06b04a107be03581ee84cf01ac15240b180d602c2011c06b0045023e035808e84cb01ac26a410780d6041a075c06b01d50276035809c84c301ac2c1424780d61262105c06b0415090e0358610845301ac114424180d6213a11bc06b0f6d051e0358146846701ac2dc422780d60992112c06b054d088e035858e844301ac196421b80d62caa10bc06b16c1081e03588f4840b01ac47141fd80d623520fbc06b11c907ae0358914837f01ac47f416180d623f20acc06b118904be0358910825701ac477411d80d6236a062c06b11ad0246035845480ff3b54120400f800225ec035807f088a243c0078ac3147a084c56c8974801f003c000897b018a01ac487844504de001c935837b06fa415c0768d79151a38b2007c00112f601ac48780c5088a01fc28a83eb0ace40741ea83b922a6004400780910256081c08e412b82c60004675817f0856108c0568db91b66088c1a4411d958628f41098974820b33e42158e8a820301ac17340c186de0b8a030c761002a1d7487382d100c1020e50382a317f101fe227897a80fb114c1c5932a80ef131c16b40358066040403b8b99029e063c0cd81468037006c08e838706fa113c01a807d029e08fc5428a670ea6114c47b806707ea111c5de8a6f155e1f5203ec44f150a299c3a9845300ce254c22381be806b006c08e838706fa114c01a88f9049a041446383f500f900d61fa8447049a006c08e8083070e0df42278067006a3b2c4a88001071605841b48c3c806b006c08e838706fa019c1ad8001006a01fc11d91ef1f8501fe4a58a690f56296201aca710936253200dc01b06fa020c0978ecb023a224c25681588037006c1fa800080370fdc1be8387229e114c097849302b2006c095807e8037114c097849302b210b477080831d960df408e88930c4e111c1c3801b04860fac060846e8037058c0e8801b006200d421d832f09ae35e472983751e12207414881130f9e150c17b8f671c4a455476d4159829e01e40ac412f849a047422784b912f600041c5811d06fa113c229822900ce3b34113851f10da0cb42f287ac823b0e1c1be844f08a61d841c5859d088e12ac00283f507d61d7436986850cae0934114811d025e0dd45228aa70ba62f9419386dd157504be3138aab141d047683d85f90001020e12683f508a6085c5dd837d070e09d402b808303a2189c0f5812f02ca04740f58bbb070e09d4227862705ba0002097c1eb08a6085c5dd838704ea015c1be808303a2113c3138003087604bc634811d03ee305488c411d9dae283c0c8811d02f504be0f5838b08a6085c5dd837d070e453c1618275025d07de0008d7912a104be26d84531dc2113c313806707c204bc000812524d625441ce8284825f3b5c196812f1d9907ae02b859d0ec2067a054c17b0f86283c054816e8383289c0e08a24837f299c47b87d514dd06e647091c111d1061e0a180af0df105660c98158825f089c816410b8ab209aa084c06b05c901f624d800080d7) (ReplayFast.packedGroup 6 0x6c00086c50d260fd4313862d0676001400981750c16130400e8010803718b431380130182001441880090a9e1a4c30583eb00620084008c5951546221a004c0050c4e034a000c44f0026002401280010a02006c00980050c4e002493583e7056d000600980050c4e002493583e70026002401280050c4e49ac00d81d5002200242bf8000804b189c0028039020a3f1a004c01300360024026804f092601942c4844f088e0014313862f004a297c34e8a3f096e3a3c081868505a20b542fc8a0d0666061c11240258026006c004804d009e001431388a300ca113c01584b701de0094329402b800a004c313804d1146006c004804f07ba113c023869309722a2444981d70d1e00ac0cc40478026013400286271146113c51f866d0a020df4004860b008e165444387cf089e00140098627009a228c00d804f147e19b427c861f05ae1bac31786b10dae124c032858900aa447402e87ba80ab00143138295195e1302026c0470012050c2c4801b0026001431383d507ce013434980610022095c289805a809b09cc1f380470012050c2c4844f0036004c0028627147e1a84351804d22a606d401d817d1282056428b887310220b641d3893a8013004c002862700aa0fa4066800900230f9c1f4844f002622ac369869921ce004486d40098026015413982d9000a189c1f48009003601ac2dd8893044e0ac4034406b8c4e004c02a83e907ce030422783d680ab0014313862d02e9013e2c48065000a189c418806104a5013600286271c761b4c5ba40478026189c002801b01b20fa4933860b07ce00c43518047147e1654369888722a61f3c0b684bf048d011e0028627009e362a018c0050c4e03ea00dc01b089e0fd41fb83eb00ce004c002862724d6038441888a30d4628fc34c85008027111c0098389070e0b641fe844f028606e401889a3144e06dc5184013802627aa018d1c1133a04345164027828600fc11980ad055d00960a7823f0435004e14a857d004e0094018862d229e011c00d83f5088e099c34c86d300260e3c180808a808f0a54013857d0c4e001431687c300621a4c01283fd0c16005455f84930b2a21fc44290470f1a0f7462b804721160f9c00e806d0286061c05781d303520152018c025006215f414a8015000a0494313862d0f8628fc227869d00ba020c0a1838b0ca6074a018c57d004a0014092862707ea0fdc3e18253141d00962be80050c4e182c31687c3009a0fd41f0817305ea0fac62b8025034e06540bd856d08664d24018404d809a15f43138005004e0a5410c84470c5a2afc8a782b30f8618bc30583071002462c0b7806b068a07b418d83c7063a132c0eb897b0172283a035c57d0c4e001414a8027229e0acc31687c30c162afc1838801231605bc161830503220be402684470c5e187c1ab902702ee093462b83f100d606ac73e84c9013e1cac0f9406b8c4e00140418295141e00c465580b11be901362be8627000a009c14a8219088e18b455f914f05661f0c3058693060a0c1c1a983470322020c40085ab231605bc8138c570ada144c2c6888511061e9c40d887b176206cc0bd86db07ce04c45078313017605fc0268250804f0a5416a88330c5a0dfc2be8295000a04942278027002a01763138005157e1f0c30583e707ba10ec62b8231028606440fd81d2804f15f431380050c5a1f0c092876907ea0fac50786a3004e015c0cf8a3e804f189c00287c3141e1a8c01384e5147d00fe0df88a7025d00160028059007d001602c800480ab14845134005800a0eac1be82ab002a0f9c032844f088e18bc1d58493229e0b0c02e81db00d60154853839f064a0e82035c22900fa02941108ecd0292147c040887314421cc451a405d8556085c1118447002a0f9c032861f0c5e0eac03e827706c614e40a680551126053c1b880b480ab0aac00a83e70c4e05440e740539f522a3477a404f9aba108c6c2403b9bd617d475a403989b6041467c84211f6d00d633680a68063020c34d8a0e805713140474027804a02a200cc00f007e003c0ef800f07c2006404883f5004e11fc05b819703d1009e02e863a8033003c00c80130c762eec3e8909500aa014c122838103ce082c396852a80330ad41384017801e0fdc01d800f002e009c7cf80311c5a0064776833d1f4e00d41f081631f3a00ac01c8f2f009e05e415980db007f006c0ef4039806a2eec14d83f51e8600e48a78121249100e60b1802b056619bc43240318132009e00b803b001e009c7a1803107b238b400c803901da081a01cc01b01b500c60a28fa907b238b401c8eec804f005c93480170076003c03583d91c5a3d8c0a28fa900323bb419e8fa701361f143e6808d014240c482083d91c5a009c01f8163022600c47a180850b4e326c159842b012902863f68643023e11641ac90f11e8500fe3f683d91c5a00fc159828f1e86169c18582cf1f5500fe01388711e862fb487880a11e5e0d6407c811f007e08047d0403197da0a3c79782b301aa00c204dc1451f524554776406b8076005c00780191dda0cf47cf80991c5a01ac7a1809b04b600ac063409b807638b400b87c501362eda063c03502c5026e01d800f002e006400d904110ca0acc16f406b9ec63bb419e816b0136058c0e8801b00d600ac08982b3057a035a04cc03b028a408204acfa11f4a0f842618f9d0ada))) (q (q (ReplayFast.packedGroup 6 0x21601e82cd00d9013e042806d009e28fc039837d06f6006c01b814512b6080c0838e5d075a023400b8014810b01b41278037038d01b649f8a23046a0174036806b00e60e1c4fb406d83ee24fc511823500e600fc8c1880f010a01b44d44085944624fc11a805c80db050c5e54057859a00f2029c06b00ae014a031c00d03c1015e01f805700da018c525405780ce02ac03681d1007e3b5426f4053801a015a023c5cd045e024a01ec01d06f6006a011c3f307ee0054026801d05560fdc023800b002a0a840018cd10b32008c03a834080470fdc00a82a10006334404381450b360fa402380230e4e17041fe800b030601cc1668a230b12014c01e8b3903c604cc3a681890109014e0018cd1010e05142cd83e907ee008c39385c10016060c0398015059a0a542c48525080a0f24165821f039a014c01a85cd007d011e1fb8015059a11141fb8015070e0e245118ed52382011a042c03f02b2025c49e4083944600fc0dc8757222a268c040c1c9143101de01b801a80c327dc1668a02807709ac7f14037801a27ac25884b306e60e1c1668a2300e603ac01d880910fa00fc520814305b6285a013c1bb0e9213ac042400d852a004c1b6837f007e009c01b80770256124c2ea80ab00c200344fe40618a2a018203bc37d135100de1be8493007e173c01b89b503fa186411d89fd0efe00344e040378b9e46bc4578160804f00dc013807700c600fa03bc037004e2b1a031c5cf011e04ba013c0270456018c01f81f7015608741ff406380e62902013c4b3004d00de1be89a0804f0a54040400d801a0a5436490f10cf90036048800d004e022c01b811707ce009e013807703c1009e14a829b0026009c32b808b07ee0262013c00d052a018c009804f004e0244045808300061f0c04a8a3f07ea0312031c08b00ee009c048800d052a018c0ff81f50101024603982950ee501de045829506620aa400d82bd0129018e013814501160c2c0414057875a0782013c29504e9003602b933b00ae002c2208037087e009c1f08063028a022c14a8095141e0cc40068081036a028c0a54057806e0a5400585b1003500de14a801301360a5401b807700ae2fb41fa830b052a004c1d6809100360b141d883af03ea020408781af041a057c20985390e060dc203bc057052a004c01b800301222fb41d6801507b209b404a82530f85015e14a8013006e000c1328077075a005402b819e80ef0a54009804f006e19b400d82c501222fb403b809f03a60df476a409f852a026e1be8bb6806f022c14a8013052a2fb401b8099852a02441d88083012a1f0c34e833106fa0dfc51f834b22860a5404887c3204e440c62b8abf0ada041c10185131c0d00de14a8bed012202541988036812b0a541048012812305043b9408b852a022c5db408f8e9213b412f8895116a4602046c6a30d3e39940018e6881030204045c37d0025021604281391179021e87380030fc502168ab88690f6208ec043813b226501be00b800e80db0a54036404584d20114037401f803e3c8a040c03f129e056449381bd04c501f60188127003901ce1c4806d86fe004a025c0bd0da6019c0f5806d14f2012c05780f080db07ac01f838906f60e1c5878ac9237e275200cc01707ea00641f5806d0d3e1a8c5a98fe680db01b434e8b531fbd01b65a98fda80330fd413c40178032019c5a980168033019c03680191bed01b60a2806708d6005a035c2950025018601f8ae1161220e4095405b8c6e0612025c5d1007d012611c917f074900d6095803f159649f4570402f807e046402d8049005e01843aa806b0cda00d4383870d0d32334426d804b0b12166c18c81b9196a2fc44c4899d14421c7c2f788ad13f2279c107837907fa10240e08a1480d704640248ed500b628b408c804923820182024c05b02321114024812b146a03444d4803f145a1d5c09580ad2341012609e910f0ec6092c33687070d32334402583f7009215a4034c02b0039018601f802f025e289c4d18a4b006a136c8c18bcb101d016e08c805b00c22672032c99d01be268a02dc05b235a04340df405b80b6289c030c11900b600bc02ec03f028605c202dc119007e111402d899f040a46fc510405b8232017401f85ed00b5017601f85ed0e9206fc4ce80d1045a02b48af405b807e173401f91b1233e07f2000c00101b9015600080f2809f0004039404d8002030a023c00101c900fe0008a3c807700040ec4039800202fa018c00102a500ae0008260804f00041214025800208da010c00123d9007600081088037000406d401380020402008c29d0ada1524254854118be1f12005c0010121002606780cb19250016070869b14bd0006000800506a60eb41988a3f088e113c0a1803f0012009c057838713d5002601f8009146204a451340098ea2229c28e80d1144100162278009000a124c316800b26621cba005c30700010026002844f0afd001600083ad0026189c0028009000220c437088a30a420cc4269400987ce002c0bb8001075a18b41988013000a189c06080090a9e0fac0188345060e0be492283f11c7609343e28011089e009a008c0050c4e39747268e271c8e169431c90270f8215bc708400b80020eb4008862d00260014313835705ea0c1418382f9061e0f9c0608009006200ec71d92450f8a1fb46a08e2700163e4a008c01b07ce) (ReplayFast.packedGroup 5 0x24007830d0002009c0a78025002600541b6837f092601dc014c00d0406293a012c37306f600940078009061a124c013814f026e050c2598082804b003c004830d03de00fc1c48027029e1b4c1468a3f004a046c2e680e680130c140138177007e0cc4000800907d20c1c016816504b20d141a9834f0f8a01ac511801d0026067402c8373208225b415982a116a6202c403802f00410026013800100120d141a7801d002600641fd9027005100be3fa802e805300048cb802b024e181404e824b0cfd0066013834f0031002618383e70002009c1a78013070e0074159803f06a628fc3a78a2300d60d140bb83310216095402c82a107120dcc3e287cb12da410443d880b100e1fd4017802901ee009407a80091b2a36640598d708017009c25b800a8067288c76a806503724704040402f89120e4c51f81a524ea010402182392442022450281bb1335006600c8a228053003c00082411bba36ac6238dd4801f0bfc17c800100360f9c0074019807e009c249833103ee12cc2c08a3a802301fc511400f85fe0c0400780590022003c00081808023003c155800d13d5003e17c800f0002018c546400f828a000400d83f302ca00040168259001e0f7400c816504b21f1c3ba87cd0f1a1f148238fa91f5638b47ce92c90846004402d866880331f2c43d87cd0f1a00647528b431f99003e000800f1b9a372407e83dd1b8100866b18dcb1936364200dc1b5004d006624680e300a200a2005c37b005d00061f58001004e063c0cd814f0016051c0198079003600840a281c5186a0dfc15c81cb09fe228a005c37b0002009c0d181a102460fdc03c8145005e28fc0e2830b02d100060008027007a01e403d834307ee0fac1f08019001601cc15a81c300a600160338485147e0aa4183800500ce0cc41a78a23028600f403c807b00d606540d382a9062e3b9c208821507de04d406484c30092009401d405380f201ec0ca81a7035a0aa441881e3062e3b9c2088215098604d200cc0e90b620fbc0e58283031900061f5800107ea019c03783f7004e01ec03c80210036064c0a2824906fe0d941018019147e2d4c7ee86a31fc900660a2826708c20a240ee400180020dec039806700de0fd401382b504962ef401f802f1446383c11391bf1b2d00061fb8019004e01ec819802707ea0dec01783f700ce01bc51f800103be0f8414a8a23066a01e402983d70d4611c411e8a8d1f9a165c79a405387ea0bea027c3a512da0152013c02713420df4036402780e6009c027812b00a600fc525806d117e0182013c04f00da009c1bd812f007e07e41034027809e01b449f803f00a602144f880272549)) (q (ReplayFast.packedGroup 4 0xe1c304400987ea288c00b806704962ef41138e0f074e203c3cd8518800b004c1c480030026002c002830b0012004c1c3801d006e1822004c0030035001600e8005006e004c5118039070e0dcc004813700650026001801d006e124c18682e9002100160008003017a28fa001c0190002003c0018485006228fc0028f1b00023c6401f858b25e6003c00e82b305f20c1c02c82a11dca084478e8ed10c7233f2002c00f0006016400780310712056c004807d07d60012004c00f02b601641838485147e007422682c30a7e0fbc000807900f60634004801e801f0d3c0134003860a000a004c00104221a6c02f8f268007004c1c380270556406c00e82b306a628fc1a282f9060e0e2415080030c120cc4511804f101a222c40587f5003a0acc01f8757232e05dc0d881550012488412e80450056179c30b4009807e284c023899a800700046ae8d8d01ee362c6c48d7f0fbe35f2000c1450002009400484e1001e00240128003061a0e241c3837b144600041f481ef1886059414a825b0f8a4104150803d056600a45a98020805300fc3ab802702ee069493a80410472017407391a0804b009418580090002009c0da8493005a004c03b836d06fe0df4014402d80120dec51183870712000401381b5092600fc0a1911503fe292c02389a2804b) (q (ReplayFast.packedGroup 3 0xfdc003800d00160dfc00b800f028a28fc00286a300020022002c00d028a0004002400f809a001a000c0010405002e0008014800f0004009400393d600061bd800307ee009c003800b05fe0e241c3800307d20aac01182ad001e44ac3c38000801f15ec03a86088017009c001800707e606d2003c3ad00060fdc182838700060fcc0139197068a000c51183310b120a841c4804f101a222c003807104961822003c03f001601a401a85e72069000e02b82ad00050006000800680171b2401e400980023c8a002c0011e35000e0098027000200141fa800300120c2c0254009800600140058a23070e0e2401c80090712) (ReplayFast.packedGroup 0 0xe0eb4001800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29196 : (runProg 6 (evenMask 217) (s29196,get4 s29196 0) p29196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h82 h84 h88 h90 h94 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4225 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4226 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4227 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4228 u20 20) u42 42) u84 84) u106 106)
  have u38 := (R (R (R (R (R Z5278 u20 20) u42 42) u84 84) u102 102) u106 106)
  have good : Claims4 f s29196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7815,(R u1 Z3 1)⟩,⟨(R u15 Z728 15),(R (R Z5220 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1874 38),(R Z6194 u82 82),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2847 127),(R Z6912 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨(R Z1048 u17 17),Z5408,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2229,Z6411,Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z7080,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4854,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z5845 u42 42) u106 106),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6608,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3209,(R Z7255 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z581,(R (R Z5039 u42 42) u106 106),Z581,Z581⟩,⟨(R u94 Z1540 94),Z6050,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2634 113),(R Z6752 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,Z7607,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z752 79),(R (R Z5260 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1933 38),(R Z6223 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u104 Z2897 104),Z6943,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u88 Z1104 88) 94),Z5508,(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨(R Z2265 u42 42),Z6474,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3089,Z7129,Z3089,Z3089⟩⟩,⟨⟨Z429,Z4900,Z429,Z429⟩,⟨Z1381,Z5870,Z1381,Z1381⟩,⟨(R u104 Z2491 104),Z6663,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3239 63),(R Z7288 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z605,(R (R (R (R Z5066 u20 20) u42 42) u84 84) u106 106),Z605,Z605⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6087,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z6810,Z2700,Z2700⟩,⟨Z3405,Z7646,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5297 u20 20) u42 42) u84 84) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2010 104),Z6260,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2930 49),Z6998,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3886,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 Z1159 88),Z5731,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2319,Z6548,Z2319,Z2319⟩,⟨Z3111,Z7172,Z3111,Z3111⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4933 u20 20) u84 84),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5968,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2531 113),Z6692,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z7418,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5165 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1785,Z6112,Z1785,Z1785⟩,⟨Z2750,Z6839,Z2750,Z2750⟩,⟨Z3465,Z7680,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z935,(R (R Z5356 u42 42) u106 106),Z935,Z935⟩,⟨(R (R Z2107 u33 33) u42 42),Z6310,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7031,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4773 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5822 u42 42) u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2352,Z6572,Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R Z7219 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4964,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1471 u30 30),Z6014,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2570 113),Z6719,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),Z7488,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5193 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6152,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2803 u102 102),(R Z6884 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3524,Z7763,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7843,(R u1 Z12 1)⟩,⟨(R u15 Z739 15),(R (R Z5239 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,(R Z6199 u82 82),Z1911,Z1911⟩,⟨Z2855,(R Z6916 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z207 1),Z3813,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1065,Z5415,Z1065,Z1065⟩,⟨Z2236,Z6436,Z2236,Z2236⟩,⟨(R u127 Z3057 127),Z7101,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4879,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1330 90),(R (R Z5849 u42 42) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6615,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R Z7267 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z585,Z5043,Z585,Z585⟩,⟨(R u94 (R u90 Z1544 90) 94),Z6062,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨Z2647,(R Z6761 u82 82),Z2647,Z2647⟩,⟨Z3353,Z7619,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z758,(R (R Z5265 u20 20) u84 84),Z758,Z758⟩,⟨(R u38 Z1943 38),(R Z6228 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u104 Z2902 104),Z6968,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u38 Z251 38),Z3863,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u94 Z1111 94),Z5605,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2275,Z6480,Z2275,Z2275⟩,⟨Z3095,Z7136,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z441 65),Z4915,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5891,Z1389,Z1389⟩,⟨(R u104 Z2498 104),Z6674,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3248 127),Z7298,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z609,(R (R Z5072 u20 20) u84 84),Z609,Z609⟩,⟨(R Z1629 u30 30),Z6091,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2713 49),Z6815,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3420,Z7650,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3704,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z790 79),(R (R Z5308 u20 20) u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6272,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2946 113),Z7006,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z4740,Z300,Z300⟩,⟨Z1168,(R (R Z5736 u42 42) u106 106),Z1168,Z1168⟩,⟨Z2330,Z6556,Z2330,Z2330⟩,⟨Z3115,(R Z7190 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z486,Z4939,Z486,Z486⟩,⟨Z1426,Z5990,Z1426,Z1426⟩,⟨(R u49 Z2542 49),Z6700,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z7432,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5169,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6123,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u38 Z2763 38),Z6845,(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3491,Z7685,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3759,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z940 u17 17) u20 20),Z5371,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6316,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u90 Z2998 90),Z7036,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4780 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,Z5828,Z1235,Z1235⟩,⟨(R u38 Z2363 38),Z6583,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3162 127),(R Z7224 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4998,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1482 94),Z6020,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2593 u82 82),Z6727,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3299 127),Z7588,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z5200 u20 20) u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6160,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z2808 63),Z6893,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3540,Z7768,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7849,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R (R Z5245 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6210 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2881 u24 24),Z6927,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u81 81),Z5441,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2241,Z6442,Z2241,Z2241⟩,⟨Z3068,Z7108,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4885 u42 42) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1343,Z5853,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6620,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3221 94),(R Z7271 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z594,Z5052,Z594,Z594⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R (R Z2670 u20 20) u36 36),Z6783,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3375,Z7624,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z762 15),(R (R Z5288 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z6242,Z1977,Z1977⟩,⟨Z2912,Z6977,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z267 38),Z3874,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u94 Z1122 94),Z5650,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u100 Z2285 100),Z6534,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3100,Z7150,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z450 65),Z4920,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨(R u49 Z2514 49),Z6679,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z7338,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z613,Z5116,Z613,Z613⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6096,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2731 113),Z6820,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,Z7662,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z113,Z3722,Z113,Z113⟩,⟨Z810,(R (R Z5312 u20 20) u84 84),Z810,Z810⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6280,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2955 113),Z7013,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4757,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1212 88),Z5749,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2342,Z6562,Z2342,Z2342⟩,⟨Z3120,(R Z7197 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R u90 Z499 90),Z4946,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1433 90),Z5996,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2546 49),Z6706,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z7459,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,(R (R Z5174 u42 42) u106 106),Z671,Z671⟩,⟨Z1808,Z6135,Z1808,Z1808⟩,⟨(R u38 Z2769 38),Z6860,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3498,Z7744,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3763,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z964 u81 81) u84 84),Z5395,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2189,Z6336,Z2189,Z2189⟩,⟨(R u90 Z3009 90),(R Z7043 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4788,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5834,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2377,Z6591,Z2377,Z2377⟩,⟨Z3177,(R Z7234 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z5009,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1530 94),Z6027,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2606 49),Z6733,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3318,Z7593,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z5204 u20 20) u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u100 Z1860 100),Z6168,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2820 63),Z6900,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3560,Z7792,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3637,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z748 79),(R (R Z5254 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1929 38),(R Z6218 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6936,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1083,Z5495,Z1083,Z1083⟩,⟨Z2252,Z6459,Z2252,Z2252⟩,⟨Z3084,Z7114,Z3084,Z3084⟩⟩,⟨⟨(R u1 Z421 1),Z4890,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1366,Z5860,Z1366,Z1366⟩,⟨(R Z2476 u40 40),Z6628,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3233 63),(R Z7284 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z601,(R (R Z5057 u20 20) u84 84),Z601,Z601⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6080,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2681 100),Z6792,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3395,Z7629,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z766 15),(R (R (R (R Z5293 u20 20) u42 42) u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2004 104),Z6254,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),Z6981,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z3880,Z284,Z284⟩,⟨(R Z1153 u24 24),Z5684,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2291 u106 106),Z6539,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3107,Z7167,Z3107,Z3107⟩⟩,⟨⟨Z460,(R (R Z4925 u20 20) u84 84),Z460,Z460⟩,⟨Z1413,Z5960,Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z6684,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z7368,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z617,(R (R Z5141 u42 42) u106 106),Z617,Z617⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R Z6103 u82 82),(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2739 113),Z6825,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,Z7673,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3730,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),Z5341,(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨Z2095,Z6288,Z2095,Z2095⟩,⟨(R Z2986 u42 42),Z7027,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4765,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1223 88),(R (R Z5817 u42 42) u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2347,Z6567,Z2347,Z2347⟩,⟨Z3124,(R Z7201 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z517 15),Z4955,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z6006,Z1447,Z1447⟩,⟨(R u49 Z2550 49),Z6712,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z7482,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z694 u30 30),Z5179,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1847 100),Z6147,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2794,Z6879,Z2794,Z2794⟩,⟨Z3506,Z7759,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3769,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z969 u81 81),(R (R Z5401 u42 42) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2212,Z6347,Z2212,Z2212⟩,⟨(R u63 Z3031 63),(R Z7052 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z380,Z4797,Z380,Z380⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5840 u42 42) u106 106),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6596,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3198,(R Z7249 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z573,Z5032,Z573,Z573⟩,⟨(R u94 Z1535 94),(R Z6035 u82 82),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2622 113),Z6746,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,Z7600,Z3324,Z3324⟩⟩,⟨⟨Z715,(R (R Z5211 u20 20) u84 84),Z715,Z715⟩,⟨(R u100 Z1864 100),(R Z6174 u82 82),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z2837 127),(R Z6907 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3579,Z7810,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7816,(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R (R Z5221 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1875 38),(R Z6195 u82 82),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2849 127),(R Z6913 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3797,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1053,Z5412,Z1053,Z1053⟩,⟨Z2230,Z6412,Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z7081,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4855,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1324 90),(R (R Z5846 u42 42) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2401,Z6610,Z2401,Z2401⟩,⟨(R u94 Z3210 94),(R Z7256 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z582,(R (R Z5040 u42 42) u106 106),Z582,Z582⟩,⟨(R u94 Z1541 94),Z6052,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2635 113),(R Z6754 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3342,Z7609,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z753 79),(R (R (R (R Z5261 u20 20) u42 42) u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1934 38),(R Z6224 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u88 Z2898 88),Z6945,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R u88 Z1105 88),(R (R Z5591 u42 42) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6475,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3091,Z7132,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4904 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z5872,Z1382,Z1382⟩,⟨(R u104 Z2494 104),Z6664,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3241 63),(R Z7290 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z606,(R (R Z5069 u20 20) u84 84),Z606,Z606⟩,⟨Z1606,Z6088,Z1606,Z1606⟩,⟨(R u49 Z2705 49),Z6812,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3412,Z7647,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3699,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z787 79),(R (R Z5300 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2029,Z6262,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6999,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4733,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1161 88),(R (R Z5732 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2326,Z6550,Z2326,Z2326⟩,⟨Z3112,(R Z7173 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4934 u20 20) u84 84),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1421 90),Z5970,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2534 113),Z6695,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),Z7424,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5166,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6117,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2753,Z6840,Z2753,Z2753⟩,⟨Z3467,Z7681,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z5365,Z936,Z936⟩,⟨(R (R Z2108 u33 33) u42 42),Z6311,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7032,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4776 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 Z1232 88),Z5823,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u38 Z2357 38),Z6579,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3152 127),(R Z7221 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4987,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1478 94),Z6015,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2572 113),Z6721,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),Z7568,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z704,(R (R Z5195 u20 20) u84 84),Z704,Z704⟩,⟨(R u100 Z1853 100),Z6155,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2804 u102 102),Z6886,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3525,Z7764,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3616,Z7844,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z741 15),(R (R (R (R Z5240 u20 20) u42 42) u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,(R Z6200 u82 82),Z1912,Z1912⟩,⟨Z2859,Z6917,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z211 1),Z3823,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1070 u81 81),Z5417,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2237,Z6437,Z2237,Z2237⟩,⟨(R u127 Z3061 127),Z7102,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4880,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5850 u42 42) u106 106),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6616,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3218 94),(R Z7268 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z588,Z5044,Z588,Z588⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6063,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2652,(R Z6762 u82 82),Z2652,Z2652⟩,⟨Z3355,Z7620,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R (R Z5266 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1944 38),(R Z6230 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u88 Z2903 88),Z6969,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨(R u94 (R u88 Z1116 88) 94),Z5607,(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨(R u100 Z2276 100),Z6482,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3096,Z7144,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z446 65),Z4916,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5915,Z1390,Z1390⟩,⟨Z2503,Z6675,Z2503,Z2503⟩,⟨(R u127 Z3249 127),Z7305,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z610,Z5077,Z610,Z610⟩,⟨(R (R Z1630 u24 24) u30 30),Z6092,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2718 49),Z6816,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3434,Z7651,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3706,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u79 Z791 79),(R (R Z5309 u20 20) u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2065 104),Z6274,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),Z7007,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4744 u42 42) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1181,(R (R Z5737 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2338,Z6558,Z2338,Z2338⟩,⟨Z3116,(R Z7192 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u90 Z488 90),Z4941,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1427,Z5991,Z1427,Z1427⟩,⟨(R u49 Z2543 49),Z6702,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z7448,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5170,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1791 u33 33),Z6130,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2764,Z6846,Z2764,Z2764⟩,⟨Z3493,Z7687,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3760,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z941 u17 17) u20 20),Z5391,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6328,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3002,(R Z7038 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z353,(R (R Z4781 u20 20) u84 84),Z353,Z353⟩,⟨Z1247,Z5829,Z1247,Z1247⟩,⟨Z2364,Z6584,Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R Z7226 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5005 u42 42) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,Z6022,Z1499,Z1499⟩,⟨Z2594,Z6728,Z2594,Z2594⟩,⟨(R u127 Z3300 127),Z7589,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z708,(R (R (R (R Z5201 u20 20) u42 42) u84 84) u106 106),Z708,Z708⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6163,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2811 63),Z6896,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3542,Z7773,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7850,(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R (R Z5246 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6211 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6929,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),Z5451,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2242,Z6444,Z2242,Z2242⟩,⟨Z3071,Z7109,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4886 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1345,Z5854,Z1345,Z1345⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6623,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3222 94),(R Z7280 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z595,Z5053,Z595,Z595⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6071,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6788,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3378,Z7625,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),(R (R Z5290 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,Z6244,Z1990,Z1990⟩,⟨(R u49 Z2914 49),Z6978,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1129,(R (R Z5656 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u100 Z2286 100),Z6535,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3101,Z7151,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4921 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5955,Z1400,Z1400⟩,⟨(R u49 Z2515 49),Z6680,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z7357,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z614,(R (R Z5120 u42 42) u106 106),Z614,Z614⟩,⟨(R u88 Z1649 88),Z6098,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2732 113),Z6821,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3455,Z7663,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z885 u17 17) u20 20) u26 26),Z5315,(R (R (R Z885 u17 17) u20 20) u26 26),(R (R (R Z885 u17 17) u20 20) u26 26)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6282,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2956 113),Z7014,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4760,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 Z1216 88),Z5750,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2343,Z6563,Z2343,Z2343⟩,⟨Z3121,(R Z7198 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R Z507 u106 106),Z4948,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1436 90),Z5998,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2547 49),Z6707,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z7465,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,(R (R Z5175 u42 42) u106 106),Z676,Z676⟩,⟨(R Z1817 u97 97),Z6136,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u38 Z2773 38),Z6861,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3500,Z7745,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3764,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5397 u42 42) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2191,Z6339,Z2191,Z2191⟩,⟨(R Z3012 u106 106),(R Z7048 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4791,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5836,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2378,Z6592,Z2378,Z2378⟩,⟨Z3182,(R Z7235 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z557 79),Z5011,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z6031,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2609 49),Z6735,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3319,Z7594,Z3319,Z3319⟩⟩,⟨⟨Z712,(R (R Z5205 u20 20) u84 84),Z712,Z712⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z6170 u82 82),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z2824 63),(R Z6901 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3561,Z7805,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R u79 Z749 79),(R (R Z5255 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1930 38),(R Z6219 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u104 Z2888 104),Z6937,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1086,Z5497,Z1086,Z1086⟩,⟨Z2261,Z6460,Z2261,Z2261⟩,⟨Z3085,Z7115,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z423 1),Z4894,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1375,Z5862,Z1375,Z1375⟩,⟨Z2477,Z6654,Z2477,Z2477⟩,⟨(R u63 Z3234 63),(R Z7285 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z602,(R (R Z5060 u20 20) u84 84),Z602,Z602⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6082,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2687 100),Z6806,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3397,Z7631,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z767 15),(R (R (R (R Z5294 u20 20) u42 42) u84 84) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2006 104),Z6255,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2926 49),Z6993,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨(R Z1154 u24 24),(R (R Z5689 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,⟨Z3108,Z7169,Z3108,Z3108⟩⟩,⟨⟨Z470,(R (R Z4926 u20 20) u84 84),Z470,Z470⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5962 u82 82),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z6686,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z7374,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5144,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R Z6104 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6826,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3462,Z7676,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3732,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z889 u17 17) u26 26),(R (R Z5345 u42 42) u106 106),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2099,Z6290,Z2099,Z2099⟩,⟨(R Z2987 u26 26),Z7028,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4766,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 Z1228 88),(R (R Z5818 u42 42) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2348,Z6568,Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R Z7215 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4959 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,Z6007,Z1464,Z1464⟩,⟨(R u49 Z2551 49),Z6713,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),Z7483,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z695 u30 30),Z5187,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1848 100),Z6148,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2800 u102 102),Z6880,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3517,Z7760,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3773,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1023,(R (R Z5402 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2214,Z6348,Z2214,Z2214⟩,⟨(R u63 Z3036 63),Z7067,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4831 u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1317 90),(R (R Z5841 u42 42) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6599,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3199 u30 30),(R Z7252 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z577,(R (R Z5036 u42 42) u106 106),Z577,Z577⟩,⟨(R u94 (R u90 Z1537 90) 94),Z6038,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2624 113),Z6747,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,Z7601,Z3325,Z3325⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z5214 u20 20) u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1868 100),(R Z6182 u82 82),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z2840 127),(R Z6908 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3585,Z7811,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z7817,(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R (R Z5235 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1886,(R Z6196 u82 82),Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R Z6914 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,Z5413,Z1063,Z1063⟩,⟨Z2231,Z6414,Z2231,Z2231⟩,⟨(R u127 Z3051 127),Z7098,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4858,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5847 u42 42) u106 106),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6611,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3212 94),(R Z7262 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z583,(R (R Z5041 u42 42) u106 106),Z583,Z583⟩,⟨(R u94 Z1542 94),Z6054,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2636 113),(R Z6756 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3351,Z7611,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),(R (R Z5263 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1941 38),(R Z6226 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u104 Z2899 104),Z6959,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R u88 Z1106 88),(R (R Z5601 u42 42) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2267 u36 36),Z6476,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3093,Z7134,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),Z4910,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,Z5882,Z1387,Z1387⟩,⟨(R u104 Z2495 104),Z6667,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3244 63),(R Z7291 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z607,(R (R Z5070 u20 20) u84 84),Z607,Z607⟩,⟨(R (R Z1627 u24 24) u30 30),Z6089,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),Z6813,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3417,Z7648,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z788 79),(R (R Z5302 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6264,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2940 113),Z7000,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4734 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 Z1162 88),(R (R Z5734 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2327,Z6551,Z2327,Z2327⟩,⟨Z3113,(R Z7178 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4935 u20 20) u84 84),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1423 90),Z5978,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6696,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3263 127),Z7429,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5167,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6119,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2755,Z6843,Z2755,Z2755⟩,⟨Z3488,Z7682,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨Z937,(R (R Z5366 u42 42) u106 106),Z937,Z937⟩,⟨(R Z2109 u33 33),Z6314,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2992,Z7034,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z4777 u20 20) u42 42) u84 84) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5824,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z7222 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4988,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1479 94),Z6016,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2573 113),Z6723,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3297 127),Z7573,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z5196 u20 20) u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1854 100),Z6156,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2805 u102 102),Z6889,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3528,Z7766,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z7846,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R (R Z5243 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1917,(R Z6202 u82 82),Z1917,Z1917⟩,⟨Z2860,Z6920,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z212 1),Z3826,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1071 u81 81),Z5432,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2238,Z6438,Z2238,Z2238⟩,⟨(R u127 Z3062 127),Z7103,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4882,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5851 u42 42) u106 106),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6618,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3219 94),(R Z7269 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z590,Z5046,Z590,Z590⟩,⟨(R u94 Z1546 94),Z6064,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2668 u36 36),(R Z6763 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3357,Z7622,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z760 15),(R (R Z5267 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6231 u82 82),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6972,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u38 Z262 38),Z3868,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u94 (R u88 Z1117 88) 94),(R (R Z5635 u42 42) u106 106),(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨(R u100 Z2277 100),Z6484,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3097,Z7147,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z447 65),Z4917,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5935,Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6676,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z7322,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z611,(R (R Z5081 u42 42) u106 106),Z611,Z611⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6093,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2719 49),Z6817,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,Z7655,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z793 79),(R (R Z5310 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2066 104),Z6276,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2952 113),Z7011,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4747,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1210 88),Z5739,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2339,Z6559,Z2339,Z2339⟩,⟨Z3118,(R Z7193 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z496,Z4944,Z496,Z496⟩,⟨Z1430,Z5994,Z1430,Z1430⟩,⟨(R u49 Z2544 49),Z6703,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z7451,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5171,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1796 100),Z6131,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u38 Z2767 38),Z6847,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3495,Z7738,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3761,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z960,Z5392,Z960,Z960⟩,⟨(R (R Z2134 u97 97) u106 106),Z6330,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u90 Z3004 90),(R Z7040 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z354,(R (R Z4782 u20 20) u84 84),Z354,Z354⟩,⟨Z1248,Z5831,Z1248,Z1248⟩,⟨(R u38 Z2368 38),Z6587,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3166 127),(R Z7228 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5006,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6023,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2597 49),Z6729,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3316,Z7591,Z3316,Z3316⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z5202 u20 20) u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1858 100),Z6164,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2814 63),Z6898,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,Z7789,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7852,(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R (R Z5247 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6214 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6930,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,Z5462,Z1076,Z1076⟩,⟨Z2248,Z6454,Z2248,Z2248⟩,⟨Z3073,Z7110,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4887 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,Z5857,Z1356,Z1356⟩,⟨Z2454,Z6624,Z2454,Z2454⟩,⟨(R u94 Z3223 94),(R Z7281 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z599,Z5054,Z599,Z599⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6072,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6790,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3392,Z7626,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z764 15),(R (R Z5291 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2001 u40 40),Z6246,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2917 49),Z6979,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z275,Z3878,Z275,Z275⟩,⟨Z1141,Z5661,Z1141,Z1141⟩,⟨Z2287,Z6536,Z2287,Z2287⟩,⟨Z3105,Z7165,Z3105,Z3105⟩⟩,⟨⟨Z455,(R (R Z4922 u20 20) u84 84),Z455,Z455⟩,⟨Z1401,Z5956,Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z6682,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z7359,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z615,(R (R Z5131 u42 42) u106 106),Z615,Z615⟩,⟨Z1712,Z6099,Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z6823,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,Z7664,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z886 u17 17) u20 20) u26 26),Z5316,(R (R (R Z886 u17 17) u20 20) u26 26),(R (R (R Z886 u17 17) u20 20) u26 26)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6283,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2958 113),Z7015,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4761 u42 42) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u88 Z1217 88),Z5751,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2344,Z6564,Z2344,Z2344⟩,⟨Z3122,(R Z7199 u82 82),Z3122,Z3122⟩⟩,⟨⟨Z512,Z4950,Z512,Z512⟩,⟨Z1439,Z5999,Z1439,Z1439⟩,⟨(R u49 Z2548 49),Z6708,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),Z7480,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z682,(R (R Z5176 u42 42) u106 106),Z682,Z682⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6139,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2775,Z6876,Z2775,Z2775⟩,⟨Z3503,Z7746,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z172,Z3765,Z172,Z172⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5399 u42 42) u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2198,Z6340,Z2198,Z2198⟩,⟨(R u63 Z3024 63),(R Z7050 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4792 u42 42) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1264 90),(R (R Z5838 u42 42) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2384,Z6594,Z2384,Z2384⟩,⟨Z3188,(R Z7236 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z562,(R (R Z5029 u42 42) u106 106),Z562,Z562⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6032,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2610 49),Z6736,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,Z7596,Z3320,Z3320⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z5206 u20 20) u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6171 u82 82),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z2826 63),(R Z6904 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3575,Z7808,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),(R (R Z5256 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1931 38),(R Z6220 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u88 Z2892 88),Z6941,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z5504,Z1095,Z1095⟩,⟨(R (R Z2263 u36 36) u42 42),Z6464,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3086,Z7116,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),Z4898,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1376,Z5863,Z1376,Z1376⟩,⟨(R Z2478 u40 40),Z6655,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3235 63),(R Z7286 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z603,(R (R Z5062 u20 20) u84 84),Z603,Z603⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6083,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2690 100),Z6808,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3399,Z7643,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3686,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z768 15),(R (R (R (R Z5295 u20 20) u42 42) u84 84) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2007 104),Z6256,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2927 49),Z6996,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z294,Z3884,Z294,Z294⟩,⟨(R u88 Z1156 88),(R (R Z5692 u42 42) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2300,Z6546,Z2300,Z2300⟩,⟨Z3109,Z7170,Z3109,Z3109⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4929 u20 20) u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5963 u82 82),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2527 113),Z6689,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z7390,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5145,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,Z6106,Z1782,Z1782⟩,⟨(R u113 Z2744 113),Z6827,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3463,Z7678,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z917,Z5350,Z917,Z917⟩,⟨(R (R Z2104 u33 33) u42 42),Z6292,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7029,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4768 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5819 u42 42) u106 106),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u38 Z2350 38),Z6570,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3128 63),(R Z7217 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4960,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,Z6010,Z1465,Z1465⟩,⟨(R u113 Z2568 113),(R Z6714 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),Z7484,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z696 u30 30),Z5189,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6150,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2801,Z6881,Z2801,Z2801⟩,⟨Z3521,Z7761,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3774,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1025,Z5404,Z1025,Z1025⟩,⟨Z2219,Z6409,Z2219,Z2219⟩,⟨(R u63 Z3037 63),Z7069,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4842 u42 42) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1318 90),(R (R Z5842 u42 42) u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2398 u102 102),Z6600,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3200 u30 30),(R Z7253 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z579,(R (R Z5037 u42 42) u106 106),Z579,Z579⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6040,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2632 113),(R Z6749 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,Z7602,Z3326,Z3326⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R (R Z5215 u20 20) u42 42) u84 84) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1871,(R Z6186 u82 82),Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R Z6909 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3589,Z7812,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z7835,(R u1 Z9 1)⟩,⟨(R u15 Z738 15),(R (R Z5236 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1897 u33 33),(R Z6198 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2852 127),(R Z6915 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1064,Z5414,Z1064,Z1064⟩,⟨Z2235,Z6430,Z2235,Z2235⟩,⟨(R u127 Z3056 127),Z7099,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4877,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5848 u42 42) u106 106),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6612,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3213 94),(R Z7263 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z584,Z5042,Z584,Z584⟩,⟨(R u94 (R u90 Z1543 90) 94),Z6055,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨Z2645,(R Z6759 u82 82),Z2645,Z2645⟩,⟨Z3352,Z7618,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z757 79),(R (R Z5264 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1942 38),(R Z6227 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6966,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨(R u94 Z1110 94),Z5604,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u100 Z2273 100),Z6479,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3094,Z7135,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4914 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5887 u82 82),Z1388,Z1388⟩,⟨(R u104 Z2497 104),Z6668,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3247 63),(R Z7292 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z608,(R (R Z5071 u20 20) u84 84),Z608,Z608⟩,⟨(R (R Z1628 u24 24) u30 30),Z6090,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2707 49),Z6814,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3418,Z7649,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z789 79),(R (R Z5307 u20 20) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6270,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2943 113),Z7004,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4735,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u88 Z1165 88),(R (R Z5735 u42 42) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2329,Z6555,Z2329,Z2329⟩,⟨Z3114,(R Z7186 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4936 u20 20) u84 84),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1424 90),Z5983,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2541,Z6699,Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z7430,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5168,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6120,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u38 Z2756 38),Z6844,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3489,Z7683,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨(R (R Z939 u17 17) u20 20),Z5369,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6315,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u90 Z2995 90),Z7035,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4778 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5825,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u38 Z2362 38),Z6582,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3154 127),(R Z7223 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4995 u42 42) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1481 94),Z6019,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2575 113),Z6726,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3298 127),Z7576,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z706,(R (R Z5197 u20 20) u84 84),Z706,Z706⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6159,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2806,Z6891,Z2806,Z2806⟩,⟨Z3536,Z7767,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7848,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R (R Z5244 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6203 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2870,Z6923,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u81 81),(R (R Z5436 u42 42) u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2240,Z6440,Z2240,Z2240⟩,⟨(R u127 Z3063 127),Z7104,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R (R Z4883 u42 42) u106 106),Z406,Z406⟩,⟨Z1341,(R (R Z5852 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6619,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,(R Z7270 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z593,Z5051,Z593,Z593⟩,⟨(R u94 Z1550 94),Z6067,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2669 u20 20),Z6767,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3359,Z7623,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z761 15),(R (R (R (R Z5285 u20 20) u42 42) u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u38 Z1947 38) u40 40),Z6234,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6974,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u38 Z263 38),Z3873,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u88 Z1118 88),Z5648,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2278,Z6490,Z2278,Z2278⟩,⟨Z3099,Z7149,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),Z4919,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5942,Z1393,Z1393⟩,⟨(R u49 Z2511 49),Z6678,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),Z7333,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z612,Z5084,Z612,Z612⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6095,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2727 113),Z6819,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3451,Z7658,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z794 79),(R (R Z5311 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6278,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2953 113),Z7012,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4751 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1211 88),Z5748,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2341,Z6560,Z2341,Z2341⟩,⟨Z3119,(R Z7196 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4945 u42 42) u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1432 90),Z5995,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2545 49),Z6704,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),Z7452,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R (R Z5172 u42 42) u106 106),Z669,Z669⟩,⟨(R u100 Z1799 100),Z6132,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2768,Z6858,Z2768,Z2768⟩,⟨Z3496,Z7743,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3762,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z961,Z5393,Z961,Z961⟩,⟨(R Z2135 u97 97),Z6331,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u90 Z3006 90),(R Z7041 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z364,(R (R Z4783 u20 20) u84 84),Z364,Z364⟩,⟨(R (R Z1257 u17 17) u26 26),Z5833,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R Z2371 u42 42),Z6588,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3175,(R Z7233 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z5008,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1529 94),Z6024,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2598 49),(R Z6731 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,Z7592,Z3317,Z3317⟩⟩,⟨⟨Z710,(R (R Z5203 u20 20) u84 84),Z710,Z710⟩,⟨(R u100 Z1859 100),Z6166,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2815 63),Z6899,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3559,Z7791,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R (R (R (R Z5251 u20 20) u42 42) u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1923 u97 97),(R Z6215 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6934,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1082,Z5486,Z1082,Z1082⟩,⟨Z2249,Z6455,Z2249,Z2249⟩,⟨Z3083,Z7113,Z3083,Z3083⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4888 u42 42) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1364,Z5859,Z1364,Z1364⟩,⟨(R Z2475 u40 40),Z6627,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3224,(R Z7283 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z600,Z5055,Z600,Z600⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6079,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6791,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3393,Z7627,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z765 15),(R (R (R (R Z5292 u20 20) u42 42) u84 84) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2002 u40 40),Z6248,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),Z6980,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨Z1142,(R (R Z5680 u42 42) u106 106),Z1142,Z1142⟩,⟨(R u100 Z2288 100),Z6538,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3106,Z7166,Z3106,Z3106⟩⟩,⟨⟨Z459,(R (R Z4924 u20 20) u84 84),Z459,Z459⟩,⟨Z1404,Z5959,Z1404,Z1404⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6683,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3255 127),Z7366,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z616,Z5140,Z616,Z616⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R Z6102 u82 82),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R u113 Z2738 113),Z6824,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,Z7665,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z887 u17 17) u20 20),Z5319,(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨Z2083,Z6286,Z2083,Z2083⟩,⟨Z2965,Z7024,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),Z4764,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 Z1222 88),Z5752,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2345,Z6566,Z2345,Z2345⟩,⟨Z3123,(R Z7200 u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z513 15),Z4953,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1445 u84 84),Z6000,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2549 49),Z6711,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),Z7481,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R (R Z5177 u42 42) u106 106),Z689,Z689⟩,⟨(R u100 Z1846 100),Z6140,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2788,Z6878,Z2788,Z2788⟩,⟨Z3505,Z7747,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3767,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5400 u42 42) u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2209,Z6344,Z2209,Z2209⟩,⟨(R u63 Z3025 63),(R Z7051 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4795,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1287 u81 81),(R (R Z5839 u42 42) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2390,Z6595,Z2390,Z2390⟩,⟨Z3194,(R Z7237 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z565,Z5030,Z565,Z565⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z6034 u82 82),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2621 113),Z6738,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,Z7597,Z3323,Z3323⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z5207 u20 20) u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6172 u82 82),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z2834 127),(R Z6905 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3578,Z7809,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),(R (R Z5257 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1932 38),(R Z6222 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6942,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5507,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6473,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3087,Z7117,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),Z4899,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1377,Z5869,Z1377,Z1377⟩,⟨(R Z2479 u40 40),Z6660,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3238 63),(R Z7287 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z604,(R (R Z5065 u20 20) u84 84),Z604,Z604⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6084,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u84 84),Z6809,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3403,Z7644,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z88,Z88⟩,⟨(R u79 Z785 79),(R (R (R (R Z5296 u20 20) u42 42) u84 84) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2009 104),Z6258,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2929 49),Z6997,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3885,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1158 88),Z5726,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2313,Z6547,Z2313,Z2313⟩,⟨Z3110,Z7171,Z3110,Z3110⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R (R Z4930 u20 20) u42 42) u84 84) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5966,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),Z6691,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z7413,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5146,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,Z6108,Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6828,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3464,Z7679,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,Z5352,Z934,Z934⟩,⟨(R (R Z2105 u33 33) u42 42),Z6298,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7030,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4771 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5821 u42 42) u106 106),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2351,Z6571,Z2351,Z2351⟩,⟨(R u63 Z3140 63),(R Z7218 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4962,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1470 u30 30),Z6011,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2569 113),Z6716,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),Z7486,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,Z5191,Z702,Z702⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6151,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2802 u102 102),Z6883,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3522,Z7762,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3793,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1046 u17 17),Z5406,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2225,Z6410,Z2225,Z2225⟩,⟨(R u127 Z3045 127),Z7070,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z390,(R (R Z4852 u42 42) u106 106),Z390,Z390⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5843 u42 42) u106 106),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6607,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3201 u30 30),(R Z7254 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z580,(R (R Z5038 u42 42) u106 106),Z580,Z580⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6043,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2633 113),(R Z6751 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,Z7604,Z3327,Z3327⟩⟩,⟨⟨Z719,(R (R Z5218 u20 20) u84 84),Z719,Z719⟩,⟨(R u38 Z1873 38),(R Z6187 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2846 127),(R Z6911 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3591,Z7813,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29196 ok29196)
